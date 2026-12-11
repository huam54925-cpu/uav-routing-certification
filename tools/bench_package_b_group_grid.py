#!/usr/bin/env python3
"""Frozen 16-input, five-pair Package B epsilon grid. Run with lake env python."""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction as F
import json
import os
from pathlib import Path
import platform
import sys
import tempfile

import bench_package_b_native as bench
from bench_package_b_retry import WARM, summarize
from check_package_b_group_completeness import require
from package_b_holdout import wire
from package_b_local import ROOT, check_with_a, digest, revision, save_json, tsv
from tree_budget_fast import Instance, orbit

FIXTURE = ROOT/'verification/fixtures/package_b_holdout_v1.json'
FIXTURE_SHA = 'cbb6bb04fe10d877fafe0d211952f6af23ed1dca196826d750eb3b29353261df'
METHODS = ('hybrid', 'hybrid-retry')
EPSILONS = ('0', '1/8', '1/4', '1/2')
REPS = 5


def frozen_cases():
    require(bench.file_hash(FIXTURE) == FIXTURE_SHA, 'holdout fixture changed')
    spec = json.loads(FIXTURE.read_text(encoding='utf-8'))['scale_family']
    require(spec['factors'] == [1, 2, 8, 32], 'scale factors changed')
    selected = []
    for k in spec['factors']:
        m, H = k*spec['m'], [k*h for h in spec['H']]
        for eps in EPSILONS:
            T = F(4)*(1+F(eps))
            x = wire(spec, H, m, T)
            I = Instance.read(dict(root=spec['root'], parents=spec['parents'], H=H,
                                   m=m, s=spec['s'], T=str(T)))
            require(I.wire() == x, 'wire constructors disagree')
            witness = [(tuple(row), k) for row in spec['base_rows']]
            require(all(I.tree.row_cost(I.s, row) == 4 for row, _ in witness),
                    'base witness no longer costs 4 per route')
            require(sum(h*I.tree.linear_weight(I.s, v) for v, h in enumerate(H)) == 4*m,
                    'mean lower bound changed')
            require(orbit.check_certificate(I.tree, H, m, I.s, T, witness), 'bad witness')
            selected.append(dict(name=f'm{m}_e{eps.replace("/", "_")}', m=m, k=k,
                                 epsilon=eps, T=str(T), expected=True, x=x,
                                 x_sha256=digest(x.encode()),
                                 predicted_paths={'hybrid': 'ordered' if T < 5 else 'groups',
                                                  'hybrid-retry': 'groups_retry' if T < 5 else 'groups'}))
    require(len(selected) == 16 and len({c['x'] for c in selected}) == 16,
            'grid must have sixteen distinct inputs')
    require(WARM not in {c['x'] for c in selected}, 'warm-up must be independent')
    return selected


def read_jsonl(path):
    return [json.loads(line) for line in path.read_text(encoding='utf-8').splitlines()]


def verify_pairs(out, tag, pairs, verifier):
    path = out/f'{tag}-verify.tsv'
    path.write_bytes(tsv((1, x, y) for x, y in sorted(pairs)))
    receipt = check_with_a([str(verifier)], path, len(pairs), 0, out/f'{tag}-a.log')
    return dict(distinct=len(pairs), accepted=len(pairs), rejected=0, receipt=receipt,
                corpus_sha256=bench.file_hash(path))


def observed_summary(cases, records, checked):
    # The reused paired summarizer rejects missing/duplicate/extra combination keys.
    table = summarize(cases, records, METHODS, REPS, checked)
    for c in cases:
        for method in METHODS:
            rr = [r for r in records if r['case'] == c['name'] and r['method'] == method]
            table[c['name']][method]['completed'] = sum(
                r['status'] == 'feasible' and r.get('expected_match') is True for r in rr)
    return table


def audit_trials(cases, records, outputs):
    """Check actual rotation, parameter identity, warm-up and raw certificate coverage."""
    expected = [(rep, ci, pos, METHODS[(rep+ci+pos) % 2])
                for rep in range(REPS) for ci in range(len(cases)) for pos in range(2)]
    require(len(records) == len(expected), 'wrong number of target records')
    raw = {tuple(r['key']): r for r in outputs if r['stage'] == 'formal'}
    require(len(raw) == sum(r['stage'] == 'formal' for r in outputs), 'duplicate raw output key')
    for r, (rep, ci, pos, method) in zip(records, expected):
        c = cases[ci]
        require((r['rep'], r['input_index'], r['position'], r['method']) == (rep, ci, pos, method),
                'wrong serial pairing order')
        require(all(r[k] == c[k] for k in ('m', 'epsilon', 'T', 'x_sha256'))
                and r['case'] == c['name'], 'wrong input identity')
        if r['status'] == 'feasible':
            require(r['warmup_path'] == 'ordered', 'warm-up did not use ordered')
            item = raw[('formal', c['name'], method, rep)]
            require(item['x'] == c['x'] and digest(item['y'].encode()) == r['y_sha256'],
                    'measured certificate not covered by raw output')


async def run(out, correctness):
    import numpy
    import scipy
    verifier = ROOT/'.lake/build/bin'/('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    accepted = json.loads((correctness/'correctness.json').read_text(encoding='utf-8'))
    require(accepted['result'] == 'passed' and accepted['parameter_regions'] == 240
            and accepted['budget_points'] == 720 and accepted['directed_regressions'] == 2,
            'complete correctness acceptance is required before timing')
    for name, sha in accepted['source_sha256'].items():
        require(bench.file_hash(ROOT/Path(name.replace('\\', '/'))) == sha,
                'correctness source changed; rerun acceptance')
    require(bench.file_hash(verifier) == accepted['verifier_sha256'], 'verifier changed')
    require(bench.file_hash(correctness/'correctness-verify.tsv') == accepted['corpus_sha256'],
            'correctness corpus changed')
    selected = frozen_cases()
    save_json(out/'frozen-inputs.json', selected)
    (out/'targets.tsv').write_bytes(tsv((c['name'], c['m'], c['epsilon'], c['T'], c['x'])
                                      for c in selected))
    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    source_paths = [ROOT/'tools'/name for name in (
        'tree_budget_fast.py', 'bench_package_b_native.py', 'bench_package_b_retry.py',
        'package_b_holdout.py', 'package_b_local.py', 'bench_package_b_group_grid.py',
        'check_package_b_group_completeness.py')]
    source_paths += [Path(orbit.__file__), ROOT/'lean-toolchain', ROOT/'lake-manifest.json']
    settings = dict(started_utc=datetime.now(timezone.utc).isoformat(), source_revision=revision(),
                    python=sys.version, executable=sys.executable, platform=platform.platform(),
                    machine=platform.node(), cpu=platform.processor(), logical_cpus=os.cpu_count(),
                    numpy=numpy.__version__, scipy=scipy.__version__,
                    lean_toolchain=(ROOT/'lean-toolchain').read_text().strip(),
                    fixture_sha256=FIXTURE_SHA, targets_sha256=bench.file_hash(out/'targets.tsv'),
                    frozen_sha256=bench.file_hash(out/'frozen-inputs.json'),
                    verifier_sha256=bench.file_hash(verifier),
                    source_sha256={p.relative_to(ROOT).as_posix(): bench.file_hash(p) for p in source_paths},
                    correctness_directory=str(correctness),
                    correctness_summary_sha256=bench.file_hash(correctness/'correctness.json'),
                    methods=METHODS, reps=REPS, wall_seconds=4, milp_seconds=2, max_vars=200000,
                    warmup=dict(x_sha256=digest(WARM.encode()), wall_seconds=60, milp_seconds=5,
                                expected_path='ordered'),
                    threads={k: env[k] for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS')})
    save_json(out/'settings.json', settings)  # Freeze all inputs before the first timed call.
    logs = out/'workers'; logs.mkdir()
    pairs = {tag: set() for tag in ('correctness', 'smoke', 'formal', 'warmup')}
    occurrences = Counter()
    for r in read_jsonl(correctness/'correctness-outputs.jsonl'):
        pairs['correctness'].add((r['x'], r['y'])); occurrences['correctness'] += 1
    require(digest(tsv((1, x, y) for x, y in sorted(pairs['correctness']))) == accepted['corpus_sha256'],
            'correctness raw outputs do not match accepted corpus')

    with (out/'outputs.jsonl').open('w', encoding='utf-8') as outputs:
        def capture(tag, x, y, key):
            pairs[tag].add((x, y)); occurrences[tag] += 1
            outputs.write(json.dumps(dict(stage=tag, key=key, x=x, y=y))+'\n'); outputs.flush()

        async def query(c, method, rep, ci, position, stage):
            command = [sys.executable, str(ROOT/'tools/bench_package_b_retry.py'), '--worker', method]
            r, y = await bench.trial(command, c['x'], 4,
                                    logs/f'{stage}-{rep}-{ci}-{method}.log', env,
                                    warm=WARM, expected_warm_path='ordered')
            key = [stage, c['name'], method, rep]
            if 'warmup_y' in r:
                wy = r.pop('warmup_y'); capture('warmup', WARM, wy, key)
                r['warmup_y_sha256'] = digest(wy.encode())
            r.update(case=c['name'], method=method, rep=rep, input_index=ci, position=position,
                     stage=stage, m=c['m'], epsilon=c['epsilon'], T=c['T'], x_sha256=c['x_sha256'])
            if r['status'] == 'feasible':
                capture(stage, c['x'], y, key); r['y_sha256'] = digest(y.encode())
                if not bench.valid_witness(c['x'], y):
                    r['status'] = 'python_rejected'
            r['expected_match'] = r['status'] == 'feasible'
            r['predicted_path_match'] = r.get('path') == c['predicted_paths'][method]
            print(stage, rep+1, c['name'], method, r['status'], r.get('path'), flush=True)
            return r

        smoke = []
        with (out/'smoke.jsonl').open('w', encoding='utf-8') as stream:
            for ci in (0, 2):
                for pos, method in enumerate(METHODS):
                    r = await query(selected[ci], method, 0, ci, pos, 'smoke')
                    smoke.append(r); stream.write(json.dumps(r)+'\n'); stream.flush()
        verify_pairs(out, 'smoke', pairs['smoke'], verifier)
        verify_pairs(out, 'smoke-warmup', pairs['warmup'], verifier)
        require(all(r['expected_match'] and r['predicted_path_match'] for r in smoke),
                'smoke failed; preserve records and investigate before formal timing')

        records = []
        with (out/'trials.jsonl').open('w', encoding='utf-8') as stream:
            for rep in range(REPS):
                for ci, c in enumerate(selected):
                    for pos in range(2):
                        method = METHODS[(rep+ci+pos) % 2]
                        r = await query(c, method, rep, ci, pos, 'formal')
                        records.append(r); stream.write(json.dumps(r)+'\n'); stream.flush()

    audit_trials(selected, records, read_jsonl(out/'outputs.jsonl'))
    receipts = {}
    for stage, ps in pairs.items():
        receipts[stage] = dict(occurrences=occurrences[stage], **verify_pairs(out, stage, ps, verifier))
    union = set().union(*pairs.values())
    receipts['union'] = verify_pairs(out, 'all', union, verifier)
    for name, sha in settings['source_sha256'].items():
        require(bench.file_hash(ROOT/name) == sha, 'source changed during run')
    require(bench.file_hash(out/'targets.tsv') == settings['targets_sha256'] and
            bench.file_hash(out/'frozen-inputs.json') == settings['frozen_sha256'], 'inputs changed')
    limits = [r for r in records if r['status'] in bench.LIMITS]
    errors = [r for r in records if r['status'] != 'feasible' and r['status'] not in bench.LIMITS]
    mismatches = [r for r in records if not r['predicted_path_match']]
    report = dict(result='failed' if errors else ('complete_with_limits' if limits else 'complete'),
                  trials=len(records), limits=len(limits), errors=len(errors),
                  prediction_mismatches=len(mismatches),
                  statuses=dict(Counter(r['status'] for r in records)),
                  paths={m: dict(Counter(r.get('path', 'unknown') for r in records if r['method'] == m))
                         for m in METHODS},
                  warmup_paths=dict(Counter(r.get('warmup_path', 'unknown') for r in smoke+records)),
                  package_a=receipts, cases=observed_summary(selected, records, True),
                  trials_sha256=bench.file_hash(out/'trials.jsonl'),
                  outputs_sha256=bench.file_hash(out/'outputs.jsonl'),
                  finished_utc=datetime.now(timezone.utc).isoformat())
    save_json(out/'summary.json', report)
    render(out)
    print(report['result'], out/'summary.json', flush=True)
    return int(bool(errors))


def render(out, figure=None):
    """Recompute table and plot from measured records, never predicted path labels."""
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.colors import ListedColormap, TwoSlopeNorm
    import numpy as np

    settings = json.loads((out/'settings.json').read_text(encoding='utf-8'))
    report = json.loads((out/'summary.json').read_text(encoding='utf-8'))
    require(bench.file_hash(out/'trials.jsonl') == report['trials_sha256'], 'trials changed')
    require(bench.file_hash(out/'outputs.jsonl') == report['outputs_sha256'], 'raw outputs changed')
    require(bench.file_hash(out/'frozen-inputs.json') == settings['frozen_sha256'], 'freeze changed')
    cases = json.loads((out/'frozen-inputs.json').read_text(encoding='utf-8'))
    for tag, data in report['package_a'].items():
        file_tag = 'all' if tag == 'union' else tag
        require(bench.file_hash(out/f'{file_tag}-verify.tsv') == data['corpus_sha256'], 'A corpus changed')
        require((out/f'{file_tag}-a.log').read_text().splitlines()[-1] == data['receipt'], 'A receipt changed')
    records = read_jsonl(out/'trials.jsonl')
    audit_trials(cases, records, read_jsonl(out/'outputs.jsonl'))
    table = observed_summary(cases, records, True)
    require(table == report['cases'], 'saved aggregates disagree with raw observations')
    lines = ['| m | ε | T | 完成 hybrid / retry | hybrid 中位 ms | retry 中位 ms | 同轮 Δ 中位 ms | 五轮 Δ 范围 ms |',
             '|---:|---:|---:|---|---:|---:|---:|---|']
    for c in cases:
        g = table[c['name']]; a, b = [g[m] for m in METHODS]; p = g.get('paired')
        fmt = lambda x: '—' if x is None else f'{x:.4f}'
        delta = '—' if not p else f"{p['new_minus_old_ms']:+.4f}"
        span = '—' if not p else '[{:+.4f}, {:+.4f}]'.format(*p['delta_range_ms'])
        lines.append(f"| {c['m']} | {c['epsilon']} | {c['T']} | {a['completed']}/5 / {b['completed']}/5 | "
                     f"{fmt(a['median_ms'])} | {fmt(b['median_ms'])} | {delta} | {span} |")
    (out/'table.md').write_text('\n'.join(lines)+'\n', encoding='utf-8')
    fig, axes = plt.subplots(1, 3, figsize=(15, 5.4), layout='constrained')
    paths = ('ordered', 'groups_retry', 'groups', 'mixed / incomplete')
    colors = ['#e69f00', '#56b4e9', '#009e73', '#aaaaaa']
    ms = (3, 6, 24, 96)
    for ax, method in zip(axes[:2], METHODS):
        data = np.full((4, 4), 3); labels = {}
        for c in cases:
            i, j = EPSILONS.index(c['epsilon']), ms.index(c['m'])
            g = table[c['name']][method]; ps = g['paths']
            if g['completed'] == 5 and len(ps) == 1 and next(iter(ps)) in paths:
                data[i, j] = paths.index(next(iter(ps)))
            labels[i, j] = '\n'.join(f'{p}\n{n}/5' for p, n in ps.items())
            if g['completed'] < 5:
                labels[i, j] += '\n' + ', '.join(f'{s}:{n}' for s, n in g['statuses'].items())
        ax.imshow(data, origin='lower', cmap=ListedColormap(colors), vmin=-.5, vmax=3.5, aspect='auto')
        for (i, j), label in labels.items():
            ax.text(j, i, label, ha='center', va='center', fontsize=9)
        ax.set_title(method+' — measured paths')
    ds = np.full((4, 4), np.nan)
    for c in cases:
        p = table[c['name']].get('paired')
        if p:
            ds[EPSILONS.index(c['epsilon']), ms.index(c['m'])] = p['new_minus_old_ms']
    bound = max(float(np.nanmax(np.abs(ds))) if np.isfinite(ds).any() else 1, .001)
    im = axes[2].imshow(ds, origin='lower', aspect='auto', cmap='RdBu_r',
                        norm=TwoSlopeNorm(vmin=-bound, vcenter=0, vmax=bound))
    for i in range(4):
        for j in range(4):
            value = ds[i, j]
            label = 'incomplete' if not np.isfinite(value) else f'{value:+.3f}'
            axes[2].text(j, i, label, ha='center', va='center', fontsize=10,
                         color='white' if np.isfinite(value) and abs(value) > .55*bound else 'black')
    axes[2].set_title('Paired median Δ (retry − hybrid)')
    fig.colorbar(im, ax=axes[2], label='ms · negative = retry faster', shrink=.82)
    for ax in axes:
        ax.set_xticks(range(4), ms); ax.set_yticks(range(4), EPSILONS)
        ax.set_xlabel('Routes m'); ax.set_ylabel('ε = (T − 4) / 4')
    fig.suptitle('Package B · frozen unequal-fee family · 5 paired rounds per cell\n'
                 'Measured end-to-end target time; startup, warm-up and external verification excluded', fontsize=12)
    figure = figure or out/'efficiency.svg'
    figure.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(figure, metadata={'Date': None})
    fig.savefig(out/'efficiency.png', dpi=180)
    plt.close(fig)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--correctness', type=Path)
    ap.add_argument('--output', type=Path)
    ap.add_argument('--render', type=Path, help='regenerate figure/table from a completed run')
    ap.add_argument('--figure', type=Path, help='selected publication figure destination with --render')
    args = ap.parse_args()
    if args.render:
        render(args.render.resolve(), args.figure)
        return 0
    if not args.correctness:
        ap.error('--correctness with a passed acceptance directory is required')
    base = ROOT/'verification/runs/package-b-group-grid'
    base.mkdir(parents=True, exist_ok=True)
    out = (args.output or Path(tempfile.mkdtemp(prefix='grid-', dir=base))).resolve()
    if not out.is_relative_to((ROOT/'verification/runs').resolve()):
        ap.error('raw output must stay under verification/runs')
    if out.exists() and any(out.iterdir()):
        ap.error('use a fresh output directory')
    out.mkdir(parents=True, exist_ok=True)
    print('Grid directory:', out, flush=True)
    return asyncio.run(run(out, args.correctness.resolve()))


if __name__ == '__main__':
    raise SystemExit(main())
