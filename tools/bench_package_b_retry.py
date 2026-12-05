"""Paired sibling-leaf retry experiments; run with lake env python from the repo."""
from __future__ import annotations

import argparse
import asyncio
from collections import Counter
import json
import os
from pathlib import Path
import platform
from statistics import median
import sys
import tempfile

import bench_package_b_native as bench
from package_b_local import ROOT, check_with_a, digest, materialize, revision, save_json, tsv
from tree_budget_fast import Instance, export, orbit

FIXTURE = ROOT / 'verification/fixtures/package_b_retry_v1.json'
FIXTURE_HASH = '204abe132716f7ff461dbe8a19bb88da515562002b7c83fd56a0b32d314409ee'
WARM_DATA = dict(root=0, parents=[0, 0, 1, 1], H=[0, 2, 4, 1],
                 s=[0, 0, 2, 4], m=2, T=6)
WARM = Instance.read(WARM_DATA).wire()


def cases(out, suite):
    frozen = materialize(out)
    holdout = materialize(out, 'holdout')
    if suite == 'fallback':
        return holdout
    if suite == 'diagnostic':
        return [c for c in holdout if 'm' in c]
    if digest(FIXTURE.read_bytes()) != FIXTURE_HASH:
        raise ValueError('retry v1 fixture differs from the pre-timing freeze')
    bank = json.loads(FIXTURE.read_text(encoding='utf-8'))['cases']
    result = []
    for c in bank:
        I = Instance.read(c['data'])
        witness = [(tuple(row), k) for k, row in c['witness']]
        if not c['expected'] or not orbit.check_certificate(I.tree, I.H, I.m, I.s, I.T, witness):
            raise ValueError(f"invalid fixed feasible witness: {c['name']}")
        result.append(dict(name=c['name'], expected=True, x=I.wire()))
    xs = {c['x'] for c in result}
    if (len(bank) != 12 or len(xs) != 12 or len({c['name'] for c in result}) != 12
            or xs & {c['x'] for c in frozen + holdout} or WARM in xs):
        raise ValueError('expected twelve distinct new inputs, separate from warm-up')
    return result


def summarize(selected, records, methods, reps, checked):
    index = {(r['case'], r['method'], r['rep']): r for r in records}
    wanted = {(c['name'], m, i) for c in selected for m in methods for i in range(reps)}
    if len(records) != len(wanted) or set(index) != wanted:
        raise ValueError('missing, duplicate or unexpected paired trial')
    table = {}
    for c in selected:
        name = c['name']
        group, times = {}, {}
        for m in methods:
            rr = [index[name, m, i] for i in range(reps)]
            full = checked and all(r.get('expected_match') and r['status'] in bench.DECISIONS for r in rr)
            values = [r['wall_ns'] for r in rr] if full else None
            group[m] = dict(statuses=dict(Counter(r['status'] for r in rr)),
                            paths=dict(Counter(r.get('path', 'unknown') for r in rr)),
                            median_ms=median(values)/1e6 if full else None)
            if full:
                times[m] = values
        if all(m in times for m in methods):
            old, new = (times[m] for m in methods)
            ds = [(n-o)/1e6 for o, n in zip(old, new)]
            group['paired'] = dict(new_minus_old_ms=median(ds), delta_range_ms=[min(ds), max(ds)],
                                   old_over_new=median(o/n for o, n in zip(old, new)))
        table[name] = group
    return table


async def run(args):
    import numpy
    import scipy
    base = ROOT / 'verification/runs/package-b-retry'
    base.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=args.suite+'-', dir=base))
    print('Run directory:', out, flush=True)
    selected = cases(out, args.suite)
    targets = tsv((c['name'], int(c['expected']), c['x']) for c in selected)
    (out/'targets.tsv').write_bytes(targets)
    if args.check:
        print('Checked', len(selected), 'inputs; targets SHA256', digest(targets), flush=True)
        return 0
    methods = ('hybrid', 'hybrid-plain' if args.suite == 'fallback' else 'hybrid-retry')
    verifier = ROOT / '.lake/build/bin' / ('bWireVerify.exe' if os.name == 'nt' else 'bWireVerify')
    if not verifier.is_file():
        raise FileNotFoundError('build bWireVerify first; run this script with lake env python')
    env = os.environ.copy()
    env.update(OPENBLAS_NUM_THREADS='1', OMP_NUM_THREADS='1', MKL_NUM_THREADS='1')
    report = dict(suite=args.suite, methods=methods, source_revision=revision(),
                  python=sys.version, platform=platform.platform(), cpu=platform.processor(),
                  numpy=numpy.__version__, scipy=scipy.__version__, fixture_sha256=FIXTURE_HASH,
                  targets_sha256=digest(targets), verifier_sha256=bench.file_hash(verifier),
                  source_sha256={n: bench.file_hash(ROOT/'tools'/n) for n in
                                 ('tree_budget_fast.py', 'bench_package_b_native.py', 'bench_package_b_retry.py')},
                  reps=args.reps, wall=4, milp_seconds=2, max_vars=200000,
                  warmup=dict(x_sha256=digest(WARM.encode()), seconds=60, milp_seconds=5),
                  threads={k: env[k] for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS')})
    save_json(out/'settings.json', report)
    logs = out/'workers'; logs.mkdir()
    records, distinct, warm_pairs = [], set(), set()
    with (out/'trials.jsonl').open('w', encoding='utf-8') as stream:
        for rep in range(args.reps):
            for ci, c in enumerate(selected):
                for j in range(2):
                    method = methods[(rep+ci+j) % 2]
                    command = [sys.executable, str(Path(__file__).resolve()), '--worker', method]
                    expected_path = 'plain' if method == 'hybrid-plain' else 'ordered'
                    r, y = await bench.trial(command, c['x'], 4, logs/f'{rep}-{ci}-{method}.log', env,
                                             warm=WARM, expected_warm_path=expected_path)
                    if 'warmup_y' in r:
                        wy = r.pop('warmup_y'); warm_pairs.add((WARM, wy))
                        r['warmup_y_sha256'] = digest(wy.encode())
                    r.update(case=c['name'], method=method, rep=rep, x_sha256=digest(c['x'].encode()))
                    if r['status'] == 'feasible':
                        distinct.add((c['x'], y)); r['y_sha256'] = digest(y.encode())
                        if not bench.valid_witness(c['x'], y):
                            r['status'] = 'python_rejected'
                    if r['status'] in bench.DECISIONS:
                        r['expected_match'] = (r['status'] == 'feasible') == bool(c['expected'])
                    records.append(r); stream.write(json.dumps(r)+'\n'); stream.flush()
                    print(rep+1, c['name'], method, r['status'], r.get('path'), flush=True)
    receipts = {}
    for tag, pairs in [('fresh', distinct), ('warmup', warm_pairs)]:
        path = out/f'{tag}-verify.tsv'; path.write_bytes(tsv((1,x,y) for x,y in sorted(pairs)))
        receipts[tag] = check_with_a([str(verifier)], path, len(pairs), 0, out/f'{tag}-a.log') if pairs else 'no positives'
    errors = [r for r in records if r['status'] not in bench.DECISIONS | bench.LIMITS
              or r.get('expected_match') is False]
    result = 'failed' if errors else ('complete_with_limits' if any(r['status'] in bench.LIMITS for r in records) else 'complete')
    report.update(result=result, trials=len(records), errors=len(errors), fresh_distinct=len(distinct),
                  warmup_distinct=len(warm_pairs), package_a=receipts,
                  cases=summarize(selected, records, methods, args.reps, True))
    save_json(out/'summary.json', report)
    print(result, out/'summary.json', flush=True)
    return int(bool(errors))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--suite', choices=['diagnostic','new','fallback'], default='new')
    ap.add_argument('--reps', type=int, default=5)
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--worker', choices=['hybrid','hybrid-retry','hybrid-plain'])
    args = ap.parse_args()
    if args.reps < 1:
        ap.error('positive repetitions required')
    if args.worker:
        bench.python_worker(args.worker, 2, 200000, warm=WARM)
        return 0
    return asyncio.run(run(args))


if __name__ == '__main__':
    raise SystemExit(main())
