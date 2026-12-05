"""The twelve pre-specified Package B held-out inputs and their paired report."""
from __future__ import annotations

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
from statistics import median
import sys

from check_tree_budget_paired_parser import instance as encode_instance

VERIFY = Path(__file__).resolve().parents[1] / "verification"
sys.path.insert(0, str(VERIFY / "runs/2026-11-25-package-c-orbit"))
import check_package_c_oracle as oracle


def wire(spec, demand, m, budget):
    fees = list(map(Fraction, spec["s"]))
    return encode_instance(m, spec["root"], spec["parents"], demand,
                           [s.numerator for s in fees], [s.denominator for s in fees],
                           budget.numerator, budget.denominator)


def heldout_cases(frozen):
    bank = json.loads((VERIFY / "fixtures/package_b_holdout_v1.json").read_text(encoding="utf-8"))
    cases = []
    for spec in bank["small_pairs"]:
        tree = oracle.RootedTree(len(spec["parents"]), spec["root"], tuple(spec["parents"]))
        best = Fraction(spec["optimum"])
        below = Fraction(spec["below"])
        region = oracle.oracle_region(tree, spec["H"], list(map(Fraction, spec["s"])), spec["m"])
        if region != oracle.lower_q(best) or below >= best:
            raise ValueError(f"independent labeled optimum disagrees for {spec['name']}")
        for suffix, budget, flag in (("tight", best, 1), ("below", below, 0)):
            cases.append(dict(name=f"{spec['name']}_{suffix}", expected=flag,
                              x=wire(spec, spec["H"], spec["m"], budget)))

    spec = bank["scale_family"]
    tree = oracle.RootedTree(len(spec["parents"]), spec["root"], tuple(spec["parents"]))
    fees, budget = list(map(Fraction, spec["s"])), Fraction(spec["optimum"])
    for k in spec["factors"]:
        m, demand = k * spec["m"], [k * h for h in spec["H"]]
        witness = [(tuple(row), k) for row in spec["base_rows"]]
        total_cost = sum(h * tree.linear_weight(fees, v) for v, h in enumerate(demand))
        if total_cost != m * budget or not oracle.check_certificate(tree, demand, m, fees, budget, witness):
            raise ValueError(f"scaled witness or mean lower bound failed for m={m}")
        cases.append(dict(name=f"{spec['name']}_m{m}", expected=1, m=m, x=wire(spec, demand, m, budget)))

    wires = {case["x"] for case in cases}
    if (len(cases) != 12 or len(wires) != len(cases) or len({c["name"] for c in cases}) != len(cases)
            or wires.intersection(c["x"] for c in frozen)):
        raise ValueError("expected twelve distinct new cases and unique names")
    return cases


def append_report(out, cases, records, summary, methods):
    """Use the same-round comparisons. A censored point breaks a size interval."""
    reps = summary["repetitions"]
    index = {(r["case"], r["method"], r["rep"]): r for r in records}
    required = {(c["name"], method, rep) for c in cases for method in methods for rep in range(reps)}
    if set(index) != required or len(records) != len(required):
        raise ValueError("missing or duplicate held-out trial")
    if not summary["result"].startswith("complete"):
        return

    lines = ["", "## 留出样例", "", f"共 {len(cases)} 个不同输入，{len(records)} 次尝试。"
             f"本轮 {summary['fresh_distinct']} 对不同成功位串通过原生 A。", "",
             "| 方法 | 实际状态与次数 |", "|---|---|"]
    for method in methods:
        counts = Counter(r["status"] for r in records if r["method"] == method)
        lines.append(f"| {method} | " + ", ".join(f"{s} × {n}" for s, n in sorted(counts.items())) + " |")
    lines.extend(["", "| 实例 | 分组命中 | 回退 | 预检拒绝 | 路径未知 | 同轮混合减 ordered 中位 ms [范围] |",
                  "|---|---:|---:|---:|---:|---|"])
    hits = all_hit = positives = 0
    for case in cases:
        name = case["name"]
        hybrid = [index[name, "hybrid", rep] for rep in range(reps)]
        paths = Counter(r.get("path") for r in hybrid)
        grouped = sum(r["status"] == "feasible" and r.get("path") == "groups" for r in hybrid)
        if case["expected"]:
            positives += 1
            hits += grouped
            all_hit += int(grouped == reps)
        deltas = []
        for rep, r in enumerate(hybrid):
            direct = index[name, "ordered", rep]
            if r.get("path") == "ordered" and r.get("expected_match") and direct.get("expected_match"):
                deltas.append((r["wall_ns"] - direct["wall_ns"]) / 1e6)
        delta = (f"{median(deltas):+.3f} [{min(deltas):+.3f}, {max(deltas):+.3f}]"
                 if len(deltas) == reps else "—")
        early = sum(r["status"] == "infeasible_exact" for r in hybrid)
        lines.append(f"| {name} | {grouped} | {paths['ordered']} | {early} | {paths[None]} | {delta} |")
    if positives:
        lines.extend(["", f"在 {positives} 个可行留出输入中，有 {all_hit} 个每轮均由分组直接解决。"
                      f"按尝试数计算，分组直接命中 {hits}/{positives * reps} 次。"])
    lines.extend(["", "回退差值含整数模型、检查与通信的波动。", "", "### 同一棵树上的规模比较", ""])

    ladder = sorted((c for c in cases if "m" in c), key=lambda c: c["m"])
    if len(ladder) == 4:
        lines += ["| 路线数 | 普通 MILP / 混合 | ordered / 混合 | 原生 C / 混合 |", "|---:|---:|---:|---:|"]
        ratios = {method: [] for method in methods[1:]}
        for c in ladder:
            cells = []
            for method in methods[1:]:
                value = summary["cases"][c["name"]][method].get("median_paired_time_over_hybrid")
                ratios[method].append(value)
                cells.append("—" if value is None else f"{value:.3f}")
            lines.append(f"| {c['m']} | " + " | ".join(cells) + " |")
        lines.append("")
        for method, values in ratios.items():
            comparable, changes = 0, []
            ties = [str(c["m"]) for c, value in zip(ladder, values) if value == 1]
            for j, (a, b) in enumerate(zip(values, values[1:])):
                if a is None or b is None:
                    continue
                comparable += 1
                if min(a, b) < 1 < max(a, b):
                    changes.append(f"{ladder[j]['m']}–{ladder[j + 1]['m']}")
            lines.append(f"- {method} 有 {comparable}/3 个可比相邻区间。严格换序区间为 "
                         f"{', '.join(changes) or '无'}。比值恰为 1 的规模为 {', '.join(ties) or '无'}。")
    else:
        lines.append("本次选择只覆盖部分规模。正式四点比较在全套运行后报告。")
    with (out / "LOCAL_RESULTS.md").open("a", encoding="utf-8") as output:
        output.write("\n".join(lines) + "\n")
