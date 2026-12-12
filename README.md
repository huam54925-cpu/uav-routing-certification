# UAV Routing Certification

**Verified tree routing: short certificates, exact solvers, and measured search.**

Can an integer flow on a rooted tree be decomposed into depot routes, each within its own service budget? This repository develops the mathematics, Lean 4 proofs, executable certificate checkers, and search algorithms for that question. The current research connects **polynomial verification**, **exact optimization modulo route permutations**, and **practical external search** through a shared certificate format.

[Results](#research-results) · [Route labels](#when-route-labels-matter) · [Experiments](#measured-search-behavior) · [Reproduce](#reproduce-and-audit) · [Source map](#further-reading)

*Research overview updated December 12, 2026. Each linked report records its own validation date and scope.*

```mermaid
flowchart LR
    I["Tree instance<br/>flow, fees, route count, budget"] --> B["B · External search<br/>grouping + MILP"]
    I --> C["C · Verified exact solver<br/>route-permutation orbits"]
    B --> W["Candidate sparse certificate"]
    C --> W
    W --> A["A · Binary certificate verifier"]
    A --> R["Accepted certificate<br/>legal budgeted routes"]
```

Package A checks the supplied witness. Package C also characterizes the entire feasible-budget region. Package B supplies candidates through Python/SciPy; its successful outputs are replayed through A. A timeout or search limit remains an unresolved query, and accepting a witness alone does not certify optimality.

## Research results

| Research question | Established result | Evidence and entry point |
| --- | --- | --- |
| **What does a route certificate capture?** | Exact equivalence between budget-feasible tree routes and flow compatibility together with an edge-count matrix satisfying column sums, one depot departure per row, ancestor closure, and row budgets. Rows can be realized as routes. | **Lean.** [Tree-budget criterion](LeanCompletion/UAV/TreeBudgetCriterion.lean), [matrix theorem and model](docs/TREE_BUDGET_MATRIX.md). |
| **A — Can binary instances have efficiently checkable witnesses?** | Every feasible instance has a sparse certificate of quadratic bit length. A standard TM2 machine verifies the binary language in polynomial time, yielding a formal NP-membership theorem. | **Lean.** [`UAVProof.A4Verifier.tree_budget_inNP`](LeanCompletion/UAV/TreeBudgetVerifierNP.lean), [A0–A4 acceptance record](docs/TREE_BUDGET_TM2_VERIFIER.md). |
| **C — Can search identify routes up to permutation?** | Joint activity/cost histograms characterize route-permutation orbits. Exact joins yield a solver for the feasible-budget region: empty, all rational budgets, or a least feasible budget. Certificate reconstruction connects the solver to A. | **Lean.** [Orbit region theorem](verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitRegion.lean), [certificate solver](verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitCert.lean), [A bridge](verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitPackageABridge.lean). |
| **B — What does a fixed exterior need to know?** | On a finite rooted tree, the active labels and the linear cost of each row suffice for the same checker result under the root-child cap. | **Lean.** [Boundary key theorem](LeanCompletion/UAV/TreeBudgetBoundaryKey.lean), [proof and tests](docs/PACKAGE_B_BOUNDARY_KEY.md). |
| **B — How many explicit representatives are necessary?** | In the five-vertex family, fixed labels require all positive compositions. Permuting whole interior rows reduces the minimum to one per integer partition with exactly $m$ parts. | **Lean.** [Labeled count](docs/PACKAGE_B_FIVE_VERTEX_COUNT.md), [permutation and partition theorems](docs/PACKAGE_B_FIVE_VERTEX_PERM.md). |
| **B — When is first-pass grouping complete?** | An exact minimum-budget formula and order-independent completeness for a whole tree consisting of one nonroot parent and equal-effective-fee leaves. | **Paper proof + independent exhaustive checks, December 11.** [Theorem, assumptions, and 720 budget checks](docs/PACKAGE_B_GROUP_COMPLETENESS.md). This grouping theorem is not yet formalized in Lean. |

Polynomial verification concerns the size and checking of a witness; the exact search algorithms do not have a general polynomial-time guarantee. The formal NP-membership result is also distinct from the [strict-hub reduction and its remaining machine-cost obligations](docs/HUB_REDUCTION_ENCODING_STATUS.md).

<details>
<summary>Model and scope</summary>

Routes start and end at the depot, have a nonempty internal visit list, never visit the depot internally, and have distinct consecutive vertices. Task vertices may be revisited; every visit incurs its service fee. Demands count visits exactly, and tree support permits unused edges. The depot's demand and service fee are ignored.

The general matrix equivalence permits rational signed fees and budgets. Normalization by splitting rows assumes nonnegative non-depot fees. A separate [cost bridge](docs/TREE_BUDGET_STATE_AND_LINEAR_COST_20261103.md) handles additive rational service and directional travel costs through virtual service fees; these virtual fees can be negative. Time windows, waiting, and order-dependent costs are outside this model.

</details>

## When route labels matter

The five-vertex theorem isolates a precise obstruction to discarding labeled interface data. Take the five-vertex tree with edges $o-h$, $h-v$, $v-x$, and $h-y$, cut at $h-v$, and fix the route labels. Let $c,c'\in\mathbb{N}_{>0}^m$ both sum to $K$, with $m\geq2$.

For vertex order $(o,h,v,x,y)$, the specified gluing produces row $i$

$$
(0,1,1,c'_i,K-c_i), \qquad \operatorname{cost}_i=c'_i+K-c_i.
$$

With demands $(0,m,m,K,(m-1)K)$, fees $(0,0,0,1,1)$, and budget $K$, Lean proves

$$
\operatorname{checkCertificate}(\operatorname{gluedCert}(K,c',c))=\mathrm{true}
\quad\Longleftrightarrow\quad c'=c.
$$

All column sums and structural constraints already hold for every such pair. The budgets force $c'_i\leq c_i$ at each label; equality of the totals forces equality everywhere.

| $m=2,\ K=5$ | Internal $c'$ | Specified external index $c$ | Row costs | Checker |
| --- | --- | --- | --- | --- |
| Matching labels | $(1,4)$ | $(1,4)$ | $(5,5)$ | Accept |
| Swapped internal labels | $(4,1)$ | $(1,4)$ | $(8,2)$ | Reject |

Both matrices have the required column sums. The checker rejects the second gluing because its first row costs 8 against a budget of 5. Swapping the two **interior** rows while keeping the exterior fixed restores costs $(5,5)$. The [fixed-label regressions](verification/CheckTreeBudgetFiveVertexGlue.lean) and [permutation tests](verification/CheckTreeBudgetFiveVertexPerm.lean) check these outcomes directly.

For general tree cuts, [B1](docs/PACKAGE_B_BOUNDARY_KEY.md) proves that two locally valid interiors with the same active labels and per-label linear costs give identical checker results for every supplied exterior supported outside the cut. The costs include the nonroot parent's service charge. At a root child, each row may cross the top edge at most once.

For the five-vertex family, [B3](LeanCompletion/UAV/TreeBudgetFiveVertexCount.lean) and [B4](LeanCompletion/UAV/TreeBudgetFiveVertexPartition.lean) give the **minimum size of an explicit subset** that preserves all exterior queries. For $K\ge m\ge 2$, fixed labels require $\binom{K-1}{m-1}$ representatives. Allowing one interior row permutation per query requires $p_m(K)$, the number of partitions of $K$ into exactly $m$ positive parts.

| Routes $m$ | Total $K$ | Fixed labels | Interior permutation allowed |
| ---: | ---: | ---: | ---: |
| 2 | 5 | 4 | 2 |
| 3 | 7 | 15 | 4 |
| 3 | 10 | 36 | 8 |
| 4 | 12 | 165 | 15 |

The compatibility matrix has rank $p_m(K)$ over every field. With fixed rational weights, one cheapest member per orbit suffices. A single subset that must preserve optima for **all** weights needs every member. The [B4 report](docs/PACKAGE_B_FIVE_VERTEX_PERM.md) connects the criterion to Package C's joint histogram on this family. These counts do not bound the size of C's full table or the runtime of a general solver. The placement and ordering of segments in a supplied walk are separate questions in [#19](https://github.com/huam54925-cpu/uav-routing-certification/issues/19). [#25](https://github.com/huam54925-cpu/uav-routing-certification/issues/25) remains open for overall review.

## Measured search behavior

Two recent studies answer different questions.

**Equal-fee grouping.** For the whole tree $o\to p\to\{v_1,\ldots,v_d\}$, with $q=m=H(p)\geq1$, parent effective fee $b$, common leaf effective fee $w>0$, and total leaf multiplicity $S$, the exact minimum budget is

$$
T^\star=b+w\left\lceil S/q\right\rceil.
$$

The paper proof establishes first-pass grouping completeness for every legal leaf order on this family. Independent enumeration checked **240 parameter sets at 720 budget points**, with directed boundary regressions. This is a whole-tree result; a group embedded in a larger tree may have unequal starting loads or fewer available routes.

**Frozen mixed-fee grid.** A separate family tests the effect of leaf-order retry at budgets $T=4(1+\varepsilon)$, with $m\in\{3,6,24,96\}$ and $\varepsilon\in\{0,1/8,1/4,1/2\}$. The `hybrid` and `hybrid-retry` entry points, each run for five paired rounds, give **160 formal queries**. All completed with feasible outputs. The measured paths confirm the predicted first-pass transition at $\varepsilon=1/4$.

![Measured paths and paired timing differences for the frozen 16-input grid](docs/figures/package_b_epsilon_grid.svg)

Below the threshold, retry was faster in all 40 paired comparisons. At $m=96$, the median within-pair difference, retry minus hybrid, was **−97.2862 ms** for $\varepsilon=0$ and **−99.0059 ms** for $\varepsilon=1/8$. At and above the threshold, both entries succeeded on the first pass, and every cell's five-round difference range crossed zero.

Across correctness checks, smoke queries, formal queries, and warmups, **509 distinct instance/certificate pairs were accepted by native A, with zero rejected**. Of these, 24 distinct pairs came from the 160 formal queries. The figure is generated from the recorded trials. Measurements are local Windows/i7-14650HX results, with process startup, warmup, and the independent A replay outside query timing; they do not imply a general speedup. See the [full protocol, all 16 rows, hashes, and reproduction commands](docs/PACKAGE_B_GROUP_COMPLETENESS.md).

Earlier [native B/C comparisons and held-out cases](docs/TREE_BUDGET_FAST_SOLVER.md) document both completed queries and resource limits. C was compiled and run natively in those comparisons; the figure above compares two B entry points.

## Reproduce and audit

The project pins **Lean 4.30.0-rc2** in [lean-toolchain](lean-toolchain) and mathlib at `5450b53e5ddc75d46418fabb605edbf36bd0beb6` in [lakefile.toml](lakefile.toml). Install Lean through elan, clone this repository, and run commands from its root. `lake exe cache get` can retrieve the pinned mathlib cache.

Build the permutation and partition proofs together with their dependencies for the cross-check against Package C.

```sh
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexPerm
lake build +LeanCompletion.UAV.TreeBudgetFiveVertexPartition
lake build +LeanCompletion.UAV.TreeBudgetBoundaryKey +TreeBudgetOrbitPrototype
lake env lean verification/CheckTreeBudgetFiveVertexPerm.lean
```

The last command checks the concrete regressions and prints theorem types and axiom dependencies. See the [December 12 verification report](docs/PACKAGE_B_FIVE_VERTEX_PERM.md) for scope and results.

<details>
<summary>Package A: build the NP-membership theorem and audit its interface</summary>

```sh
lake build +LeanCompletion.UAV.TreeBudgetVerifierNP
lake build +LeanCompletion.UAV.TreeBudgetVerifierExamples
lake env lean verification/AuditTreeBudgetVerifier.lean
```

See the [A acceptance record](docs/TREE_BUDGET_TM2_VERIFIER.md) for the standard-machine contract, malformed-input cases, and dated targeted-build results.

</details>

<details>
<summary>Package B: rerun the exhaustive checks, then the frozen grid</summary>

The recorded Python environment used Python 3.13.4, NumPy 2.2.6, SciPy 1.16.3, and Matplotlib 3.10.7. Install these dependencies in your Python environment. Build the native A verifier first, then run the following PowerShell commands:

```powershell
lake build bWireVerify
$runTag = Get-Date -Format 'yyyyMMdd-HHmmss'
$proofOut = "verification/runs/package-b-group-grid/$runTag-correctness"
$gridOut = "verification/runs/package-b-group-grid/$runTag-grid"
lake env python tools/check_package_b_group_completeness.py --output $proofOut
lake env python tools/bench_package_b_group_grid.py --correctness $proofOut --output $gridOut
```

The grid runner validates the correctness record before timing. It saves trials, A receipts, tables, and `efficiency.svg` / `efficiency.png` under the chosen local output directory. The [full report](docs/PACKAGE_B_GROUP_COMPLETENESS.md) also lists the Python regressions and the command for rendering an existing run without repeating the benchmark.

For the earlier native A/C drivers, build `lake build bOrbitWire bWireVerify` and follow the [local acceptance instructions](docs/PACKAGE_B_LOCAL_ACCEPTANCE.md).

</details>

Validation records describe targeted checks in their stated environments, with cache reuse where recorded. They are not a fresh-clone full-repository build or a blanket CI claim. Keep generated logs and run data under ignored `verification/runs/`, following the [repository policy](docs/REPOSITORY_POLICY.md).

## Further reading

| Topic | Start here |
| --- | --- |
| Tree flows, route realization, and the original matrix equivalence | [Tree-flow theory](docs/TREE_FLOW_EXISTENCE.md) · [budget matrices](docs/TREE_BUDGET_MATRIX.md) |
| Sparse witnesses and the standard-machine verifier | [Package A](docs/TREE_BUDGET_TM2_VERIFIER.md) |
| Grouping, MILP fallback, retry, merging, leaf filling, and root splitting | [Package B solver and experiment index](docs/TREE_BUDGET_FAST_SOLVER.md) |
| Orbit joins, exact optimization, replay, and execution counters | [Package C development and acceptance record](verification/runs/2026-11-25-package-c-orbit/RUN_RECORD.md) |
| Explicit search refinement and binary execution costs | [Stored executor](docs/TREE_BUDGET_STORED_EXECUTION_STATUS.md) · [vector refinement](docs/TREE_BUDGET_VECTOR_MEMO_REFINEMENT_STATUS.md) |
| Subtree DP resources, arithmetic costs, and route output | [Resources](docs/TREE_BUDGET_SUBTREE_RESOURCES_STATUS.md) · [scalar costs](docs/TREE_BUDGET_SUBTREE_SCALAR_STATUS.md) · [profiles, heap, and routes](docs/TREE_BUDGET_PROFILES_HEAP_AND_ROUTES.md) |
| Hardness semantics and binary reduction encoding | [Three-partition equivalence](docs/HUB_THREE_PARTITION_STATUS.md) · [encoding](docs/HUB_REDUCTION_ENCODING_STATUS.md) |
| Research positioning and attribution | [Dated scope statement](docs/TREE_ROUTING_RESEARCH_STATUS_20261118.md) · [literature review](docs/TREE_BUDGET_LITERATURE_REVIEW_20261118.md) |

Some Package C sources remain at their historical tracked paths under `verification/runs/2026-11-25-package-c-orbit/`. New run output stays local. Several detailed B reports are in Chinese; Lean identifiers, commands, and this overview are in English.

<details>
<summary>Historical UAV application, papers, and provenance</summary>

The project began with a multi-UAV inspection benchmark. The original paper, the repeated-visit correction, the Lean lower-bound proof, and the independently checked four-UAV witness are separate evidence layers. For the fixed historical Case1 model, the minimum-fleet conclusion combines a Lean lower bound with a Python-checked feasible witness. It is not a Lean proof of four-UAV feasibility or globally optimal completion time.

- [Original paper](paper/original/README.md) and [separately identified correction](paper/revised/README.md).
- [Case1 kernel closure](docs/CASE1_KERNEL_CLOSURE_STATUS.md) and [model correspondence](docs/MODEL_CORRESPONDENCE.md).
- [Problem statements and inputs](source_materials/problem_A/README.md), [Question 1–3 programs](submission_package/README.md), and [ALNS research](research/README.md).
- [Historical Lean module index](LeanCompletion/UAV/README.md), [sources](docs/SOURCES.md), [reproduction notes](docs/REPRODUCIBILITY.md), and [timeline](docs/RESEARCH_TIMELINE.md).
- Historical November 1 illustrated overview: [model and flow](docs/images/tree-routing-20261101/page-01.png), [matrix constraints](docs/images/tree-routing-20261101/page-02.png), and [then-current verification scope](docs/images/tree-routing-20261101/page-03.png).

</details>

## License

[Apache-2.0](LICENSE). Problem statements and third-party materials retain their original sources and attribution; provenance notes do not relicense those materials.
