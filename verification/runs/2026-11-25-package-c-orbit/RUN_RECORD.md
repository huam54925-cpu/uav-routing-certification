# Package C (Issue #26) Prototype Run Record — 2026-11-25

## Environment & Baseline
- **Repository root**: `G:\lean666\jsp_001022_extension`
- **Local `HEAD`**: `2d3781e807a61c0e2478ac26510332e595ed4d78`
- **Lean version**: `Lean (version 4.30.0-rc2, x86_64-w64-windows-gnu, commit 3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc, Release)`
- **Working directory**: `G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit`
- **Read-only baseline imported**: `LeanCompletion.UAV.TreeBudgetSubtreeCompact` (no existing repository files modified)

## Deliverables (`TreeBudgetOrbitPrototype.lean`)
1. **Unified reindexing (`reindexMatrix`, `reindex`)**:
   - `reindexMatrix σ n i v = n (σ i) v`
   - `(reindex σ z).active = Finset.univ.filter (fun i => σ i ∈ z.active)` (`i ∈ (reindex σ z).active ↔ σ i ∈ z.active`)
   - `(reindex σ z).cost i = z.cost (σ i)`
2. **C0 — `compactRep_reindex`**:
   - Proves `CompactRep R H m s v z → CompactRep R H m s v (reindex σ z)` via explicit matrix witness `reindexMatrix σ n`.
3. **C1 — `jointHist_eq_iff_reindex`**:
   - Proves `jointHist y = jointHist z ↔ ∃ σ : Equiv.Perm (Fin m), y = reindex σ z` using the same `reindex` definition, constructing `σ` via `Fintype.equivOfCardEq` on per-type fibers and `Equiv.sigmaFiberEquiv`.
4. **Three Verification Examples**:
   - **Example 1 (`m = 0`)**: `example_m_zero_hist_eq`, `example_m_zero_exists_reindex`, `example_m_zero_compactRep_reindex`.
   - **Example 2 (repeated joint types + negative rational costs, `m = 3`)**: `ex2_z` / `ex2_y` with `(true, -3/2)` repeated twice and `(false, 5/4)`.
   - **Example 3 (same active count and same cost multiset, different joint histograms, `m = 2`)**: `[(true, 0), (false, 1)]` vs `[(true, 1), (false, 0)]` (`example_split_loss_active_card`, `example_split_loss_cost_multiset`, `example_split_loss_jointHist_ne`, `example_split_loss_not_reindex`).
5. **Optional C2 Candidate Signature (`TransportRealizeExactSpec`)**:
   - Typechecked `LegalTable`, `inducedTable`, and `TransportRealizeExactSpec : Prop` without `sorry`.

## Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitPrototype.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.compactRep_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.jointHist_eq_iff_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Both outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 2: C2 (`transport_realize_exact`) — `TreeBudgetTransportExact.lean`

### Deliverables
1. **Step 1 (`legalTable_of_perm`)**: Proves that any compatible permutation `σ : Equiv.Perm (Fin m)` induces a `LegalTable` (row sums via `Finset.card_eq_sum_card_fiberwise`, column sums via `σ`-bijection + fiberwise sum, forbidden cells equal to `0`).
2. **Step 2 (`exists_perm_of_legalTable`)**: Constructs cell slot space `Σ a : A, Σ b : B, Fin (N a b)`, builds left/right equivalences `eL, eR : Fin m ≃ Slot` from row/column marginals via `Fintype.equivOfCardEq` + `Equiv.sigmaFiberEquiv`, sets `σ := eL.trans eR.symm`, and proves both per-route compatibility `K (x i) (y (σ i))` and exact cell count `inducedTable x y σ a.1 b.1 = N a b` simultaneously for all `(a, b)`.
3. **Main Theorem**: `theorem transport_realize_exact : TransportRealizeExactSpec` (exact match to the C0/C1 candidate signature).
4. **Regression Examples**:
   - **2×2 all-ones split-block regression (`ex_split_legal`, `ex_split_exists_perm`, `ex_split_breaks_repeated_block`)**: `x = y = ![false, false, true, true]`, `N _ _ = 1`; proves any realizing `σ` must split the two repeated `false` routes across distinct right types `false` and `true`.
   - **Empty route set (`ex_m_zero_transport`)**: `m = 0`, `A = B = ∅`.
   - **Internal compatibility `K_in` with forbidden cell and negative rational costs (`ex3_forbidden_realizable`)**: `(true, -3/2)` and `(false, 1/2)` with forbidden cell `(false, _) → (true, _)` zeroed out.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetTransportExact.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_c2.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.legalTable_of_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exists_perm_of_legalTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.transport_realize_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All three outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 3: C3 (`inside_join_hist_iff`) — `TreeBudgetInsideJoin.lean`

### Shared Import & Single-Source Cleanup
- Removed the duplicate `NextRoundCandidateSignature` section from `TreeBudgetOrbitPrototype.lean` (now `inducedTable`, `LegalTable`, `TransportRealizeExactSpec` have a single source in `TreeBudgetTransportExact.lean`).
- Renamed C2's local regression helpers from `ex3_*` to `exC2_*` to eliminate namespace collision with C0/C1's `ex3_*`.
- Built `.olean` files for both `TreeBudgetOrbitPrototype.lean` (`E1=0`) and `TreeBudgetTransportExact.lean` (`E2=0`) inside `verification/runs/2026-11-25-package-c-orbit/`, and imported both in `TreeBudgetInsideJoin.lean` with live `#check compactRep_reindex` and `#check transport_realize_exact`.

### Deliverables (`TreeBudgetInsideJoin.lean`)
1. **Pushforward histogram counting (`g_in`, `tablePushforwardHist`, `count_tablePushforwardHist`, `count_merged_eq_sum_table`, `merged_hist_eq_tablePushforwardHist`)**:
   - Proves that whenever `σ` realizes every cell count of `N`, the merged output multiset under `g_in (a, b) = (a.1, a.2 + b.2)` satisfies `Multiset.count t h_out = ∑ a, ∑ b, if g_in a b = t then N a b else 0` and equals `tablePushforwardHist N`.
2. **Single-child witnessed inside join (`parentState`, `extendChild`, `inside_join_hist_iff`)**:
   - Fixes non-root vertex `v`, parent top-edge counts `q` (counting `linearWeight R s v * q i` once), already-processed children `S` with witnesses `ns`, and one new child `u ∉ S` with witness `nChild` representing `zChild`.
   - Proves that for any target histogram `h`, a legal transport table `N` pushing forward to `h` exists iff a child row permutation `σ` exists such that `reindexMatrix σ nChild` preserves `PartialValid` / `RootChildCap` / `CompactRep` (via C0 `compactRep_reindex`), respects parent activity `0 < reindexMatrix σ nChild i u → 0 < q i`, and extends the parent histogram to `h`.
3. **Four Regression Examples**:
   - **Output-type merging (`exMerge_output_count_two`)**: two distinct cells contributing `0 + 1` and `1 + 0` with active flag `true` yield `Multiset.count (true, 1) h_out = 2`.
   - **Parent-child forbidden pairing (`exForbidden_no_legal_table`)**: `K_in` rules out any legal table pairing `(false, 0)` with `(true, 1)`.
   - **Negative rational cost addition (`exNeg_signed_cost_addition`)**: `5 + (-7) = -2` and `(-3/2) + (1/2) = -1` under `g_in` and `K_in`.
   - **Zero routes (`exZeroRoutes_inside_join`)**: `m = 0` instantiation of `inside_join_hist_iff`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetInsideJoin.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_c3.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.count_merged_eq_sum_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.merged_hist_eq_tablePushforwardHist' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.inside_join_hist_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 4: Multi-Child Fold Step 1 (`PrefixValid` & Two-Child Sequential Insertion) — `TreeBudgetPrefixFold.lean`

### Deliverables (`TreeBudgetPrefixFold.lean`)
Imports `TreeBudgetInsideJoin` (and transitively `TreeBudgetOrbitPrototype` + `TreeBudgetTransportExact`).
1. **Prefix invariant (`PrefixValid`)**: records `S ⊆ R.children v`, per-child `PartialValid R H m w (ns w)`, `RootChildCap R w (fun i => ns w i w)`, and row-by-row parent compatibility `∀ i, 0 < ns w i w → 0 < q i`.
2. **Empty prefix (`prefixValid_empty`, `parentState_empty_cost`)**: vacuously valid on `∅`, charging `linearWeight R s v * q i` once.
3. **Single-insertion preservation (`extendChild_preserves_old`, `parentState_cost_insert`, `prefixValid_insert`, `prefixValid_insert_of_transport`)**: inserting a fresh child `u ∈ R.children v \ S` preserves `PrefixValid`, leaves every earlier child's matrix untouched row-for-row, adds `subtreeLinearCost R s u` once, and lifts any legal transport table via `inside_join_hist_iff`.
4. **Two-child sequential insertion (`two_child_insert_preserves_first`)**: starting from `∅` and inserting `u₁` then `u₂ ≠ u₁`, proves `PrefixValid` at both `{u₁}` and `{u₂, u₁}`, row-by-row preservation `ns₂ u₁ = reindexMatrix σ₁ n₁` and `PartialValid R H m u₁ (ns₂ u₁)`, and that `linearWeight R s v * q i` is counted once.
5. **Concrete 4-vertex regression (`ex_two_child_hub_regression`)**: hub `v = 1` below root `0` with leaves `2, 3`, `m = 2`, signed costs `s = ![0, 2, -5, 3]`, `H = ![0, 2, 1, 1]`, `q = ![1, 1]`, `σ₁ = id`, `σ₂ = swap 0 1`; verifies `PrefixValid`, `ns₂ 2 = ns₁ 2`, and exact final route costs `-1` and `7`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetPrefixFold.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_prefix1.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.prefixValid_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixValid_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixValid_insert_of_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.two_child_insert_preserves_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex_two_child_hub_regression' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All five outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 5: Multi-Child Fold Step 2 (`prefixReach_iff_witness`) — `TreeBudgetPrefixReach.lean`

### Deliverables (`TreeBudgetPrefixReach.lean`)
Imports `TreeBudgetPrefixFold` (after exporting `TreeBudgetPrefixFold.olean` with `E4=0`).
Fixed two minor elaboration details in the candidate file: removed unused `Multiset.mem_map` simp arg in `jointHist_support_image` and closed `reindexMatrix (Equiv.refl (Fin m)) (ns u) = ns u` by `rfl` in `histAdvance_prefixWitness_iff`.

1. **Histogram-marginal bridge (`HistJoinOn`, `HistJoin`, `histJoin_jointHist_iff`)**: links histogram-level transport tables to `LegalTable` on arbitrary concrete representatives `(x, y)`.
2. **Single-step witness equivalence (`histAdvance_prefixWitness_iff`)**: for a fresh child `u ∈ R.children v \ S`, proves `histAdvance ... (PrefixWitnessHist ... S) u h ↔ PrefixWitnessHist ... (insert u S) h` (forward via `prefixValid_insert_of_transport`, backward via `ns u` with `Equiv.refl` and `inside_join_hist_iff`).
3. **Left-to-right list induction & order independence (`histFold_from_iff`, `prefixReach_iff_witness`, `prefixReach_iff_of_same_children`)**: proves `PrefixReach R H s v q us h ↔ ∃ ns, PrefixValid R H v q us.toFinset ns ∧ jointHist (parentState R s v q us.toFinset ns) = h` for any `us.Nodup` with `∀ u ∈ us, u ∈ R.children v`, plus order independence over lists with the same `toFinset`.
4. **Boundary & regression checks**: `prefixReach_nil_iff`, `prefixReach_zero_routes_only_empty` (`m = 0`), and `ex_prefixReach_two_child_hub` (4-vertex signed-cost `{-1, 7}` witness lifted through `PrefixReach`).

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetPrefixReach.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_prefix2.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.histJoin_jointHist_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.histAdvance_prefixWitness_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.histFold_from_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixReach_iff_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixReach_iff_of_same_children' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixReach_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.prefixReach_zero_routes_only_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex_prefixReach_two_child_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All eight outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 6: Multi-Child Fold Step 3 (`childHist_iff_fullPrefixReach`) — `TreeBudgetPrefixMerge.lean`

### Deliverables (`TreeBudgetPrefixMerge.lean`)
Imports `TreeBudgetPrefixReach` (after exporting `TreeBudgetPrefixReach.olean` with `E5=0`).

1. **Full-node orbit equivalence (`childHist_iff_fullPrefixReach`)**:
   - For any non-root vertex `v` (`hv : v ≠ R.root`) and any duplicate-free list `us` covering `R.children v` (`us.toFinset = R.children v`), proves:
     `ChildHist R H m s v h ↔ ∃ q : Fin m → ℕ, (∑ i, q i) = H v ∧ RootChildCap R v q ∧ PrefixReach R H s v q us h`.
   - Forward (`ChildHist → PrefixReach`): unpacks `compactRep_merge_iff.mp`, chooses child matrices `ns` from `CompactRep`, proves `PrefixValid` and `parentState ... = z`, then applies `prefixReach_iff_witness.mpr`.
   - Backward (`PrefixReach → ChildHist`): unpacks `prefixReach_iff_witness.mp`, instantiates `z := parentState R s v q (R.children v) ns` and per-child `zs u` from `ns u`, and closes via `compactRep_merge_iff.mpr`.
2. **Regression (`ex_childHist_two_child_hub`)**:
   - Reuses `ex_prefixReach_two_child_hub` through `childHist_iff_fullPrefixReach.mpr` to derive `ChildHist R H 2 s 1 (jointHist ⟨Finset.univ, ![-1, 7]⟩)` on the 4-vertex signed-cost hub example.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetPrefixMerge.lean
```

- **Exit code**: `0` (zero errors, zero warnings, first-pass build)
- **Saved raw log**: `lean_check_prefix3.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.childHist_iff_fullPrefixReach' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex_childHist_two_child_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Both outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 7: C2 Closure (Zero-Multiplicity Regression, Executable Enumerator & Python Differential Check) — `TreeBudgetTransportEnum.lean`

### Deliverables
1. **Task 1 — Zero-multiplicity-in-support regression (`exZeroMult_legal`, `exZeroMult_unique`, `exZeroMult_realizable`)**:
   - `m = 1`, `A = B = Finset.univ : Finset Bool`, `x = y = fun _ => false`, `K _ _ = True`.
   - Proves `exZeroMult_N` (`N false false = 1`, other 3 cells `0`) is the unique `LegalTable`, and invokes `transport_realize_exact` to obtain the realizing permutation.
2. **Task 2 — Executable enumerator & membership / permutation bridge (`TreeBudgetTransportEnum.lean`)**:
   - Executable enumerators `rowChoices`, `tableChoices`, `enumTables` and table encoder `encodeTable`.
   - `mem_rowChoices_iff`, `mem_tableChoices_iff`, and main theorem `encodeTable_mem_enumTables_iff_legalTable`: for duplicate-free ordered supports `as, bs` containing the images of `x, y`, `encodeTable as bs N ∈ enumTables K as bs x y ↔ LegalTable as.toFinset bs.toFinset x y (fun a b => K a b = true) N`.
   - End-to-end bridge `enumTables_pushforward_iff_exists_perm` combining `encodeTable_mem_enumTables_iff_legalTable`, `transport_realize_exact`, and `merged_hist_eq_tablePushforwardHist` to equate enumerated pushforward histograms with all `K_in`-compatible permutations' merged histograms.
3. **Task 3 — Independent Python exhaustive permutation check (`check_transport_enum.py`, `python_enum_check.log`)**:
   - Tested 67 cases across `m = 0..4` (7 targeted cases covering empty support, zero-multiplicity support, `m = 4` repeated-type split-block, `K_in` forbidden infeasibility, `0+1`/`1+0` output-type merging, and signed rationals + 60 randomized stress cases).
   - Verified exact set equality for both cell-count tables (total 84 tables) and merged output histograms (total 81 histograms), with `PY_EXIT=0`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetTransportEnum.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw logs**: `lean_check_c2_enum.log`, `python_enum_check.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.exZeroMult_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exZeroMult_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exZeroMult_realizable' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.encodeTable_mem_enumTables_iff_legalTable' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.enumTables_pushforward_iff_exists_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All five outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 8: Multi-Child Fold Step 3 Boundary Regressions (`childHist_leaf_iff`, `childHist_zero_routes_imp`) — `TreeBudgetPrefixMerge.lean`

### Additions to `TreeBudgetPrefixMerge.lean`
1. **Non-root leaf (`childHist_leaf_iff`)**: assuming `R.children v = ∅`, takes `us = []` and simplifies `childHist_iff_fullPrefixReach` via `prefixReach_nil_iff` to `ChildHist R H m s v h ↔ ∃ q, (∑ i, q i) = H v ∧ RootChildCap R v q ∧ prefixSeed R s v q = h`.
2. **Zero routes (`childHist_zero_routes_imp`)**: one-way implication from `ChildHist R H 0 s v h` to `H v = 0 ∧ h = 0` via `childHist_iff_fullPrefixReach` (`Fin 0` empty sum) and `prefixReach_zero_routes_only_empty` (kept one-way because descendants may still carry positive demand).

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetPrefixMerge.lean
```

- **Exit code**: `0` (zero errors, zero warnings, first-pass build)
- **Saved raw log**: `lean_check_prefix3.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.childHist_iff_fullPrefixReach' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex_childHist_two_child_hub' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.childHist_leaf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.childHist_zero_routes_imp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All four outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 9: Root Branch Decomposition (`root_split_iff`, `matrixFeasible_iff_root_split`) — `TreeBudgetRootSplit.lean`

### Deliverables (`TreeBudgetRootSplit.lean`)
Imports `TreeBudgetPrefixMerge` (after exporting `TreeBudgetPrefixMerge.olean` with `E6=0`).

1. **Local lemmas**:
   - `compactRep_cost_zero_of_not_active`: inactive routes (`i ∉ z.active`) have zero counts across the entire subtree (`PartialValid.zero_of_top_zero`) and hence `z.cost i = 0`.
   - `compactRep_rootChild_active_card`: at any root child `u ∈ R.children R.root`, `RootChildCap`, `capped_eq_indicator`, and the top-edge column sum give `z.active.card = H u`.
   - `exists_perm_map_finset`: constructs a permutation `σ : Equiv.Perm (Fin m)` aligning any two `Finset (Fin m)` blocks of equal cardinality.
2. **Main theorem (`root_split_iff`)**:
   - Proves `CompactRootAccept R H m s T ↔ (∑ u ∈ R.children R.root, H u) = m ∧ ∀ u ∈ R.children R.root, ∃ h : OrbitHist, ChildHist R H m s u h ∧ ∀ c : ℚ, (true, c) ∈ h → c ≤ T`, checking budget only on active routes so `T < 0` is handled accurately.
3. **Bridge to original matrix feasibility (`matrixFeasible_iff_root_split`)**:
   - Chains `compactRootAccept_iff_matrixFeasible.symm` with `root_split_iff`.
4. **Negative-budget regression (`ex_root_split_negative_budget`)**:
   - Root `0` with two leaf children `1, 2`, `m = 2`, `H = ![0, 1, 1]`, leaf costs `s = ![0, -3, -2]`, budget `T = -1`; proves `MatrixFeasible R H 2 s (-1)` through `matrixFeasible_iff_root_split`, verifying that inactive rows (`cost = 0 > -1`) are not tested against `T`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetRootSplit.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_root_split.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.compactRep_cost_zero_of_not_active' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.compactRep_rootChild_active_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.root_split_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.matrixFeasible_iff_root_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex_root_split_negative_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All five outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 10: C3 Executable Internal Histogram Join (`histJoinExec`, `exists_mem_histJoinExec_iff_histJoin`) — `TreeBudgetHistJoinExec.lean`

### Deliverables (`TreeBudgetHistJoinExec.lean`)
Imports `TreeBudgetTransportEnum` (after exporting `TreeBudgetTransportEnum.olean`, `E7=0`) and `TreeBudgetPrefixReach`.

1. **Executable multiplicity-level join**:
   - `HistEntries := List (JointType × ℕ)` with semantic denotation `denoteHist` and validity predicate `ValidHistEntries` (distinct keys, strictly positive multiplicities).
   - `histJoinTables p c := tableChoices K_in_bool (c.map Prod.fst) p (c.map Prod.snd)` and `histJoinExec p c` accumulating positive cells `N a b` directly into `g_in a b` via `addEntry` / `addRowEntries` / `tableToEntries` (merging multiplicities on colliding output types and skipping zero cells).
   - `validHistEntries_of_mem_histJoinExec`: every emitted output preserves distinct keys and positive multiplicities.
2. **Exact membership theorem (`exists_mem_histJoinExec_iff_histJoin`)**:
   - Under `ValidHistEntries p` and `ValidHistEntries c`, proves `(∃ out ∈ histJoinExec p c, denoteHist out = h) ↔ HistJoin (denoteHist p) (denoteHist c) h`, connecting `mem_tableChoices_iff` and `count_tablePushforwardHist`.
3. **Three Executable Boundary Regressions**:
   - **Double empty (`exExec_double_empty`, `exExec_double_empty_histJoin`)**: `histJoinExec [] [] = [[]]`, denoting `0`.
   - **All pairings forbidden with positive demand (`exExec_all_forbidden`, `exExec_all_forbidden_not_histJoin`)**: `p = [((false, 0), 1)]`, `c = [((true, 1), 1)]` → `histJoinExec p c = []` and `¬ HistJoin ... h`.
   - **Collision example (`exExec_collision_exact`, `exExec_collision_merged_mult_two`, `exExec_collision_both_histJoin`)**: `p = [((true, 0), 1), ((true, 1), 1)]`, `c = [((true, 1), 1), ((false, 0), 1)]` → exact output `[[((true, 0), 1), ((true, 2), 1)], [((true, 1), 2)]]` (preserving merged multiplicity `2` on `(true, 1)`), lifted to `HistJoin`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetHistJoinExec.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_hist_join_exec.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.validHistEntries_of_mem_histJoinExec' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exists_mem_histJoinExec_iff_histJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exExec_double_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exExec_all_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exExec_collision_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exExec_collision_both_histJoin' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All six outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 11: C3 Executable Multi-Child Prefix Fold for Fixed `q` (`prefixFoldExec`, `exists_mem_prefixFoldExec_iff_prefixReach`) — `TreeBudgetPrefixExec.lean`

### Deliverables (`TreeBudgetPrefixExec.lean`)
Imports `TreeBudgetHistJoinExec` (after exporting `TreeBudgetHistJoinExec.olean`, `E8=0`).

1. **Executable multi-child fold**:
   - `seedEntries w q`, `advanceExec prev child`, `prefixFoldExec tables us seed`.
   - `validHistEntries_seedEntries` and `denoteHist_seedEntries`: proves `seedEntries (linearWeight R s v) q` is valid (distinct keys, positive counts) and denotes `prefixSeed R s v q`.
2. **Fold equivalence (`exists_mem_advanceExec_iff`, `exists_mem_foldl_advanceExec_iff`, `exists_mem_prefixFoldExec_iff_prefixReach`)**:
   - Generalizes initial candidate list `[seed]` to arbitrary valid `prev` and applies `exists_mem_histJoinExec_iff_histJoin` at each step to prove:
     `(∃ out ∈ prefixFoldExec tables us (seedEntries (linearWeight R s v) q), denoteHist out = h) ↔ PrefixReach R H s v q us h`.
3. **Three Verification Examples**:
   - **Empty child list (`exFold_nil`)**: `prefixFoldExec tables [] seed = [seed]`.
   - **Empty child table (`exFold_empty_child_returns_nil`)**: encountering any `u ∈ us` with `tables u = []` yields `[]`.
   - **4-vertex signed-cost example in `[2, 3]` and `[3, 2]` orders (`ex4_fold_23_eq`, `ex4_fold_32_eq`, `ex4_both_orders_same_denoted_hists`)**: under `denoteHist`, both orders produce the exact same set of two all-active histograms `{(true, -1), (true, 7)}` and `{(true, 2), (true, 4)}`, confirming order invariance and single charging of parent weight `w₁ * q_i = 2`.

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetPrefixExec.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_prefix_exec.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.validHistEntries_seedEntries' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.denoteHist_seedEntries' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exists_mem_prefixFoldExec_iff_prefixReach' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exFold_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exFold_empty_child_returns_nil' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ex4_both_orders_same_denoted_hists' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All six outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 12: C3 Executable Complete Non-Root Node (`topRows`, `nodeExec`, `exists_mem_nodeExec_iff_childHist`) — `TreeBudgetNodeExec.lean`

### Deliverables (`TreeBudgetNodeExec.lean`)
Imports `TreeBudgetPrefixExec` (after exporting `TreeBudgetPrefixExec.olean`, `E9=0`) and `TreeBudgetPrefixMerge`.

1. **Exact top-row enumeration (`topRows`, `mem_topRows_length`, `ofFn_mem_topRows_iff`)**:
   - Reuses `rowChoices d (List.replicate m (true, if isRootChild then 1 else d))`.
   - Proves every emitted row has length `m` (so `row.getD i.val 0` is always in-bounds) and `List.ofFn q ∈ topRows m (H v) (decide (R.parent v = R.root)) ↔ (∑ i, q i) = H v ∧ RootChildCap R v q`.
2. **Complete non-root node interface (`nodeExec`, `validHistEntries_of_mem_nodeExec`, `exists_mem_nodeExec_iff_childHist`)**:
   - Proves every emitted candidate satisfies `ValidHistEntries` (ready for parent-layer recursion).
   - Chains `exists_mem_prefixFoldExec_iff_prefixReach` and `childHist_iff_fullPrefixReach` to prove `(∃ out ∈ nodeExec m (H v) (decide (R.parent v = R.root)) (linearWeight R s v) tables us, denoteHist out = h) ↔ ChildHist R H m s v h`.
3. **Two Boundary Regressions**:
   - `m = 0`: `exTopRows_m0_d0` (`topRows 0 0 _ = [[]]`), `exTopRows_m0_dpos` (`d > 0 → topRows 0 d _ = []`).
   - `m = 2, d = 2`: `exTopRows_m2_d2_rootChild` (`topRows 2 2 true = [[1, 1]]`), `exTopRows_m2_d2_deeper` (`topRows 2 2 false = [[0, 2], [1, 1], [2, 0]]`).

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetNodeExec.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_node_exec.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.mem_topRows_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.ofFn_mem_topRows_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.validHistEntries_of_mem_nodeExec' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exists_mem_nodeExec_iff_childHist' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exTopRows_m0_d0' does not depend on any axioms
'UAVProof.TreeBudgetOrbitPrototype.exTopRows_m0_dpos' depends on axioms: [propext]
'UAVProof.TreeBudgetOrbitPrototype.exTopRows_m2_d2_rootChild' does not depend on any axioms
'UAVProof.TreeBudgetOrbitPrototype.exTopRows_m2_d2_deeper' does not depend on any axioms
```
All eight outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.

---

## Round 13: Whole-Tree Executable Orbit Boolean Decision (`orbitTable`, `checkOrbit`, `checkOrbit_eq_true_iff`) — `TreeBudgetOrbitDecision.lean`

### Deliverables (`TreeBudgetOrbitDecision.lean`)
Imports `LeanCompletion.UAV.TreeBudgetSubtreeDP`, `TreeBudgetNodeExec` (`E_NODE=0`), and `TreeBudgetRootSplit` (`E_ROOT=0`).

1. **Recursive whole-tree orbit table (`nodeExecList`, `orbitTable`, `orbitTable_eq`, `orbitTable_valid`, `orbitTable_spec`)**:
   - Materializes each direct child's orbit table once per node by well-founded recursion on `R.rank v` (avoiding recomputation across `topRows`).
   - Eliminates both child-table hypotheses by tree induction, proving `ValidHistEntries` for every emitted entry and `(∃ out ∈ orbitTable R H s m v, denoteHist out = h) ↔ ChildHist R H m s v h` for every non-root `v : Fin N`.
2. **Whole-tree Boolean decision (`histActiveBudgetOk`, `checkOrbit`, `checkOrbit_eq_true_iff`, `checkOrbit_eq_false_iff`)**:
   - Checks `(rootChildren.map H).sum = m` and `rootChildren.all fun u => (orbitTable R H s m u).any (histActiveBudgetOk T)` (testing budget only on active routes, handling `T < 0`).
   - Chains `orbitTable_spec` and `matrixFeasible_iff_root_split` to prove `checkOrbit R H s m T = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T`.
3. **Regressions through `checkOrbit`**:
   - Two leaves with costs `-3, -2`, `m = 2`, `H = ![0, 1, 1]`: `exCheckOrbit_two_leaves_accept_neg1` (`T = -1 → true`), `exCheckOrbit_two_leaves_reject_neg3` (`T = -3 → false`).
   - Root children demand sum `≠ m`: `exCheckOrbit_root_sum_mismatch_reject` (`m = 3 → false`).
   - `m = 0` on 3-vertex chain `0 → 1 → 2`: `exCheckOrbit_m0_all_zero_accept` (`H = ![0, 0, 0] → true`), `exCheckOrbit_m0_deep_positive_reject` (`H = ![0, 0, 1] → false`).

### Verification Command & Output
Command run from `G:\lean666\jsp_001022_extension`:
```powershell
$env:LEAN_PATH = "G:\lean666\jsp_001022_extension\verification\runs\2026-11-25-package-c-orbit"
lake env lean verification/runs/2026-11-25-package-c-orbit/TreeBudgetOrbitDecision.lean
```

- **Exit code**: `0` (zero errors, zero warnings)
- **Saved raw log**: `lean_check_orbit_decision.log`
- **Axiom audit (`#print axioms`)**:
```text
'UAVProof.TreeBudgetOrbitPrototype.orbitTable_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.orbitTable_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.checkOrbit_eq_true_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.checkOrbit_eq_false_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_two_leaves_accept_neg1' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_two_leaves_reject_neg3' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_root_sum_mismatch_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_m0_all_zero_accept' depends on axioms: [propext, Classical.choice, Quot.sound]
'UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_m0_deep_positive_reject' depends on axioms: [propext, Classical.choice, Quot.sound]
```
All nine outputs are subsets of `{propext, Classical.choice, Quot.sound}` with no `sorryAx` or custom axioms.


---

## Round 14: Integration 1 — Canonical Key, Per-Layer Dedup, Direct Seed & Three-State Exact Minimum Budget (`K + V`)

### Deliverables
1. **`TreeBudgetOrbitCanon.lean` (K1–K2)**:
   - Total order `jointTypeLt` / `jointTypeLe` on `JointType := Bool × ℚ` and canonical sorting `canon : HistEntries → HistEntries`.
   - `canon_eq_iff_denoteHist_eq : ValidHistEntries e → ValidHistEntries f → (canon e = canon f ↔ denoteHist e = denoteHist f)` and `canon_idem`.
   - Generic stable first-witness deduplication `dedupByKey` (`mem_of_mem_dedupByKey`, `nodup_map_key_dedupByKey`, `exists_mem_dedupByKey_iff`).
   - Per-layer deduplicated orbit DP (`histJoinExecDedup`, `advanceExecDedup`, `nodeExecListDedup`, `orbitTableDedup`, `checkOrbitDedup`) with `orbitTableDedup_valid`, `orbitTableDedup_nodup_canon`, `orbitTableDedup_spec`, `checkOrbitDedup_eq_checkOrbit`, and `checkOrbitDedup_eq_true_iff`.
2. **`TreeBudgetDirectSeed.lean` (K3)**:
   - Positive-multiplicity top-edge count distributions `TopDist := List (ℕ × ℕ)` and direct enumerator `directTopDists m d isRootChild` (O(1) single distribution for root children, descending partition recursion for deeper nodes).
   - `exists_mem_directTopDists_iff`, `orbitTableDirect`, `orbitTableDirect_valid`, `orbitTableDirect_nodup_canon`, `orbitTableDirect_spec`, `checkOrbitDirect_eq_checkOrbit`, `checkOrbitDirect_eq_true_iff`.
   - Regressions: `exDirectTopDists_rootChild_12_6` (`directTopDists 12 6 true = [[(1, 6), (0, 6)]]` — 1 distribution vs 924 labeled vectors); `exDirectTopDists_zero_weight_collision` (`w = 0, m = 2, d = 4` enumerates both `[(3, 1), (1, 1)]` and `[(2, 2)]` under identical canonical key `[((true, 0), 2)]`).
3. **`TreeBudgetOrbitRegion.lean` (V)**:
   - Three-state `BudgetRegion` (`emptyQ | allQ | lower (q : ℚ)`), `unionRegion`, `interRegion`, `entryRegion`, `branchRegion`, `orbitRegion` (over `orbitTableDirect`), and `orbitRegionBaseline` (over `orbitTable`).
   - `budgetRegion_ext`, `holds_orbitRegion_iff_checkOrbitDirect`, `holds_orbitRegion_iff_matrixFeasible`, `orbitRegion_eq_orbitRegionBaseline`, and optimality corollaries `orbitRegion_eq_lower_spec` / `orbitRegion_eq_allQ_spec` / `orbitRegion_eq_emptyQ_spec`.
   - Regressions: `exOrbitRegion_two_leaves_neg2` & `exOrbitRegion_two_leaves_accept_neg2_reject_neg5_2` (`s = ![0, -3, -2], m = 2` → `.lower (-2)`, accepted at `-2`, rejected at `-5/2`); `exOrbitRegion_root_only` (`N = 1`: `m = 0 → .allQ`, `m = 1 → .emptyQ`); `exOrbitRegion_deep_pos_under_zero_root_child` (`H = ![0, 0, 1], m = 0 → .emptyQ`).

### Verification & Axiom Audit (All `EXIT_CODE=0`, zero errors, zero warnings)
- `TreeBudgetOrbitCanon.lean` (`lake env lean -o TreeBudgetOrbitCanon.olean TreeBudgetOrbitCanon.lean`):
  - `canon_eq_iff_denoteHist_eq`, `orbitTableDedup_nodup_canon`, `orbitTableDedup_spec`, `checkOrbitDedup_eq_checkOrbit`, `checkOrbitDedup_eq_true_iff`: `[propext, Classical.choice, Quot.sound]`; `dedupByKey`: `[propext]`.
- `TreeBudgetDirectSeed.lean` (`lake env lean -o TreeBudgetDirectSeed.olean TreeBudgetDirectSeed.lean`):
  - `exists_mem_directTopDists_iff`, `orbitTableDirect_nodup_canon`, `orbitTableDirect_spec`, `checkOrbitDirect_eq_checkOrbit`, `checkOrbitDirect_eq_true_iff`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetOrbitRegion.lean` (`lake env lean -o TreeBudgetOrbitRegion.olean TreeBudgetOrbitRegion.lean`):
  - `budgetRegion_ext`, `holds_orbitRegion_iff_checkOrbitDirect`, `holds_orbitRegion_iff_matrixFeasible`, `orbitRegion_eq_orbitRegionBaseline`, `orbitRegion_eq_lower_spec`, `exOrbitRegion_two_leaves_neg2`: `[propext, Classical.choice, Quot.sound]`.

---

## Round 15: Integration 2 — Multiplicity-Preserving Compressed Certificate Replay, Package A Bridge, C0 Closure & Independent Oracle (`W + A-Bridge + C0 + E`)

### Deliverables
1. **`TreeBudgetOrbitReplay.lean` (W1–W2)**:
   - Fuel-bounded synchronous mass-splitting kernel `zipMassAux` / `zipMass` with universal completeness `zipMass_isSome`, positivity `zipMassAux_pos`, left/right marginal preservation `zipMassAux_left_marginal` / `zipMassAux_right_marginal`, total mass preservation `zipMassAux_massSum`, and multiplicity-independent segment bound `zipMassAux_length_le` (`≤ xs.length + ys.length - 1`).
   - Coarse-to-fine transport refinement `refineTransport` and universal theorem `refineTransport_spec`: lifts any valid coarse transport table `cells` to fine pattern transport `W` for *arbitrary* same-key pattern representatives, preserving left/right pattern marginals and every coarse cell mass.
   - Regressions: `exZipMass_pow_2_80` (single segment of mass `2^80`), `exRefineTransport_all_ones_2x2` (splitting a coarse block across a `2 × 2` all-ones table).
2. **`TreeBudgetOrbitCert.lean` (W3 + Integration)**:
   - Compressed pattern queues `PatternQueue N` with multiplicity-merging `addPattern` / `mergePatterns` (distinct full rows, strictly positive multiplicities).
   - Provenance-carrying deduplicated orbit DP (`HistSource`, `SourcedHist`, `orbitTableSourced`) with exact projection `orbitTableSourced_map_hist : (orbitTableSourced R H s m v).map SourcedHist.hist = orbitTableDirect R H s m v`.
   - Recursive compressed-pattern replay `replaySource` backed by `refineTransport` (never expands `m × N` matrix), proving `replaySource_orbitTableSourced_valid`.
   - Whole-tree certificate solver `solveOrbitCert` and optimal-budget entry `solveOrbitOptCert`:
     - `solveOrbitCert_isSome_iff : (solveOrbitCert R H s m T).isSome = true ↔ MatrixFeasible R H m s T`;
     - `solveOrbitCert_eq_none_iff : solveOrbitCert R H s m T = none ↔ ¬ MatrixFeasible R H m s T`;
     - `solveOrbitCert_checkCertificate : solveOrbitCert R H s m T = some C → checkCertificate R H m s T C = true`;
     - `solveOrbitCert_pos_and_nodup : solveOrbitCert R H s m T = some C → (∀ i, 0 < C.count i) ∧ Function.Injective C.row`;
     - `solveOrbitOptCert_spec`: optimal-budget certificate across `.lower q`, `.allQ`, and `.emptyQ`.
3. **`TreeBudgetOrbitPackageABridge.lean` (Package A Sparse Verifier Bridge)**:
   - `verify_encoded_of_checked` and `verify_encoded_solveOrbitCert`: connects `solveOrbitCert` outputs directly to `TreeBudgetSparseVerifier.verify x (encodeCert C) = true` via `checkWire_encode`.
4. **`TreeBudgetC0Closure.lean` (C0 Complete-Matrix Permutation Invariance & Merge Equivariance)**:
   - `matrixWitness_reindex` (explicit witness-level transport of all four `MatrixFeasible` constraints), `rowCost_reindexMatrix`, `rowCostMultiset_reindexMatrix`, `peakCost_reindexMatrix` (exact peak-cost invariance for non-empty route families), `mergeCompact_reindex`, and `reindexMatrix_add`.
5. **`check_package_c_oracle.py` (E: Independent Brute-Force Oracle & 4-Stage Metrics)**:
   - 8/8 fixed regression suites from Section 6 of `package_c_local_handoff_20261129.md` passed (including `m = 12, d = 6` 924 vs 1, `zipMass` `2^80`, `(4, 4)` vs `(0, 8) + (0, 8)` peak-pruning control, `w_v = 0` collision, non-zero root renumbering, asymmetric axis-shuffle negative control).
   - 175/175 small-instance brute-force labeled-matrix oracle cases (`1 ≤ N ≤ 4, 0 ≤ m ≤ 3, 0 ≤ H(v) ≤ 2`, non-zero roots, signed rationals) matched 100% on three-state `BudgetRegion`, boundary `q` vs `q - 1/1000`, and `check_certificate`.
   - Separate 4-stage metrics (e.g. `star5_m4`: Baseline `32` seeds / `756` tables → Dedup `32` seeds / `7` tables → DirectSeed `6` seeds / `7` tables → Replay `4` segments / `2` distinct certificate rows for `m = 4` routes), total runtime `0.03s`.

### Verification & Axiom Audit (All `EXIT_CODE=0`, zero errors, zero warnings)
- `TreeBudgetOrbitReplay.lean`:
  - `zipMass_isSome`, `refineTransport_spec`: `[propext, Classical.choice, Quot.sound]`; `zipMassAux_left_marginal`, `zipMassAux_right_marginal`, `zipMassAux_length_le`: `[propext, Quot.sound]`; `exZipMass_pow_2_80`: `[propext]`.
- `TreeBudgetOrbitCert.lean`:
  - `orbitTableSourced_map_hist`, `replaySource_orbitTableSourced_valid`, `solveOrbitCert_isSome_iff`, `solveOrbitCert_eq_none_iff`, `solveOrbitCert_checkCertificate`, `solveOrbitCert_pos_and_nodup`, `solveOrbitOptCert_spec`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetOrbitPackageABridge.lean` (verified against `TreeBudgetSparseVerifier.olean` + `TreeBudgetOrbitCert.olean`):
  - `verify_encoded_of_checked`, `verify_encoded_solveOrbitCert`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetC0Closure.lean`:
  - `matrixWitness_reindex`, `rowCostMultiset_reindexMatrix`, `peakCost_reindexMatrix`, `mergeCompact_reindex`: `[propext, Classical.choice, Quot.sound]`; `reindexMatrix_add`: `[Quot.sound]`.
- `python check_package_c_oracle.py`: `EXIT_CODE=0`, `ALL CHECKS PASSED in 0.03s`.


---

## Round 16: Spec Closure (`.allQ` & `optimize` Equivalence), C4 `refineTransport` Bound, Single-Pass Optimal Certificate, and Real Lean Benchmark (2026-11-29)

### Deliverables
1. **V · Spec Closure (`TreeBudgetOrbitCert.lean` + `TreeBudgetOrbitOptimizeBridge.lean`)**:
   - `.allQ` universal-budget certificate (`TreeBudgetOrbitCert.lean`):
     - `orbitRegion_eq_allQ_imp_m_zero`: `orbitRegion R H s m = .allQ → m = 0`;
     - `checkCertificate_of_size_zero`: `C.size = 0 → checkCertificate R H m s 0 C = true → checkCertificate R H m s T C = true` for all `T : ℚ`. Acceptance at zero supplies the total multiplicity and non-root column equations.
     - Strengthened `solveOrbitOptCert_spec`: in the `.allQ` branch, the returned certificate `C` satisfies `C.size = 0 ∧ ∀ T : ℚ, checkCertificate R H m s T C = true`.
   - Equivalence with legacy `TreeBudgetSubtreeBudgetProfile.optimize` (`TreeBudgetOrbitOptimizeBridge.lean`):
     - `optimumToRegion : Optimum α → BudgetRegion` (certificate-erasing projection);
     - `orbitRegion_eq_optimumToRegion_optimize : orbitRegion R H s m = optimumToRegion (optimize R H s m)`;
     - Three-regime regressions: `exOptimizeBridge_two_leaves_neg2` (`.lower (-2)`), `exOptimizeBridge_root_only_m0` (`.allQ`), `exOptimizeBridge_infeasible` (`.emptyQ`).
2. **W · C4 First Main Theorem (`TreeBudgetC4Bounds.lean`)**:
   - `zipMass_length_bound`: `zipMass xs ys = some W → (xs ≠ [] ∨ ys ≠ []) → W.length + 1 ≤ xs.length + ys.length`.
   - `refineTransport_length_bound`: for any valid coarse transport `cells` and fine pattern queues `leftQ`, `rightQ` (allowing unused zero-marginal types in `rowKeys`/`colKeys`, and covering empty inputs), if `refineTransport projL projR rowKeys colKeys cells leftQ rightQ = some W`, then
     `W.length + a + b ≤ leftQ.length + rightQ.length + cells.length`,
     where `a` and `b` are the counts of positive-marginal rows in `rowKeys` and columns in `colKeys` respectively — completely independent of multiplicity magnitudes.
   - Regression: `exC4_empty_with_unused_keys` (empty transport with unused zero-marginal axis keys).
3. **Integrator · Single-Pass Optimal Certificate (`TreeBudgetOrbitCert.lean`)**:
   - `assembleCertFromTables` and `solveOrbitOptCertSinglePass`: builds each root child's `orbitTableSourced` at most once (1 round instead of 2), derives `BudgetRegion` directly from those tables, and replays the optimal certificate from the same tables.
   - Exact behavioral equivalence: `solveOrbitOptCertSinglePass_eq_solveOrbitOptCert : solveOrbitOptCertSinglePass R H s m = solveOrbitOptCert R H s m`.
4. **E · Experiment & Regression Closure (`check_package_c_oracle.py` + `TreeBudgetOrbitBench.lean`)**:
   - Fixed Case 6 child-order-swap regression in `check_package_c_oracle.py`: explicitly folds `[2, 3]` vs `[3, 2]` at hub `v = 1` (`H = [0, 2, 1, 1]`, `s = [0, 0, 10, 3]`, `m = 2`), verifying identical canonical key sets, `min = 10`, and `check_certificate` passing for both orders (`8/8` fixed regressions + `175/175` small-instance oracle cases passed in `0.04s`).
   - The following seven measurements are historical single samples from `27f52d0`. The timer for `optSP` ends before `checkCertificate` runs. The runner calls the typed certificate checker. The raw-bit verifier is covered by the bridge theorem. The “1 round” label in the original output described the algorithm and was printed as a literal. With no root children, the single-pass solver builds zero child tables. The Lean hub pair exchanges the leaf fees on the fixed tree. The Python regression above reverses child traversal on the same input.
   - Added real Lean 4 executable benchmark `TreeBudgetOrbitBench.lean` (strict `IO.Ref`-forced timing) invoking `checkOrbitDirect`, `orbitRegion`, `solveOrbitOptCertSinglePass`, and `checkCertificate`:
     - `two_leaves_neg_m2`: `dec(-2)=true` (`12.81ms`), `reg=lower(-2)` (`2.25ms`), `optSP: rows=2, checkCert=true` (`11.68ms`, 1 round)
     - `hub_order_10_3_m2`: `dec(10)=true` (`10.18ms`), `reg=lower(10)` (`0.17ms`), `optSP: rows=2, checkCert=true` (`11.48ms`, 1 round)
     - `hub_order_3_10_m2`: `dec(10)=true` (`0.22ms`), `reg=lower(10)` (`0.19ms`), `optSP: rows=2, checkCert=true` (`0.87ms`, 1 round)
     - `dup_rich_uniform_m4` (uniform leaf fees `5, 5, 5`, `m = 4`): `dec(10)=true` (`1.12ms`), `reg=lower(10)` (`1.06ms`), `optSP: rows=2, checkCert=true` (`1.90ms`, 1 round)
     - `distinct_prime_m4` (distinct leaf fees `7, 11, 13`, `m = 4`): `dec(25)=true` (`5.41ms`), `reg=lower(21)` (`5.22ms`), `optSP: rows=2, checkCert=true` (`6.09ms`, 1 round)
     - `signed_path_m2`: `dec(4)=false` (`0.39ms`), `reg=lower(6)` (`0.12ms`), `optSP: rows=2, checkCert=true` (`0.40ms`, 1 round)
     - `depot_only_m0`: `dec(-99)=true` (`0.0025ms`), `reg=allQ` (`0.0017ms`), `optSP: rows=0, checkCert=true` (`0.0038ms`, 1 round)

### Verification & Axiom Audit (All `EXIT_CODE=0`, zero errors, zero warnings)
- `TreeBudgetOrbitCert.lean`:
  - `orbitTableSourced_map_hist`, `replaySource_orbitTableSourced_valid`, `solveOrbitCert_isSome_iff`, `solveOrbitCert_eq_none_iff`, `solveOrbitCert_checkCertificate`, `solveOrbitCert_pos_and_nodup`, `orbitRegion_eq_allQ_imp_m_zero`, `solveOrbitOptCert_spec`, `solveOrbitOptCertSinglePass_eq_solveOrbitOptCert`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetOrbitPackageABridge.lean` (re-verified against updated `TreeBudgetOrbitCert.olean` + `TreeBudgetSparseVerifier.olean`):
  - `verify_encoded_of_checked`, `verify_encoded_solveOrbitCert`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetOrbitOptimizeBridge.lean` (verified against `TreeBudgetSubtreeBudgetProfile.olean` + `TreeBudgetOrbitRegion.olean`):
  - `orbitRegion_eq_optimumToRegion_optimize`, `exOptimizeBridge_two_leaves_neg2`, `exOptimizeBridge_root_only_m0`, `exOptimizeBridge_infeasible`: `[propext, Classical.choice, Quot.sound]`.
- `TreeBudgetC4Bounds.lean`:
  - `zipMass_length_bound`, `exC4_empty_with_unused_keys`: `[propext, Quot.sound]`; `refineTransport_length_bound`: `[propext, Classical.choice, Quot.sound]`.
- `lake env lean --run TreeBudgetOrbitBench.lean`: `BENCH_EXIT=0`.
- `python check_package_c_oracle.py`: `EXIT_CODE=0`, `ALL CHECKS PASSED in 0.04s`.

### Counting candidates across the four Python modes

`CandRaw` counts every histogram emitted by a transport table before per-pair or per-prefix deduplication. `CandUniq` sums distinct canonical keys for each vertex and nonempty child prefix across all seeds reaching that prefix. Seeds are counted separately. The script checks `CandRaw == Tables` and agreement on `CandUniq` across the four modes. The `join_collision_m3` case exercises multiple tables for one histogram. On `star5_m4`, baseline and direct seeds both reach six distinct keys summed over the nonempty prefixes, after generating 756 and seven transport tables respectively. These are counts from the Python implementations.

## Round 17 — Whole-tree C4 and forward accounting (2026-11-29)

This round resumes the local R/E/K drafts against `777c0fd99e2c7449d860a5620effe886e672a1fd`.
Every previously published Lean source in this directory was hash-compared with that
baseline and left unchanged. The checks below were newly executed on native Windows
with `leanprover/lean4:v4.30.0-rc2`; the Round 16 measurements above remain historical.

| Module | Verified scope | Axiom audits |
| --- | --- | ---: |
| `TreeBudgetC4ReplayForest.lean` | Actual selected provenance, two whole-tree inequalities, exact seed/join counts, coarse mass bound, all three certificate entries | 23 |
| `TreeBudgetC4TransportStats.lean` | Row/table/join Nodup; fixed positive-axis box bound including explicit zero axes; one-traversal enumeration, ordered erasure and recursive-call identities | 19 |
| `TreeBudgetC4KeyStats.lean` | Canon insertion comparisons, whole-key probes, first-source retention, two-layer collisions, finite signed-fee alphabet and multichoose bound | 25 |

All three final compilations returned exit code 0, with zero warnings. All 67 printed
axiom sets are subsets of `{propext, Classical.choice, Quot.sound}`; none contains
`sorryAx`. Raw compilation output remains local and is not part of this record.

The replay trace is constructed from membership in the actual `orbitTableSourced`.
It is not an assumed cost trace. On a successful original entry, the selected forest
has exactly `N - 1` seeds and `N - 1 - k` joins, where `k` is the root-child count.
Its final certificate and cumulative raw replay segments satisfy respectively:

```
C.size + forestPosAxes F <= forestSeedEntries F + forestPosCells F
raw + forestDepthAxes 0 F <= forestDepthSeedEntries 0 F + forestDepthCells 0 F
raw <= m * (N - 1 - k),    C.size <= m
```

Depth is measured in the selected binary provenance trees. The wide-hub kernel
regression has provenance join depth 3 and original tree depth 2. The other kernel
regressions cover the empty forest, a single seed, and multiple root children.

The forward regressions distinguish one empty table from no legal table. The forbidden
single cell with unit demand has one table call, two row calls and zero emitted tables;
the failed `n = 0` recursive attempt is counted. The specified collision pair emits six
distinct transportation tables and five canonical keys. The cross-pair regression
checks first concrete provenance retention; `[A,B,A,B]` performs four whole-key probes.
The `2^80` single-cell replay remains one segment.

Reproduction, from the pinned Lake project directory (the module path is required):

```powershell
$orbit = 'G:/lean666/jsp_001022_extension/verification/runs/2026-11-25-package-c-orbit'
$env:LEAN_PATH = $orbit
$lake = 'C:/Users/pinkl/.elan/bin/lake.exe'
foreach ($module in @('TreeBudgetC4ReplayForest', 'TreeBudgetC4TransportStats', 'TreeBudgetC4KeyStats')) {
  & $lake env lean -o "$orbit/$module.olean" "$orbit/$module.lean"
  if ($LASTEXITCODE -ne 0) { throw "Lean failed: $module" }
}
python "$orbit/check_package_c_oracle.py"
```

The independent Python checks newly passed the eight fixed regression groups, the
175-case original matrix-oracle cross-check, and the additional R/E/K/B accounting
checks over the same 175 inputs: 106 feasible, 21 compatible but infeasible, and
48 root-mass mismatches. This run also checks the wide-hub depth distinction and
the two selected-forest inequalities. Two defects in the inherited Python draft
were fixed: Windows console encoding and unpacking sourced candidates during
the signed-alphabet check. Python results are independent executable checks, not
substitutes for the Lean theorems.
