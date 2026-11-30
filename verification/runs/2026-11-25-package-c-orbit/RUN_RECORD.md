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

## Round 18 — Counted entries and paired native experiment (2026-11-29)

`TreeBudgetC4EntryStats.lean` composes the counted enumerator, shared-key deduplication
and counted replay in the same traversal that constructs the returned lists. The
statistics record sits outside the optional certificate. Thus `emptyQ` retains all
forward work performed before failure. Both the result's region and the actual ordered
certificate erase exactly to the original entry:

```
(solveOrbitOptCertCounted R H s m).1 = solveOrbitOptCert R H s m
(solveOrbitOptCertSinglePassCounted R H s m).1 = solveOrbitOptCertSinglePass R H s m
```

`TreeBudgetC4EntryCalls.lean` projects the four call fields from these executions,
proves that the local joins add no table-builder entries, and sums the actual recursive
entry events using subtree cardinalities. Its six principal theorems prove the
following table; no counts are reconstructed from the answer's region at runtime.

| Regime | Two-pass root (direct, sourced) | Single-pass root | Two-pass all nodes | Single-pass all nodes |
| --- | --- | --- | --- | --- |
| Root mass mismatch | (0, 0) | (0, 0) | (0, 0) | (0, 0) |
| Compatible, `emptyQ` | (k, 0) | (0, k) | (N-1, 0) | (0, N-1) |
| Compatible, `allQ` or `lower q` | (k, k) | (0, k) | (N-1, N-1) | (0, N-1) |

Both modules compiled with exit code 0 and zero warnings; all eight principal axiom
audits contain only the three allowed axioms. The benchmark driver also compiled with
exit code 0 and zero warnings. Its two deep-tree construction audits have only allowed
axioms. The driver's first ten-case executable statistics check passed, and every
field was independently compared with the Python implementation, including ordered
certificate entries, all forward counters and all eight selected-forest totals.
The eight certificate-producing inputs passed both `checkCertificate` and Package A's
raw-bit `verify (encodeSpecified m raw) (encodeCert C)`, including the empty certificate.
For the two `none` results, these checker fields are `null`, not claimed passes.

The strengthened `deep_infeasible_hub` has seven vertices, parents
`[0,0,1,1,1,1,5]`, demands `[0,4,2,2,2,0,1]`, fees `[0,0,5,5,5,0,7]`, and mass 4.
The hub folds three nontrivial leaf tables before the zero-demand ancestor with a
positive-demand descendant makes the result infeasible. Both modes enumerate 36 tables
(`A=36, B=36, D=16`, 94 table calls, 403 row calls). The sourced mode creates 45 logical
source nodes before failure; the direct-only failed mode creates none.

### Measurement and interpretation

`TreeBudgetC4PairedBench.lean` provides `noop`, `stats CASE`, `two-opt CASE REPS` and
`one-opt CASE REPS`. Timed runs call the unchanged, uninstrumented original entries.
Every iteration reads its inputs through `IO.Ref`, stores the answer through `IO.Ref`,
and forces the same complete ordered certificate and region. `solveNs` stops after
the solve; `solvePlusMaterializeCertNs` also includes materialization and JSON
serialization. Certificate checking runs separately from these timers.

`run_c4_round18_bench.py` builds native Windows C with the pinned Lean compiler and
`leanc -O3`, retaining the entire dependency-initialization closure. Custom modules
are regenerated together as C and `.olean` under one explicit module root in scratch;
their public import names therefore agree with their initializer symbols. Generated C
is never edited. Cached outputs are checked against their recorded input and output
hashes. The locally reused Package A sources match the published repository byte for
byte; the development project and publication project pin the same Mathlib revision
`5450b53e5ddc75d46418fabb605edbf36bd0beb6`.

Each input uses 15 independently shuffled two-mode timing pairs, with five solves per
process. Reported timing medians and IQRs summarize those 15 per-process means, in
nanoseconds per solve. Paired differences are **single-pass minus two-pass**. Memory is
a separate 15-pair experiment with a fresh process and one solve per mode, querying
Win32 `PROCESS_MEMORY_COUNTERS.PeakWorkingSetSize` in bytes. It includes executable and
module initialization, solving and result serialization. The same executable's `noop`
peak is reported separately; it is not silently subtracted from the measured peaks.

`sourcedNodesCreated` counts logical source constructors. The two
`summed*AtReturn` fields sum logical entries/unfolded source sizes over recursive
table returns; they are neither simultaneously live object counts nor physical memory.
Selected-forest counters exclude discarded candidates. Forward counters include them.
Canonical comparisons and whole-key probes describe the proved shared-key refinement;
they are operation counts, not a claim about machine instructions or rational bit cost.
`wireBytes` is the ceiling of the Package A certificate bit length divided by eight;
`resultJsonBytes` separately reports UTF-8 JSON size.


The completed native run started at **2026-11-29 16:49:37 JST** on an Intel Core
i7-14650HX (24 logical CPUs), Windows 11 build 26200, Python 3.13.4, Lean
4.30.0-rc2 (`3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`) and clang 19.1.2.
The `-O3` executable links 8,407 unmodified generated C modules. Native build and
full experiment both exited 0. No Lean or C compiler processes were running during
measurement. All ten native statistics results again matched the independent oracle.
The empty-driver peak working set had median **49,647,616 bytes**, IQR **34,816 bytes**
(Q1 49,635,328; Q3 49,670,144).

Executable SHA256:
`d40668e2d60e617dae0a3a0c11292699bcbe8902ca6a12a97b17ad5946c43f8a`.
The raw per-pair values, randomized orders, source hashes, dependency pins and native
build provenance remain local under `%LOCALAPPDATA%/brain/c4-round18/scratch/` in
`paired-results.json`, its timestamped archive, `native-stats.json`, and `native-build.json`.
They are deliberately excluded from the repository; the following are curated tables.

### Round 18 actual native measurements

Median [IQR]; paired delta = one-opt minus two-opt. All values come from the completed 15-pair run.

#### Solve time (microseconds)

| Case | two-opt median [IQR] | one-opt median [IQR] | paired delta median [IQR] |
|---|---:|---:|---:|
| depot_only_m0 | 3.24 [0.75] | 2.56 [0.31] | -0.70 [0.80] |
| two_leaves_neg_m2 | 16.36 [1.02] | 12.34 [0.69] | -3.88 [1.99] |
| root_mismatch | 1.24 [0.35] | 0.84 [0.12] | -0.44 [0.37] |
| hub_order_10_3_m2 | 182.96 [4.02] | 160.00 [9.69] | -23.28 [10.02] |
| hub_order_3_10_m2 | 181.20 [27.41] | 159.62 [10.78] | -25.80 [29.51] |
| dup_rich_uniform_m4 | 378.42 [34.34] | 260.42 [12.14] | -114.48 [33.48] |
| distinct_prime_m4 | 1085.72 [82.29] | 615.72 [29.62] | -470.00 [129.17] |
| signed_path_m2 | 95.50 [5.60] | 81.20 [4.10] | -12.50 [7.50] |
| deep_infeasible_hub | 120.22 [7.67] | 134.92 [9.80] | 15.48 [6.69] |
| join_collision_m3 | 236.46 [10.88] | 150.86 [8.95] | -85.60 [9.41] |

#### Solve plus ordered certificate and JSON materialization (microseconds)

| Case | two-opt median [IQR] | one-opt median [IQR] | paired delta median [IQR] |
|---|---:|---:|---:|
| depot_only_m0 | 7.40 [1.11] | 6.52 [1.10] | -0.70 [1.70] |
| two_leaves_neg_m2 | 24.30 [1.60] | 20.68 [0.87] | -3.44 [3.01] |
| root_mismatch | 5.50 [0.59] | 5.08 [0.41] | -0.38 [0.89] |
| hub_order_10_3_m2 | 191.96 [3.82] | 169.44 [10.02] | -21.34 [10.55] |
| hub_order_3_10_m2 | 189.64 [29.18] | 170.04 [11.30] | -26.18 [30.84] |
| dup_rich_uniform_m4 | 387.50 [35.65] | 270.04 [13.64] | -113.80 [35.98] |
| distinct_prime_m4 | 1095.32 [82.78] | 624.78 [29.20] | -470.54 [130.56] |
| signed_path_m2 | 103.72 [5.92] | 90.06 [4.41] | -10.88 [8.38] |
| deep_infeasible_hub | 123.42 [7.97] | 137.86 [10.11] | 15.34 [6.27] |
| join_collision_m3 | 243.06 [10.19] | 157.98 [8.85] | -85.96 [9.72] |

#### Fresh-process PeakWorkingSetSize (bytes)

| Case | two-opt median [IQR] | one-opt median [IQR] | paired delta median [IQR] |
|---|---:|---:|---:|
| depot_only_m0 | 49,750,016 [18,432] | 49,750,016 [20,480] | 0 [36,864] |
| two_leaves_neg_m2 | 49,799,168 [20,480] | 49,799,168 [16,384] | 0 [32,768] |
| root_mismatch | 49,737,728 [12,288] | 49,733,632 [18,432] | 0 [22,528] |
| hub_order_10_3_m2 | 49,827,840 [20,480] | 49,831,936 [20,480] | 0 [34,816] |
| hub_order_3_10_m2 | 49,827,840 [20,480] | 49,836,032 [8,192] | 4,096 [18,432] |
| dup_rich_uniform_m4 | 49,868,800 [26,624] | 49,876,992 [22,528] | 0 [24,576] |
| distinct_prime_m4 | 49,901,568 [18,432] | 49,897,472 [16,384] | -4,096 [20,480] |
| signed_path_m2 | 49,823,744 [12,288] | 49,827,840 [10,240] | 8,192 [22,528] |
| deep_infeasible_hub | 49,782,784 [18,432] | 49,827,840 [20,480] | 24,576 [38,912] |
| join_collision_m3 | 49,852,416 [12,288] | 49,852,416 [18,432] | 0 [36,864] |



#### Actual table-builder entries

Pairs below are (direct, sourced).

| Case | Region | two root | two nodes | one root | one nodes |
|---|---|---:|---:|---:|---:|
| depot_only_m0 | allQ | (0, 0) | (0, 0) | (0, 0) | (0, 0) |
| two_leaves_neg_m2 | lower | (2, 2) | (2, 2) | (0, 2) | (0, 2) |
| root_mismatch | emptyQ | (0, 0) | (0, 0) | (0, 0) | (0, 0) |
| hub_order_10_3_m2 | lower | (1, 1) | (4, 4) | (0, 1) | (0, 4) |
| hub_order_3_10_m2 | lower | (1, 1) | (4, 4) | (0, 1) | (0, 4) |
| dup_rich_uniform_m4 | lower | (1, 1) | (4, 4) | (0, 1) | (0, 4) |
| distinct_prime_m4 | lower | (1, 1) | (4, 4) | (0, 1) | (0, 4) |
| signed_path_m2 | lower | (1, 1) | (3, 3) | (0, 1) | (0, 3) |
| deep_infeasible_hub | emptyQ | (1, 0) | (6, 0) | (0, 1) | (0, 6) |
| join_collision_m3 | lower | (1, 1) | (4, 4) | (0, 1) | (0, 4) |

#### Actual forward enumeration

| Case | Mode | pairs | table calls | table branches | row starts | row calls | row branches | emitted A |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| depot_only_m0 | two | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| depot_only_m0 | one | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| two_leaves_neg_m2 | two | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| two_leaves_neg_m2 | one | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| root_mismatch | two | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| root_mismatch | one | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hub_order_10_3_m2 | two | 8 | 26 | 18 | 16 | 68 | 52 | 10 |
| hub_order_10_3_m2 | one | 4 | 13 | 9 | 8 | 34 | 26 | 5 |
| hub_order_3_10_m2 | two | 8 | 26 | 18 | 16 | 68 | 52 | 10 |
| hub_order_3_10_m2 | one | 4 | 13 | 9 | 8 | 34 | 26 | 5 |
| dup_rich_uniform_m4 | two | 32 | 186 | 154 | 114 | 788 | 674 | 72 |
| dup_rich_uniform_m4 | one | 16 | 93 | 77 | 57 | 394 | 337 | 36 |
| distinct_prime_m4 | two | 48 | 392 | 344 | 252 | 1548 | 1296 | 140 |
| distinct_prime_m4 | one | 24 | 196 | 172 | 126 | 774 | 648 | 70 |
| signed_path_m2 | two | 8 | 18 | 10 | 10 | 60 | 50 | 8 |
| signed_path_m2 | one | 4 | 9 | 5 | 5 | 30 | 25 | 4 |
| deep_infeasible_hub | two | 17 | 94 | 77 | 58 | 403 | 345 | 36 |
| deep_infeasible_hub | one | 17 | 94 | 77 | 58 | 403 | 345 | 36 |
| join_collision_m3 | two | 38 | 158 | 120 | 100 | 560 | 460 | 58 |
| join_collision_m3 | one | 19 | 79 | 60 | 50 | 280 | 230 | 29 |

#### Actual forward key accounting

| Case | Mode | raw seeds | unique seeds | A | B | D | A-B | B-D | canon comparisons | key probes |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| depot_only_m0 | two | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| depot_only_m0 | one | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| two_leaves_neg_m2 | two | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 4 | 0 |
| two_leaves_neg_m2 | one | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| root_mismatch | two | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| root_mismatch | one | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| hub_order_10_3_m2 | two | 8 | 8 | 10 | 10 | 10 | 0 | 0 | 24 | 6 |
| hub_order_10_3_m2 | one | 4 | 4 | 5 | 5 | 5 | 0 | 0 | 12 | 3 |
| hub_order_3_10_m2 | two | 8 | 8 | 10 | 10 | 10 | 0 | 0 | 24 | 6 |
| hub_order_3_10_m2 | one | 4 | 4 | 5 | 5 | 5 | 0 | 0 | 12 | 3 |
| dup_rich_uniform_m4 | two | 14 | 14 | 72 | 72 | 32 | 0 | 40 | 248 | 268 |
| dup_rich_uniform_m4 | one | 7 | 7 | 36 | 36 | 16 | 0 | 20 | 124 | 134 |
| distinct_prime_m4 | two | 14 | 14 | 140 | 140 | 138 | 0 | 2 | 772 | 3572 |
| distinct_prime_m4 | one | 7 | 7 | 70 | 70 | 69 | 0 | 1 | 386 | 1786 |
| signed_path_m2 | two | 8 | 8 | 8 | 8 | 8 | 0 | 0 | 20 | 6 |
| signed_path_m2 | one | 4 | 4 | 4 | 4 | 4 | 0 | 0 | 10 | 3 |
| deep_infeasible_hub | two | 9 | 9 | 36 | 36 | 16 | 0 | 20 | 125 | 134 |
| deep_infeasible_hub | one | 9 | 9 | 36 | 36 | 16 | 0 | 20 | 125 | 134 |
| join_collision_m3 | two | 16 | 16 | 58 | 56 | 34 | 2 | 22 | 176 | 194 |
| join_collision_m3 | one | 8 | 8 | 29 | 28 | 17 | 1 | 11 | 88 | 97 |

#### Logical source and replay observations

Summed return counts are summed over all recursive builder returns, not simultaneous live heap sizes.

| Case | Mode | source nodes created | summed returned entries | summed unfolded nodes | replay raw segments | certificate rows |
|---|---|---:|---:|---:|---:|---:|
| depot_only_m0 | two | 0 | 0 | 0 | 0 | 0 |
| depot_only_m0 | one | 0 | 0 | 0 | 0 | 0 |
| two_leaves_neg_m2 | two | 2 | 2 | 2 | 0 | 2 |
| two_leaves_neg_m2 | one | 2 | 2 | 2 | 0 | 2 |
| root_mismatch | two | 0 | 0 | 0 | 0 | 0 |
| root_mismatch | one | 0 | 0 | 0 | 0 | 0 |
| hub_order_10_3_m2 | two | 9 | 5 | 17 | 6 | 2 |
| hub_order_10_3_m2 | one | 9 | 5 | 17 | 6 | 2 |
| hub_order_3_10_m2 | two | 9 | 5 | 17 | 6 | 2 |
| hub_order_3_10_m2 | one | 9 | 5 | 17 | 6 | 2 |
| dup_rich_uniform_m4 | two | 43 | 15 | 69 | 6 | 2 |
| dup_rich_uniform_m4 | one | 43 | 15 | 69 | 6 | 2 |
| distinct_prime_m4 | two | 77 | 64 | 412 | 6 | 2 |
| distinct_prime_m4 | one | 77 | 64 | 412 | 6 | 2 |
| signed_path_m2 | two | 8 | 5 | 17 | 4 | 2 |
| signed_path_m2 | one | 8 | 5 | 17 | 4 | 2 |
| deep_infeasible_hub | two | 0 | 0 | 0 | 0 | 0 |
| deep_infeasible_hub | one | 45 | 7 | 7 | 0 | 0 |
| join_collision_m3 | two | 37 | 14 | 56 | 3 | 1 |
| join_collision_m3 | one | 37 | 14 | 56 | 3 | 1 |

### What the measurements establish

On these inputs and this host, the feasible nontrivial cases benefit from eliminating
the direct-table pass. `distinct_prime_m4` has a paired solve-time median reduction of
470.00 microseconds. In contrast, `deep_infeasible_hub` performs the same enumeration
in both modes and pays for provenance in the single-pass mode: its paired solve-time
median increases by 15.48 microseconds. This is a measured regression, not an excluded
outlier. Neither result establishes a universal speedup or an asymptotic runtime claim.

Memory is dominated by the roughly 49.65 MB empty-driver baseline. The deep failure
case has a positive paired peak median of 24,576 bytes, with a 38,912-byte IQR;
several other cases have zero paired peak medians. These small, variable differences
do not establish a general memory improvement. A paired median is computed after
subtracting each matched pair, so it need not equal the difference of the two marginal
medians. The timing and memory data are separate experiments and are not substituted
for one another.

### Reproducing Round 18

The current pinned Lake project and native dependency artifacts are prerequisites.
The runner's module preflight lists explicit `lake build +MODULE:c` targets because
the repository's default target does not necessarily build the relevant modules.
This was a targeted Windows build using the existing pinned dependency cache, not
a fresh-environment rebuild of the complete repository.

```powershell
$project = 'G:/lean666/jsp_001022_extension'
$orbit = "$project/verification/runs/2026-11-25-package-c-orbit"
$scratch = "$env:LOCALAPPDATA/brain/c4-round18/scratch"
$lake = 'C:/Users/pinkl/.elan/bin/lake.exe'
$env:LEAN_PATH = $orbit
Set-Location -LiteralPath $project
foreach ($module in @('TreeBudgetC4EntryStats', 'TreeBudgetC4EntryCalls', 'TreeBudgetC4PairedBench')) {
  & $lake env lean -o "$orbit/$module.olean" "$orbit/$module.lean"
  if ($LASTEXITCODE -ne 0) { throw "Lean failed: $module" }
}
python "$orbit/run_c4_round18_bench.py" --project $project --scratch $scratch --build-only
python "$orbit/run_c4_round18_bench.py" --project $project --scratch $scratch --skip-build --pairs 15 --inner-reps 5 --seed 20261129
```

The development workspace lacked two Package A import objects. Only the missing
`TreeBudgetSparseCodec.olean` and `TreeBudgetSparseVerifier.olean` were supplied from
the existing `a4-verifier-20261121/worktree` build into the ignored Lake artifact
directory; existing objects and all source/dependency pins were preserved. A legacy
`RouteToFlow.c` in that cache referenced an unprefixed Flow initializer. The missing
initializer was generated from the unchanged Flow source by the following official
compiler invocation, with no C editing or `.olean` replacement:

```powershell
$a4 = "$project/verification/runs/a4-verifier-20261121/worktree"
New-Item -ItemType Directory -Force -Path "$scratch/supplemental" | Out-Null
& $lake env lean -R $a4 -c "$scratch/supplemental/LeanCompletion.UAV.Flow.c" "$a4/LeanCompletion/UAV/Flow.lean"
```

This compatibility step is needed only for that legacy cache layout. The published
repository already contains the Package A sources. The native builder indexes actual
exported initializer symbols, retains both real package namespaces where present,
and rejects unresolved imports. Its local manifest records this supplemental source
hash and compiler command. Measurement refuses a missing build manifest or an
executable/Lean-source mismatch; the measured runner and oracle hashes are also saved.

Round 17 was published separately as `473418e`. Round 18 adds only the three new Lean
entry/driver modules, the Python runner and this curated record. Raw measurements,
generated C/objects/executable and audit output remain local. Issue #26 remains open.


## Round 19 - General common-forward counter identities (2026-11-29)

Implemented locally on `4843bddfcb71d09fc787bb1978e398626c9e44a4`, using one
Lean-writing agent. The new proof section is appended to
`TreeBudgetC4EntryCalls.lean`; the existing Round 18 section is preserved byte for
byte. No measured executor, source constructor, deduplication routine, benchmark
input, or timing code changed. All edits are inside this Package C directory.

### General Lean statements

`ForwardField` and `forwardCounts` select exactly the fourteen fields in
`check_c4_forward.py`: `seedsRaw`, `seedsUnique`, `pairCalls`, `tableCalls`,
`tableBranches`, `rowEnumStarts`, `rowCalls`, `rowBranches`, `tablesEmitted`,
`rawA`, `pairUniqueB`, `prefixUniqueD`, `canonComps`, and `dedupProbes`.
Provenance allocation, replay, certificate and builder-entry fields have their
separate existing meanings.

`joinSourcedMeasured_forward`, `advanceSourcedMeasured_forward`,
`foldStats_forward`, `nodeSourcedMeasured_forward`,
`orbitTableSourcedCounted_forward` and `sourcedRootTablesCounted_forward` prove
ordered histogram projection and equality of all fourteen counters together.
The proof preserves both stable deduplication layers, including canonical-sort
comparisons and whole-key probes. It is uniform over candidate lists, child
prefixes and trees, and does not assume that intermediate searches succeed.

`forwardPassCounts` is the actual `directRootTablesCounted` forward cost.
`solveOrbitOptCertSinglePassCounted_forward` and
`solveOrbitOptCertCounted_forward` express both actual counted solvers in terms of
that common pass. Assembly and replay add zero to this projection. The resulting
fieldwise corollaries are:

| Condition | Theorem | Each of the fourteen fields |
| --- | --- | --- |
| Root mass mismatch | `forward_mass_mismatch` | Both modes return zero |
| Compatible root, `emptyQ` | `forward_infeasible_equal` | Two-pass equals single-pass, including pre-failure work |
| Compatible root, `allQ` or `lower q` | `forward_feasible_double` | Two-pass equals twice single-pass |
| No root children | `forward_no_children` | Both modes return zero for every mass |

Seven `ForwardRegressions` theorems exercise the feasible empty-root case, root
mismatch, forbidden-cell failure (`tableCalls=1`, `rowCalls=2`, `rowBranches=1`,
`tablesEmitted=0`), the collision pair (`A=6`, `B=D=5`), deep failure with positive
row work, fieldwise equality on that failure, and a feasible negative budget.
The small deep-failure kernel example uses `pathFour`, demands `[0,1,0,1]`,
fees `[0,0,0,1]`, and mass `1`; the richer Round 18 `deep_infeasible_hub` remains
covered by the independent ten-case numeric and archive checks.

### Targeted compilation and axiom audit

Freshly executed in native Windows PowerShell using pinned Lean `4.30.0-rc2`
(`3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`), with the existing pinned dependency
cache. This is a targeted module build, not a clean-environment repository build.

```powershell
$repo = 'G:/lean666/uav-routing-certification'
$project = 'G:/lean666/jsp_001022_extension'
$source = "$repo/verification/runs/2026-11-25-package-c-orbit"
$objects = "$project/verification/runs/2026-11-25-package-c-orbit"
Set-Location -LiteralPath $project
$env:LEAN_PATH = $objects
& C:/Users/pinkl/.elan/bin/lake.exe env lean -R $source -o "$objects/TreeBudgetC4EntryCalls.olean" "$source/TreeBudgetC4EntryCalls.lean"
```

Result: `EXIT_CODE=0`, zero compiler/linter warnings, no `sorry` or `admit`.
All 27 newly added theorems have explicit `#print axioms` checks. Together with
the six existing printed audits, all 33 audit results are subsets of
`{propext, Classical.choice, Quot.sound}`. The regressions use kernel evaluation,
not an unchecked native evaluator.

### One-shot Python checks and original archive comparison

Freshly executed, with each process exiting after its report:

```powershell
Set-Location -LiteralPath 'G:/lean666/uav-routing-certification'
$pkg = 'verification/runs/2026-11-25-package-c-orbit'
$checks = "$env:LOCALAPPDATA/brain/c4-checks"
python "$pkg/check_package_c_oracle.py"
python "$pkg/check_c4_forward.py" --output "$checks/forward-python-round19.json"
python "$pkg/check_c4_forward.py" --paired-results "$env:LOCALAPPDATA/brain/c4-round18/scratch/paired-results.json" --output "$checks/forward-native-archive-round19.json"
```

| Check | Fresh result |
| --- | --- |
| Existing independent oracle | `EXIT_CODE=0`; 175 cases: 106 feasible, 21 compatible `emptyQ`, 48 root mismatch |
| Python forward checker | `EXIT_CODE=0`; 10/10 fixed cases |
| Original local native archive checker | `EXIT_CODE=0`; 10/10 fixed cases |
| Exact comparison of the two reports' `cases` objects | PASS; all 140 pairs (280 scalar counts), regions and regimes identical |

The archive read here is the actual local Round 18 `paired-results.json`, not a
reconstruction from published tables. Its SHA-256 is
`a9d879f3dd6116f07fbcf7ca161aaf93a25be25495048e719a44df8636b806b9`.
The report equality is reproducible as
`assert json.loads(python_report.read_text())['cases'] == json.loads(archive_report.read_text())['cases']`.

Raw audit output and generated JSON, including the consolidated
`round19-validation.json`, stay under `%LOCALAPPDATA%/brain/c4-checks/`.
No native timing or peak-memory experiment was rerun: the measured execution
paths and timing definitions are unchanged. Round 18's measurements remain
historical measurements; these new counter equalities do not claim a universal
factor-two elapsed-time or memory improvement.

Round 19's general fourteen-field identity proof is complete locally. Round 20's
recursive enumeration-call upper bounds and their accumulation to the counted
entries remain pending. Issue #26 stays open; this local batch does not change
its remote checklist.


## Round 20 - Recursive enumeration-call bounds (2026-11-29)

Round 20 is complete and delivered together with Round 19. Both proof sections
are in `TreeBudgetC4EntryCalls.lean`. The measured Lean executors and native driver
are unchanged; `check_c4_forward.py` gains an optional one-shot `--search-bounds`
mode. The combined change contains only these two sources and this curated record.
The original Round 18 proof section remains byte-for-byte intact.

### Parameters, units and single-pair theorems

Let `G(q,d) = sum_{0 <= i < d} q^i`, with `G(q,0)=0`.
`searchLevels_eq_sum` proves that the recursive `searchLevels` definition is this
finite geometric sum. Every bound is a count of function entries, including the
initial call and failed terminal calls; it is not a count of emitted tables,
root/node builder calls, machine instructions or elapsed time.

For a row search, let `r <= M` and let `b` bound the length of its column-spec list.
`rowChoicesCounted_search_bounds` proves both:

- Successful row-list length is at most `(M+1)^b`.
- Recursive row calls are at most `G(M+1,b+1)`.

For a table search, let `a` be the full input row-list length, `b` the full column-key
list length, and `M` an upper bound on every row demand. Write `L=(M+1)^b`.
`tableChoicesCounted_search_bounds` proves:

- `tableCalls <= tableSearchBound M a b = G(L,a+1)`.
- `rowCalls <= rowSearchBound M a b = G(M+1,b+1) * G(L,a)`.

These statements allow empty axes, zero demands, forbidden cells, failed searches
and column/capacity lists of different lengths. **Zero-marginal axes count toward
`a` and `b`.** The positive-axis counts used for the legal-table cardinality bound
cannot be substituted here. For a histogram pair `(p,c)`,
`histJoinTablesCounted_search_bounds` uses `M = sum(p.map snd)`, `a=p.length`, and
`b=c.length`, so it needs no unproved mass or validity premise.

### Accumulation through the actual forward computation

`pairSearchBudget` contains the two formulas above. `prefixSearchBudget` sums them
over the actual Cartesian product of candidates at that child prefix.
`foldSearchBudget` advances to the next prefix with the original stable-deduplicated
`advanceExecDedup` output. `nodeSearchBudget` starts with the actual direct seed
histograms. `orbitSearchBudget` sums all child-subtree budgets and the current
node's prefix budget; `rootSearchBudget` sums the root-child forest.

The matching bound theorems cover `joinDirectMeasured`, `advanceDirectMeasured`,
`foldStats`, `nodeDirectMeasured`, both recursive counted table builders, and the
direct root collector. The final theorems are
`solveOrbitOptCertSinglePassCounted_search_bound` and
`solveOrbitOptCertCounted_search_bound`. Round 19's general equalities transfer the
same pass bound to sourced execution. Mass mismatch charges zero; compatible
infeasibility charges one pass in either mode; feasibility charges one pass for
the single-pass entry and two for the two-pass entry.

This is a data-dependent sum over **all generated candidate pairs**, including
candidates later discarded and work before failure. It is not a sum over selected
replay sources, and it is not a closed or tight complexity bound in `N,m` alone.

### Zero-capacity-axis and boundary regressions

`rowSearchCalls_zero_column` proves for every demand, compatibility flag and tail:
`rowSearchCalls r ((ok,0)::cs) = 1 + rowSearchCalls r cs`.
`rowChoices_zero_column` proves the corresponding output list is just prefixed
with zero. `rowSearchCalls_zero_demand` proves the exact `b+1` calls at zero demand.

Five kernel regressions cover insertion of a zero column, double-empty axes,
forbidden-cell failure, an empty root forest and positive work before deep failure.
The insertion example retains exactly one legal table and two table calls, while
row calls increase from `3` to `4`; the row-call upper bounds are `3` and `7`.
Thus equal emitted-table counts do not imply equal enumeration work.

### Targeted Lean compilation and axiom audit

Fresh native Windows compilation of the final combined `TreeBudgetC4EntryCalls`
module used the Round 19 PowerShell command above and pinned Lean `4.30.0-rc2`.
Result: `EXIT_CODE=0`, zero warnings, no `sorry` or `admit`. All **29 Round 20
new theorems** have explicit axiom audits. The combined module's **62 printed
audits** (27 new Round 19, 29 new Round 20, six existing) use only subsets of
`{propext, Classical.choice, Quot.sound}`. This uses the existing pinned dependency
cache; no clean-environment build is claimed.

### One-shot Python and original-archive checks

The original command still checks the fourteen equalities. Add `--search-bounds`
to compute the two per-pair formulas, reconstruct each actual ordered prefix,
check its measured work, accumulate the full forest, and report both entry bounds.
The JSON includes prefix identifiers, candidate-pair counts, bounds and proof-source
SHA-256. The process exits after writing its report.

```powershell
Set-Location -LiteralPath 'G:/lean666/uav-routing-certification'
$pkg = 'verification/runs/2026-11-25-package-c-orbit'
$checks = "$env:LOCALAPPDATA/brain/c4-checks"
python "$pkg/check_package_c_oracle.py"
python "$pkg/check_c4_forward.py" --search-bounds --output "$checks/round20-forward-python.json"
python "$pkg/check_c4_forward.py" --search-bounds --paired-results "$env:LOCALAPPDATA/brain/c4-round18/scratch/paired-results.json" --output "$checks/round20-forward-archive.json"
```

Fresh results: existing 175-case oracle PASS; original default forward checker
10/10 PASS; both new modes 10/10 PASS. The Python and original native archive
reports' complete `cases` objects match, including all 140 forward-counter pairs,
all prefix budgets and 40 entry call bounds (two units times two modes times ten
cases). The archive SHA-256 is unchanged from Round 19.

Single-pass observed calls and bounds from this fresh check:

| Input | Table calls | Table bound | Row calls | Row bound |
| --- | ---: | ---: | ---: | ---: |
| `depot_only_m0` | 0 | 0 | 0 | 0 |
| `two_leaves_neg_m2` | 0 | 0 | 0 | 0 |
| `root_mismatch` | 0 | 0 | 0 | 0 |
| `hub_order_10_3_m2` | 13 | 127 | 34 | 175 |
| `hub_order_3_10_m2` | 13 | 127 | 34 | 175 |
| `dup_rich_uniform_m4` | 93 | 70416 | 394 | 87296 |
| `distinct_prime_m4` | 196 | 983124 | 774 | 1219044 |
| `signed_path_m2` | 9 | 121 | 30 | 169 |
| `deep_infeasible_hub` | 94 | 70442 | 403 | 87327 |
| `join_collision_m3` | 79 | 275711 | 280 | 366047 |


The bounds are deliberately conservative. In particular, their large values on
rich histograms are upper bounds on search-tree size, not predictions of runtime.

A negative test added one to both archived `rowCalls` values on
`deep_infeasible_hub`, preserving Round 19's equality. The new check localized the
error to `deep_infeasible_hub` / `rowCalls` and returned the expected exit code `1`.
Running the assertion-based search-bound mode under Python `-O` was rejected with
the expected exit code `2`. The original archive was not modified.

Raw logs, generated JSON, fault-injection copies and build outputs stay local.
`%LOCALAPPDATA%/brain/c4-checks/round19-20-validation.json` consolidates the checks.
No native timing or memory experiment was rerun because the measured execution
path and timing definitions did not change. Issue #26 remains open; this combined
source delivery does not close it or claim stronger/tighter bounds than those
stated above.


## Round 21 - Direct-seed generation cost (`seedAuxCalls`) and exact solver formulas (2026-11-29)

Implemented on baseline `fe2b82c64457bdce59de1b41dbe9a23d39637fef` with a single local agent. All edits remain inside `verification/runs/2026-11-25-package-c-orbit/` (`TreeBudgetC4EntryStats.lean`, `TreeBudgetC4EntryCalls.lean`, `TreeBudgetC4PairedBench.lean`, `check_c4_forward.py`, and `RUN_RECORD.md`). Round 19's `ForwardField` preserves its exact 14 fields, and the uninstrumented timing entry points (`solveOrbitOptCert`, `solveOrbitOptCertSinglePass`) remain untouched.

### Counted seed kernel, exact recurrence, and both universal upper bounds

`TreeBudgetC4EntryStats.lean` defines:
- `enumTopDistsCalls j r b`: exact invocation recurrence $C(0, r, b) = 1$, $C(j, r, b) = 1 + \sum_{k=0}^{\min(r, \lfloor b/j \rfloor)} C(j - 1, r - k, b - j k)$ ($j > 0$), counting every function entry including failed terminal leaves (`j = 0, b ≠ 0`).
- `enumTopDistsAuxCounted` and `directTopDistsCounted`: single-traversal refinements returning `(distributions, seedAuxCalls)`, where root children (`isRootChild = true`) take the $O(1)$ shortcut with `0` auxiliary calls (even when $d > m$), and deeper vertices invoke `enumTopDistsAuxCounted d m d`.
- Ordered erasure & recurrence theorems: `enumTopDistsAuxCounted_fst`, `enumTopDistsAuxCounted_snd`, `directTopDistsCounted_fst`, `directTopDistsCounted_snd`.
- `EntryStats.seedAuxCalls : Nat := 0` (with `Add EntryStats`), recorded at the actual seed-generation sites in `nodeDirectMeasured` and `nodeSourcedMeasured`.

`TreeBudgetC4EntryCalls.lean` proves **both** universal upper bounds on `enumTopDistsCalls`:
1. **Geometric `searchLevels` bound**: `enumTopDistsCalls_le_searchLevels` ($C(j, r, b) \le \mathrm{searchLevels}(M + 1)(j + 1)$ for $r \le M$) and `enumTopDistsCalls_le_geom_sum` ($C(j, r, b) \le \sum_{t=0}^{j} (r + 1)^t$).
2. **Tight binomial bound (completed in Lean)**: `enumTopDistsCalls_le_seedBinomRec`, `seedBinomRec_eq_choose`, and `enumTopDistsCalls_le_choose`:
   $$C(j, r, b) \le \binom{r + j + 1}{j}.$$

### Exact subtree, root-forest, and two-solver branch formulas

Let `deepVertices R := Finset.univ.filter (fun v => v ≠ R.root ∧ R.parent v ≠ R.root)` and
$$S(R, H, m) = \texttt{seedAuxPassTotal R H m} = \sum_{v \in \texttt{deepVertices } R} C(H(v), m, H(v)),$$
which depends only on `(R, H, m)` and is independent of edge fees `s`.
- `orbitTableDirectCounted_seedAuxCalls` and `orbitTableSourcedCounted_seedAuxCalls` prove the exact subtree sum for every non-root vertex `v ≠ R.root`.
- `directRootTablesCounted_seedAuxCalls` and `sourcedRootTablesCounted_seedAuxCalls` prove that one complete root-child forest pass incurs `seedAuxPassTotal R H m` auxiliary calls.
- `solveOrbitOptCertSinglePassCounted_seedAuxCalls` and `solveOrbitOptCertCounted_seedAuxCalls` prove the exact three-regime formulas on the real counted solvers:
  - Root mass mismatch (`((childrenList R R.root).map H).sum ≠ m`): single-pass `0`, two-pass `0`.
  - Compatible root, `orbitRegion = .emptyQ`: single-pass `S`, two-pass `S`.
  - Compatible root, `orbitRegion = .allQ` or `.lower q`: single-pass `S`, two-pass `2 * S`.

Seven kernel regressions in `SeedAuxRegressions` verify: `terminal_j_zero` (`j = 0, b = 0` vs `b + 1`), `root_child_zero_zero` (`([[]], 0)`), `root_child_demand_gt_routes` (`([], 0)` for all `m < d`), `deep_zero_routes_pos_demand` (`([], d + 1)` for all `d > 0`), `deep_zero_demand` (`([addDist 0 m []], 1)`, including `m = 0`), `deep_two_two` (`([[(1, 2)], [(2, 1), (0, 1)]], 7)` with `7 ≤ Nat.choose 5 2`), and `deep_failure_pathFour` (`emptyQ` with both solvers recording positive `seedAuxCalls = 4`).

### Targeted Lean compilation and axiom audit

Executed in native Windows PowerShell with pinned `leanprover/lean4:v4.30.0-rc2`:

```powershell
$project = 'G:/lean666/jsp_001022_extension'
$orbit = "$project/verification/runs/2026-11-25-package-c-orbit"
$s = 'C:/Users/pinkl/.gemini/antigravity/brain/b99e5d40-8113-49df-98f3-1913259abb90/scratch/lean_merged'
Set-Location -LiteralPath $project
$env:LEAN_PATH = $orbit
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4EntryStats.olean" "$orbit/TreeBudgetC4EntryStats.lean"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4EntryCalls.olean" "$orbit/TreeBudgetC4EntryCalls.lean"
$env:LEAN_PATH = "$orbit;$s"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4PairedBench.olean" "$orbit/TreeBudgetC4PairedBench.lean"
```

All three targeted builds completed with **`EXIT_CODE=0`**, **zero compiler/linter warnings**, and no `sorry` or `admit`. Every printed `#print axioms` audit (`6` in `TreeBudgetC4EntryStats.lean`, `81` in `TreeBudgetC4EntryCalls.lean` including all `19` new Round 21 theorems, and `2` in `TreeBudgetC4PairedBench.lean`) is a subset of `{propext, Classical.choice, Quot.sound}`.

### Ten-case Lean + Python `seedAuxCalls` verification, negative control, and 175-case regression

`TreeBudgetC4PairedBench.lean` emits `"seedAuxCalls"` in `statsJson`. `check_c4_forward.py` adds `--seed-calls` (with optional `--lean-stats` and `--inject-omit-failed-seed-leaf`), wrapping `oracle.enum_top_dists_aux` at its live entry (restored in `finally`) and cross-checking against $S(R, H, m)$, the binomial and geometric bounds, and fresh Lean `stats` JSON output while keeping default, `--search-bounds`, and Round 18 `--paired-results` archive modes passing.

| Input | Regime | `seedsRaw` (one / two) | `seedAuxCalls` one (Lean / Hook / Expected) | `seedAuxCalls` two (Lean / Hook / Expected) | Per-pass binomial bound | Per-pass geometric bound |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `depot_only_m0` | feasible (`allQ`) | 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 |
| `two_leaves_neg_m2` | feasible (`lower`) | 2 / 4 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 |
| `root_mismatch` | `root_mismatch` | 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 | 0 |
| `hub_order_10_3_m2` | feasible (`lower`) | 4 / 8 | 7 / 7 / 7 | 14 / 14 / 14 | 9 | 9 |
| `hub_order_3_10_m2` | feasible (`lower`) | 4 / 8 | 7 / 7 / 7 | 14 / 14 / 14 | 9 | 9 |
| `dup_rich_uniform_m4` | feasible (`lower`) | 7 / 14 | 21 / 21 / 21 | 42 / 42 / 42 | 63 | 93 |
| `distinct_prime_m4` | feasible (`lower`) | 7 / 14 | 21 / 21 / 21 | 42 / 42 / 42 | 63 | 93 |
| `signed_path_m2` | feasible (`lower`) | 4 / 8 | 10 / 10 / 10 | 20 / 20 / 20 | 14 | 17 |
| `deep_infeasible_hub` | `compatible_empty` | 9 / 9 | 25 / 25 / 25 | 25 / 25 / 25 | 70 | 100 |
| `join_collision_m3` | feasible (`lower`) | 8 / 16 | 27 / 27 / 27 | 54 / 54 / 54 | 71 | 171 |

- **175-case independent oracle** (`python check_package_c_oracle.py`): `EXIT_CODE=0` (`ALL CHECKS PASSED in 0.08s`).
- **Round 18 archive compatibility** (`python check_c4_forward.py --paired-results ... --search-bounds`): `EXIT_CODE=0` (`PASS | 10/10 cases`).
- **Round 21 Lean + Python check** (`python check_c4_forward.py --seed-calls --search-bounds --lean-stats ...`): `EXIT_CODE=0` (`PASS | 10/10 cases`).
- **Intentional negative control** (`--seed-calls --inject-omit-failed-seed-leaf`, omitting `+1` on failed terminal leaves `j = 0, b ≠ 0`): localized mismatches by case name, field (`seedAuxCalls[one]` / `seedAuxCalls[two]`), expected vs actual (e.g. `hub_order_10_3_m2: expected=7, actual=5`, `deep_infeasible_hub: expected=25, actual=18`), and exited with `EXIT_CODE=1`. Running `--seed-calls` under Python `-O` was rejected with `EXIT_CODE=2`.
- Raw JSON reports remain in local scratch; no timing or memory benchmark was rerun because the uninstrumented execution paths are unchanged. Issue #26 remains open.


## Round 22 - Short-circuit canonical-key entry-pair comparisons (`keyEntryPairs`) (2026-11-30)

Implemented on baseline `6c296ff346edcac06add97f0749836a09146ef39`. All edits remain inside `verification/runs/2026-11-25-package-c-orbit/` (`Round22Core.lean`, `TreeBudgetC4EntryStats.lean`, `TreeBudgetC4EntryCalls.lean`, `TreeBudgetC4PairedBench.lean`, `round22_oracle.py`, and `RUN_RECORD.md`). Round 19's `ForwardField` preserves its exact 14 fields, Round 21's `seedAuxCalls` is unchanged, and the uninstrumented timing entry points (`solveOrbitOptCert`, `solveOrbitOptCertSinglePass`) remain untouched.

### Short-circuit entry-pair counter, exact LCP identity, and deduplication wiring

`Round22Core.lean` defines:
- `Round22.eqEntries`: short-circuit comparison of two canonical keys `List (ℚ × Nat)`, returning `(Bool, Nat)` where the count increments by `1` on each compared head pair and stops immediately at the first differing pair or list exhaustion (`eqEntries_ok`, `eqEntries_eq_lcp` proving $e(x, y) = \ell(x, y) + \mathbf{1}_{\ell(x, y) < \min(|x|, |y|)}$, and `eqEntries_bound` proving $e(x, y) \le \min(|x|, |y|)$).
- `Round22.probe` and `Round22.dedupAux`: single-pass deduplication returning `{ kept, canonComps, probes, entries }`, retaining the first surviving source on collision, and proving exact erasure to the Round 18 `dedupHistCounted` / `dedupSourcedCounted` (`probe_old`, `probe_bound`, `dedupAux_old`, `dedupAux_bound`, `dedupAux_map`).
- Proof-only comparison-pair traces (`probePairs`, `dedupAuxPairs`, `sum_eqEntries_le_sum_min`, `sum_eqEntries_le_mul_length`) with zero runtime overhead, plus the `[A₁, B₁, A₂, B₂]` regression (`reg_ABAB_first_source_and_entries`: keeps `[A₁, B₁]`, `probes = 4`, `entries = 8`).

`TreeBudgetC4EntryStats.lean` adds `EntryStats.keyEntryPairs : Nat := 0` (with `Add EntryStats`) and wires `Round22.dedupHistEntries` / `Round22.dedupSourcedEntries` into all **6** deduplication sites (`joinDirectMeasured`, `joinSourcedMeasured`, `advanceDirectMeasured`, `advanceSourcedMeasured`, `nodeDirectMeasured`, `nodeSourcedMeasured`), preserving exact ordered outputs and all prior counters.

### Whole-solver three-regime formulas and probed-key-only upper bounds

`TreeBudgetC4EntryCalls.lean` proves:
- **Direct/sourced equality**: `joinSourcedMeasured_keyEntryPairs`, `advanceSourcedMeasured_keyEntryPairs`, `foldStats_keyEntryPairs`, `nodeSourcedMeasured_keyEntryPairs`, `orbitTableSourcedCounted_keyEntryPairs`, `sourcedRootTablesCounted_keyEntryPairs`.
- **Three-regime solver identities** (`keyEntryPairs_no_children`, `solveOrbitOptCertSinglePassCounted_keyEntryPairs`, `solveOrbitOptCertCounted_keyEntryPairs`): letting $F = \texttt{(directRootTablesCounted R H s m).2.keyEntryPairs}$,
  - Root mass mismatch: single-pass `0`, two-pass `0`.
  - Compatible root, `orbitRegion = .emptyQ`: single-pass `F`, two-pass `F`.
  - Compatible root, `orbitRegion = .allQ` or `.lower q`: single-pass `F`, two-pass `2 * F`.
- **Whole-run probed-key-only upper bounds** (`directRootProbeTrace_spec`, `singlePassProbeTrace_spec`, `twoPassProbeTrace_spec`, `solveOrbitOptCertSinglePassCounted_keyEntryPairs_bounds`, `solveOrbitOptCertCounted_keyEntryPairs_bounds`): for every tree, demand, fee vector, and route count, there exists a finite list `qs` of the actual compared canonical-key pairs `(x_i, y_i)` with `qs.length = st.dedupProbes` such that
  $$E = \sum_i e(x_i, y_i) \le \sum_i \min(|x_i|, |y_i|) \le \left(\max_{q \in \texttt{qs}} \min(|q.1|, |q.2|)\right) \cdot P,$$
  where $E = \texttt{st.keyEntryPairs}$ and $P = \texttt{st.dedupProbes}$ (counting only actually probed key pairs, never unprobed keys).
- Three kernel regressions in `KeyEntryPairsRegressions` (`root_mismatch`, `deep_failure_pathFour`, `feasible_negative_budget`).

### Targeted Lean compilation and axiom audit

Executed in native Windows PowerShell with pinned `leanprover/lean4:v4.30.0-rc2`:

```powershell
$project = 'G:/lean666/jsp_001022_extension'
$orbit = "$project/verification/runs/2026-11-25-package-c-orbit"
$s = 'C:/Users/pinkl/.gemini/antigravity/brain/b99e5d40-8113-49df-98f3-1913259abb90/scratch/lean_merged'
Set-Location -LiteralPath $project
$env:LEAN_PATH = "$orbit;$s"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/Round22Core.olean" "$orbit/Round22Core.lean"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4EntryStats.olean" "$orbit/TreeBudgetC4EntryStats.lean"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4EntryCalls.olean" "$orbit/TreeBudgetC4EntryCalls.lean"
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o "$orbit/TreeBudgetC4PairedBench.olean" "$orbit/TreeBudgetC4PairedBench.lean"
```

All four targeted builds completed with **`EXIT_CODE=0`**, **zero compiler/linter warnings**, and no `sorry` or `admit`. Every printed `#print axioms` audit (`20` in `Round22Core.lean`, `6` in `TreeBudgetC4EntryStats.lean`, `98` in `TreeBudgetC4EntryCalls.lean` including all `17` new Round 22 theorems/regressions, and `2` in `TreeBudgetC4PairedBench.lean`) is a subset of `{propext, Classical.choice, Quot.sound}`.

### Ten-case Lean + Python `keyEntryPairs` verification, negative control, and regression checks

`TreeBudgetC4PairedBench.lean` emits `"keyEntryPairs"` in `statsJson`. Fresh 10-case Lean `stats` JSONL was exported (`EXPORT_JSONL_EXIT=0`) and cross-checked against `round22_oracle.py`, `check_c4_forward.py --seed-calls --search-bounds`, and `check_package_c_oracle.py`:

| Input | Regime | `keyEntryPairs` (`one`, Lean = Python) | `keyEntryPairs` (`two`, Lean = Python) |
| --- | --- | ---: | ---: |
| `depot_only_m0` | feasible (`allQ`) | 0 | 0 |
| `two_leaves_neg_m2` | feasible (`lower`) | 0 | 0 |
| `root_mismatch` | `root_mismatch` | 0 | 0 |
| `hub_order_10_3_m2` | feasible (`lower`) | 3 | 6 |
| `hub_order_3_10_m2` | feasible (`lower`) | 3 | 6 |
| `dup_rich_uniform_m4` | feasible (`lower`) | 189 | 378 |
| `distinct_prime_m4` | feasible (`lower`) | 2298 | 4596 |
| `signed_path_m2` | feasible (`lower`) | 3 | 6 |
| `deep_infeasible_hub` | `compatible_empty` | 189 | 189 |
| `join_collision_m3` | feasible (`lower`) | 128 | 256 |

- **`round22_oracle.py`**: `EXIT_CODE=0`, exact match on all 10 cases × 2 modes (`one`, `two`), verifying `keyEntryPairs`, `dedupProbes`, `canonComps`, `seedsRaw`, `seedsUnique`, `seedAuxCalls`, and `keyEntryPairs ≤ sum(min(|x|, |y|))`.
- **Negative control (`round22_oracle.py --omit-first-mismatch`)**: `EXIT_CODE=1` with localized error `ValueError: hub_order_10_3_m2/one/keyEntryPairs: Lean=3, Python=0`.
- **Round 19–21 forward & seed-call check** (`check_c4_forward.py --seed-calls --search-bounds --lean-stats ...`): `EXIT_CODE=0` (`PASS | 10/10 cases`).
- **175-case independent oracle** (`check_package_c_oracle.py`): `EXIT_CODE=0` (`ALL CHECKS PASSED in 0.08s`).
- No timing or memory benchmark was rerun because the uninstrumented execution paths are unchanged. Issue #26 remains open.


## Round 23 - Replay filter scans (`replayFilterVisits`), pattern probes (`replayPatternProbes`), and C4 Closure Summary (2026-11-30)

Implemented on baseline `096264aada938e5905683eda7c9da4e97ae28f49`. All edits remain inside `verification/runs/2026-11-25-package-c-orbit/` (`Round23Core.lean`, `TreeBudgetC4EntryStats.lean`, `TreeBudgetC4EntryCalls.lean`, `TreeBudgetC4PairedBench.lean`, `round23_oracle.py`, and `RUN_RECORD.md`). All prior counters (`ForwardField`, `seedAuxCalls`, `keyEntryPairs`) and the uninstrumented timing entry points remain untouched.

### Stage A — Counted `refineTransport` filter scans (`replayFilterVisits`)

`Round23Core.lean` defines `filterCounted`, `optFlatMapCounted`, `splitLeftForRowCounted`, `splitRightForColCounted`, and `refineTransportCounted` returning `Option (List ((α × β) × ℕ)) × ℕ` so partial-prefix visits are preserved even on `none`:
- **Erasure**: `Round23.refineTransportCounted_fst` proves exact equality to `refineTransport`.
- **Exact success formula**: `Round23.refineTransportCounted_snd_some` proves
  $$F_{\mathrm{filter}} = a(L + z) + b(R + z) + z(U + V).$$
- **Failure-prefix accounting**: `Round23.optFlatMapCounted_snd_none` proves that any failing step accumulates all succeeded prefix elements plus the failing element's filter scans.
- **Three hand-computed regressions**:
  - `Round23.reg_refine_pow_2_80` (single row/col/cell, mass $2^{80}$): `(some ..., 6)`
  - `Round23.reg_refine_all_ones_2x2` (`exRefineTransport_all_ones_2x2`, $a=b=2, z=4, L=R=3, U=V=4$): `isSome = true ∧ visits = 60`
  - `Round23.reg_refine_row_fail_prefix` (left mass 2 vs cell mass 1, first row split fails): `(none, 2)`

### Stage B — Counted `mergePatterns` full-pattern comparisons (`replayPatternProbes`)

`Round23Core.lean` defines `addPatternCounted` and `mergePatternsCounted` in the exact `foldr` order of `mergePatterns`, counting every `p = p'` test against existing patterns (including scanning the full queue on `k = 0` misses before dropping):
- **Erasure**: `Round23.addPatternCounted_fst`, `Round23.mergePatternsCounted_fst`.
- **Triangular upper bound**: `Round23.mergePatternsCounted_snd_le_choose` proves $P_{\mathrm{merge}} \le \binom{k}{2}$.
- **Four regressions**: `Round23.reg_merge_empty` (`0`), `Round23.reg_merge_four_distinct` (`6`), `Round23.reg_merge_four_same` (`3`), and `Round23.reg_merge_zero_miss` (`addPatternCounted` visits `2` existing patterns before dropping; `mergePatternsCounted` totals `3`).

### Stage C — Whole-tree replay and both real counted solvers (`(0, 0)` / `(0, 0)` / `(F, F)`)

`Round23Core.lean` defines `ReplayStats`, `optMapMeasured`, `replaySourceMeasured`, `replayBranchEntryMeasured` (explicitly counting the root-branch active-row `filterCounted`), and `assembleCertFromTablesMeasured` (explicitly counting the final `mergePatternsCounted allActive`), proving exact erasure to `assembleCertFromTablesCounted` (`optMapMeasured_fst`, `replaySourceMeasured_fst`, `replayBranchEntryMeasured_fst`, `assembleCertFromTablesMeasured_fst`).

`TreeBudgetC4EntryStats.lean` adds `replayFilterVisits : Nat := 0` and `replayPatternProbes : Nat := 0` to `EntryStats` and wires `Round23.assembleCertFromTablesMeasured` into `assembleMeasured` (retaining `ReplayStats` on both `none` and `some`).

`TreeBudgetC4EntryCalls.lean` proves:
- Forward table construction incurs zero replay cost: `directRootTablesCounted_replay_zero`, `sourcedRootTablesCounted_replay_zero`.
- Both real counted solvers obey the exact three-regime formulas (`solveOrbitOptCertSinglePassCounted_replay`, `solveOrbitOptCertCounted_replay`, `solveOrbitOptCert_replay_eq`):
  - Root mass mismatch: `(0, 0)`
  - Compatible root, `orbitRegion = .emptyQ`: `(0, 0)`
  - Compatible root, `orbitRegion = .allQ` (`T = 0`) or `.lower q` (`T = q`): `(F, F)`, where `F = replayAssemblyStats R H s m T` is the single-assembly cost on the identical selected sources.
- Three kernel regressions in `ReplayCostRegressions` (`root_mismatch`, `deep_failure_pathFour`, `feasible_negative_budget_equal`).

### Targeted Lean compilation and axiom audit

Executed in native Windows PowerShell with pinned `leanprover/lean4:v4.30.0-rc2`:
- `Round23Core.lean`: `R23_CORE_EXIT=0`, 0 warnings, 29 `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
- `TreeBudgetC4EntryStats.lean`: `ENTRY_STATS_EXIT=0`, 0 warnings, 6 `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
- `TreeBudgetC4EntryCalls.lean`: `ENTRY_CALLS_EXIT=0`, 0 warnings, 106 `#print axioms` (including all 8 new Round 23 solver/regression audits) ⊆ `{propext, Classical.choice, Quot.sound}`.
- `TreeBudgetC4PairedBench.lean`: `PAIRED_BENCH_EXIT=0`, 0 warnings, 2 `#print axioms` ⊆ `{propext, Classical.choice, Quot.sound}`.
- Fresh 10-case JSONL export (`dump_lean_stats.lean`): `EXPORT_JSONL_EXIT=0`.

### Stage D — 40-value Lean/Python cross-check, negative controls, and regressions

| Input | Regime | `replayFilterVisits` (`one`, `two`) | `replayPatternProbes` (`one`, `two`) | Forward `keyEntryPairs` (`one`, `two`) |
| --- | --- | ---: | ---: | ---: |
| `depot_only_m0` | feasible (`allQ`) | `(0, 0)` | `(0, 0)` | `(0, 0)` |
| `two_leaves_neg_m2` | feasible (`lower`) | `(4, 4)` | `(3, 3)` | `(0, 0)` |
| `root_mismatch` | `root_mismatch` | `(0, 0)` | `(0, 0)` | `(0, 0)` |
| `hub_order_10_3_m2` | feasible (`lower`) | `(64, 64)` | `(6, 6)` | `(3, 6)` |
| `hub_order_3_10_m2` | feasible (`lower`) | `(64, 64)` | `(6, 6)` | `(3, 6)` |
| `dup_rich_uniform_m4` | feasible (`lower`) | `(65, 65)` | `(7, 7)` | `(189, 378)` |
| `distinct_prime_m4` | feasible (`lower`) | `(69, 69)` | `(7, 7)` | `(2298, 4596)` |
| `signed_path_m2` | feasible (`lower`) | `(40, 40)` | `(4, 4)` | `(3, 6)` |
| `deep_infeasible_hub` | `compatible_empty` | `(0, 0)` | `(0, 0)` | `(189, 189)` |
| `join_collision_m3` | feasible (`lower`) | `(19, 19)` | `(0, 0)` | `(128, 256)` |

- **`round23_oracle.py`**: `R23_ORACLE_EXIT=0`, exact match on all 40 values (10 cases × 2 modes × 2 fields), confirming `(0, 0)` on mismatch/`emptyQ` and `(F, F)` across all 10 cases.
- **Negative control 1 (`round23_oracle.py --omit-root-active-filter`)**: `R23_NEG_FILTER_EXIT=1`, `ValueError: two_leaves_neg_m2/one/replayFilterVisits: Lean=4, Python=0`.
- **Negative control 2 (`round23_oracle.py --omit-final-merge`)**: `R23_NEG_MERGE_EXIT=1`, `ValueError: two_leaves_neg_m2/one/replayPatternProbes: Lean=3, Python=2`.
- **Legacy regressions**: `round22_oracle.py` (`R22_ORACLE_EXIT=0`), `check_c4_forward.py --seed-calls --search-bounds` (`C4_FWD_EXIT=0`, `10/10 PASS`), `check_package_c_oracle.py` (`ORACLE_175_EXIT=0`, `175/175 PASS`).

### C4 Consolidated Summary Table (Rounds 16–23)

| Comparison | Data Source | Metric | Result | Supported Conclusion |
| --- | --- | --- | --- | --- |
| Labeled root-child vectors vs direct seed distributions (`m=12, d=6`) | `check_package_c_oracle.py` Regression 8 & `TreeBudgetDirectSeed.lean` | Generated root-child distributions | `924` labeled vs `1` direct (`seedAuxCalls = 0`) | Direct seed generation eliminates combinatorial relabeling at root children without invoking `enumTopDistsAux`. |
| Baseline Python DP vs deduplicated/direct Python DP on `star5_m4` | `check_package_c_oracle.py` stage metrics | Transport tables enumerated (`Tables`) | `756` baseline vs `7` deduplicated/direct | Canonical-key deduplication + direct seeds collapses redundant transport-table enumeration by >100× on symmetric instances. |
| Native `-O3` single-pass vs two-pass on `distinct_prime_m4` (15 paired runs) | Round 18 native Windows benchmark (`RUN_RECORD.md`) | Paired solve-time delta (`one - two`) | **`-470.00 µs`** `[IQR 129.17]` (`1085.72 → 615.72 µs`) | On this instance, single-pass is 470.00 µs faster while forward `keyEntryPairs` halves (`4596 → 2298`) and both replay counts stay identical (`69` filter visits, `7` pattern probes); exact per-stage wall-clock shares require stage-level timing. |
| Native `-O3` single-pass vs two-pass on `deep_infeasible_hub` (15 paired runs) | Round 18 native Windows benchmark (`RUN_RECORD.md`) | Paired solve-time delta (`one - two`) | **`+15.48 µs`** `[IQR 6.69]` (`120.22 → 134.92 µs`) | On this instance, single-pass is 15.48 µs slower while common forward counts match (`keyEntryPairs: 189/189`, `tablesEmitted: 36/36`), replay is `0/0`, and single-pass additionally constructs `45` source nodes (`0` in two-pass); isolating the exact time share of source construction requires stage-level timing. |
| Native `-O3` fresh-process PeakWorkingSetSize (10 cases, 15 paired runs) | Round 18 native Windows benchmark (`RUN_RECORD.md`) | Paired median delta (`one - two`) | **`-4,096` to `+24,576 B`** (`-4` to `+24 KiB`, including `-4,096 B` on `distinct_prime_m4` and `+24,576 B` on `deep_infeasible_hub`) | The paired deltas compare the two solver entries directly (whereas ~`49.65 MB` is the empty-driver `noop` process reference baseline); these small, mixed-sign deltas do not establish a general memory reduction. |
| Proved symbolic & operational cost layers (Rounds 16–23) | `TreeBudgetC4ReplayForest.lean`, `TreeBudgetC4EntryCalls.lean`, `Round22Core.lean`, `Round23Core.lean` | Whole-tree certificate rows, replay segments, forward calls/search bounds, `seedAuxCalls`, `keyEntryPairs`, `replayFilterVisits`, `replayPatternProbes` | All exact formulas & upper bounds proved in Lean 4 (zero `sorry`, standard axioms only) and cross-checked on 10×2 cases + 175-case oracle | Complete machine-checked operational accounting of forward DP (`0/0`, `F/F`, `F/2F`), direct seed recursion ($\le \binom{r+j+1}{j}$), short-circuit canonical-key comparisons ($E \le \sum \min(|x_i|, |y_i|) \le S \cdot P$), and single-assembly replay (`0/0`, `0/0`, `F/F`). |

### Uncovered Costs (Explicit Scope Boundary)
- Rational (`ℚ`) arithmetic bit-complexity (gcd/normalization inside `linearWeight`, `patternLinearCost`, and `ℚ` comparisons), allocator/GC overhead, and machine-instruction counts are not modeled in the operational counters.
- Native timing/memory measurements cover the 10-case Windows `-O3` benchmark suite and do not constitute an asymptotic worst-case runtime proof across arbitrary tree families.
