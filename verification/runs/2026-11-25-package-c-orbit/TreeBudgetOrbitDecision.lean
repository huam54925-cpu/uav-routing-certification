import LeanCompletion.UAV.TreeBudgetSubtreeDP
import TreeBudgetNodeExec
import TreeBudgetRootSplit

/-!
# Package C (Issue #26) — Whole-Tree Executable Orbit Decision Procedure (`checkOrbit`)

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `LeanCompletion.UAV.TreeBudgetSubtreeDP` (for `Fin N` tree `childrenList`),
`TreeBudgetNodeExec`, and `TreeBudgetRootSplit`.

Contents:
1. Recursive whole-tree orbit table generator `orbitTable` (computing each direct child's
   table once per node by well-founded recursion on `R.rank v`), with validity
   `orbitTable_valid` and completeness/soundness `orbitTable_spec`.
2. Root acceptance check `checkOrbit` and main equivalence theorem:
   `checkOrbit_eq_true_iff : checkOrbit R H s m T = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T`.
3. Regressions directly through `checkOrbit`:
   - two leaves `-3, -2`, `m = 2`: accepted at `T = -1`, rejected at `T = -3`;
   - root children demand sum `≠ m`: rejected;
   - `m = 0`: all-zero demands accepted vs deep positive demand rejected.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable

section OrbitTableRecursion

/-- Fold precomputed child tables for each top-edge row `q` without recomputing child tables. -/
def nodeExecList (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) : List HistEntries :=
  (topRows m d isRootChild).flatMap fun row =>
    let q : Fin m → ℕ := fun i => row.getD i.val 0
    childTables.foldl advanceExec [seedEntries w q]

/-- Recursive whole-tree orbit table generator for `Fin N` trees.
Materializes each direct child's table once before iterating over `topRows`. -/
def orbitTable {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) : List HistEntries :=
  let childTables := (childrenList R v).attach.map fun u => orbitTable R H s m u.val
  nodeExecList m (H v) (decide (R.parent v = R.root)) (linearWeight R s v) childTables
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem orbitTable_eq {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) :
    orbitTable R H s m v =
      nodeExec m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
        (orbitTable R H s m) (childrenList R v) := by
  rw [orbitTable]
  simp only [nodeExecList, nodeExec, prefixFoldExec, List.attach_map_val, List.foldl_map]

/-- Every entry list emitted by `orbitTable` satisfies `ValidHistEntries`. -/
theorem orbitTable_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (out : HistEntries) (hout : out ∈ orbitTable R H s m v) :
    ValidHistEntries out := by
  rw [orbitTable_eq] at hout
  exact validHistEntries_of_mem_nodeExec m (H v) (decide (R.parent v = R.root))
    (linearWeight R s v) (orbitTable R H s m) (childrenList R v) out hout

theorem childrenList_toFinset_eq {N : ℕ} (R : RootedTree (Fin N)) (v : Fin N) :
    (childrenList R v).toFinset = R.children v := by
  ext u
  rw [List.mem_toFinset, mem_childrenList]

/-- Whole-tree induction eliminating the child-table hypotheses:
for every non-root vertex `v`, `orbitTable` denotes exactly `ChildHist R H m s v`. -/
theorem orbitTable_spec {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (h : OrbitHist) :
    (∃ out ∈ orbitTable R H s m v, denoteHist out = h) ↔ ChildHist R H m s v h := by
  rw [orbitTable_eq]
  apply exists_mem_nodeExec_iff_childHist R H s v hv (orbitTable R H s m) (childrenList R v)
    (childrenList_nodup R v) (childrenList_toFinset_eq R v)
  · intro u _ c hc
    exact orbitTable_valid R H s m u c hc
  · intro u hu t
    have hch : u ∈ R.children v := (mem_childrenList R v u).mp hu
    exact orbitTable_spec R H s m u ((R.mem_children v u).mp hch).1 t
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u).mp hu)

end OrbitTableRecursion

section RootDecision

/-- Check that every active entry in `e` has cost `≤ T` (inactive entries are ignored,
handling `T < 0` accurately). -/
def histActiveBudgetOk (T : ℚ) (e : HistEntries) : Bool :=
  e.all fun kv => !kv.1.1 || decide (kv.1.2 ≤ T)

theorem histActiveBudgetOk_eq_true_iff (T : ℚ) (e : HistEntries) (he : ValidHistEntries e) :
    histActiveBudgetOk T e = true ↔ ∀ c : ℚ, (true, c) ∈ denoteHist e → c ≤ T := by
  unfold histActiveBudgetOk
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · intro hall c hc
    have hmem : (true, c) ∈ (denoteHist e).toFinset := Multiset.mem_toFinset.mpr hc
    rw [denoteHist_toFinset e he, List.mem_toFinset, List.mem_map] at hmem
    rcases hmem with ⟨kv, hkv, hfst⟩
    rcases hall kv hkv with hfalse | hle
    · rw [hfst] at hfalse
      simp at hfalse
    · rw [hfst] at hle
      exact hle
  · intro hbud kv hkv
    rcases kv with ⟨⟨act, c⟩, k⟩
    cases act
    · exact Or.inl rfl
    · right
      have hk : 0 < k := he.2 ((true, c), k) hkv
      have hcnt : (denoteHist e).count (true, c) = k :=
        denoteHist_count_of_mem e he.1 ((true, c), k) hkv
      have hmem : (true, c) ∈ denoteHist e :=
        Multiset.count_pos.mp (hcnt.symm ▸ hk)
      exact hbud c hmem

/-- Whole-tree executable Boolean feasibility decision via orbit DP and root splitting. -/
def checkOrbit {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) : Bool :=
  let rootChildren := childrenList R R.root
  decide ((rootChildren.map H).sum = m) &&
    rootChildren.all fun u => (orbitTable R H s m u).any (histActiveBudgetOk T)

theorem sum_map_childrenList {N : ℕ} (R : RootedTree (Fin N)) (v : Fin N) (f : Fin N → ℕ) :
    ((childrenList R v).map f).sum = ∑ u ∈ R.children v, f u := by
  rw [← childrenList_toFinset_eq R v, List.sum_toFinset _ (childrenList_nodup R v)]

/-- Main Theorem: the whole-tree executable orbit DP decision `checkOrbit` is equivalent
to `TreeBudgetMatrix.MatrixFeasible`. -/
theorem checkOrbit_eq_true_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbit R H s m T = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  rw [matrixFeasible_iff_root_split]
  unfold checkOrbit
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    sum_map_childrenList]
  constructor
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u hu
    obtain ⟨out, hout, hok⟩ := hbranches u ((mem_childrenList R R.root u).mpr hu)
    have hvalid : ValidHistEntries out := orbitTable_valid R H s m u out hout
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    refine ⟨denoteHist out, (orbitTable_spec R H s m u hne (denoteHist out)).mp ⟨out, hout, rfl⟩,
      (histActiveBudgetOk_eq_true_iff T out hvalid).mp hok⟩
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u huList
    have hu : u ∈ R.children R.root := (mem_childrenList R R.root u).mp huList
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    obtain ⟨h, hchild, hbud⟩ := hbranches u hu
    obtain ⟨out, hout, rfl⟩ := (orbitTable_spec R H s m u hne h).mpr hchild
    have hvalid : ValidHistEntries out := orbitTable_valid R H s m u out hout
    exact ⟨out, hout, (histActiveBudgetOk_eq_true_iff T out hvalid).mpr hbud⟩

theorem checkOrbit_eq_false_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbit R H s m T = false ↔ ¬ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  have h := checkOrbit_eq_true_iff R H s m T
  cases hb : checkOrbit R H s m T <;> simp [hb] at h ⊢ <;> exact h

end RootDecision

section Regressions

/-! ### Regression 1 & 2: Two leaves with costs `-3, -2`, `m = 2`, `H = ![0, 1, 1]`
Accepted at `T = -1`, rejected at `T = -3`. -/

theorem exCheckOrbit_two_leaves_accept_neg1
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    checkOrbit R H s 2 (-1) = true := by
  intro H s
  rw [checkOrbit_eq_true_iff]
  exact ex_root_split_negative_budget R hroot hparent

theorem exCheckOrbit_two_leaves_reject_neg3
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    checkOrbit R H s 2 (-3) = false := by
  intro H s
  rw [checkOrbit_eq_false_iff, matrixFeasible_iff_root_split]
  rintro ⟨_, hbranches⟩
  have h2ch : (2 : Fin 3) ∈ R.children R.root := by
    rw [R.mem_children, hroot, hparent]; decide
  obtain ⟨h, ⟨z, ⟨n, hn, hcap, ha, hc⟩, rfl⟩, hbud⟩ := hbranches 2 h2ch
  have hsum2 : (∑ i : Fin 2, n i 2) = 1 := by
    simpa [H] using hn.column 2 .self
  have hex : ∃ i : Fin 2, 0 < n i 2 := by
    by_contra hno
    push Not at hno
    have h0 : ∀ i : Fin 2, n i 2 = 0 := fun i => Nat.eq_zero_of_le_zero (hno i)
    simp [h0] at hsum2
  rcases hex with ⟨i, hi⟩
  have hact : i ∈ z.active := (ha i).mpr hi
  have hle1 : n i 2 ≤ 1 := hcap (by rw [hroot, hparent]; decide) i
  have hni : n i 2 = 1 := by omega
  have hsub2 : ∀ x : Fin 3, InSubtree R 2 x ↔ x = 2 := by
    intro x
    constructor
    · intro hx
      cases hx with
      | self => rfl
      | step hy hp =>
        have hrank : R.rank (R.parent x) ≤ R.rank 2 := hp.rank_le
        have h2rank : R.rank 2 < R.rank 0 := by
          have := R.parent_rank 2 (by rw [hroot]; decide)
          simpa [hparent] using this
        fin_cases x
        · exact (hy hroot.symm).elim
        · rw [hparent] at hrank; simp at hrank; omega
        · rw [hparent] at hrank; simp at hrank; omega
    · rintro rfl; exact .self
  have hsub2_eq : subtree R 2 = {2} := by
    ext x; simp [mem_subtree, hsub2]
  have hcost : z.cost i = -2 := by
    rw [← hc i, subtreeLinearCost, hsub2_eq, Finset.sum_singleton, hni]
    simp [linearWeight, parentCharge, hroot, hparent, s]
  have hmem : (true, (-2 : ℚ)) ∈ jointHist z := by
    simp only [jointHist, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    exact ⟨i, by simp [jointType, hact, hcost]⟩
  have hle : (-2 : ℚ) ≤ -3 := hbud (-2) hmem
  norm_num at hle

/-! ### Regression 3: Root children demand sum `≠ m` is rejected -/

theorem exCheckOrbit_root_sum_mismatch_reject
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    checkOrbit R H s 3 (-1) = false := by
  intro H s
  rw [checkOrbit_eq_false_iff, matrixFeasible_iff_root_split]
  rintro ⟨hsum, _⟩
  have hch : R.children R.root = {1, 2} := by
    ext u; rw [R.mem_children, hroot, hparent]; fin_cases u <;> decide
  rw [hch, Finset.sum_pair (by decide)] at hsum
  simp [H] at hsum

/-! ### Regression 4: `m = 0` on 3-vertex chain `0 → 1 → 2` (all-zero accepted vs deep positive rejected) -/

theorem exCheckOrbit_m0_all_zero_accept
    (R : RootedTree (Fin 3)) (_hroot : R.root = 0) (_hparent : R.parent = ![0, 0, 1]) :
    let H : Fin 3 → ℕ := ![0, 0, 0]
    let s : Fin 3 → ℚ := ![0, 5, 7]
    checkOrbit R H s 0 (-1) = true := by
  intro H s
  rw [checkOrbit_eq_true_iff]
  refine ⟨fun i _ => Fin.elim0 i, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  intro x _
  fin_cases x <;> simp [H]

theorem exCheckOrbit_m0_deep_positive_reject
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (_hparent : R.parent = ![0, 0, 1]) :
    let H : Fin 3 → ℕ := ![0, 0, 1]
    let s : Fin 3 → ℚ := ![0, 5, 7]
    checkOrbit R H s 0 10 = false := by
  intro H s
  rw [checkOrbit_eq_false_iff]
  rintro ⟨n, hcol, _, _, _⟩
  have h2 : (2 : Fin 3) ≠ R.root := by rw [hroot]; decide
  have hc := hcol 2 h2
  simp [H] at hc

end Regressions

end UAVProof.TreeBudgetOrbitPrototype

#print axioms UAVProof.TreeBudgetOrbitPrototype.orbitTable_valid
#print axioms UAVProof.TreeBudgetOrbitPrototype.orbitTable_spec
#print axioms UAVProof.TreeBudgetOrbitPrototype.checkOrbit_eq_true_iff
#print axioms UAVProof.TreeBudgetOrbitPrototype.checkOrbit_eq_false_iff
#print axioms UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_two_leaves_accept_neg1
#print axioms UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_two_leaves_reject_neg3
#print axioms UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_root_sum_mismatch_reject
#print axioms UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_m0_all_zero_accept
#print axioms UAVProof.TreeBudgetOrbitPrototype.exCheckOrbit_m0_deep_positive_reject
