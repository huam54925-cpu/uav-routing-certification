import TreeBudgetDirectSeed

/-!
# Package C (Issue #26) — V Three-State Exact Minimum Budget (`orbitRegion`)

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetDirectSeed`.

Contents:
1. Three-state budget region algebra `BudgetRegion` (`emptyQ | allQ | lower (q : ℚ)`),
   `unionRegion`, `interRegion`, `entryRegion`, `branchRegion`, `orbitRegion` (backed by
   `orbitTableDirect`) and `orbitRegionBaseline` (backed by baseline `orbitTable`).
2. Extensionality `budgetRegion_ext` and exact equivalence theorems:
   - `(orbitRegion R H s m).holds T ↔ checkOrbitDirect R H s m T = true`;
   - `(orbitRegion R H s m).holds T ↔ TreeBudgetMatrix.MatrixFeasible R H m s T`;
   - `orbitRegion R H s m = orbitRegionBaseline R H s m`;
   - exact optimality corollaries for `.lower q`, `.allQ`, and `.emptyQ`.
3. Regressions:
   - negative-cost two leaves (`-3, -2`, `m = 2`): `orbitRegion = .lower (-2)`, accepted at `-2`,
     rejected at `-5/2`;
   - root-only tree (`N = 1`): `m = 0` gives `.allQ`, `m = 1` gives `.emptyQ`;
   - zero-demand root child with deep positive demand (`0 → 1 → 2`, `H = ![0, 0, 1]`): `.emptyQ`.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable

section BudgetRegionAlgebra

/-- Three possible feasible budget subsets of `ℚ`: empty, all of `ℚ`, or `[q, ∞)`. -/
inductive BudgetRegion where
  | emptyQ
  | allQ
  | lower (q : ℚ)
  deriving DecidableEq, Repr

/-- Membership of a rational budget `t` in a `BudgetRegion`. -/
def BudgetRegion.holds : BudgetRegion → ℚ → Prop
  | .emptyQ, _ => False
  | .allQ, _ => True
  | .lower q, t => q ≤ t

/-- Union of two `BudgetRegion`s. -/
def unionRegion : BudgetRegion → BudgetRegion → BudgetRegion
  | .allQ, _ | _, .allQ => .allQ
  | .emptyQ, b => b
  | a, .emptyQ => a
  | .lower a, .lower b => .lower (min a b)

/-- Intersection of two `BudgetRegion`s. -/
def interRegion : BudgetRegion → BudgetRegion → BudgetRegion
  | .emptyQ, _ | _, .emptyQ => .emptyQ
  | .allQ, b => b
  | a, .allQ => a
  | .lower a, .lower b => .lower (max a b)

/-- Feasible budget region of a single histogram entry list (intersection over active entries). -/
def entryRegion (e : HistEntries) : BudgetRegion :=
  e.foldl (fun z kv => if kv.1.1 then interRegion z (.lower kv.1.2) else z) .allQ

/-- Feasible budget region of a root child's candidate table (union over candidates). -/
def branchRegion (xs : List HistEntries) : BudgetRegion :=
  xs.foldl (fun z e => unionRegion z (entryRegion e)) .emptyQ

/-- Exact three-state budget region over `orbitTableDirect` (deduplicated + direct seed). -/
def orbitRegion {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) : BudgetRegion :=
  let us := childrenList R R.root
  if (us.map H).sum = m then
    us.foldl (fun z u => interRegion z (branchRegion (orbitTableDirect R H s m u))) .allQ
  else .emptyQ

/-- Reference three-state budget region over baseline `orbitTable`. -/
def orbitRegionBaseline {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) : BudgetRegion :=
  let us := childrenList R R.root
  if (us.map H).sum = m then
    us.foldl (fun z u => interRegion z (branchRegion (orbitTable R H s m u))) .allQ
  else .emptyQ

end BudgetRegionAlgebra

section BudgetRegionTheorems

theorem holds_unionRegion (a b : BudgetRegion) (T : ℚ) :
    (unionRegion a b).holds T ↔ a.holds T ∨ b.holds T := by
  cases a <;> cases b <;> simp [unionRegion, BudgetRegion.holds]

theorem holds_interRegion (a b : BudgetRegion) (T : ℚ) :
    (interRegion a b).holds T ↔ a.holds T ∧ b.holds T := by
  cases a <;> cases b <;> simp [interRegion, BudgetRegion.holds]

/-- Extensionality of `BudgetRegion`: two regions accepting the same rational budgets are equal. -/
theorem budgetRegion_ext {a b : BudgetRegion}
    (h : ∀ T : ℚ, a.holds T ↔ b.holds T) : a = b := by
  cases a with
  | emptyQ =>
    cases b with
    | emptyQ => rfl
    | allQ => exact ((h 0).mpr trivial).elim
    | lower q => exact ((h q).mpr (le_refl q)).elim
  | allQ =>
    cases b with
    | emptyQ => exact ((h 0).mp trivial).elim
    | allQ => rfl
    | lower q =>
      have hle : q ≤ q - 1 := (h (q - 1)).mp trivial
      linarith
  | lower q₁ =>
    cases b with
    | emptyQ => exact ((h q₁).mp (le_refl q₁)).elim
    | allQ =>
      have hle : q₁ ≤ q₁ - 1 := (h (q₁ - 1)).mpr trivial
      linarith
    | lower q₂ =>
      have h1 : q₂ ≤ q₁ := (h q₁).mp (le_refl q₁)
      have h2 : q₁ ≤ q₂ := (h q₂).mpr (le_refl q₂)
      exact congrArg BudgetRegion.lower (le_antisymm h2 h1)

theorem holds_foldl_entryRegion (e : HistEntries) (init : BudgetRegion) (T : ℚ) :
    (e.foldl (fun z kv => if kv.1.1 then interRegion z (.lower kv.1.2) else z) init).holds T ↔
      init.holds T ∧ histActiveBudgetOk T e = true := by
  induction e generalizing init with
  | nil => simp [histActiveBudgetOk]
  | cons kv rest ih =>
    rcases kv with ⟨⟨act, c⟩, k⟩
    simp only [List.foldl_cons, histActiveBudgetOk, List.all_cons, Bool.and_eq_true]
    rw [ih]
    cases act with
    | false =>
      simp [histActiveBudgetOk]
    | true =>
      simp only [↓reduceIte, Bool.not_true, Bool.false_or, decide_eq_true_eq]
      rw [holds_interRegion]
      simp only [BudgetRegion.holds]
      tauto

theorem holds_entryRegion (e : HistEntries) (T : ℚ) :
    (entryRegion e).holds T ↔ histActiveBudgetOk T e = true := by
  unfold entryRegion
  rw [holds_foldl_entryRegion]
  simp [BudgetRegion.holds]

theorem holds_foldl_branchRegion (xs : List HistEntries) (init : BudgetRegion) (T : ℚ) :
    (xs.foldl (fun z e => unionRegion z (entryRegion e)) init).holds T ↔
      init.holds T ∨ xs.any (histActiveBudgetOk T) = true := by
  induction xs generalizing init with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.any_cons, Bool.or_eq_true]
    rw [ih, holds_unionRegion, holds_entryRegion]
    tauto

theorem holds_branchRegion (xs : List HistEntries) (T : ℚ) :
    (branchRegion xs).holds T ↔ xs.any (histActiveBudgetOk T) = true := by
  unfold branchRegion
  rw [holds_foldl_branchRegion]
  simp [BudgetRegion.holds]

theorem holds_foldl_inter_branch {V : Type*} (tables : V → List HistEntries)
    (us : List V) (init : BudgetRegion) (T : ℚ) :
    (us.foldl (fun z u => interRegion z (branchRegion (tables u))) init).holds T ↔
      init.holds T ∧ us.all (fun u => (tables u).any (histActiveBudgetOk T)) = true := by
  induction us generalizing init with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [ih, holds_interRegion, holds_branchRegion]
    tauto

/-- `orbitRegion` agrees with `checkOrbitDirect` at every rational budget `T`. -/
theorem holds_orbitRegion_iff_checkOrbitDirect {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    (orbitRegion R H s m).holds T ↔ checkOrbitDirect R H s m T = true := by
  unfold orbitRegion checkOrbitDirect
  dsimp only
  split_ifs with hsum
  · rw [holds_foldl_inter_branch]
    simp [BudgetRegion.holds, hsum]
  · simp [BudgetRegion.holds, hsum]

/-- Main V Theorem: `(orbitRegion R H s m).holds T ↔ MatrixFeasible R H m s T`. -/
theorem holds_orbitRegion_iff_matrixFeasible {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    (orbitRegion R H s m).holds T ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  rw [holds_orbitRegion_iff_checkOrbitDirect, checkOrbitDirect_eq_true_iff]

/-- Baseline `orbitRegionBaseline` also characterizes `MatrixFeasible`. -/
theorem holds_orbitRegionBaseline_iff_matrixFeasible {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    (orbitRegionBaseline R H s m).holds T ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  unfold orbitRegionBaseline
  rw [← checkOrbit_eq_true_iff]
  unfold checkOrbit
  dsimp only
  split_ifs with hsum
  · rw [holds_foldl_inter_branch]
    simp [BudgetRegion.holds, hsum]
  · simp [BudgetRegion.holds, hsum]

/-- Direct-seed deduplicated `orbitRegion` equals baseline `orbitRegionBaseline`. -/
theorem orbitRegion_eq_orbitRegionBaseline {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) :
    orbitRegion R H s m = orbitRegionBaseline R H s m := by
  apply budgetRegion_ext
  intro T
  rw [holds_orbitRegion_iff_matrixFeasible, holds_orbitRegionBaseline_iff_matrixFeasible]

/-- Exact minimum budget optimality when `orbitRegion = .lower q`. -/
theorem orbitRegion_eq_lower_spec {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) {q : ℚ}
    (hq : orbitRegion R H s m = .lower q) :
    TreeBudgetMatrix.MatrixFeasible R H m s q ∧
      ∀ T : ℚ, T < q → ¬ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  refine ⟨(holds_orbitRegion_iff_matrixFeasible R H s m q).mp (by simp [hq, BudgetRegion.holds]), ?_⟩
  intro T hlt hfeas
  have hle : q ≤ T := by
    have := (holds_orbitRegion_iff_matrixFeasible R H s m T).mpr hfeas
    simpa [hq, BudgetRegion.holds] using this
  linarith

theorem orbitRegion_eq_allQ_spec {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ)
    (hall : orbitRegion R H s m = .allQ) :
    ∀ T : ℚ, TreeBudgetMatrix.MatrixFeasible R H m s T := by
  intro T
  exact (holds_orbitRegion_iff_matrixFeasible R H s m T).mp (by simp [hall, BudgetRegion.holds])

theorem orbitRegion_eq_emptyQ_spec {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ)
    (hempty : orbitRegion R H s m = .emptyQ) :
    ∀ T : ℚ, ¬ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  intro T hfeas
  have := (holds_orbitRegion_iff_matrixFeasible R H s m T).mpr hfeas
  simp [hempty, BudgetRegion.holds] at this

end BudgetRegionTheorems

section Regressions

/-- Regression 1: Negative-cost two leaves (`s = ![0, -3, -2]`, `H = ![0, 1, 1]`, `m = 2`)
yields exact minimum budget `lower (-2)` — accepted at `-2` and rejected at `-5/2`. -/
theorem exOrbitRegion_two_leaves_neg2
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    orbitRegion R H s 2 = .lower (-2) := by
  intro H s
  apply budgetRegion_ext
  intro T
  rw [holds_orbitRegion_iff_matrixFeasible, matrixFeasible_iff_root_split]
  simp only [BudgetRegion.holds]
  have hch : R.children R.root = {1, 2} := by
    ext u; rw [R.mem_children, hroot, hparent]; fin_cases u <;> decide
  have hsub1 : subtree R 1 = {1} := by
    ext x
    rw [mem_subtree, Finset.mem_singleton]
    constructor
    · intro hx
      cases hx with
      | self => rfl
      | step hy hp =>
        have hrank : R.rank (R.parent x) ≤ R.rank 1 := hp.rank_le
        have h1rank : R.rank 1 < R.rank 0 := by
          have := R.parent_rank 1 (by rw [hroot]; decide)
          simpa [hparent] using this
        fin_cases x
        · exact (hy hroot.symm).elim
        · rw [hparent] at hrank; simp at hrank; omega
        · rw [hparent] at hrank; simp at hrank; omega
    · rintro rfl; exact .self
  have hsub2 : subtree R 2 = {2} := by
    ext x
    rw [mem_subtree, Finset.mem_singleton]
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
  constructor
  · rintro ⟨_, hbranches⟩
    have h2ch : (2 : Fin 3) ∈ R.children R.root := by rw [hch]; simp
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
    have hcost : z.cost i = -2 := by
      rw [← hc i, subtreeLinearCost, hsub2, Finset.sum_singleton, hni]
      simp [linearWeight, parentCharge, hroot, hparent, s]
    have hmem : (true, (-2 : ℚ)) ∈ jointHist z := by
      simp only [jointHist, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
      exact ⟨i, by simp [jointType, hact, hcost]⟩
    exact hbud (-2) hmem
  · intro hT
    rw [← matrixFeasible_iff_root_split]
    let M : Fin 2 → Fin 3 → ℕ := fun i v =>
      if i = 0 then (if v = 1 then 1 else 0) else (if v = 2 then 1 else 0)
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ 0 := by rwa [hroot] at hv
      fin_cases v
      · exact (hne rfl).elim
      · simp [M, H]
      · simp [M, H]
    · intro i
      unfold rootDegree
      rw [hch, Finset.sum_pair (by decide)]
      fin_cases i <;> simp [M]
    · intro i v hv _ hp
      have hne : v ≠ 0 := by rwa [hroot] at hv
      fin_cases v
      · exact (hne rfl).elim
      · exact (hp (by rw [hparent, hroot]; rfl)).elim
      · exact (hp (by rw [hparent, hroot]; rfl)).elim
    · have hch1 : R.children 1 = ∅ := by
        ext u; rw [R.mem_children, hparent]; fin_cases u <;> simp
      have hch2 : R.children 2 = ∅ := by
        ext u; rw [R.mem_children, hparent]; fin_cases u <;> simp
      intro i
      fin_cases i
      · have h1 : rowCost R (M 0) s = -3 := by
          unfold rowCost rowVisits
          rw [Fin.sum_univ_three]
          simp [M, s, hch1, hch2, hroot]
        change rowCost R (M 0) s ≤ T
        rw [h1]; linarith
      · have h2 : rowCost R (M 1) s = -2 := by
          unfold rowCost rowVisits
          rw [Fin.sum_univ_three]
          simp [M, s, hch1, hch2, hroot]
        change rowCost R (M 1) s ≤ T
        rw [h2]; exact hT

theorem exOrbitRegion_two_leaves_accept_neg2_reject_neg5_2
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    checkOrbitDirect R H s 2 (-2) = true ∧ checkOrbitDirect R H s 2 (-5 / 2) = false := by
  intro H s
  have hreg := exOrbitRegion_two_leaves_neg2 R hroot hparent
  obtain ⟨hfeas, hmin⟩ := orbitRegion_eq_lower_spec R H s 2 hreg
  refine ⟨(checkOrbitDirect_eq_true_iff R H s 2 (-2)).mpr hfeas, ?_⟩
  by_contra htrue
  have htrue' : checkOrbitDirect R H s 2 (-5 / 2) = true := by
    cases hb : checkOrbitDirect R H s 2 (-5 / 2)
    · exact (htrue hb).elim
    · rfl
  exact hmin (-5 / 2) (by norm_num) ((checkOrbitDirect_eq_true_iff R H s 2 (-5 / 2)).mp htrue')

/-- Regression 2: Root-only tree (`N = 1`): `m = 0` yields `allQ`, `m = 1` yields `emptyQ`. -/
theorem exOrbitRegion_root_only (R : RootedTree (Fin 1)) (H : Fin 1 → ℕ) (s : Fin 1 → ℚ) :
    orbitRegion R H s 0 = .allQ ∧ orbitRegion R H s 1 = .emptyQ := by
  have hch_empty : childrenList R R.root = [] := by
    cases h : childrenList R R.root with
    | nil => rfl
    | cons u rest =>
      have hmem : u ∈ R.children R.root := (mem_childrenList R R.root u).mp (h ▸ List.mem_cons_self ..)
      have hne : u ≠ R.root := ((R.mem_children R.root u).mp hmem).1
      exact (hne (Subsingleton.elim u R.root)).elim
  simp [orbitRegion, hch_empty]

/-- Regression 3: Zero-demand root child with deep positive demand (`0 → 1 → 2`, `H = ![0, 0, 1]`,
`m = 0`) yields `emptyQ`. -/
theorem exOrbitRegion_deep_pos_under_zero_root_child
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (_hparent : R.parent = ![0, 0, 1]) :
    let H : Fin 3 → ℕ := ![0, 0, 1]
    let s : Fin 3 → ℚ := ![0, 5, 7]
    orbitRegion R H s 0 = .emptyQ := by
  intro H s
  apply budgetRegion_ext
  intro T
  rw [holds_orbitRegion_iff_matrixFeasible]
  simp only [BudgetRegion.holds, iff_false]
  rintro ⟨M, hcol, _, _, _⟩
  have h2 := hcol 2 (by rw [hroot]; decide)
  simp [H] at h2

end Regressions

#print axioms budgetRegion_ext
#print axioms holds_orbitRegion_iff_checkOrbitDirect
#print axioms holds_orbitRegion_iff_matrixFeasible
#print axioms orbitRegion_eq_orbitRegionBaseline
#print axioms orbitRegion_eq_lower_spec
#print axioms exOrbitRegion_two_leaves_neg2

end UAVProof.TreeBudgetOrbitPrototype
