import LeanCompletion.UAV.TreeBudgetBoundaryKey
import LeanCompletion.UAV.TreeBudgetFiveVertexGlue

/-! Independent kernel evaluations of supplied matrices, plus an application
of the general theorem to genuinely distinct interiors. -/
namespace UAVProof.TreeBudgetBoundaryKeyCheck
open TreeFlowExistence TreeBudgetSubtreeState TreeBudgetCertificate TreeBudgetPatterns
open TreeBudgetBoundaryKey TreeBudgetFiveVertexGlue

abbrev Rows (n : ℕ) := Fin 2 → Fin n → ℕ

def interior (a b c d : ℕ) : Rows 5 := ![![0,0,a,b,0], ![0,0,c,d,0]]
def exterior : Rows 5 := fun _ => ![0,1,0,0,0]
def badExterior : Rows 5 := ![![0,0,0,0,0], ![0,1,0,0,0]]
def left : Rows 5 := interior 1 2 2 1
def right : Rows 5 := interior 2 1 1 2
def H : Fin 5 → ℕ := ![0,2,3,3,0]
def s : Fin 5 → ℚ := ![99,1,0,1,0]

theorem inside5 (x : Fin 5) : InSubtree tree 2 x ↔ x = 2 ∨ x = 3 := by
  constructor
  · intro h
    induction h with
    | self => exact Or.inl rfl
    | @step x _ _ ih =>
      fin_cases x <;> simp [tree_parent] at ih ⊢
  · rintro (rfl | rfl)
    · exact .self
    · exact .step (by decide +kernel) (by change InSubtree tree 2 2; exact .self)

theorem exterior_support : OutsideOnly tree 2 exterior ∧ OutsideOnly tree 2 badExterior := by
  simp only [OutsideOnly, inside5]
  decide +kernel

theorem interior_valid : PartialValid tree H 2 2 left ∧ PartialValid tree H 2 2 right := by
  constructor <;> constructor <;> simp only [inside5] <;> decide +kernel

theorem interior_caps : RootChildCap tree 2 (fun i => left i 2) ∧
    RootChildCap tree 2 (fun i => right i 2) := by
  unfold RootChildCap
  decide +kernel

theorem unequal_crossings : (fun i => left i 2) ≠ (fun i => right i 2) := by
  intro h
  exact (by decide +kernel : left 0 2 ≠ right 0 2) (congrFun h 0)

theorem interior_cost (n : Rows 5) (fees' : Fin 5 → ℚ) (i : Fin 2) :
    (boundaryKey tree fees' 2 n).cost i =
      linearWeight tree fees' 2 * (n i 2 : ℚ) + linearWeight tree fees' 3 * (n i 3 : ℚ) := by
  have he : subtree tree 2 = {2, 3} := by
    ext x
    simp [inside5]
  simp [boundaryKey, subtreeLinearCost, he]

theorem key_fields :
    (∀ i, i ∈ (boundaryKey tree s 2 left).active ∧ i ∈ (boundaryKey tree s 2 right).active) ∧
    (∀ i, (boundaryKey tree s 2 left).cost i = 3 ∧ (boundaryKey tree s 2 right).cost i = 3) := by
  simp only [active_iff, interior_cost]
  decide +kernel

theorem same_key : boundaryKey tree s 2 left = boundaryKey tree s 2 right := by
  have ha : (boundaryKey tree s 2 left).active = (boundaryKey tree s 2 right).active :=
    Finset.ext fun i => iff_of_true (key_fields.1 i).1 (key_fields.1 i).2
  have hc : (boundaryKey tree s 2 left).cost = (boundaryKey tree s 2 right).cost :=
    funext fun i => (key_fields.2 i).1.trans (key_fields.2 i).2.symm
  exact congrArg₂ CompactState.mk ha hc

theorem all_budgets (E : Rows 5) (hE : OutsideOnly tree 2 E) (T : ℚ) :
    checkCertificate tree H 2 s T (suppliedCert left E) =
    checkCertificate tree H 2 s T (suppliedCert right E) :=
  boundaryKey_eq_preserves_checkCertificate (by decide +kernel) interior_valid.1
    interior_valid.2 interior_caps.1 interior_caps.2 same_key E hE T

theorem equal_full_costs : ∀ i : Fin 2,
    cost tree ((suppliedCert left exterior).row i) s = 4 ∧
    cost tree ((suppliedCert right exterior).row i) s = 4 := by decide +kernel

theorem equal_checks :
    checkCertificate tree H 2 s 4 (suppliedCert left exterior) = true ∧
    checkCertificate tree H 2 s 4 (suppliedCert right exterior) = true ∧
    checkCertificate tree H 2 s 3 (suppliedCert left exterior) = false ∧
    checkCertificate tree H 2 s 3 (suppliedCert right exterior) = false := by decide +kernel

theorem wrong_exterior :
    checkCertificate tree H 2 s 4 (suppliedCert left badExterior) = false ∧
    checkCertificate tree H 2 s 4 (suppliedCert right badExterior) = false := by decide +kernel

def rawA := interior 1 0 3 0
def rawB := interior 2 0 2 0
def rawH : Fin 5 → ℕ := ![0,2,4,0,0]
def rawS : Fin 5 → ℚ := ![99,1,0,0,0]

theorem raw_fields : ∀ i, i ∈ (boundaryKey tree rawS 2 rawA).active ∧
    i ∈ (boundaryKey tree rawS 2 rawB).active ∧
    subtreeCost tree rawS 2 (rawA i) = 0 ∧ subtreeCost tree rawS 2 (rawB i) = 0 := by
  have hz (n : Fin 5 → ℕ) : subtreeCost tree rawS 2 n = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rcases (inside5 x).mp ((mem_subtree _ _ _).mp hx) with rfl | rfl <;> simp [rawS]
  simp only [hz, active_iff]
  decide +kernel

theorem compensated_keys_differ :
    boundaryKey tree rawS 2 rawA ≠ boundaryKey tree rawS 2 rawB := by
  intro he
  have h := congrArg (fun z : CompactState 2 => z.cost 0) he
  change (boundaryKey tree rawS 2 rawA).cost 0 = (boundaryKey tree rawS 2 rawB).cost 0 at h
  rw [interior_cost, interior_cost] at h
  revert h
  decide +kernel

theorem compensation_costs : ∀ i : Fin 2,
    cost tree ((suppliedCert rawA exterior).row i) rawS = ![2,4] i ∧
    cost tree ((suppliedCert rawB exterior).row i) rawS = 3 := by decide +kernel

theorem compensation_checks :
    checkCertificate tree rawH 2 rawS 3 (suppliedCert rawA exterior) = false ∧
    checkCertificate tree rawH 2 rawS 3 (suppliedCert rawB exterior) = true := by decide +kernel

def negA := interior 1 1 1 4
def negB := interior 1 4 1 1
def negH : Fin 5 → ℕ := ![0,2,2,5,0]
def negS : Fin 5 → ℚ := ![99,1,-3,3,0]

theorem signed_key : boundaryKey tree negS 2 negA = boundaryKey tree negS 2 negB := by
  refine congrArg₂ CompactState.mk (Finset.ext fun i => ?_) (funext fun i => ?_)
  · change i ∈ (boundaryKey tree negS 2 negA).active ↔ i ∈ (boundaryKey tree negS 2 negB).active
    simp only [active_iff]
    revert i
    decide +kernel
  · change (boundaryKey tree negS 2 negA).cost i = (boundaryKey tree negS 2 negB).cost i
    rw [interior_cost, interior_cost]
    revert i
    decide +kernel

theorem signed_costs : linearWeight tree negS 2 = -2 ∧ linearWeight tree negS 3 = 0 ∧
    ∀ i : Fin 2, cost tree ((suppliedCert negA exterior).row i) negS = -1 ∧
    cost tree ((suppliedCert negB exterior).row i) negS = -1 := by decide +kernel

theorem signed_checks :
    checkCertificate tree negH 2 negS (-1) (suppliedCert negA exterior) = true ∧
    checkCertificate tree negH 2 negS (-1) (suppliedCert negB exterior) = true ∧
    checkCertificate tree negH 2 negS (-2) (suppliedCert negA exterior) = false ∧
    checkCertificate tree negH 2 negS (-2) (suppliedCert negB exterior) = false := by
  decide +kernel

theorem supplied_glued_row (K a' a : ℕ) (x : Fin 5) :
    insideRow a' x + outsideRow K a x = gluedRow K a' a x := by
  fin_cases x <;> simp [insideRow, outsideRow, gluedRow_eq]

def diag : Rows 5 := fun i => insideRow (![1,4] i)
def swapRows : Rows 5 := fun i => insideRow (![4,1] i)
def specified : Rows 5 := fun i => outsideRow 5 (![1,4] i)

theorem labeled_fields :
    (boundaryKey tree fees 2 diag).active = (boundaryKey tree fees 2 swapRows).active ∧
    (boundaryKey tree fees 2 diag).cost = ![1,4] ∧
    (boundaryKey tree fees 2 swapRows).cost = ![4,1] := by
  refine ⟨Finset.ext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · simp only [active_iff]
    revert i
    decide +kernel
  · rw [interior_cost]
    revert i
    decide +kernel
  · rw [interior_cost]
    revert i
    decide +kernel

theorem labeled_multiset :
    (Finset.univ : Finset (Fin 2)).val.map (boundaryKey tree fees 2 diag).cost =
    (Finset.univ : Finset (Fin 2)).val.map (boundaryKey tree fees 2 swapRows).cost := by
  rw [labeled_fields.2.1, labeled_fields.2.2]
  change ({1,4} : Multiset ℚ) = {4,1}
  exact Multiset.pair_comm _ _

theorem labeled_distinct : boundaryKey tree fees 2 diag ≠ boundaryKey tree fees 2 swapRows := by
  intro he
  have h := congrArg CompactState.cost he
  rw [labeled_fields.2.1, labeled_fields.2.2] at h
  exact (by decide : (1 : ℚ) ≠ 4) (congrFun h 0)

theorem labeled_costs : ∀ i : Fin 2,
    cost tree ((suppliedCert diag specified).row i) fees = ![5,5] i ∧
    cost tree ((suppliedCert swapRows specified).row i) fees = ![8,2] i := by decide +kernel

theorem labeled_checks :
    checkCertificate tree (demand 2 5) 2 fees 5 (suppliedCert diag specified) = true ∧
    checkCertificate tree (demand 2 5) 2 fees 5 (suppliedCert swapRows specified) = false := by
  decide +kernel

def fourParents : TreeBudgetParentArray.ParentArray 4 := ⟨0, #v[0,0,1,0]⟩
theorem four_valid : TreeBudgetParentArray.validateB fourParents = true := by decide +kernel
noncomputable def four : RootedTree (Fin 4) :=
  TreeBudgetParentArray.toRootedTree fourParents
    ((TreeBudgetParentArray.validateB_eq_true fourParents).mp four_valid)

def hRow : Fin 4 → ℕ := ![0,1,0,0]
def supported : Rows 4 := ![hRow, ![0,0,0,1]]
def vCol (a b : ℕ) : Rows 4 := ![![0,0,a,0], ![0,0,b,0]]
def zCol (a b : ℕ) : Rows 4 := ![![0,0,0,a], ![0,0,0,b]]
def hOnly : Rows 4 := ![hRow, 0]

theorem crossing_costs : ∀ i : Fin 2,
    cost four ((suppliedCert (vCol 1 0) supported).row i) 0 = 0 ∧
    cost four ((suppliedCert (vCol 0 1) supported).row i) 0 = 0 := by decide +kernel

theorem crossing_checks :
    checkCertificate four ![0,1,1,1] 2 0 0 (suppliedCert (vCol 1 0) supported) = true ∧
    checkCertificate four ![0,1,1,1] 2 0 0 (suppliedCert (vCol 0 1) supported) = false ∧
    ¬ TreeBudgetRow.AncestorClosed four ((suppliedCert (vCol 0 1) supported).row (1 : Fin 2)) := by
  unfold TreeBudgetRow.AncestorClosed
  decide +kernel

theorem root_checks :
    checkCertificate four ![0,1,0,1] 2 0 0 (suppliedCert (zCol 0 1) hOnly) = true ∧
    checkCertificate four ![0,1,0,1] 2 0 0 (suppliedCert (zCol 1 0) hOnly) = false := by
  decide +kernel

theorem cap_violation :
    ¬ RootChildCap four 3 (fun i => zCol 0 2 i 3) ∧
    (∀ i : Fin 2, rootCount four ((suppliedCert (zCol 0 2) hOnly).row i) = ![1,2] i) ∧
    checkCertificate four ![0,1,0,2] 2 0 0 (suppliedCert (zCol 0 2) hOnly) = false := by
  unfold RootChildCap
  decide +kernel

theorem cap_support_same :
    (boundaryKey four 0 3 (zCol 0 1)).active = (boundaryKey four 0 3 (zCol 0 2)).active := by
  ext i
  simp only [active_iff]
  revert i
  decide +kernel

theorem empty_checks :
    checkCertificate four 0 0 0 0 (suppliedCert (m := 0) 0 0) = true ∧
    checkCertificate four ![0,1,0,0] 0 0 0 (suppliedCert (m := 0) 0 0) = false ∧
    checkCertificate four ![0,1,0,0] 1 0 0 (suppliedCert (m := 1) 0 (fun _ => hRow)) = true := by
  decide +kernel

theorem inactive_one : (boundaryKey (m := 1) four 0 2 0).active = ∅ := by
  ext i
  simp [active_iff]

end UAVProof.TreeBudgetBoundaryKeyCheck

#check UAVProof.TreeBudgetBoundaryKey.valid_suppliedCert_iff_keyAccepts
#check UAVProof.TreeBudgetBoundaryKey.boundaryKey_eq_preserves_gluing
#check UAVProof.TreeBudgetBoundaryKey.boundaryKey_eq_preserves_checkCertificate

#print axioms UAVProof.TreeBudgetBoundaryKey.active_iff
#print axioms UAVProof.TreeBudgetBoundaryKey.compactRep_boundaryKey
#print axioms UAVProof.TreeBudgetBoundaryKey.boundaryKey_cost
#print axioms UAVProof.TreeBudgetBoundaryKey.boundaryKey_eq_of_full
#print axioms UAVProof.TreeBudgetBoundaryKey.row_inside
#print axioms UAVProof.TreeBudgetBoundaryKey.row_outside
#print axioms UAVProof.TreeBudgetBoundaryKey.columns_iff
#print axioms UAVProof.TreeBudgetBoundaryKey.ancestor_iff
#print axioms UAVProof.TreeBudgetBoundaryKey.rootCount_supplied
#print axioms UAVProof.TreeBudgetBoundaryKey.cost_add
#print axioms UAVProof.TreeBudgetBoundaryKey.cost_inside
#print axioms UAVProof.TreeBudgetBoundaryKey.cost_supplied
#print axioms UAVProof.TreeBudgetBoundaryKey.valid_suppliedCert_iff_keyAccepts
#print axioms UAVProof.TreeBudgetBoundaryKey.boundaryKey_eq_preserves_gluing
#print axioms UAVProof.TreeBudgetBoundaryKey.boundaryKey_eq_preserves_checkCertificate
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.inside5
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.exterior_support
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.interior_valid
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.interior_caps
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.unequal_crossings
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.interior_cost
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.key_fields
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.same_key
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.all_budgets
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.equal_full_costs
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.equal_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.wrong_exterior
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.raw_fields
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.compensated_keys_differ
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.compensation_costs
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.compensation_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.signed_key
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.signed_costs
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.signed_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.supplied_glued_row
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.labeled_fields
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.labeled_multiset
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.labeled_distinct
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.labeled_costs
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.labeled_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.four_valid
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.crossing_costs
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.crossing_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.root_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.cap_violation
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.cap_support_same
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.empty_checks
#print axioms UAVProof.TreeBudgetBoundaryKeyCheck.inactive_one
