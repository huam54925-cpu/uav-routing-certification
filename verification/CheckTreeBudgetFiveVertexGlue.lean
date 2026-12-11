import LeanCompletion.UAV.TreeBudgetFiveVertexGlue

/-! Kernel computation of the original checker on five fixed, labeled matrices.
The regressions do not use the general iff theorem to predict checker results. -/
namespace UAVProof.TreeBudgetFiveVertexGlueCheck

open TreeBudgetFiveVertexGlue TreeBudgetCertificate TreeBudgetPatterns

def diagonal25 : Certificate (Fin 5) := gluedCert 5 ![1, 4] ![1, 4]
def swapped25 : Certificate (Fin 5) := gluedCert 5 ![4, 1] ![1, 4]
def repeated24 : Certificate (Fin 5) := gluedCert 4 ![2, 2] ![2, 2]
def boundary33 : Certificate (Fin 5) := gluedCert 3 ![1, 1, 1] ![1, 1, 1]
def sameMax310 : Certificate (Fin 5) := gluedCert 10 ![2, 3, 5] ![1, 4, 5]

theorem diagonal25_matrix : diagonal25.row = ![![0, 1, 1, 1, 4], ![0, 1, 1, 4, 1]] := by
  funext i; fin_cases i <;> rfl
theorem swapped25_matrix : swapped25.row = ![![0, 1, 1, 4, 4], ![0, 1, 1, 1, 1]] := by
  funext i; fin_cases i <;> rfl
theorem repeated24_matrix : repeated24.row = ![![0, 1, 1, 2, 2], ![0, 1, 1, 2, 2]] := by
  funext i; fin_cases i <;> rfl
theorem boundary33_matrix :
    boundary33.row = ![![0, 1, 1, 1, 2], ![0, 1, 1, 1, 2], ![0, 1, 1, 1, 2]] := by
  funext i; fin_cases i <;> rfl
theorem sameMax310_matrix :
    sameMax310.row = ![![0, 1, 1, 2, 9], ![0, 1, 1, 3, 6], ![0, 1, 1, 5, 5]] := by
  funext i; fin_cases i <;> rfl

theorem diagonal25_checked : checkCertificate tree (demand 2 5) 2 fees 5 diagonal25 = true := by
  decide +kernel
theorem swapped25_checked : checkCertificate tree (demand 2 5) 2 fees 5 swapped25 = false := by
  decide +kernel
theorem repeated24_checked : checkCertificate tree (demand 2 4) 2 fees 4 repeated24 = true := by
  decide +kernel
theorem boundary33_checked : checkCertificate tree (demand 3 3) 3 fees 3 boundary33 = true := by
  decide +kernel
theorem sameMax310_checked : checkCertificate tree (demand 3 10) 3 fees 10 sameMax310 = false := by
  decide +kernel

theorem diagonal25_costs : ∀ i : Fin 2, cost tree (diagonal25.row i) fees = ![5, 5] i := by
  decide +kernel
theorem swapped25_costs : ∀ i : Fin 2, cost tree (swapped25.row i) fees = ![8, 2] i := by
  decide +kernel
theorem repeated24_costs : ∀ i : Fin 2, cost tree (repeated24.row i) fees = ![4, 4] i := by
  decide +kernel
theorem boundary33_costs : ∀ i : Fin 3, cost tree (boundary33.row i) fees = ![3, 3, 3] i := by
  decide +kernel
theorem sameMax310_costs : ∀ i : Fin 3, cost tree (sameMax310.row i) fees = ![11, 9, 10] i := by
  decide +kernel

/-- Both rejected matrices still have exactly the required nonroot columns. -/
theorem rejected_columns_correct :
    (∀ v, ∑ i, swapped25.count i * swapped25.row i v = demand 2 5 v) ∧
    (∀ v, ∑ i, sameMax310.count i * sameMax310.row i v = demand 3 10 v) := by
  decide +kernel

theorem rejected_rows_structural :
    (∀ i, swapped25.row i tree.root = 0 ∧
      (∀ v, swapped25.row i v ≤ demand 2 5 v) ∧
      rootCount tree (swapped25.row i) = 1 ∧ TreeBudgetRow.AncestorClosed tree (swapped25.row i)) ∧
    (∀ i, sameMax310.row i tree.root = 0 ∧
      (∀ v, sameMax310.row i v ≤ demand 3 10 v) ∧
      rootCount tree (sameMax310.row i) = 1 ∧ TreeBudgetRow.AncestorClosed tree (sameMax310.row i)) := by
  unfold TreeBudgetRow.AncestorClosed
  decide +kernel

theorem below_length_empty : ¬ ∃ c : Fin 3 → ℕ, PositiveComposition 2 c := by
  rintro ⟨c, hc⟩
  exact no_composition_of_lt (by decide : 2 < 3) hc

end UAVProof.TreeBudgetFiveVertexGlueCheck

-- Display the kernel-checked result types, including the exact cost vectors.
#check UAVProof.TreeBudgetFiveVertexGlueCheck.diagonal25_checked
#check UAVProof.TreeBudgetFiveVertexGlueCheck.swapped25_checked
#check UAVProof.TreeBudgetFiveVertexGlueCheck.repeated24_checked
#check UAVProof.TreeBudgetFiveVertexGlueCheck.boundary33_checked
#check UAVProof.TreeBudgetFiveVertexGlueCheck.sameMax310_checked
#check UAVProof.TreeBudgetFiveVertexGlueCheck.diagonal25_costs
#check UAVProof.TreeBudgetFiveVertexGlueCheck.swapped25_costs
#check UAVProof.TreeBudgetFiveVertexGlueCheck.repeated24_costs
#check UAVProof.TreeBudgetFiveVertexGlueCheck.boundary33_costs
#check UAVProof.TreeBudgetFiveVertexGlueCheck.sameMax310_costs

-- Audit every new public theorem in the implementation module.
#print axioms UAVProof.TreeBudgetFiveVertexGlue.parentArray_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlue.tree_root
#print axioms UAVProof.TreeBudgetFiveVertexGlue.tree_parent
#print axioms UAVProof.TreeBudgetFiveVertexGlue.composition_length_le
#print axioms UAVProof.TreeBudgetFiveVertexGlue.no_composition_of_lt
#print axioms UAVProof.TreeBudgetFiveVertexGlue.component_le
#print axioms UAVProof.TreeBudgetFiveVertexGlue.component_lt
#print axioms UAVProof.TreeBudgetFiveVertexGlue.complement_pos
#print axioms UAVProof.TreeBudgetFiveVertexGlue.complement_sum
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_eq
#print axioms UAVProof.TreeBudgetFiveVertexGlue.inside_recovered
#print axioms UAVProof.TreeBudgetFiveVertexGlue.outside_recovered
#print axioms UAVProof.TreeBudgetFiveVertexGlue.inside_columns
#print axioms UAVProof.TreeBudgetFiveVertexGlue.outside_columns
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_rootCount
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_ancestor
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_cost
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_budget_iff
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedCert_mass
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedCert_columns
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedRow_bounded
#print axioms UAVProof.TreeBudgetFiveVertexGlue.gluedCert_structure
#print axioms UAVProof.TreeBudgetFiveVertexGlue.glueFeasible_iff_pointwise
#print axioms UAVProof.TreeBudgetFiveVertexGlue.pointwise_iff_eq
#print axioms UAVProof.TreeBudgetFiveVertexGlue.fiveVertex_glue_iff
#print axioms UAVProof.TreeBudgetFiveVertexGlue.fiveVertex_checkCertificate_iff

#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.diagonal25_matrix
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.swapped25_matrix
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.repeated24_matrix
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.boundary33_matrix
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.sameMax310_matrix
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.diagonal25_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.swapped25_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.repeated24_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.boundary33_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.sameMax310_checked
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.diagonal25_costs
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.swapped25_costs
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.repeated24_costs
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.boundary33_costs
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.sameMax310_costs
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.rejected_columns_correct
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.rejected_rows_structural
#print axioms UAVProof.TreeBudgetFiveVertexGlueCheck.below_length_empty
