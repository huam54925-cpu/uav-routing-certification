import LeanCompletion.UAV.TreeBudgetFiveVertexCount

/-! Count specializations and an independent computation of the 16 checker entries. -/
namespace UAVProof.TreeBudgetFiveVertexCountCheck

open TreeBudgetFiveVertexGlue TreeBudgetCertificate TreeBudgetFiveVertexRepresentatives

theorem count_2_0 : Nat.card (Composition 2 0) = 0 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_3_2 : Nat.card (Composition 3 2) = 0 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_3_3 : Nat.card (Composition 3 3) = 1 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_2_4 : Nat.card (Composition 2 4) = 3 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_2_5 : Nat.card (Composition 2 5) = 4 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_3_7 : Nat.card (Composition 3 7) = 15 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem count_3_10 : Nat.card (Composition 3 10) = 36 := by
  rw [composition_card_eq_choose (by decide)]
  decide +kernel

theorem empty_2_0 : IsEmpty (Composition 2 0) := composition_empty (by decide)
theorem empty_3_2 : IsEmpty (Composition 3 2) := composition_empty (by decide)

def vectors : Fin 4 → Fin 2 → ℕ := ![![1,4], ![2,3], ![3,2], ![4,1]]

theorem vectors_valid : ∀ i, PositiveComposition 5 (vectors i) := by
  unfold PositiveComposition
  decide +kernel

theorem vectors_injective : Function.Injective vectors := by
  have h : ∀ i j, vectors i 0 = vectors j 0 → i = j := by decide +kernel
  exact fun i j e => h i j (congrFun e 0)

def labeled (i : Fin 4) : Composition 2 5 := ⟨vectors i, vectors_valid i⟩

theorem vectors_exhaustive : Function.Bijective labeled := by
  letI := composition_finite 2 5
  apply (Nat.bijective_iff_injective_and_card labeled).mpr
  refine ⟨fun _ _ he => vectors_injective (congrArg Subtype.val he), ?_⟩
  rw [count_2_5, Nat.card_eq_fintype_card, Fintype.card_fin]

def expected : Fin 4 → Fin 4 → Bool :=
  ![![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![false, false, false, true]]

/-- Neither the compatibility theorem nor the formula for the count is used here. -/
theorem checker_table : ∀ i j : Fin 4,
    checkCertificate tree (demand 2 5) 2 fees 5
      (gluedCert 5 (vectors i) (vectors j)) = expected i j := by
  decide +kernel

theorem delete_23_loses_query :
    (∃ a : Composition 2 5, GlueFeasible 5 a.val (labeled 1).val) ∧
    ¬ (∃ a ∈ ({labeled 1}ᶜ : Set (Composition 2 5)), GlueFeasible 5 a.val (labeled 1).val) := by
  constructor
  · exact ⟨labeled 1, (fiveVertex_glue_iff (by decide) (vectors_valid 1) (vectors_valid 1)).mpr rfl⟩
  · rw [query_iff_mem (by decide)]
    simp

theorem univ_preserves : PreservesQueries (Set.univ : Set (Composition 2 5)) :=
  (preservesQueries_iff_univ (by decide) _).mpr rfl

theorem delete_23_weighted (w : Composition 2 5 → ℚ) :
    queryOptimum w {labeled 1}ᶜ (labeled 1) = ⊤ ∧
    queryOptimum w Set.univ (labeled 1) = ↑(w (labeled 1)) := by
  classical
  simp [queryOptimum_eq (by decide : 2 ≤ 2)]

end UAVProof.TreeBudgetFiveVertexCountCheck

#check UAVProof.TreeBudgetFiveVertexRepresentatives.lowerOneEquiv
#check UAVProof.TreeBudgetFiveVertexRepresentatives.compositionEquivSym
#check UAVProof.TreeBudgetFiveVertexRepresentatives.composition_card_eq_choose
#check UAVProof.TreeBudgetFiveVertexRepresentatives.completionRepresentative_card_eq
#check UAVProof.TreeBudgetFiveVertexRepresentatives.completionRepresentative_card_lower
#check UAVProof.TreeBudgetFiveVertexRepresentatives.composition_antichain
#check UAVProof.TreeBudgetFiveVertexRepresentatives.compatibilityMatrix_eq_identity
#check UAVProof.TreeBudgetFiveVertexRepresentatives.compatibilityMatrix_rank
#check UAVProof.TreeBudgetFiveVertexRepresentatives.weightedRepresentative_card_eq

#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.composition_empty
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.composition_finite
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.composition_card_eq_choose
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.completionRepresentative_card_eq
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.completionRepresentative_card_lower
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.composition_antichain
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.compatibilityMatrix_eq_identity
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.compatibilityMatrix_rank
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.queryOptimum_eq
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.weightedRepresentative_iff_univ
#print axioms UAVProof.TreeBudgetFiveVertexRepresentatives.weightedRepresentative_card_eq
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_2_0
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_3_2
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_3_3
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_2_4
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_2_5
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_3_7
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.count_3_10
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.empty_2_0
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.empty_3_2
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.vectors_valid
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.vectors_injective
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.vectors_exhaustive
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.checker_table
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.delete_23_loses_query
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.univ_preserves
#print axioms UAVProof.TreeBudgetFiveVertexCountCheck.delete_23_weighted
