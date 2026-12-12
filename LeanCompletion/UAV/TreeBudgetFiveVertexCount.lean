import LeanCompletion.UAV.TreeBudgetFiveVertexRepresentatives
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Fixed-label positive compositions, checker compatibility and explicit representatives. -/

namespace UAVProof.TreeBudgetFiveVertexRepresentatives

variable {m K : ℕ}

open TreeBudgetFiveVertexGlue TreeBudgetCertificate

/-- Remove the compulsory unit at each route label. -/
def lowerOneEquiv (h : m ≤ K) :
    Composition m K ≃ {d : Fin m → ℕ // ∑ i, d i = K - m} where
  toFun c := ⟨fun i => c.val i - 1, by
    have hs : (∑ i, (c.val i - 1)) + m = K := by
      calc
        _ = ∑ i, (c.val i - 1 + 1) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = ∑ i, c.val i := by
          apply Finset.sum_congr rfl
          intro i _
          exact Nat.sub_add_cancel (c.property.1 i)
        _ = K := c.property.2
    exact (Nat.add_sub_cancel _ m).symm.trans (congrArg (· - m) hs)⟩
  invFun d := ⟨fun i => d.val i + 1, by
    refine ⟨fun i => Nat.succ_pos _, ?_⟩
    change (∑ i, (d.val i + 1)) = K
    rw [Finset.sum_add_distrib, d.property]
    simpa using Nat.sub_add_cancel h⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    exact Nat.sub_add_cancel (c.property.1 i)
  right_inv d := by
    apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel (d.val i) 1

noncomputable def compositionEquivSym (h : m ≤ K) :
    Composition m K ≃ Sym (Fin m) (K - m) :=
  (lowerOneEquiv h).trans
    (Sym.equivNatSumOfFintype (Fin m) (K - m)).symm

theorem composition_empty (h : K < m) : IsEmpty (Composition m K) :=
  ⟨fun c => h.not_ge (composition_length_le c.property)⟩

theorem composition_finite (m K : ℕ) : Finite (Composition m K) := by
  by_cases h : m ≤ K
  · exact Finite.of_injective _ (compositionEquivSym h).injective
  · letI := composition_empty (Nat.lt_of_not_ge h)
    infer_instance

theorem composition_card_eq_choose (hm : 2 ≤ m) (K : ℕ) :
    Nat.card (Composition m K) = Nat.choose (K - 1) (m - 1) := by
  by_cases h : m ≤ K
  · rw [Nat.card_congr (compositionEquivSym h), Nat.card_eq_fintype_card,
      Sym.card_sym_eq_choose, Fintype.card_fin]
    rw [show m + (K - m) - 1 = K - 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  · letI := composition_empty (Nat.lt_of_not_ge h)
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (show K - 1 < m - 1 by omega)]

theorem completionRepresentative_card_eq (hm : 2 ≤ m)
    (D : Set (Composition m K)) (hD : PreservesQueries D) :
    D.ncard = Nat.choose (K - 1) (m - 1) := by
  rw [(preservesQueries_iff_univ hm D).mp hD, Set.ncard_univ]
  exact composition_card_eq_choose hm K

theorem completionRepresentative_card_lower (hm : 2 ≤ m)
    (D : Set (Composition m K)) (hD : PreservesQueries D) :
    Nat.choose (K - 1) (m - 1) ≤ D.ncard :=
  (completionRepresentative_card_eq hm D hD).ge

theorem composition_antichain (a c : Composition m K) (hle : ∀ i, a.val i ≤ c.val i) :
    a = c :=
  Subtype.ext ((pointwise_iff_eq a.property c.property).mp hle)

/-- Rows supply interiors, columns specify exteriors. Only the original
Boolean certificate checker determines an entry. -/
noncomputable def compatibilityMatrix (m K : ℕ) (F : Type*) [Zero F] [One F] :
    Matrix (Composition m K) (Composition m K) F :=
  Matrix.of fun a c =>
    if checkCertificate tree (demand m K) m fees (K : ℚ) (gluedCert K a.val c.val)
    then 1 else 0

theorem compatibilityMatrix_eq_identity (hm : 2 ≤ m) (K : ℕ) (F : Type*) [Zero F] [One F] :
    compatibilityMatrix m K F = 1 := by
  ext a c
  rw [Matrix.one_apply]
  simp only [compatibilityMatrix, Matrix.of_apply,
    fiveVertex_checkCertificate_iff hm a.property c.property, Subtype.val_inj]

theorem compatibilityMatrix_rank (hm : 2 ≤ m) (K : ℕ) (F : Type*) [Field F]
    [Fintype (Composition m K)] :
    (compatibilityMatrix m K F).rank = Nat.choose (K - 1) (m - 1) := by
  rw [compatibilityMatrix_eq_identity hm, Matrix.rank_one, ← Nat.card_eq_fintype_card]
  exact composition_card_eq_choose hm K

/-- The minimum over the feasible members of D, with +∞ for an empty query. -/
noncomputable def queryOptimum (w : Composition m K → ℚ) (D : Set (Composition m K))
    (c : Composition m K) : WithTop ℚ := by
  classical
  letI := composition_finite m K
  exact (Set.toFinite {a ∈ D | GlueFeasible K a.val c.val}).toFinset.inf (fun a => ↑(w a))

theorem queryOptimum_eq (hm : 2 ≤ m) (w : Composition m K → ℚ)
    (D : Set (Composition m K)) (c : Composition m K) [Decidable (c ∈ D)] :
    queryOptimum w D c = if c ∈ D then ↑(w c) else ⊤ := by
  classical
  letI := composition_finite m K
  have hh (a : Composition m K) : GlueFeasible K a.val c.val ↔ a = c :=
    (fiveVertex_glue_iff hm a.property c.property).trans Subtype.val_inj
  unfold queryOptimum
  by_cases hc : c ∈ D
  · have he : (Set.toFinite {a ∈ D | GlueFeasible K a.val c.val}).toFinset = {c} := by
      ext a
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hh, Finset.mem_singleton]
      exact ⟨And.right, fun he => ⟨he.symm ▸ hc, he⟩⟩
    rw [he, Finset.inf_singleton, if_pos hc]
  · have he : (Set.toFinite {a ∈ D | GlueFeasible K a.val c.val}).toFinset = ∅ := by
      ext a
      rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hh]
      exact iff_of_false (fun h => hc (h.2 ▸ h.1)) (Finset.notMem_empty a)
    rw [he, Finset.inf_empty, if_neg hc]

theorem weightedRepresentative_iff_univ (hm : 2 ≤ m) (w : Composition m K → ℚ)
    (D : Set (Composition m K)) :
    (∀ c, queryOptimum w D c = queryOptimum w Set.univ c) ↔ D = Set.univ := by
  classical
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro c
    by_contra hc
    simpa [queryOptimum_eq hm, hc] using h c
  · rintro rfl c
    rfl

theorem weightedRepresentative_card_eq (hm : 2 ≤ m) (w : Composition m K → ℚ)
    (D : Set (Composition m K)) (h : ∀ c, queryOptimum w D c = queryOptimum w Set.univ c) :
    D.ncard = Nat.choose (K - 1) (m - 1) := by
  rw [(weightedRepresentative_iff_univ hm w D).mp h, Set.ncard_univ]
  exact composition_card_eq_choose hm K

end UAVProof.TreeBudgetFiveVertexRepresentatives
