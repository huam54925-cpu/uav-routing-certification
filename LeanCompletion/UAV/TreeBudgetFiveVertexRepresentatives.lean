import LeanCompletion.UAV.TreeBudgetFiveVertexGlue

/-! B3: explicit subsets of the labeled five-vertex family.
The query fixes the exterior. No reindexing or new representatives are allowed. -/
namespace UAVProof.TreeBudgetFiveVertexRepresentatives
open TreeBudgetFiveVertexGlue

abbrev Composition (m K : ℕ) := {c : Fin m → ℕ // PositiveComposition K c}

variable {m K : ℕ}

/-- Preserve existence of an accepted gluing for every specified exterior. -/
def PreservesQueries (D : Set (Composition m K)) : Prop :=
  ∀ c : Composition m K, (∃ a : Composition m K, GlueFeasible K a.val c.val) ↔
    ∃ a ∈ D, GlueFeasible K a.val c.val

/-- Each exterior singles out exactly its own labeled interior. -/
theorem query_iff_mem (hm : 2 ≤ m) (D : Set (Composition m K)) (c : Composition m K) :
    (∃ a ∈ D, GlueFeasible K a.val c.val) ↔ c ∈ D := by
  constructor
  · rintro ⟨a, ha, h⟩
    have he : a = c := Subtype.ext ((fiveVertex_glue_iff hm a.property c.property).mp h)
    exact he ▸ ha
  · intro hc
    exact ⟨c, hc, (fiveVertex_glue_iff hm c.property c.property).mpr rfl⟩

theorem preservesQueries_iff_univ (hm : 2 ≤ m) (D : Set (Composition m K)) :
    PreservesQueries D ↔ D = Set.univ := by
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro c
    exact (query_iff_mem hm D c).mp ((h c).mp
      ⟨c, (fiveVertex_glue_iff hm c.property c.property).mpr rfl⟩)
  · rintro rfl c
    simp

def first14 : Composition 2 5 :=
  ⟨![1,4], by unfold PositiveComposition; decide +kernel⟩

theorem delete_first14_loses_query :
    (∃ a : Composition 2 5, GlueFeasible 5 a.val first14.val) ∧
    ¬ (∃ a ∈ ({first14}ᶜ : Set (Composition 2 5)), GlueFeasible 5 a.val first14.val) := by
  constructor
  · exact ⟨first14, (fiveVertex_glue_iff (by decide) first14.property first14.property).mpr rfl⟩
  · rw [query_iff_mem (by decide)]
    simp

#check preservesQueries_iff_univ
#print axioms query_iff_mem
#print axioms preservesQueries_iff_univ
#print axioms delete_first14_loses_query

end UAVProof.TreeBudgetFiveVertexRepresentatives
