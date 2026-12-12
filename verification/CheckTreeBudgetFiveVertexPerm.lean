import LeanCompletion.UAV.TreeBudgetFiveVertexPartition
import LeanCompletion.UAV.TreeBudgetBoundaryKey
import TreeBudgetOrbitPrototype

/-! Concrete checks call the original checker independently of the bag criterion. -/
namespace UAVProof.TreeBudgetFiveVertexPermCheck
open TreeBudgetFiveVertexRepresentatives (Composition first14)
open TreeBudgetFiveVertexGlue TreeBudgetCertificate TreeBudgetFiveVertexPartition
open TreeBudgetFiveVertexPerm TreeBudgetPatterns TreeBudgetSubtreeState TreeBudgetBoundaryKey
open TreeBudgetOrbitPrototype

variable {m K : ℕ}

def insideMatrix (a : Composition m K) (i : Fin m) := insideRow (a.val i)

theorem c_reindex (a : Composition m K) (σ : Equiv.Perm (Fin m)) :
    insideMatrix (reindexInside σ a) = reindexMatrix σ (insideMatrix a) := rfl

noncomputable def state (a : Composition m K) : CompactState m :=
  boundaryKey tree fees 2 (insideMatrix a)

theorem c_type (a : Composition m K) (i : Fin m) :
    jointType (state a) i = (true, (a.val i : ℚ)) := by
  have he : subtree tree 2 = {2, 3} := by
    ext x
    rw [mem_subtree]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      induction h with
      | self => exact Or.inl rfl
      | @step x _ _ ih => fin_cases x <;> simp [tree_parent] at ih ⊢
    · rintro (rfl | rfl)
      · exact .self
      · exact .step (by decide +kernel) (by change InSubtree tree 2 2; exact .self)
  simp [jointType, state, boundaryKey, insideMatrix, insideRow, subtreeLinearCost,
    he, linearWeight, parentCharge, fees]

theorem c_histogram (hm : 2 ≤ m) (a c : Composition m K) :
    PermCheck a c ↔ jointHist (state c) = jointHist (state a) := by
  rw [permCheck_iff_glue, permGlue_iff_reindex hm, jointHist_eq_iff_reindex]
  apply exists_congr
  intro σ
  rw [eq_reindex_iff_jointType, funext_iff]
  simp only [c_type, Prod.mk.injEq, true_and, Nat.cast_inj, Function.comp_apply]
  exact forall_congr' fun _ => eq_comm

def rows : Fin 4 → Fin 2 → ℕ := ![![1,4], ![2,3], ![3,2], ![4,1]]

noncomputable def checked (a c : Fin m → ℕ) (K : ℕ) :=
  checkCertificate tree (demand m K) m fees (K : ℚ) (gluedCert K a c)

def flipped (a : Fin 2 → ℕ) : Fin 2 → ℕ := ![a 1, a 0]

theorem flipped_reindex (a : Fin 2 → ℕ) :
    flipped a = a ∘ Equiv.swap (0 : Fin 2) 1 := by
  funext i
  fin_cases i <;> simp [flipped]

def permTable : Fin 4 → Fin 4 → Bool :=
  ![![true,false,false,true], ![false,true,true,false],
    ![false,true,true,false], ![true,false,false,true]]

theorem fixed_table : ∀ i j, checked (rows i) (rows j) 5 = decide (i = j) := by
  decide +kernel

theorem allowed_table : ∀ i j,
    (checked (rows i) (rows j) 5 || checked (flipped (rows i)) (rows j) 5) = permTable i j := by
  decide +kernel

theorem swapped_costs : ∀ i : Fin 2,
    cost tree ((gluedCert 5 (rows 3) (rows 0)).row i) fees = ![8,2] i ∧
    cost tree ((gluedCert 5 (flipped (rows 3)) (rows 0)).row i) fees = 5 := by
  decide +kernel

def second23 : Composition 2 5 := ⟨![2,3], by unfold PositiveComposition; decide +kernel⟩

theorem two_cover : PreservesPermQueries ({first14, second23} : Set (Composition 2 5)) := by
  rw [preserves_iff_cover (by decide), ← pairBag_range]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨a, _, rfl⟩
    rw [pairBag_range]
    exact ⟨a, rfl⟩
  · rintro _ ⟨j, rfl⟩
    change Fin 2 at j
    fin_cases j
    · exact ⟨first14, by simp, rfl⟩
    · exact ⟨second23, by simp, rfl⟩

theorem lose_first_orbit :
    ¬ ∃ a ∈ ({second23, reindexInside (Equiv.swap 0 1) second23} : Set (Composition 2 5)),
      PermGlue a first14 := by
  have hn : bag second23 ≠ bag first14 := by
    intro h
    have hm : 2 ∈ bag first14 := h ▸ (show 2 ∈ bag second23 by simp [bag_two, second23])
    simp [bag_two, first14] at hm
  have hs : bag (reindexInside (Equiv.swap 0 1) second23) = bag second23 :=
    ((reindex_iff_bag second23 _).mp ⟨Equiv.swap 0 1, rfl⟩).symm
  rintro ⟨a, ha, h⟩
  have e := (fiveVertex_perm_compatible_iff_multiset (by decide) a first14).mp h
  rcases Set.mem_insert_iff.mp ha with rfl | hb
  · exact hn e
  · rw [Set.mem_singleton_iff.mp hb, hs] at e
    exact hn e

theorem repeated_parts :
    checked ![2,3,2] ![2,2,3] 7 = false ∧
    checked (![2,3,2] ∘ Equiv.swap (1 : Fin 3) 2) ![2,2,3] 7 = true ∧
    ∀ i : Fin 3, cost tree ((gluedCert 7 (![2,3,2] ∘ Equiv.swap (1 : Fin 3) 2)
      ![2,2,3]).row i) fees = 7 := by decide +kernel

def triples : Fin 6 → Fin 3 → ℕ :=
  ![![2,3,5], ![2,5,3], ![3,2,5], ![3,5,2], ![5,2,3], ![5,3,2]]

theorem rejected_six : ∀ j, checked (triples j) ![1,4,5] 10 = false ∧
    10 < cost tree ((gluedCert 10 (triples j) ![1,4,5]).row (0 : Fin 3)) fees := by
  decide +kernel

theorem two_counts :
    (orbits 2 0).ncard = 0 ∧ (orbits 2 1).ncard = 0 ∧
    (orbits 2 4).ncard = 2 ∧ (orbits 2 5).ncard = 2 := by
  simp only [twoRoute_orbit_card]
  decide +kernel

theorem exact_two : pExact 2 0 = 0 ∧ pExact 2 1 = 0 ∧ pExact 2 4 = 2 ∧ pExact 2 5 = 2 := by
  simp only [twoRoute_partition_card]
  decide +kernel

theorem two_not_universal :
    ¬ ∀ w : Composition 2 5 → ℚ, PreservesWeighted w {first14, second23} := by
  intro h
  have he := (all_weights_iff_univ (by decide : 2 ≤ 2) _).mp h
  let a := reindexInside (Equiv.swap 0 1) first14
  have ha : a ∈ ({first14, second23} : Set (Composition 2 5)) := by
    rw [he]
    exact Set.mem_univ _
  have hf : a.val 0 = 4 := by simp [a, reindexInside, first14]
  rcases Set.mem_insert_iff.mp ha with hx | hx
  · rw [hx] at hf
    exact (by decide : first14.val 0 ≠ 4) hf
  · rw [Set.mem_singleton_iff.mp hx] at hf
    exact (by decide : second23.val 0 ≠ 4) hf

end UAVProof.TreeBudgetFiveVertexPermCheck

#check UAVProof.TreeBudgetFiveVertexPerm.fiveVertex_perm_compatible_iff_multiset
#check UAVProof.TreeBudgetFiveVertexPerm.fiveVertex_perm_check_iff_multiset
#check UAVProof.TreeBudgetFiveVertexPerm.preserves_iff_cover
#check UAVProof.TreeBudgetFiveVertexPerm.orbit_lower
#check UAVProof.TreeBudgetFiveVertexPerm.orbit_attained
#check UAVProof.TreeBudgetFiveVertexPerm.twoRoute_orbit_card
#check UAVProof.TreeBudgetFiveVertexPartition.partition_card
#check UAVProof.TreeBudgetFiveVertexPartition.minimum_perm_representatives
#check UAVProof.TreeBudgetFiveVertexPartition.twoRoute_partition_card
#check UAVProof.TreeBudgetFiveVertexPartition.perm_rank
#check UAVProof.TreeBudgetFiveVertexPartition.weighted_iff
#check UAVProof.TreeBudgetFiveVertexPartition.minimum_weighted
#check UAVProof.TreeBudgetFiveVertexPartition.all_weights_iff_univ
#check UAVProof.TreeBudgetFiveVertexPermCheck.c_histogram

#print axioms UAVProof.TreeBudgetFiveVertexPerm.reindexed_row
#print axioms UAVProof.TreeBudgetFiveVertexPerm.permCheck_iff_glue
#print axioms UAVProof.TreeBudgetFiveVertexPerm.permGlue_iff_reindex
#print axioms UAVProof.TreeBudgetFiveVertexPerm.bag_count
#print axioms UAVProof.TreeBudgetFiveVertexPerm.reindex_iff_bag
#print axioms UAVProof.TreeBudgetFiveVertexPerm.fiveVertex_perm_compatible_iff_multiset
#print axioms UAVProof.TreeBudgetFiveVertexPerm.fiveVertex_perm_check_iff_multiset
#print axioms UAVProof.TreeBudgetFiveVertexPerm.preserves_iff_cover
#print axioms UAVProof.TreeBudgetFiveVertexPerm.orbit_lower
#print axioms UAVProof.TreeBudgetFiveVertexPerm.orbitOf_surjective
#print axioms UAVProof.TreeBudgetFiveVertexPerm.orbit_representative
#print axioms UAVProof.TreeBudgetFiveVertexPerm.orbit_attained
#print axioms UAVProof.TreeBudgetFiveVertexPerm.bag_two
#print axioms UAVProof.TreeBudgetFiveVertexPerm.pairBag_injective
#print axioms UAVProof.TreeBudgetFiveVertexPerm.pairBag_range
#print axioms UAVProof.TreeBudgetFiveVertexPerm.twoRoute_orbit_card
#print axioms UAVProof.TreeBudgetFiveVertexPartition.enumerate_bag
#print axioms UAVProof.TreeBudgetFiveVertexPartition.parts_injective
#print axioms UAVProof.TreeBudgetFiveVertexPartition.parts_range
#print axioms UAVProof.TreeBudgetFiveVertexPartition.partition_card
#print axioms UAVProof.TreeBudgetFiveVertexPartition.partition_lower
#print axioms UAVProof.TreeBudgetFiveVertexPartition.partition_attained
#print axioms UAVProof.TreeBudgetFiveVertexPartition.minimum_perm_representatives
#print axioms UAVProof.TreeBudgetFiveVertexPartition.twoRoute_partition_card
#print axioms UAVProof.TreeBudgetFiveVertexPartition.perm_rank
#print axioms UAVProof.TreeBudgetFiveVertexPartition.cheapest_exists
#print axioms UAVProof.TreeBudgetFiveVertexPartition.glue_iff_orbit
#print axioms UAVProof.TreeBudgetFiveVertexPartition.weighted_iff
#print axioms UAVProof.TreeBudgetFiveVertexPartition.minimum_weighted
#print axioms UAVProof.TreeBudgetFiveVertexPartition.all_weights_iff_univ
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.c_reindex
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.c_type
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.c_histogram
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.flipped_reindex
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.fixed_table
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.allowed_table
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.swapped_costs
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.two_cover
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.lose_first_orbit
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.repeated_parts
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.rejected_six
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.two_counts
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.exact_two
#print axioms UAVProof.TreeBudgetFiveVertexPermCheck.two_not_universal
