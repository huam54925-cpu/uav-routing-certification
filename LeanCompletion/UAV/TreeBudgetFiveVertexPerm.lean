import LeanCompletion.UAV.TreeBudgetFiveVertexCount
import Mathlib.Data.List.FinRange

/-! An exterior keeps its labels. A query may permute whole interior rows once. -/
namespace UAVProof.TreeBudgetFiveVertexPerm
open TreeBudgetFiveVertexGlue TreeBudgetCertificate TreeBudgetFiveVertexRepresentatives

variable {m K : ℕ}

def reindexInside (σ : Equiv.Perm (Fin m)) (a : Composition m K) : Composition m K :=
  ⟨a.val ∘ σ, fun i => a.property.1 (σ i), (Equiv.sum_comp σ a.val).trans a.property.2⟩

def PermGlue (a c : Composition m K) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), GlueFeasible K (reindexInside σ a).val c.val

def PermCheck (a c : Composition m K) : Prop :=
  ∃ σ : Equiv.Perm (Fin m),
    checkCertificate tree (demand m K) m fees (K : ℚ)
      (gluedCert K (reindexInside σ a).val c.val) = true

theorem reindexed_row (σ : Equiv.Perm (Fin m)) (a c : Composition m K) (i : Fin m) :
    (gluedCert K (reindexInside σ a).val c.val).row i =
      glueRow (insideRow (a.val (σ i))) (outsideRow K (c.val i)) := rfl

def bag (a : Composition m K) : Multiset ℕ :=
  (Finset.univ : Finset (Fin m)).val.map a.val

theorem permCheck_iff_glue (a c : Composition m K) :
    PermCheck a c ↔ PermGlue a c := by
  unfold PermCheck PermGlue GlueFeasible
  simp only [checkCertificate_eq_true_iff]

theorem permGlue_iff_reindex (hm : 2 ≤ m) (a c : Composition m K) :
    PermGlue a c ↔ ∃ σ : Equiv.Perm (Fin m), a.val ∘ σ = c.val := by
  apply exists_congr
  intro σ
  exact fiveVertex_glue_iff hm (reindexInside σ a).property c.property

theorem bag_count (a : Composition m K) (t : ℕ) :
    (bag a).count t = Fintype.card {i // a.val i = t} := by
  rw [bag, Multiset.count_map, Fintype.card_subtype]
  have he : Multiset.filter (fun i => t = a.val i) (Finset.univ : Finset (Fin m)).val =
      (Finset.univ.filter fun i => a.val i = t).val := by
    rw [Finset.filter_val]
    congr 1
    funext i
    exact propext eq_comm
  rw [he]
  rfl

theorem reindex_iff_bag (a c : Composition m K) :
    (∃ σ : Equiv.Perm (Fin m), a.val ∘ σ = c.val) ↔ bag a = bag c := by
  constructor
  · rintro ⟨σ, he⟩
    rw [bag, bag, Fin.univ_val_map, Fin.univ_val_map, ← he]
    exact Quot.sound (σ.ofFn_comp_perm a.val).symm
  · intro h
    have hc (t : ℕ) : Fintype.card {i // c.val i = t} = Fintype.card {i // a.val i = t} := by
      rw [← bag_count, ← bag_count, h]
    let e : ∀ t : ℕ, {i // c.val i = t} ≃ {j // a.val j = t} :=
      fun t => Fintype.equivOfCardEq (hc t)
    let σ : Equiv.Perm (Fin m) := (Equiv.sigmaFiberEquiv c.val).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a.val))
    exact ⟨σ, funext fun i => (e (c.val i) ⟨i, rfl⟩).2⟩

theorem fiveVertex_perm_compatible_iff_multiset (hm : 2 ≤ m) (a c : Composition m K) :
    PermGlue a c ↔ bag a = bag c :=
  (permGlue_iff_reindex hm a c).trans (reindex_iff_bag a c)

theorem fiveVertex_perm_check_iff_multiset (hm : 2 ≤ m) (a c : Composition m K) :
    PermCheck a c ↔ bag a = bag c :=
  (permCheck_iff_glue a c).trans (fiveVertex_perm_compatible_iff_multiset hm a c)

def PreservesPermQueries (D : Set (Composition m K)) : Prop :=
  ∀ c : Composition m K, (∃ a, PermGlue a c) ↔ ∃ a ∈ D, PermGlue a c

def orbits (m K : ℕ) := Set.range (bag (m := m) (K := K))

theorem preserves_iff_cover (hm : 2 ≤ m) (D : Set (Composition m K)) :
    PreservesPermQueries D ↔ bag '' D = orbits m K := by
  constructor
  · intro h
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨c, rfl⟩
    obtain ⟨a, ha, hac⟩ := (h c).mp ⟨c, (fiveVertex_perm_compatible_iff_multiset hm c c).mpr rfl⟩
    exact ⟨a, ha, (fiveVertex_perm_compatible_iff_multiset hm a c).mp hac⟩
  · intro h c
    have hc : bag c ∈ bag '' D := h.symm ▸ (show bag c ∈ orbits m K from ⟨c, rfl⟩)
    obtain ⟨a, ha, e⟩ := hc
    exact ⟨fun _ => ⟨a, ha, (fiveVertex_perm_compatible_iff_multiset hm a c).mpr e⟩,
      fun ⟨b, _, hb⟩ => ⟨b, hb⟩⟩

theorem orbit_lower (hm : 2 ≤ m) (D : Set (Composition m K)) (h : PreservesPermQueries D) :
    (orbits m K).ncard ≤ D.ncard := by
  letI := composition_finite m K
  rw [← (preserves_iff_cover hm D).mp h]
  exact Set.ncard_image_le

/-- A section chooses one existing interior from each nonempty fiber. -/
def orbitOf (a : Composition m K) : orbits m K := ⟨bag a, a, rfl⟩

theorem orbitOf_surjective : Function.Surjective (orbitOf (m := m) (K := K)) := by
  rintro ⟨_, c, rfl⟩
  exact ⟨c, rfl⟩

noncomputable def representative : orbits m K → Composition m K :=
  Function.surjInv orbitOf_surjective

theorem orbit_representative (b : orbits m K) : orbitOf (representative b) = b :=
  Function.surjInv_eq orbitOf_surjective b

theorem orbit_attained (hm : 2 ≤ m) (K : ℕ) :
    ∃ D : Set (Composition m K), PreservesPermQueries D ∧ D.ncard = (orbits m K).ncard := by
  refine ⟨Set.range representative, (preserves_iff_cover hm _).mpr ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    intro b hb
    let x : orbits m K := ⟨b, hb⟩
    exact ⟨representative x, ⟨x, rfl⟩, congrArg Subtype.val (orbit_representative x)⟩
  · have hi : Function.Injective (representative (m := m) (K := K)) :=
      Function.LeftInverse.injective orbit_representative
    rw [Set.ncard_range_of_injective hi]
    rfl

/-- Smaller part j+1, including the equal pair when K is even. -/
def pairBag (K : ℕ) (j : Fin (K / 2)) : Multiset ℕ := {j.val + 1, K - (j.val + 1)}

theorem bag_two (a : Composition 2 K) : bag a = {a.val 0, a.val 1} := rfl

theorem pairBag_injective (K : ℕ) : Function.Injective (pairBag K) := by
  intro i j h
  have hi : i.val + 1 ∈ pairBag K j := by rw [← h]; simp [pairBag]
  have hj : j.val + 1 ∈ pairBag K i := by rw [h]; simp [pairBag]
  have parts (x : ℕ) (k : Fin (K / 2)) :
      x ∈ pairBag K k ↔ x = k.val + 1 ∨ x = K - (k.val + 1) := by simp [pairBag]
  rw [parts] at hi hj
  apply Fin.ext
  omega

theorem pairBag_range (K : ℕ) : Set.range (pairBag K) = orbits 2 K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    let t := j.val + 1
    have ht : 0 < t ∧ t ≤ K - t := by dsimp [t]; omega
    have hp : PositiveComposition K ![t, K - t] := by
      constructor
      · intro i
        fin_cases i
        · exact ht.1
        · exact ht.1.trans_le ht.2
      · rw [Fin.sum_univ_two]
        change t + (K - t) = K
        omega
    exact ⟨⟨_, hp⟩, rfl⟩
  · rintro _ ⟨c, rfl⟩
    have hs := c.property.2
    rw [Fin.sum_univ_two] at hs
    have hx := c.property.1 0
    have hy := c.property.1 1
    rw [bag_two]
    by_cases h : c.val 0 ≤ c.val 1
    · refine ⟨⟨c.val 0 - 1, by omega⟩, ?_⟩
      change ({c.val 0 - 1 + 1, K - (c.val 0 - 1 + 1)} : Multiset ℕ) = _
      rw [Nat.sub_add_cancel hx, show K - c.val 0 = c.val 1 by omega]
    · refine ⟨⟨c.val 1 - 1, by omega⟩, ?_⟩
      change ({c.val 1 - 1 + 1, K - (c.val 1 - 1 + 1)} : Multiset ℕ) = _
      rw [Nat.sub_add_cancel hy, show K - c.val 1 = c.val 0 by omega]
      exact Multiset.pair_comm _ _

theorem twoRoute_orbit_card (K : ℕ) : (orbits 2 K).ncard = K / 2 := by
  rw [← pairBag_range, Set.ncard_range_of_injective (pairBag_injective K),
    Nat.card_eq_fintype_card, Fintype.card_fin]

end UAVProof.TreeBudgetFiveVertexPerm
