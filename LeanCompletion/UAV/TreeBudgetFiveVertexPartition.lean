import LeanCompletion.UAV.TreeBudgetFiveVertexPerm
import Mathlib.Combinatorics.Enumerative.Partition.Basic

/-! Exact partition count, rank, and the two quantifier orders for weighted queries. -/
namespace UAVProof.TreeBudgetFiveVertexPartition
open TreeBudgetFiveVertexPerm
open TreeBudgetFiveVertexRepresentatives (Composition composition_finite)
open TreeBudgetFiveVertexGlue (PositiveComposition)

variable {m K : ℕ}

/-- Exactly m positive parts, with no restriction on repeated parts. -/
abbrev FixedParts (m K : ℕ) := {p : Nat.Partition K // p.parts.card = m}

noncomputable def pExact (m K : ℕ) := Nat.card (FixedParts m K)

theorem enumerate_bag (b : Multiset ℕ) (h : b.card = m) :
    ∃ f : Fin m → ℕ, (Finset.univ : Finset (Fin m)).val.map f = b := by
  induction b using Quotient.inductionOn with
  | _ l =>
    change l.length = m at h
    subst m
    exact ⟨l.get, by
      rw [Fin.univ_val_map, List.ofFn_get]
      rfl⟩

def parts (p : FixedParts m K) : Multiset ℕ := p.val.parts

theorem parts_injective : Function.Injective (parts (m := m) (K := K)) :=
  fun _ _ h => Subtype.ext (Nat.Partition.ext h)

theorem parts_range (m K : ℕ) : Set.range (parts (m := m) (K := K)) = orbits m K := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, rfl⟩
    obtain ⟨f, hf⟩ := enumerate_bag p.val.parts p.property
    have hp : PositiveComposition K f := by
      constructor
      · intro i
        apply p.val.parts_pos
        rw [← hf]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · change ((Finset.univ : Finset (Fin m)).val.map f).sum = K
        rw [hf, p.val.parts_sum]
    exact ⟨⟨f, hp⟩, hf⟩
  · rintro _ ⟨a, rfl⟩
    have hpos : ∀ {i}, i ∈ bag a → 0 < i := by
      intro i hi
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hi
      exact a.property.1 j
    let p : Nat.Partition K := ⟨bag a, hpos, a.property.2⟩
    have hp : p.parts.card = m := by
      change (bag a).card = m
      simp [bag]
    exact ⟨⟨p, hp⟩, rfl⟩

theorem partition_card (m K : ℕ) : (orbits m K).ncard = pExact m K := by
  rw [← parts_range, Set.ncard_range_of_injective parts_injective]
  rfl

theorem partition_lower (hm : 2 ≤ m) (D : Set (Composition m K)) (h : PreservesPermQueries D) :
    pExact m K ≤ D.ncard :=
  (partition_card m K).symm.le.trans (orbit_lower hm D h)

theorem partition_attained (hm : 2 ≤ m) (K : ℕ) :
    ∃ D : Set (Composition m K), PreservesPermQueries D ∧ D.ncard = pExact m K := by
  rw [← partition_card]
  exact orbit_attained hm K

theorem minimum_perm_representatives (hm : 2 ≤ m) (K : ℕ) :
    IsLeast {n : ℕ | ∃ D : Set (Composition m K), PreservesPermQueries D ∧ D.ncard = n}
      (pExact m K) := by
  refine ⟨partition_attained hm K, ?_⟩
  rintro _ ⟨D, h, rfl⟩
  exact partition_lower hm D h

theorem twoRoute_partition_card (K : ℕ) : pExact 2 K = K / 2 :=
  (partition_card 2 K).symm.trans (twoRoute_orbit_card K)

/-- A true entry means that some permutation passes the original checker. -/
noncomputable def permMatrix (m K : ℕ) (F : Type*) [Zero F] [One F] :
    Matrix (Composition m K) (Composition m K) F := by
  classical
  exact Matrix.of fun a c => if PermCheck a c then 1 else 0

theorem perm_rank (hm : 2 ≤ m) (K : ℕ) (F : Type*) [Field F]
    [Fintype (Composition m K)] : (permMatrix m K F).rank = pExact m K := by
  classical
  letI : Finite (orbits m K) := Finite.of_surjective _ orbitOf_surjective
  letI : Fintype (orbits m K) := Fintype.ofFinite _
  let I : Matrix (orbits m K) (orbits m K) F := 1
  have pull : permMatrix m K F = I.submatrix orbitOf orbitOf := by
    ext a c
    have h : PermCheck a c ↔ orbitOf a = orbitOf c :=
      (fiveVertex_perm_check_iff_multiset hm a c).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [permMatrix, Matrix.of_apply, Matrix.submatrix_apply, I, Matrix.one_apply, h]
  have section_eq : (permMatrix m K F).submatrix representative representative = I := by
    rw [pull]
    ext a c
    simp only [Matrix.submatrix_apply, orbit_representative]
  have hi : I.rank = pExact m K := by
    rw [← partition_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact Matrix.rank_one
  rw [← hi]
  apply le_antisymm
  · rw [pull]
    exact Matrix.rank_submatrix_le _ _ _
  · exact section_eq ▸ (permMatrix m K F).rank_submatrix_le representative representative

/-- A finite optimum is specified by the rational thresholds it meets.
An empty feasible set meets no threshold. The weight belongs to the original
candidate and does not depend on the permutation used for a query. -/
def PreservesWeighted (w : Composition m K → ℚ) (D : Set (Composition m K)) : Prop :=
  ∀ c : Composition m K, ∀ t : ℚ, (∃ a, PermGlue a c ∧ w a ≤ t) ↔
    ∃ a ∈ D, PermGlue a c ∧ w a ≤ t

def Cheapest (w : Composition m K → ℚ) (b : orbits m K) (a : Composition m K) : Prop :=
  orbitOf a = b ∧ ∀ x, orbitOf x = b → w a ≤ w x

theorem cheapest_exists (w : Composition m K → ℚ) (b : orbits m K) :
    ∃ a, Cheapest w b a := by
  classical
  letI := composition_finite m K
  let s := (Set.toFinite {x : Composition m K | orbitOf x = b}).toFinset
  have mem (x) : x ∈ s ↔ orbitOf x = b := by simp [s]
  obtain ⟨x,hx⟩ := orbitOf_surjective b
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image w ⟨x, (mem x).mpr hx⟩
  exact ⟨a, (mem a).mp ha, fun y hy => hmin y ((mem y).mpr hy)⟩

theorem glue_iff_orbit (hm : 2 ≤ m) (a c : Composition m K) :
    PermGlue a c ↔ orbitOf a = orbitOf c :=
  (fiveVertex_perm_compatible_iff_multiset hm a c).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem weighted_iff (hm : 2 ≤ m) (w : Composition m K → ℚ) (D : Set (Composition m K)) :
    PreservesWeighted w D ↔ ∀ b : orbits m K, ∃ a ∈ D, Cheapest w b a := by
  constructor
  · intro h b
    obtain ⟨x, hx, hmin⟩ := cheapest_exists w b
    have self : PermGlue x x := (glue_iff_orbit hm x x).mpr rfl
    obtain ⟨a, ha, hag, hw⟩ := (h x (w x)).mp ⟨x, self, le_rfl⟩
    exact ⟨a, ha, ((glue_iff_orbit hm a x).mp hag).trans hx,
      fun y hy => hw.trans (hmin y hy)⟩
  · intro h c t
    constructor
    · rintro ⟨x, hx, hxt⟩
      obtain ⟨a, ha, he, hmin⟩ := h (orbitOf c)
      exact ⟨a, ha, (glue_iff_orbit hm a c).mpr he,
        (hmin x ((glue_iff_orbit hm x c).mp hx)).trans hxt⟩
    · exact fun ⟨a, _, hglue, ht⟩ => ⟨a, hglue, ht⟩

theorem minimum_weighted (hm : 2 ≤ m) (w : Composition m K → ℚ) :
    IsLeast {n : ℕ | ∃ D : Set (Composition m K), PreservesWeighted w D ∧ D.ncard = n}
      (pExact m K) := by
  choose s hs using cheapest_exists w
  have hi : Function.Injective s :=
    fun b c he => (hs b).1.symm.trans ((congrArg orbitOf he).trans (hs c).1)
  constructor
  · refine ⟨Set.range s, (weighted_iff hm w _).mpr (fun b => ⟨s b, ⟨b, rfl⟩, hs b⟩), ?_⟩
    rw [Set.ncard_range_of_injective hi, Nat.card_coe_set_eq, partition_card]
  · rintro _ ⟨D, h, rfl⟩
    apply partition_lower hm D
    intro c
    obtain ⟨a, ha, he, _⟩ := (weighted_iff hm w D).mp h (orbitOf c)
    exact ⟨fun _ => ⟨a, ha, (glue_iff_orbit hm a c).mpr he⟩, fun ⟨x, _, hx⟩ => ⟨x, hx⟩⟩

theorem all_weights_iff_univ (hm : 2 ≤ m) (D : Set (Composition m K)) :
    (∀ w : Composition m K → ℚ, PreservesWeighted w D) ↔ D = Set.univ := by
  classical
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro c
    let w : Composition m K → ℚ := fun x => if x = c then 0 else 1
    obtain ⟨a, ha, _, hw⟩ := (h w c 0).mp ⟨c, (glue_iff_orbit hm c c).mpr rfl, by simp [w]⟩
    by_cases he : a = c
    · exact he ▸ ha
    · change (if a = c then (0 : ℚ) else 1) ≤ 0 at hw
      rw [if_neg he] at hw
      exact (not_le_of_gt zero_lt_one hw).elim
  · rintro rfl w c t
    simp

end UAVProof.TreeBudgetFiveVertexPartition
