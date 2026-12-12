import LeanCompletion.UAV.TreeBudgetSubtreeCompact
import LeanCompletion.UAV.TreeBudgetCertificate

/-! Fixed-label completion at a nonroot cut. A key is read from the actual
interior. The outside may fail any global check, even a column sum. -/
namespace UAVProof.TreeBudgetBoundaryKey

open TreeFlowExistence TreeBudgetSubtreeState TreeBudgetRow TreeBudgetPatterns
open TreeBudgetCertificate

variable {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}

noncomputable def boundaryKey (R : RootedTree V) (s : V → ℚ)
    (v : V) (N : Fin m → V → ℕ) : CompactState m where
  active := Finset.univ.filter (fun i => 0 < N i v)
  cost i := subtreeLinearCost R s v (N i)

def OutsideOnly (R : RootedTree V) (v : V) (E : Fin m → V → ℕ) : Prop :=
  ∀ i x, InSubtree R v x → E i x = 0

def suppliedCert (N E : Fin m → V → ℕ) : Certificate V where
  size := m
  row i x := N i x + E i x
  count _ := 1

def ExteriorOK (R : RootedTree V) (H : V → ℕ) (v : V) (E : Fin m → V → ℕ) : Prop :=
  (∀ i, E i R.root = 0 ∧ AncestorClosed R (E i)) ∧
  ∀ x, x ≠ R.root → ¬ InSubtree R v x → ∑ i, E i x = H x

def KeyAccepts (R : RootedTree V) (H : V → ℕ) (s : V → ℚ) (v : V)
    (T : ℚ) (E : Fin m → V → ℕ) (z : CompactState m) : Prop :=
  ExteriorOK R H v E ∧ ∀ i,
    (R.parent v ≠ R.root → i ∈ z.active → 0 < E i (R.parent v)) ∧
    rootCount R (E i) + (if R.parent v = R.root then
      (if i ∈ z.active then 1 else 0) else 0) = 1 ∧
    cost R (E i) s + z.cost i ≤ T

variable {R : RootedTree V} {H : V → ℕ} {s : V → ℚ} {v : V}
  {N N' E : Fin m → V → ℕ}

theorem active_iff (i : Fin m) :
    i ∈ (boundaryKey R s v N).active ↔ 0 < N i v := by
  simp [boundaryKey]

theorem compactRep_boundaryKey (hN : PartialValid R H m v N)
    (hc : RootChildCap R v (fun i => N i v)) :
    CompactRep R H m s v (boundaryKey R s v N) :=
  ⟨N, hN, hc, active_iff, fun _ => rfl⟩

theorem boundaryKey_cost (hv : v ≠ R.root) (i : Fin m) :
    (boundaryKey R s v N).cost i =
      subtreeCost R s v (N i) + parentCharge R s v * (N i v : ℚ) :=
  subtreeLinearCost_eq R s v hv (N i)

theorem boundaryKey_eq_of_full (hv : v ≠ R.root)
    (hq : ∀ i, N i v = N' i v)
    (hs : ∀ i, subtreeCost R s v (N i) = subtreeCost R s v (N' i)) :
    boundaryKey R s v N = boundaryKey R s v N' := by
  unfold boundaryKey
  congr 1
  · ext i
    simp [hq]
  · funext i
    rw [subtreeLinearCost_eq R s v hv, subtreeLinearCost_eq R s v hv, hq, hs]

omit [Fintype V] [DecidableEq V] in
theorem row_inside (hE : OutsideOnly R v E) (i : Fin m) {x : V} (hx : InSubtree R v x) :
    (suppliedCert N E).row i x = N i x := by
  simp [suppliedCert, hE i x hx]

omit [Fintype V] [DecidableEq V] in
theorem row_outside (hN : PartialValid R H m v N) (i : Fin m) {x : V}
    (hx : ¬ InSubtree R v x) : (suppliedCert N E).row i x = E i x := by
  simp [suppliedCert, hN.outside i x hx]

omit [Fintype V] [DecidableEq V] in
theorem columns_iff (hN : PartialValid R H m v N) (hE : OutsideOnly R v E) :
    (∀ x, x ≠ R.root → ∑ i : Fin m, (suppliedCert N E).row i x = H x) ↔
    (∀ x, x ≠ R.root → ¬ InSubtree R v x → ∑ i, E i x = H x) := by
  constructor
  · intro h x hx ho
    simpa only [row_outside hN _ ho] using h x hx
  · intro h x hx
    by_cases hi : InSubtree R v x
    · simp only [row_inside hE _ hi, hN.column x hi]
    · simp only [row_outside hN _ hi, h x hx hi]

theorem ancestor_iff (hv : v ≠ R.root) (hN : PartialValid R H m v N)
    (hE : OutsideOnly R v E) (i : Fin m) :
    AncestorClosed R ((suppliedCert N E).row i) ↔ AncestorClosed R (E i) ∧
      (R.parent v ≠ R.root → i ∈ (boundaryKey R s v N).active → 0 < E i (R.parent v)) := by
  have hp : ¬ InSubtree R v (R.parent v) :=
    fun h => (R.parent_rank v hv).not_ge h.rank_le
  rw [active_iff]
  constructor
  · intro h
    constructor
    · intro x hx he hxr
      have ho : ¬ InSubtree R v x := fun hi => he.ne' (hE i x hi)
      have hpo : ¬ InSubtree R v (R.parent x) := fun hi => ho (.step hx hi)
      rw [← row_outside (E := E) hN i hpo]
      exact h x hx (by rwa [row_outside hN i ho]) hxr
    · intro hvr hn
      rw [← row_outside (E := E) hN i hp]
      exact h v hv (by rwa [row_inside hE i .self]) hvr
  · rintro ⟨he, htop⟩ x hx hpos hxr
    by_cases hi : InSubtree R v x
    · rw [row_inside hE i hi] at hpos
      by_cases heq : x = v
      · subst x
        rw [row_outside hN i hp]
        exact htop hxr hpos
      · rw [row_inside hE i (parent_mem_subtree_of_ne_top hi heq)]
        exact hN.ancestor i x hi heq hpos
    · rw [row_outside hN i hi] at hpos
      rw [row_outside hN i (show ¬ InSubtree R v (R.parent x) from fun h => hi (.step hx h))]
      exact he x hx hpos hxr

theorem rootCount_supplied (hv : v ≠ R.root) (hN : PartialValid R H m v N)
    (hc : RootChildCap R v (fun i => N i v)) (i : Fin m) :
    rootCount R ((suppliedCert N E).row i) = rootCount R (E i) +
      (if R.parent v = R.root then (if i ∈ (boundaryKey R s v N).active then 1 else 0)
        else 0) := by
  have hz : ∀ x ∈ R.children R.root, x ≠ v → N i x = 0 := by
    intro x hx hne
    apply hN.outside
    intro hin
    exact subtree_ne_root hv (parent_mem_subtree_of_ne_top hin hne)
      ((R.mem_children _ _).mp hx).2
  simp only [rootCount, children_eq, suppliedCert, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  by_cases hp : R.parent v = R.root
  · rw [if_pos hp, Finset.sum_eq_single_of_mem v ((R.mem_children _ _).mpr ⟨hv, hp⟩) hz]
    exact capped_eq_indicator (fun j => N j v) (boundaryKey R s v N).active
      (hc hp) active_iff i
  · rw [if_neg hp]
    exact Finset.sum_eq_zero fun x hx => hz x hx
      (fun he => hp (he ▸ ((R.mem_children _ _).mp hx).2))

theorem cost_add (R : RootedTree V) (s : V → ℚ) (n e : V → ℕ) :
    cost R (fun x => n x + e x) s = cost R e s + cost R n s := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = R.root <;> simp [hx, mul_add, add_comm]

theorem cost_inside (hv : v ≠ R.root) (hN : PartialValid R H m v N) (i : Fin m) :
    cost R (N i) s = (boundaryKey R s v N).cost i := by
  change (∑ x, if x = R.root then (0 : ℚ) else linearWeight R s x * (N i x : ℚ)) =
    subtreeLinearCost R s v (N i)
  unfold subtreeLinearCost
  rw [← Finset.sum_subset (Finset.subset_univ (subtree R v))
    (f := fun x => if x = R.root then (0 : ℚ) else linearWeight R s x * (N i x : ℚ))
    (by
      intro x _ hx
      simp [hN.outside i x (mt (mem_subtree _ _ _).mpr hx)])]
  apply Finset.sum_congr rfl
  intro x hx
  exact if_neg (subtree_ne_root hv ((mem_subtree _ _ _).mp hx))

theorem cost_supplied (hv : v ≠ R.root) (hN : PartialValid R H m v N) (i : Fin m) :
    cost R ((suppliedCert N E).row i) s = cost R (E i) s + (boundaryKey R s v N).cost i :=
  (cost_add R s (N i) (E i)).trans (congrArg (cost R (E i) s + ·) (cost_inside hv hN i))

/-- The right side reads only the specified exterior and the labeled key. -/
theorem valid_suppliedCert_iff_keyAccepts (hv : v ≠ R.root)
    (hN : PartialValid R H m v N) (hc : RootChildCap R v (fun i => N i v))
    (hE : OutsideOnly R v E) (T : ℚ) :
    Valid R H m s T (suppliedCert N E) ↔ KeyAccepts R H s v T E (boundaryKey R s v N) := by
  have hr : ¬ InSubtree R v R.root := fun h => subtree_ne_root hv h rfl
  have cols : (∀ x, x ≠ R.root →
      ∑ i, (suppliedCert N E).count i * (suppliedCert N E).row i x = H x) ↔
      (∀ x, x ≠ R.root → ¬ InSubtree R v x → ∑ i, E i x = H x) := by
    simpa only [suppliedCert, one_mul] using columns_iff hN hE
  constructor
  · rintro ⟨hrows, _, hcols⟩
    refine ⟨⟨?_, cols.mp hcols⟩, ?_⟩
    · intro i
      exact ⟨(row_outside (E := E) hN i hr).symm.trans (hrows i).1,
        ((ancestor_iff (s := s) hv hN hE i).mp (hrows i).2.2.2.1).1⟩
    · intro i
      refine ⟨((ancestor_iff (s := s) hv hN hE i).mp (hrows i).2.2.2.1).2, ?_, ?_⟩
      · rw [← rootCount_supplied hv hN hc i]
        exact (hrows i).2.2.1
      · rw [← cost_supplied hv hN i]
        exact (hrows i).2.2.2.2
  · rintro ⟨⟨he, hcols⟩, hrows⟩
    have mass : ∑ i, (suppliedCert N E).count i = m := by
      change (∑ _ : Fin m, (1 : ℕ)) = m
      simp
    refine ⟨?_, mass, cols.mpr hcols⟩
    intro i
    refine ⟨(row_outside hN i hr).trans (he i).1, ?_, ?_,
      (ancestor_iff (s := s) hv hN hE i).mpr ⟨(he i).2, (hrows i).1⟩, ?_⟩
    · intro x hx
      rw [← (columns_iff hN hE).mpr hcols x hx]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((suppliedCert N E).row j x))
        (Finset.mem_univ i)
    · rw [rootCount_supplied (s := s) hv hN hc i]
      exact (hrows i).2.1
    · rw [cost_supplied hv hN i]
      exact (hrows i).2.2

theorem boundaryKey_eq_preserves_gluing (hv : v ≠ R.root)
    (hN : PartialValid R H m v N) (hN' : PartialValid R H m v N')
    (hc : RootChildCap R v (fun i => N i v))
    (hc' : RootChildCap R v (fun i => N' i v))
    (hk : boundaryKey R s v N = boundaryKey R s v N') :
    ∀ E : Fin m → V → ℕ, OutsideOnly R v E → ∀ T : ℚ,
      Valid R H m s T (suppliedCert N E) ↔ Valid R H m s T (suppliedCert N' E) := by
  intro E hE T
  rw [valid_suppliedCert_iff_keyAccepts hv hN hc hE,
    valid_suppliedCert_iff_keyAccepts hv hN' hc' hE, hk]

theorem boundaryKey_eq_preserves_checkCertificate (hv : v ≠ R.root)
    (hN : PartialValid R H m v N) (hN' : PartialValid R H m v N')
    (hc : RootChildCap R v (fun i => N i v))
    (hc' : RootChildCap R v (fun i => N' i v))
    (hk : boundaryKey R s v N = boundaryKey R s v N') :
    ∀ E : Fin m → V → ℕ, OutsideOnly R v E → ∀ T : ℚ,
      checkCertificate R H m s T (suppliedCert N E) =
      checkCertificate R H m s T (suppliedCert N' E) := by
  intro E hE T
  rw [Bool.eq_iff_iff, checkCertificate_eq_true_iff, checkCertificate_eq_true_iff]
  exact boundaryKey_eq_preserves_gluing hv hN hN' hc hc' hk E hE T

end UAVProof.TreeBudgetBoundaryKey
