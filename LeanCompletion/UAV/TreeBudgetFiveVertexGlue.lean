import LeanCompletion.UAV.TreeBudgetParentArray
import LeanCompletion.UAV.TreeBudgetCertificate

/-! Label-preserving specified completion at the h-v cut of the five-vertex tree.
The checker always sees the supplied rows; there is no existential re-selection
of a matrix and no permutation of route labels. -/
namespace UAVProof.TreeBudgetFiveVertexGlue

open TreeFlowExistence TreeBudgetRow TreeBudgetPatterns TreeBudgetCertificate
open scoped BigOperators

def parentArray : TreeBudgetParentArray.ParentArray 5 := ⟨0, #v[0, 0, 1, 2, 1]⟩

theorem parentArray_checked : TreeBudgetParentArray.validateB parentArray = true := by
  decide +kernel

noncomputable def tree : RootedTree (Fin 5) :=
  TreeBudgetParentArray.toRootedTree parentArray
    ((TreeBudgetParentArray.validateB_eq_true parentArray).mp parentArray_checked)

@[simp] theorem tree_root : tree.root = 0 := rfl

@[simp] theorem tree_parent (v : Fin 5) : tree.parent v = ![0, 0, 1, 2, 1] v := by
  fin_cases v <;> rfl

def demand (m K : ℕ) : Fin 5 → ℕ := ![0, m, m, K, (m - 1) * K]
def fees : Fin 5 → ℚ := ![0, 0, 0, 1, 1]

/-- Positive compositions retain their original `Fin m` route labels. -/
def PositiveComposition {m : ℕ} (K : ℕ) (c : Fin m → ℕ) : Prop :=
  (∀ i, 0 < c i) ∧ ∑ i, c i = K

variable {m K : ℕ} {c c' : Fin m → ℕ}

theorem composition_length_le (hc : PositiveComposition K c) : m ≤ K := by
  calc
    m = ∑ _i : Fin m, 1 := by simp
    _ ≤ ∑ i, c i := Finset.sum_le_sum (fun i _ => hc.1 i)
    _ = K := hc.2

theorem no_composition_of_lt (hKm : K < m) : ¬ PositiveComposition K c := by
  intro hc
  exact (Nat.not_le_of_lt hKm) (composition_length_le hc)

theorem component_le (hc : PositiveComposition K c) (i : Fin m) : c i ≤ K := by
  rw [← hc.2]
  exact Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)

theorem component_lt (hm : 2 ≤ m) (hc : PositiveComposition K c) (i : Fin m) :
    c i < K := by
  obtain ⟨j, hji⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro he
      have he' := congrArg Fin.val he
      simp only at he'
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro he
      have he' := congrArg Fin.val he
      simp only at he'
      omega
  have hp : 0 < ∑ j ∈ Finset.univ.erase i, c j :=
    Finset.sum_pos_iff.mpr ⟨j, by simp [hji], hc.1 j⟩
  have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin m)) c (Finset.mem_univ i)
  rw [hc.2] at hs
  omega

theorem complement_pos (hm : 2 ≤ m) (hc : PositiveComposition K c) (i : Fin m) :
    0 < K - c i := Nat.sub_pos_of_lt (component_lt hm hc i)

theorem complement_sum (hm : 2 ≤ m) (hc : PositiveComposition K c) :
    ∑ i, (K - c i) = (m - 1) * K := by
  have hs : (∑ i, (K - c i)) + K = m * K := by
    calc
      (∑ i, (K - c i)) + K = ∑ i, ((K - c i) + c i) := by
        rw [Finset.sum_add_distrib, hc.2]
      _ = ∑ _i : Fin m, K := Finset.sum_congr rfl
        (fun i _ => Nat.sub_add_cancel (component_le hc i))
      _ = m * K := by simp
  have hm' : m = (m - 1) + 1 := by omega
  calc
    ∑ i, (K - c i) = (m * K) - K := by omega
    _ = (m - 1) * K := by rw [hm']; simp [Nat.add_mul]

/-- Coordinates (v,x) on the inside; zeros outside this side of the cut. -/
def insideRow (a : ℕ) : Fin 5 → ℕ := ![0, 0, 1, a, 0]

/-- Coordinates (o,h,y) on the specified outside, indexed by its original c_i. -/
def outsideRow (K a : ℕ) : Fin 5 → ℕ := ![0, 1, 0, 0, K - a]

/-- Join coordinates at the same label, without choosing another route matching. -/
def glueRow (inside outside : Fin 5 → ℕ) : Fin 5 → ℕ :=
  ![outside 0, outside 1, inside 2, inside 3, outside 4]

def gluedRow (K a' a : ℕ) : Fin 5 → ℕ :=
  glueRow (insideRow a') (outsideRow K a)

@[simp] theorem gluedRow_eq (K a' a : ℕ) :
    gluedRow K a' a = ![0, 1, 1, a', K - a] := rfl

theorem inside_recovered (K a' a : ℕ) :
    (gluedRow K a' a 2, gluedRow K a' a 3) = (1, a') := rfl

theorem outside_recovered (K a' a : ℕ) (ha : a ≤ K) :
    gluedRow K a' a 0 = 0 ∧ gluedRow K a' a 1 = 1 ∧
      K - gluedRow K a' a 4 = a := by
  simp [gluedRow_eq, Nat.sub_sub_self ha]

theorem inside_columns (hc' : PositiveComposition K c') :
    (∑ i, insideRow (c' i) 2) = m ∧ (∑ i, insideRow (c' i) 3) = K := by
  simp [insideRow, hc'.2]

theorem outside_columns (hm : 2 ≤ m) (hc : PositiveComposition K c) :
    (∑ i, outsideRow K (c i) 1) = m ∧
      (∑ i, outsideRow K (c i) 4) = (m - 1) * K := by
  simp [outsideRow, complement_sum hm hc]

theorem gluedRow_rootCount (K a' a : ℕ) : rootCount tree (gluedRow K a' a) = 1 := by
  simp [rootCount, children, Finset.sum_filter, Fin.sum_univ_succ]

theorem gluedRow_ancestor (K a' a : ℕ) : AncestorClosed tree (gluedRow K a' a) := by
  intro v hv hn hp
  fin_cases v <;> simp_all

theorem gluedRow_cost (K a' a : ℕ) :
    cost tree (gluedRow K a' a) fees = (a' : ℚ) + ((K - a : ℕ) : ℚ) := by
  simp [cost, fees, Fin.sum_univ_succ]

theorem gluedRow_budget_iff (a' : ℕ) (hc : PositiveComposition K c) (i : Fin m) :
    cost tree (gluedRow K a' (c i)) fees ≤ (K : ℚ) ↔ a' ≤ c i := by
  rw [gluedRow_cost, Nat.cast_sub (component_le hc i)]
  constructor
  · intro h
    have : (a' : ℚ) ≤ (c i : ℚ) := by linarith
    exact_mod_cast this
  · intro h
    have : (a' : ℚ) ≤ (c i : ℚ) := by exact_mod_cast h
    linarith

def gluedCert (K : ℕ) (c' c : Fin m → ℕ) : Certificate (Fin 5) where
  size := m
  row i := gluedRow K (c' i) (c i)
  count _ := 1

theorem gluedCert_mass (c' c : Fin m → ℕ) :
    ∑ i, (gluedCert K c' c).count i = m := by
  change (∑ _i : Fin m, (1 : ℕ)) = m
  simp

theorem gluedCert_columns (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) (v : Fin 5) :
    ∑ i, (gluedCert K c' c).count i * (gluedCert K c' c).row i v = demand m K v := by
  change (∑ i : Fin m, 1 * gluedRow K (c' i) (c i) v) = demand m K v
  simp only [one_mul]
  fin_cases v <;> simp [demand, hc'.2, complement_sum hm hc]

theorem gluedRow_bounded (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) (i : Fin m) (v : Fin 5) :
    gluedRow K (c' i) (c i) v ≤ demand m K v := by
  have hs := gluedCert_columns hm hc' hc v
  simp only [gluedCert, one_mul] at hs
  rw [← hs]
  exact Finset.single_le_sum (f := fun j : Fin m => gluedRow K (c' j) (c j) v)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

/-- All structural checks hold even for mismatched compositions. -/
theorem gluedCert_structure (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) :
    (∀ i, (gluedCert K c' c).row i tree.root = 0 ∧
      (∀ v, (gluedCert K c' c).row i v ≤ demand m K v) ∧
      rootCount tree ((gluedCert K c' c).row i) = 1 ∧
      AncestorClosed tree ((gluedCert K c' c).row i)) ∧
    (∑ i, (gluedCert K c' c).count i) = m ∧
    ∀ v, ∑ i, (gluedCert K c' c).count i * (gluedCert K c' c).row i v = demand m K v := by
  refine ⟨?_, gluedCert_mass c' c, gluedCert_columns hm hc' hc⟩
  intro i
  exact ⟨rfl, gluedRow_bounded hm hc' hc i, gluedRow_rootCount K _ _, gluedRow_ancestor K _ _⟩

/-- B0's labeled observation: validity of this specified glued certificate. -/
def GlueFeasible (K : ℕ) (c' c : Fin m → ℕ) : Prop :=
  Valid tree (demand m K) m fees (K : ℚ) (gluedCert K c' c)

theorem glueFeasible_iff_pointwise (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) : GlueFeasible K c' c ↔ ∀ i, c' i ≤ c i := by
  constructor
  · intro h i
    exact (gluedRow_budget_iff (c' i) hc i).mp ((h.1 i).2.2.2.2)
  · intro h
    refine ⟨?_, gluedCert_mass c' c, fun v _ => gluedCert_columns hm hc' hc v⟩
    intro i
    exact ⟨rfl, fun v _ => gluedRow_bounded hm hc' hc i v,
      gluedRow_rootCount K _ _, gluedRow_ancestor K _ _,
      (gluedRow_budget_iff (c' i) hc i).mpr (h i)⟩

theorem pointwise_iff_eq (hc' : PositiveComposition K c') (hc : PositiveComposition K c) :
    (∀ i, c' i ≤ c i) ↔ c' = c := by
  constructor
  · intro h
    have he : ∑ i, c' i = ∑ i, c i := hc'.2.trans hc.2.symm
    have heq := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ Finset.univ) => h i)).mp he
    exact funext (fun i => heq i (Finset.mem_univ i))
  · rintro rfl i
    exact le_rfl

theorem fiveVertex_glue_iff (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) : GlueFeasible K c' c ↔ c' = c :=
  (glueFeasible_iff_pointwise hm hc' hc).trans (pointwise_iff_eq hc' hc)

theorem fiveVertex_checkCertificate_iff (hm : 2 ≤ m) (hc' : PositiveComposition K c')
    (hc : PositiveComposition K c) :
    checkCertificate tree (demand m K) m fees (K : ℚ) (gluedCert K c' c) = true ↔ c' = c := by
  rw [checkCertificate_eq_true_iff]
  exact fiveVertex_glue_iff hm hc' hc

end UAVProof.TreeBudgetFiveVertexGlue
