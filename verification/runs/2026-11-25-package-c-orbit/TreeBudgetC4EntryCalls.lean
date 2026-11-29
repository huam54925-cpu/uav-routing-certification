import TreeBudgetC4EntryStats

/-! Exact table-builder entry counts, including calls on failed searches. -/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable

/-- In order: root direct, root sourced, all-node direct, all-node sourced. -/
abbrev EntryCallCounts := Nat × Nat × Nat × Nat

def entryCallCounts (st : EntryStats) : EntryCallCounts :=
  (st.rootDirectCalls, st.rootSourcedCalls, st.nodeDirectCalls, st.nodeSourcedCalls)

@[simp] theorem entryCallCounts_zero : entryCallCounts 0 = 0 := rfl
@[simp] theorem entryCallCounts_add (a b : EntryStats) :
    entryCallCounts (a + b) = entryCallCounts a + entryCallCounts b := rfl

@[simp] theorem collectStats_calls {α : Type*} (xs : List (α × EntryStats)) :
    entryCallCounts (collectStats xs).2 = (xs.map fun x => entryCallCounts x.2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collectStats, entryCallCounts_add, List.map_cons, List.sum_cons, ih]

@[simp] theorem joinDirectMeasured_calls (p c : HistEntries) :
    entryCallCounts (joinDirectMeasured p c).2 = 0 := rfl

@[simp] theorem joinSourcedMeasured_calls {N : Nat} (p c : SourcedHist N) :
    entryCallCounts (joinSourcedMeasured p c).2 = 0 := rfl

@[simp] theorem advanceDirectMeasured_calls (prev child : List HistEntries) :
    entryCallCounts (advanceDirectMeasured prev child).2 = 0 := by
  change entryCallCounts (collectStats
    (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)).2 + 0 = 0
  simp [List.map_flatMap, List.map_map, Function.comp_def]
  induction prev with
  | nil => rfl
  | cons p ps ih => simpa [List.flatMap_cons, List.sum_append] using ih

@[simp] theorem advanceSourcedMeasured_calls {N : Nat} (prev child : List (SourcedHist N)) :
    entryCallCounts (advanceSourcedMeasured prev child).2 = 0 := by
  change entryCallCounts (collectStats
    (prev.flatMap fun p => child.map fun c => joinSourcedMeasured p c)).2 + 0 = 0
  simp [List.map_flatMap, List.map_map, Function.comp_def]
  induction prev with
  | nil => rfl
  | cons p ps ih => simpa [List.flatMap_cons, List.sum_append] using ih

theorem foldStats_calls_zero {α β : Type*} (f : α → β → α × EntryStats)
    (h : ∀ a b, entryCallCounts (f a b).2 = 0) (xs : List β) (a : α) :
    entryCallCounts (foldStats f xs a).2 = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [foldStats, entryCallCounts_add, h, ih, add_zero]

@[simp] theorem nodeDirectMeasured_calls (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) :
    entryCallCounts (nodeDirectMeasured m d b w children).2 = 0 := by
  change 0 + entryCallCounts (foldStats advanceDirectMeasured children _).2 = 0
  rw [foldStats_calls_zero _ advanceDirectMeasured_calls, add_zero]

@[simp] theorem nodeSourcedMeasured_calls {N : Nat} (v : Fin N) (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) :
    entryCallCounts (nodeSourcedMeasured v m d b w children).2 = 0 := by
  change 0 + entryCallCounts (foldStats advanceSourcedMeasured children _).2 = 0
  rw [foldStats_calls_zero _ advanceSourcedMeasured_calls, add_zero]

private theorem sum_direct_vectors {α : Type*} (xs : List α) (f : α → Nat) :
    (xs.map fun x => ((0, 0, f x, 0) : EntryCallCounts)).sum =
      (0, 0, (xs.map f).sum, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

private theorem sum_sourced_vectors {α : Type*} (xs : List α) (f : α → Nat) :
    (xs.map fun x => ((0, 0, 0, f x) : EntryCallCounts)).sum =
      (0, 0, 0, (xs.map f).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; rfl

private theorem subtree_card_list {N : Nat} (R : RootedTree (Fin N)) (v : Fin N) :
    (subtree R v).card = 1 + ((childrenList R v).map fun u => (subtree R u).card).sum := by
  have h := sum_subtree R v (fun _ => (1 : Nat))
  simpa [childrenList_sum] using h

/-- Every direct builder visits its entire subtree once, independently of feasibility. -/
theorem orbitTableDirectCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    entryCallCounts (orbitTableDirectCounted R H s m v).2 =
      (0, 0, (subtree R v).card, 0) := by
  rw [orbitTableDirectCounted]
  simp only [entryCallCounts_add, nodeDirectMeasured_calls, add_zero, collectStats_calls,
    List.map_map, Function.comp_def]
  have hchildren :
      ((childrenList R v).attach.map fun u =>
        entryCallCounts (orbitTableDirectCounted R H s m u.val).2) =
      (childrenList R v).map fun u => ((0, 0, (subtree R u).card, 0) : EntryCallCounts) := by
    conv_rhs => rw [← List.attach_map_val]
    apply List.map_congr_left
    intro u _
    exact orbitTableDirectCounted_calls R H s m u.val
  rw [hchildren, sum_direct_vectors, subtree_card_list R v]
  rfl
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

/-- Provenance does not change the number of visited subtree vertices. -/
theorem orbitTableSourcedCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    entryCallCounts (orbitTableSourcedCounted R H s m v).2 =
      (0, 0, 0, (subtree R v).card) := by
  rw [orbitTableSourcedCounted]
  simp only [entryCallCounts_add, nodeSourcedMeasured_calls, add_zero, collectStats_calls,
    List.map_map, Function.comp_def]
  have hchildren :
      ((childrenList R v).attach.map fun u =>
        entryCallCounts (orbitTableSourcedCounted R H s m u.val).2) =
      (childrenList R v).map fun u => ((0, 0, 0, (subtree R u).card) : EntryCallCounts) := by
    conv_rhs => rw [← List.attach_map_val]
    apply List.map_congr_left
    intro u _
    exact orbitTableSourcedCounted_calls R H s m u.val
  rw [hchildren, sum_sourced_vectors, subtree_card_list R v]
  rfl
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

private theorem sum_root_direct_vectors {α : Type*} (xs : List α) (f : α → Nat) :
    (xs.map fun x => ((1, 0, f x, 0) : EntryCallCounts)).sum =
      (xs.length, 0, (xs.map f).sum, 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

private theorem sum_root_sourced_vectors {α : Type*} (xs : List α) (f : α → Nat) :
    (xs.map fun x => ((0, 1, 0, f x) : EntryCallCounts)).sum =
      (0, xs.length, 0, (xs.map f).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, Nat.add_comm]

@[simp] theorem directRootTablesCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    entryCallCounts (directRootTablesCounted R H s m).2 =
      ((childrenList R R.root).length, 0, N - 1, 0) := by
  simp only [directRootTablesCounted, collectStats_calls, List.map_map, Function.comp_def, entryCallCounts_add,
    orbitTableDirectCounted_calls]
  simp only [entryCallCounts, Prod.mk_add_mk, Nat.add_zero, Nat.zero_add]
  change ((childrenList R R.root).map fun u =>
    ((1, 0, (subtree R u).card, 0) : EntryCallCounts)).sum = _
  rw [sum_root_direct_vectors, sum_rootChildren_subtree_card]

@[simp] theorem sourcedRootTablesCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    entryCallCounts (sourcedRootTablesCounted R H s m).2 =
      (0, (childrenList R R.root).length, 0, N - 1) := by
  simp only [sourcedRootTablesCounted, collectStats_calls, List.map_map, Function.comp_def, entryCallCounts_add,
    orbitTableSourcedCounted_calls]
  simp only [entryCallCounts, Prod.mk_add_mk, Nat.add_zero, Nat.zero_add]
  change ((childrenList R R.root).map fun u =>
    ((0, 1, 0, (subtree R u).card) : EntryCallCounts)).sum = _
  rw [sum_root_sourced_vectors, sum_rootChildren_subtree_card]

@[simp] theorem assembleMeasured_calls {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    entryCallCounts (assembleMeasured R s T tables).2 = 0 := by
  unfold assembleMeasured
  cases assembleCertFromTablesCounted R s T tables <;> rfl

@[simp] theorem finishMeasured_calls {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (tables : List (Fin N × List (SourcedHist N))) (reg : BudgetRegion) :
    entryCallCounts (finishMeasured R s tables reg).2 = 0 := by
  cases reg <;> simp [finishMeasured]

/-- Single-pass counts: mismatch makes no calls; every compatible input makes one sourced pass. -/
theorem solveOrbitOptCertSinglePassCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    entryCallCounts (solveOrbitOptCertSinglePassCounted R H s m).2 =
      if ((childrenList R R.root).map H).sum = m then
        (0, (childrenList R R.root).length, 0, N - 1) else 0 := by
  unfold solveOrbitOptCertSinglePassCounted
  dsimp only
  split_ifs <;> simp

/-- Two-pass counts distinguish mismatch, deep infeasibility, and feasible regions. -/
theorem solveOrbitOptCertCounted_calls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    entryCallCounts (solveOrbitOptCertCounted R H s m).2 =
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => ((childrenList R R.root).length, 0, N - 1, 0)
        | _ => ((childrenList R R.root).length, (childrenList R R.root).length, N - 1, N - 1)
      else 0 := by
  unfold solveOrbitOptCertCounted
  dsimp only
  split_ifs with hm
  · have hreg : (directRootTablesCounted R H s m).1.foldl
        (fun z xs => interRegion z (branchRegion xs)) .allQ = orbitRegion R H s m := by
      simp [orbitRegion, hm, List.foldl_map]
    simp only [hreg]
    cases orbitRegion R H s m <;> simp
  · rfl

#print axioms orbitTableDirectCounted_calls
#print axioms orbitTableSourcedCounted_calls
#print axioms directRootTablesCounted_calls
#print axioms sourcedRootTablesCounted_calls
#print axioms solveOrbitOptCertSinglePassCounted_calls
#print axioms solveOrbitOptCertCounted_calls
end UAVProof.TreeBudgetOrbitPrototype
