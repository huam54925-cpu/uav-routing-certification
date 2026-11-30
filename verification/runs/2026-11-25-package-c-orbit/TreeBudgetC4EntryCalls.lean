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
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> rfl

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


/-!
Round 19: equality of the fourteen common forward counters.
This module only adds observations and proofs; the measured executors are unchanged.
All statements concern the actual counted executions, including work before failure.
-/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable
set_option autoImplicit false

/-- Exactly the fields selected by `check_c4_forward.py`. -/
inductive ForwardField where
  | seedsRaw | seedsUnique | pairCalls | tableCalls | tableBranches
  | rowEnumStarts | rowCalls | rowBranches | tablesEmitted
  | rawA | pairUniqueB | prefixUniqueD | canonComps | dedupProbes
  deriving DecidableEq, Repr

def forwardCounts (st : EntryStats) : ForwardField → Nat
  | .seedsRaw => st.seedsRaw
  | .seedsUnique => st.seedsUnique
  | .pairCalls => st.enumeration.pairCalls
  | .tableCalls => st.enumeration.tableCalls
  | .tableBranches => st.enumeration.tableBranches
  | .rowEnumStarts => st.enumeration.rowEnumStarts
  | .rowCalls => st.enumeration.rowCalls
  | .rowBranches => st.enumeration.rowBranches
  | .tablesEmitted => st.enumeration.tablesEmitted
  | .rawA => st.rawA
  | .pairUniqueB => st.pairUniqueB
  | .prefixUniqueD => st.prefixUniqueD
  | .canonComps => st.canonComps
  | .dedupProbes => st.dedupProbes

@[simp] theorem forwardCounts_zero : forwardCounts 0 = 0 := by
  funext f; cases f <;> rfl

@[simp] theorem forwardCounts_add (a b : EntryStats) :
    forwardCounts (a + b) = forwardCounts a + forwardCounts b := by
  funext f; cases f <;> rfl

/-- Observe ordered data and forward work, forgetting provenance-only work. -/
def forwardView {α β : Type*} (f : α → β) (run : α × EntryStats) :
    β × (ForwardField → Nat) := (f run.1, forwardCounts run.2)

theorem collectStats_forward {α : Type*} (xs : List (α × EntryStats)) :
    forwardCounts (collectStats xs).2 = (xs.map fun x => forwardCounts x.2).sum := by
  induction xs with
  | nil => exact forwardCounts_zero
  | cons x xs ih => simp only [collectStats, forwardCounts_add, List.map_cons, List.sum_cons, ih]

theorem collectStats_forward_congr {α β : Type*} (f : α → β)
    (xs : List (α × EntryStats)) (ys : List (β × EntryStats))
    (h : xs.map (forwardView f) = ys.map (forwardView id)) :
    forwardView (List.map f) (collectStats xs) = forwardView id (collectStats ys) := by
  apply Prod.ext
  · have hh := congrArg (List.map Prod.fst) h
    simpa only [List.map_map, forwardView, collectStats_fst, Function.comp_def, id_eq] using hh
  · have hh := congrArg (fun zs => (zs.map Prod.snd).sum) h
    simpa only [List.map_map, forwardView, collectStats_forward, Function.comp_def] using hh

theorem dedupSourcedCounted_map_hist {N : Nat} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).1.map SourcedHist.hist =
      (dedupHistCounted (xs.map SourcedHist.hist)).1 :=
  (dedupByCountedKey_map SourcedHist.hist canonCounted xs).1

theorem dedupSourcedCounted_length {N : Nat} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).1.length = (dedupHistCounted (xs.map SourcedHist.hist)).1.length := by
  simpa only [List.length_map] using congrArg List.length (dedupSourcedCounted_map_hist xs)

/-- Single candidate pair: both layers see the same table list, keys and comparisons. -/
theorem joinSourcedMeasured_forward {N : Nat} (p c : SourcedHist N) :
    forwardView (List.map SourcedHist.hist) (joinSourcedMeasured p c) =
      forwardView id (joinDirectMeasured p.hist c.hist) := by
  apply Prod.ext
  · simpa only [forwardView, joinSourcedMeasured_fst, joinDirectMeasured_fst, id_eq] using
      histJoinSourced_map_hist p c
  · unfold forwardView joinSourcedMeasured joinDirectMeasured
    dsimp only
    simp only [(Round22.dedupSourcedEntries_old _).1, (Round22.dedupSourcedEntries_old _).2.1,
      (Round22.dedupSourcedEntries_old _).2.2, (Round22.dedupHistEntries_old _).1,
      (Round22.dedupHistEntries_old _).2.1, (Round22.dedupHistEntries_old _).2.2]
    rw [dedupSourcedCounted_length, dedupSourcedCounted_snd_eq_hist]
    simp only [List.map_map, Function.comp_def]
    funext f
    cases f <;> simp [forwardCounts]

/-- One child-prefix step includes inner and outer stable deduplication. -/
theorem advanceSourcedMeasured_forward {N : Nat} (prev child : List (SourcedHist N)) :
    forwardView (List.map SourcedHist.hist) (advanceSourcedMeasured prev child) =
      forwardView id (advanceDirectMeasured (prev.map SourcedHist.hist) (child.map SourcedHist.hist)) := by
  let ps := prev.flatMap fun p => child.map fun c => joinSourcedMeasured p c
  let pd := (prev.map SourcedHist.hist).flatMap fun p =>
    (child.map SourcedHist.hist).map fun c => joinDirectMeasured p c
  have hp : ps.map (forwardView (List.map SourcedHist.hist)) = pd.map (forwardView id) := by
    simp only [ps, pd, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
      joinSourcedMeasured_forward]
  have hc := collectStats_forward_congr (List.map SourcedHist.hist) ps pd hp
  have hflat : (collectStats ps).1.flatten.map SourcedHist.hist = (collectStats pd).1.flatten := by
    have hh := congrArg (fun x => x.1.flatten) hc
    simpa only [forwardView, List.flatten_eq_flatMap, List.flatMap_map, List.map_flatMap,
      Function.comp_def, id_eq] using hh
  have hd := dedupSourcedCounted_snd_eq_hist (collectStats ps).1.flatten
  rw [hflat] at hd
  have hl := dedupSourcedCounted_length (collectStats ps).1.flatten
  rw [hflat] at hl
  apply Prod.ext
  · simpa only [forwardView, advanceSourcedMeasured_fst, advanceDirectMeasured_fst, id_eq] using
      advanceSourced_map_hist prev child
  · change forwardCounts ((collectStats ps).2 + _) = forwardCounts ((collectStats pd).2 + _)
    rw [forwardCounts_add, forwardCounts_add]
    have hs := congrArg Prod.snd hc
    change forwardCounts (collectStats ps).2 = forwardCounts (collectStats pd).2 at hs
    rw [hs]
    congr 1
    funext f
    cases f <;> simp only [forwardCounts, (Round22.dedupSourcedEntries_old _).1,
      (Round22.dedupSourcedEntries_old _).2.1, (Round22.dedupSourcedEntries_old _).2.2,
      (Round22.dedupHistEntries_old _).1, (Round22.dedupHistEntries_old _).2.1,
      (Round22.dedupHistEntries_old _).2.2] <;> first
      | rfl
      | exact hl
      | exact congrArg Prod.snd hd
      | exact congrArg (fun x => x.1.wholeKeyProbes) hd

/-- Arbitrary prefix length, including an empty child table or empty prefix. -/
theorem foldStats_forward {N : Nat} (children : List (List (SourcedHist N)))
    (seeds : List (SourcedHist N)) :
    forwardView (List.map SourcedHist.hist) (foldStats advanceSourcedMeasured children seeds) =
      forwardView id (foldStats advanceDirectMeasured (children.map (List.map SourcedHist.hist))
        (seeds.map SourcedHist.hist)) := by
  induction children generalizing seeds with
  | nil => rfl
  | cons child rest ih =>
    have hs := advanceSourcedMeasured_forward seeds child
    have hv := congrArg Prod.fst hs
    have hw := congrArg Prod.snd hs
    change (advanceSourcedMeasured seeds child).1.map SourcedHist.hist =
      (advanceDirectMeasured (seeds.map SourcedHist.hist) (child.map SourcedHist.hist)).1 at hv
    have hr := ih (advanceSourcedMeasured seeds child).1
    simp only [forwardView] at hs hw hr
    rw [hv] at hr
    apply Prod.ext
    · have hh := congrArg Prod.fst hr
      exact hh
    · simpa only [forwardView, foldStats, List.map_cons, forwardCounts_add] using
        congrArg₂ (· + ·) hw (congrArg Prod.snd hr)

/-- Node seeds and all child-prefix transitions have equal forward work. -/
theorem nodeSourcedMeasured_forward {N : Nat} (v : Fin N) (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) :
    forwardView (List.map SourcedHist.hist) (nodeSourcedMeasured v m d b w children) =
      forwardView id (nodeDirectMeasured m d b w (children.map (List.map SourcedHist.hist))) := by
  let raw := (directTopDists m d b).map fun dist =>
    (⟨distToHistEntries w dist, .seed v dist⟩ : SourcedHist N)
  have hs := dedupSourcedCounted_map_hist raw
  have hd := dedupSourcedCounted_snd_eq_hist raw
  have hl := dedupSourcedCounted_length raw
  have hr := foldStats_forward children (dedupSourcedCounted raw).1
  change ((foldStats advanceSourcedMeasured children (dedupSourcedCounted raw).1).1.map _,
    forwardCounts (foldStats advanceSourcedMeasured children (dedupSourcedCounted raw).1).2) = _ at hr
  simp only [forwardView, id_eq] at hr
  rw [hs] at hr
  simp only [raw, List.map_map, Function.comp_def] at hs hd hl hr
  have hdata := congrArg Prod.fst hr
  have hstats := congrArg Prod.snd hr
  dsimp only at hdata hstats
  apply Prod.ext
  · unfold forwardView nodeSourcedMeasured nodeDirectMeasured
    dsimp only
    simp only [directTopDistsCounted_fst, (Round22.dedupSourcedEntries_old _).1,
      (Round22.dedupHistEntries_old _).1, id_eq]
    exact hdata
  · unfold forwardView nodeSourcedMeasured nodeDirectMeasured
    dsimp only
    simp only [directTopDistsCounted_fst, (Round22.dedupSourcedEntries_old _).1,
      (Round22.dedupSourcedEntries_old _).2.1, (Round22.dedupSourcedEntries_old _).2.2,
      (Round22.dedupHistEntries_old _).1, (Round22.dedupHistEntries_old _).2.1,
      (Round22.dedupHistEntries_old _).2.2]
    rw [forwardCounts_add, forwardCounts_add, hstats]
    congr 1
    funext f
    cases f <;> simp only [forwardCounts, List.length_map] <;> first
      | rfl
      | exact hl
      | exact congrArg Prod.snd hd
      | exact congrArg (fun x => x.1.wholeKeyProbes) hd

theorem orbitTableSourcedCounted_forward {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    forwardView (List.map SourcedHist.hist) (orbitTableSourcedCounted R H s m v) =
      forwardView id (orbitTableDirectCounted R H s m v) := by
  let cs := (childrenList R v).attach.map fun u => orbitTableSourcedCounted R H s m u.val
  let cd := (childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val
  have hc := collectStats_forward_congr (List.map SourcedHist.hist) cs cd (by
    simp only [cs, cd, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro u _
    exact orbitTableSourcedCounted_forward R H s m u.val)
  have hv := congrArg Prod.fst hc
  change (collectStats cs).1.map (List.map SourcedHist.hist) = (collectStats cd).1 at hv
  have hn := nodeSourcedMeasured_forward v m (H v) (decide (R.parent v = R.root))
    (linearWeight R s v) (collectStats cs).1
  simp only [forwardView, id_eq] at hn
  rw [hv] at hn
  have hdata := congrArg Prod.fst hn
  have hstats := congrArg Prod.snd hn
  dsimp only at hdata hstats
  rw [orbitTableSourcedCounted, orbitTableDirectCounted]
  apply Prod.ext
  · exact hdata
  · change forwardCounts (_ + (collectStats cs).2 + _) =
      forwardCounts (_ + (collectStats cd).2 + _)
    simp only [forwardCounts_add]
    rw [show forwardCounts (collectStats cs).2 = forwardCounts (collectStats cd).2 from
      congrArg Prod.snd hc, hstats]
    congr 2
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

/-- Replaying or assembling a certificate does not add any of these fourteen fields. -/
@[simp] theorem assembleMeasured_forward {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    forwardCounts (assembleMeasured R s T tables).2 = 0 := by
  unfold assembleMeasured
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> funext f <;> cases f <;> rfl

@[simp] theorem finishMeasured_forward {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (tables : List (Fin N × List (SourcedHist N))) (reg : BudgetRegion) :
    forwardCounts (finishMeasured R s tables reg).2 = 0 := by
  cases reg <;> simp [finishMeasured]

/-- A complete root-child forest preserves both ordered tables and forward work. -/
theorem sourcedRootTablesCounted_forward {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    forwardView (List.map fun ut => ut.2.map SourcedHist.hist)
        (sourcedRootTablesCounted R H s m) =
      forwardView id (directRootTablesCounted R H s m) := by
  apply collectStats_forward_congr
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro u _
  have h := orbitTableSourcedCounted_forward R H s m u
  have hd := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  dsimp only [forwardView] at hd hs ⊢
  apply Prod.ext
  · exact hd
  · change forwardCounts (_ + _) = forwardCounts (_ + _)
    rw [forwardCounts_add, forwardCounts_add, hs]
    rfl

/-- The shared cost of exactly one complete forward pass. -/
def forwardPassCounts {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) : ForwardField → Nat :=
  forwardCounts (directRootTablesCounted R H s m).2

theorem solveOrbitOptCertSinglePassCounted_forward {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    forwardCounts (solveOrbitOptCertSinglePassCounted R H s m).2 =
      if ((childrenList R R.root).map H).sum = m then forwardPassCounts R H s m else 0 := by
  have hs := congrArg Prod.snd (sourcedRootTablesCounted_forward R H s m)
  change forwardCounts (sourcedRootTablesCounted R H s m).2 = forwardPassCounts R H s m at hs
  unfold solveOrbitOptCertSinglePassCounted
  dsimp only
  split_ifs <;> simp only [forwardCounts_add, finishMeasured_forward, add_zero,
    hs, forwardCounts_zero]

theorem solveOrbitOptCertCounted_forward {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    forwardCounts (solveOrbitOptCertCounted R H s m).2 =
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => forwardPassCounts R H s m
        | .allQ | .lower _ => forwardPassCounts R H s m + forwardPassCounts R H s m
      else 0 := by
  have hs := congrArg Prod.snd (sourcedRootTablesCounted_forward R H s m)
  change forwardCounts (sourcedRootTablesCounted R H s m).2 = forwardPassCounts R H s m at hs
  unfold solveOrbitOptCertCounted orbitRegion
  dsimp only
  split_ifs with hm
  · simp only [directRootTablesCounted_fst, List.foldl_map]
    generalize (childrenList R R.root).foldl
      (fun z u => interRegion z (branchRegion (orbitTableDirect R H s m u))) .allQ = reg
    cases reg <;> simp only [forwardCounts_add, finishMeasured_forward, add_zero, hs,
      forwardPassCounts]
  · exact forwardCounts_zero

/-- Root mass mismatch: every common field is zero in both actual executions. -/
theorem forward_mass_mismatch {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat)
    (hm : ((childrenList R R.root).map H).sum ≠ m) (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted R H s m).2 f = 0 ∧
      forwardCounts (solveOrbitOptCertSinglePassCounted R H s m).2 f = 0 := by
  simp only [solveOrbitOptCertCounted_forward, solveOrbitOptCertSinglePassCounted_forward,
    if_neg hm, Pi.zero_apply, and_self]

/-- Compatible but infeasible: the failed searches retain identical forward work. -/
theorem forward_infeasible_equal {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat)
    (hm : ((childrenList R R.root).map H).sum = m)
    (hr : orbitRegion R H s m = .emptyQ) (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted R H s m).2 f =
      forwardCounts (solveOrbitOptCertSinglePassCounted R H s m).2 f := by
  rw [solveOrbitOptCertCounted_forward, solveOrbitOptCertSinglePassCounted_forward,
    if_pos hm, if_pos hm, hr]

/-- Feasible (`allQ` or `lower q`): each two-pass field is exactly twice the one-pass field. -/
theorem forward_feasible_double {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat)
    (hm : ((childrenList R R.root).map H).sum = m)
    (hr : orbitRegion R H s m ≠ .emptyQ) (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted R H s m).2 f =
      2 * forwardCounts (solveOrbitOptCertSinglePassCounted R H s m).2 f := by
  rw [solveOrbitOptCertCounted_forward, solveOrbitOptCertSinglePassCounted_forward,
    if_pos hm, if_pos hm]
  cases he : orbitRegion R H s m with
  | emptyQ => exact (hr he).elim
  | allQ => simp only [Pi.add_apply, two_mul]
  | lower q => simp only [Pi.add_apply, two_mul]

/-- No root children means no forward work, even for the feasible empty certificate. -/
theorem forward_no_children {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat)
    (hc : childrenList R R.root = []) :
    forwardCounts (solveOrbitOptCertCounted R H s m).2 = 0 ∧
      forwardCounts (solveOrbitOptCertSinglePassCounted R H s m).2 = 0 := by
  have hp : forwardPassCounts R H s m = 0 := by
    simp [forwardPassCounts, directRootTablesCounted, hc, collectStats]
  rw [solveOrbitOptCertCounted_forward, solveOrbitOptCertSinglePassCounted_forward]
  cases orbitRegion R H s m <;> simp [hp]

namespace ForwardRegressions
open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

theorem empty_root :
    orbitRegion depotOnly ![0] ![0] 0 = .allQ ∧
      forwardCounts (solveOrbitOptCertCounted depotOnly ![0] ![0] 0).2 = 0 ∧
      forwardCounts (solveOrbitOptCertSinglePassCounted depotOnly ![0] ![0] 0).2 = 0 := by
  exact ⟨by decide +kernel, forward_no_children _ _ _ _ (by decide +kernel)⟩

theorem mismatch (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 3).2 f = 0 ∧
      forwardCounts (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 3).2 f = 0 :=
  forward_mass_mismatch _ _ _ _ (by decide +kernel) f

/-- The unsuccessful forbidden-cell branch still performs the `n = 0` recursive call. -/
theorem forbidden_pair :
    let p : SourcedHist 1 := ⟨exForb_p, .seed 0 [(0, 1)]⟩
    let c : SourcedHist 1 := ⟨exForb_c, .seed 0 [(1, 1)]⟩
    let st := (joinSourcedMeasured p c).2
    forwardView (List.map SourcedHist.hist) (joinSourcedMeasured p c) =
      forwardView id (joinDirectMeasured p.hist c.hist) ∧
    st.enumeration.tableCalls = 1 ∧ st.enumeration.rowCalls = 2 ∧
      st.enumeration.rowBranches = 1 ∧ st.enumeration.tablesEmitted = 0 := by
  refine ⟨joinSourcedMeasured_forward _ _, ?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem collision_pair :
    let p : SourcedHist 1 := ⟨joinCollisionM3Left, .seed 0 []⟩
    let c : SourcedHist 1 := ⟨joinCollisionM3Right, .seed 0 []⟩
    let run := advanceSourcedMeasured [p] [c]
    forwardView (List.map SourcedHist.hist) run =
      forwardView id (advanceDirectMeasured [p.hist] [c.hist]) ∧
      run.2.rawA = 6 ∧ run.2.pairUniqueB = 5 ∧ run.2.prefixUniqueD = 5 := by
  refine ⟨advanceSourcedMeasured_forward _ _, ?_⟩
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- An ancestor of demand zero fails below a mass-compatible root, after positive work. -/
theorem deep_failure_work :
    orbitRegion pathFour ![0,1,0,1] ![0,0,0,1] 1 = .emptyQ ∧
      0 < forwardCounts (solveOrbitOptCertSinglePassCounted pathFour
        ![0,1,0,1] ![0,0,0,1] 1).2 .rowCalls := by
  decide +kernel

theorem deep_failure_equal (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2 f =
      forwardCounts (solveOrbitOptCertSinglePassCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2 f :=
  forward_infeasible_equal _ _ _ _ (by decide +kernel) deep_failure_work.1 f

theorem feasible_negative_budget (f : ForwardField) :
    forwardCounts (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 2).2 f =
      2 * forwardCounts (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 2).2 f :=
  forward_feasible_double _ _ _ _ (by decide +kernel) (by decide +kernel) f

end ForwardRegressions

#print axioms forwardCounts_zero
#print axioms forwardCounts_add
#print axioms collectStats_forward
#print axioms collectStats_forward_congr
#print axioms dedupSourcedCounted_map_hist
#print axioms dedupSourcedCounted_length
#print axioms assembleMeasured_forward
#print axioms finishMeasured_forward
#print axioms joinSourcedMeasured_forward
#print axioms advanceSourcedMeasured_forward
#print axioms foldStats_forward
#print axioms nodeSourcedMeasured_forward
#print axioms orbitTableSourcedCounted_forward
#print axioms sourcedRootTablesCounted_forward
#print axioms solveOrbitOptCertSinglePassCounted_forward
#print axioms solveOrbitOptCertCounted_forward
#print axioms forward_mass_mismatch
#print axioms forward_infeasible_equal
#print axioms forward_feasible_double
#print axioms forward_no_children
#print axioms ForwardRegressions.empty_root
#print axioms ForwardRegressions.mismatch
#print axioms ForwardRegressions.forbidden_pair
#print axioms ForwardRegressions.collision_pair
#print axioms ForwardRegressions.deep_failure_work
#print axioms ForwardRegressions.deep_failure_equal
#print axioms ForwardRegressions.feasible_negative_budget
end UAVProof.TreeBudgetOrbitPrototype


/-! Round 20: bounds count recursive invocations, including unsuccessful leaves.
Axis lengths below include zero-capacity axes. No runtime code is changed. -/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable
set_option autoImplicit false

/-- Number of vertices in the first `depth` levels of a full `branch`-ary tree. -/
def searchLevels (branch : Nat) : Nat → Nat
  | 0 => 0
  | depth + 1 => 1 + branch * searchLevels branch depth

theorem searchLevels_step (q n : Nat) :
    searchLevels q (n + 1) = searchLevels q n + q ^ n := by
  induction n with
  | zero => simp [searchLevels]
  | succ n ih =>
    change 1 + q * searchLevels q (n + 1) = (1 + q * searchLevels q n) + q ^ (n + 1)
    rw [ih, pow_succ]
    ring

theorem searchLevels_eq_sum (q n : Nat) :
    searchLevels q n = ((List.range n).map fun i => q ^ i).sum := by
  induction n with
  | zero => rfl
  | succ n ih => simp [searchLevels_step, List.range_succ, ih]

theorem searchLevels_mono (q : Nat) : Monotone (searchLevels q) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [searchLevels_step]
  omega

theorem sum_map_le_length_mul {α : Type*} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- One row search has at most `(M+1)^b` successful leaves and a full search-tree
bound on calls. No compatibility or total-capacity assumption is needed. -/
theorem rowChoices_search_bounds (M r : Nat) (cs : List (Bool × Nat)) (hr : r ≤ M) :
    (rowChoices r cs).length ≤ (M + 1) ^ cs.length ∧
      rowSearchCalls r cs ≤ searchLevels (M + 1) (cs.length + 1) := by
  induction cs generalizing r with
  | nil =>
    simp only [rowChoices, rowSearchCalls, List.length_nil, pow_zero, searchLevels,
      Nat.mul_zero, Nat.add_zero]
    split_ifs <;> simp
  | cons p cs ih =>
    rcases p with ⟨ok, cap⟩
    let hi := if ok then min r cap else 0
    have hhi : hi ≤ M := by dsimp [hi]; split <;> omega
    have hl := sum_map_le_length_mul (List.range (hi + 1))
      (fun n => (rowChoices (r - n) cs).length) ((M + 1) ^ cs.length)
      (fun n _ => (ih (r - n) (by omega)).1)
    have hc := sum_map_le_length_mul (List.range (hi + 1))
      (fun n => rowSearchCalls (r - n) cs) (searchLevels (M + 1) (cs.length + 1))
      (fun n _ => (ih (r - n) (by omega)).2)
    simp only [List.length_range] at hl hc
    constructor
    · simp only [rowChoices, List.length_flatMap, List.length_map, List.length_cons]
      change ((List.range (hi + 1)).map fun n => (rowChoices (r - n) cs).length).sum ≤ _
      calc
        _ ≤ (hi + 1) * (M + 1) ^ cs.length := hl
        _ ≤ (M + 1) * (M + 1) ^ cs.length := Nat.mul_le_mul_right _ (by omega)
        _ = (M + 1) ^ (cs.length + 1) := by rw [pow_succ, Nat.mul_comm]
    · change 1 + ((List.range (hi + 1)).map fun n => rowSearchCalls (r - n) cs).sum ≤
        1 + (M + 1) * searchLevels (M + 1) (cs.length + 1)
      exact Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_right _ (by omega))) 1

theorem rowChoicesCounted_search_bounds (M r b : Nat) (cs : List (Bool × Nat))
    (hr : r ≤ M) (hb : cs.length ≤ b) :
    (rowChoicesCounted r cs).1.length ≤ (M + 1) ^ b ∧
      (rowChoicesCounted r cs).2.1 ≤ searchLevels (M + 1) (b + 1) := by
  rw [rowChoicesCounted_fst, rowChoicesCounted_calls]
  have h := rowChoices_search_bounds M r cs hr
  exact ⟨h.1.trans (pow_le_pow_right' (by omega) hb),
    h.2.trans (searchLevels_mono _ (by omega))⟩

/-- `a` counts all row axes, `b` all column axes, and `M` bounds each row demand.
The first bound counts table-recursion entries; the second counts row-recursion entries. -/
def tableSearchBound (M a b : Nat) : Nat := searchLevels ((M + 1) ^ b) (a + 1)
def rowSearchBound (M a b : Nat) : Nat :=
  searchLevels (M + 1) (b + 1) * searchLevels ((M + 1) ^ b) a

theorem tableChoicesCountedAux_search_bounds {J : Type*} (K : J → J → Bool)
    (bs : List J) (M : Nat) (rows : List (J × Nat)) (caps : List Nat)
    (hm : ∀ x ∈ rows, x.2 ≤ M) :
    (tableChoicesCountedAux K bs rows caps).2.tableCalls ≤ tableSearchBound M rows.length bs.length ∧
    (tableChoicesCountedAux K bs rows caps).2.rowCalls ≤ rowSearchBound M rows.length bs.length := by
  induction rows generalizing caps with
  | nil =>
    simp only [tableChoicesCountedAux]
    split <;> simp [tableSearchBound, rowSearchBound, searchLevels]
  | cons x rows ih =>
    rcases x with ⟨a, r⟩
    let cs := bs.zipWith (fun b c => (K a b, c)) caps
    let out := (rowChoicesCounted r cs).1
    have hb : cs.length ≤ bs.length := by simp [cs, List.length_zipWith]
    have hrow := rowChoicesCounted_search_bounds M r bs.length cs (hm (a, r) (by simp)) hb
    have ht := fun row => (ih (caps.zipWith (· - ·) row)
      (fun x hx => hm x (by simp [hx]))).1
    have hr := fun row => (ih (caps.zipWith (· - ·) row)
      (fun x hx => hm x (by simp [hx]))).2
    have hts := sum_map_le_length_mul out
      (fun row => (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableCalls)
      (tableSearchBound M rows.length bs.length) (fun row _ => ht row)
    have hrs := sum_map_le_length_mul out
      (fun row => (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowCalls)
      (rowSearchBound M rows.length bs.length) (fun row _ => hr row)
    have ht' := hts.trans (Nat.mul_le_mul_right _ hrow.1)
    have hr' := hrs.trans (Nat.mul_le_mul_right _ hrow.1)
    simp only [tableChoicesCountedAux, List.map_map]
    constructor
    · change 1 + (out.map fun row =>
        (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableCalls).sum ≤ _
      exact Nat.add_le_add_left ht' 1
    · change (rowChoicesCounted r cs).2.1 + (out.map fun row =>
        (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowCalls).sum ≤ _
      calc
        _ ≤ searchLevels (M + 1) (bs.length + 1) +
            (M + 1) ^ bs.length * rowSearchBound M rows.length bs.length :=
          Nat.add_le_add hrow.2 hr'
        _ = rowSearchBound M (rows.length + 1) bs.length := by
          simp only [rowSearchBound, searchLevels]
          ring

theorem tableChoicesCounted_search_bounds {J : Type*} (K : J → J → Bool)
    (bs : List J) (M : Nat) (rows : List (J × Nat)) (caps : List Nat)
    (hm : ∀ x ∈ rows, x.2 ≤ M) :
    (tableChoicesCounted K bs rows caps).2.tableCalls ≤ tableSearchBound M rows.length bs.length ∧
    (tableChoicesCounted K bs rows caps).2.rowCalls ≤ rowSearchBound M rows.length bs.length :=
  tableChoicesCountedAux_search_bounds K bs M rows caps hm

theorem histJoinTablesCounted_search_bounds (p c : HistEntries) :
    (histJoinTablesCounted p c).2.tableCalls ≤
        tableSearchBound (p.map Prod.snd).sum p.length c.length ∧
      (histJoinTablesCounted p c).2.rowCalls ≤
        rowSearchBound (p.map Prod.snd).sum p.length c.length := by
  have h := tableChoicesCounted_search_bounds K_in_bool (c.map Prod.fst)
    (p.map Prod.snd).sum p (c.map Prod.snd)
    (fun x hx => List.single_le_sum (fun _ _ => Nat.zero_le _) x.2 (List.mem_map.mpr ⟨x, hx, rfl⟩))
  simpa only [histJoinTablesCounted, List.length_map] using h

/-- These units are function entries, not emitted tables, machine instructions or seconds. -/
inductive SearchCall where
  | table | row
  deriving DecidableEq, Repr

def searchField : SearchCall → ForwardField
  | .table => .tableCalls
  | .row => .rowCalls

def searchCalls (st : EntryStats) (k : SearchCall) : Nat := forwardCounts st (searchField k)

@[simp] theorem searchCalls_zero (k : SearchCall) : searchCalls 0 k = 0 := by
  cases k <;> rfl

@[simp] theorem searchCalls_add (a b : EntryStats) (k : SearchCall) :
    searchCalls (a + b) k = searchCalls a k + searchCalls b k := by
  cases k <;> rfl

theorem collectStats_searchCalls {α : Type*} (xs : List (α × EntryStats)) (k : SearchCall) :
    searchCalls (collectStats xs).2 k = (xs.map fun x => searchCalls x.2 k).sum := by
  induction xs with
  | nil => exact searchCalls_zero k
  | cons x xs ih => simp only [collectStats, searchCalls_add, List.map_cons, List.sum_cons, ih]

/-- Per-pair parameters use the actual incoming histograms, including zero axes. -/
def pairSearchBudget (p c : HistEntries) : SearchCall → Nat
  | .table => tableSearchBound (p.map Prod.snd).sum p.length c.length
  | .row => rowSearchBound (p.map Prod.snd).sum p.length c.length

theorem joinDirectMeasured_search_bound (p c : HistEntries) (k : SearchCall) :
    searchCalls (joinDirectMeasured p c).2 k ≤ pairSearchBudget p c k := by
  cases k
  · exact (histJoinTablesCounted_search_bounds p c).1
  · exact (histJoinTablesCounted_search_bounds p c).2

/-- Sum over precisely the candidate pairs at this child prefix. -/
def prefixSearchBudget (prev child : List HistEntries) (k : SearchCall) : Nat :=
  (prev.flatMap fun p => child.map fun c => pairSearchBudget p c k).sum

theorem advanceDirectMeasured_search_bound (prev child : List HistEntries) (k : SearchCall) :
    searchCalls (advanceDirectMeasured prev child).2 k ≤ prefixSearchBudget prev child k := by
  have hzero : ∀ (n a b kp : Nat), searchCalls
      { prefixUniqueD := n, canonComps := a, dedupProbes := b, keyEntryPairs := kp } k = 0 := by
    intro n a b kp; cases k <;> rfl
  unfold advanceDirectMeasured
  dsimp only
  rw [searchCalls_add, hzero, Nat.add_zero, collectStats_searchCalls]
  simp only [prefixSearchBudget, List.map_flatMap, List.map_map, Function.comp_def]
  induction prev with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.sum_append]
    exact Nat.add_le_add
      (sum_map_le_sum_map child _ _ (fun c _ => joinDirectMeasured_search_bound p c k)) ih

/-- The next prefix uses the actual stable-deduplicated histogram list. -/
def foldSearchBudget : List (List HistEntries) → List HistEntries → SearchCall → Nat
  | [], _, _ => 0
  | child :: rest, prev, k =>
    prefixSearchBudget prev child k + foldSearchBudget rest (advanceExecDedup prev child) k

theorem foldStats_search_bound (children : List (List HistEntries)) (prev : List HistEntries)
    (k : SearchCall) :
    searchCalls (foldStats advanceDirectMeasured children prev).2 k ≤
      foldSearchBudget children prev k := by
  induction children generalizing prev with
  | nil => simp only [foldStats, searchCalls_zero, foldSearchBudget, Nat.le_refl]
  | cons child rest ih =>
    change searchCalls ((advanceDirectMeasured prev child).2 +
      (foldStats advanceDirectMeasured rest (advanceDirectMeasured prev child).1).2) k ≤ _
    rw [searchCalls_add]
    apply Nat.add_le_add (advanceDirectMeasured_search_bound prev child k)
    simpa only [advanceDirectMeasured_fst] using ih (advanceDirectMeasured prev child).1

def nodeSearchBudget (m d : Nat) (b : Bool) (w : ℚ) (children : List (List HistEntries))
    (k : SearchCall) : Nat :=
  foldSearchBudget children (dedupByKey canon ((directTopDists m d b).map (distToHistEntries w))) k

theorem nodeDirectMeasured_search_bound (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) (k : SearchCall) :
    searchCalls (nodeDirectMeasured m d b w children).2 k ≤ nodeSearchBudget m d b w children k := by
  have h := foldStats_search_bound children
    (dedupHistCounted ((directTopDists m d b).map (distToHistEntries w))).1 k
  rw [dedupHistCounted_fst] at h
  have hzero : ∀ (sc n u a p kp : Nat), searchCalls
      { seedAuxCalls := sc, seedsRaw := n, seedsUnique := u, canonComps := a,
        dedupProbes := p, keyEntryPairs := kp } k = 0 := by
    intro sc n u a p kp; cases k <;> rfl
  unfold nodeDirectMeasured
  dsimp only
  simp only [directTopDistsCounted_fst, (Round22.dedupHistEntries_old _).1]
  rw [searchCalls_add, hzero, Nat.zero_add, dedupHistCounted_fst]
  exact h

/-- Sum node-prefix budgets over the actual forward computation, not selected replay sources. -/
def orbitSearchBudget {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (v : Fin N) (k : SearchCall) : Nat :=
  ((childrenList R v).attach.map fun u => orbitSearchBudget R H s m u.val k).sum +
    nodeSearchBudget m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
      ((childrenList R v).map (orbitTableDirect R H s m)) k
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem orbitTableDirectCounted_search_bound {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) (k : SearchCall) :
    searchCalls (orbitTableDirectCounted R H s m v).2 k ≤ orbitSearchBudget R H s m v k := by
  rw [orbitTableDirectCounted, orbitSearchBudget]
  have hzero : searchCalls { nodeDirectCalls := 1 } k = 0 := by cases k <;> rfl
  simp only [searchCalls_add, hzero, Nat.zero_add]
  apply Nat.add_le_add
  · rw [collectStats_searchCalls]
    simp only [List.map_map, Function.comp_def]
    apply sum_map_le_sum_map
    intro u _
    exact orbitTableDirectCounted_search_bound R H s m u.val k
  · have h := nodeDirectMeasured_search_bound m (H v) (decide (R.parent v = R.root))
      (linearWeight R s v)
      (collectStats ((childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val)).1 k
    simp only [collectStats_fst, List.map_map, List.attach_map_val] at h ⊢
    simpa only [Function.comp_def, orbitTableDirectCounted_fst] using h
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem orbitTableSourcedCounted_search_bound {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) (k : SearchCall) :
    searchCalls (orbitTableSourcedCounted R H s m v).2 k ≤ orbitSearchBudget R H s m v k := by
  have h := congrArg Prod.snd (orbitTableSourcedCounted_forward R H s m v)
  change forwardCounts (orbitTableSourcedCounted R H s m v).2 =
    forwardCounts (orbitTableDirectCounted R H s m v).2 at h
  unfold searchCalls
  rw [h]
  exact orbitTableDirectCounted_search_bound R H s m v k

def rootSearchBudget {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (k : SearchCall) : Nat :=
  ((childrenList R R.root).map fun u => orbitSearchBudget R H s m u k).sum

theorem directRootTablesCounted_search_bound {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (k : SearchCall) :
    searchCalls (directRootTablesCounted R H s m).2 k ≤ rootSearchBudget R H s m k := by
  have hzero : searchCalls { rootDirectCalls := 1 } k = 0 := by cases k <;> rfl
  simp only [directRootTablesCounted, collectStats_searchCalls, List.map_map,
    Function.comp_def, searchCalls_add, hzero, Nat.zero_add, rootSearchBudget]
  exact sum_map_le_sum_map _ _ _ (fun u _ => orbitTableDirectCounted_search_bound R H s m u k)

/-- Actual single-pass entry, with a zero bound on the early mass-mismatch branch. -/
theorem solveOrbitOptCertSinglePassCounted_search_bound {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (k : SearchCall) :
    searchCalls (solveOrbitOptCertSinglePassCounted R H s m).2 k ≤
      if ((childrenList R R.root).map H).sum = m then rootSearchBudget R H s m k else 0 := by
  unfold searchCalls
  rw [solveOrbitOptCertSinglePassCounted_forward]
  split_ifs
  · exact directRootTablesCounted_search_bound R H s m k
  · exact Nat.le_refl 0

/-- Actual two-pass entry: one pass on deep failure, two on `allQ` or `lower q`. -/
theorem solveOrbitOptCertCounted_search_bound {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (k : SearchCall) :
    searchCalls (solveOrbitOptCertCounted R H s m).2 k ≤
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => rootSearchBudget R H s m k
        | .allQ | .lower _ => 2 * rootSearchBudget R H s m k
      else 0 := by
  unfold searchCalls
  rw [solveOrbitOptCertCounted_forward]
  split_ifs
  · have h := directRootTablesCounted_search_bound R H s m k
    cases orbitRegion R H s m
    · exact h
    · simpa only [Pi.add_apply, two_mul] using Nat.add_le_add h h
    · simpa only [Pi.add_apply, two_mul] using Nat.add_le_add h h
  · exact Nat.le_refl 0

/-- A zero-capacity column still contributes a recursive entry, even if forbidden. -/
theorem rowSearchCalls_zero_column (r : Nat) (ok : Bool) (cs : List (Bool × Nat)) :
    rowSearchCalls r ((ok, 0) :: cs) = 1 + rowSearchCalls r cs := by
  cases ok <;> simp [rowSearchCalls]

theorem rowChoices_zero_column (r : Nat) (ok : Bool) (cs : List (Bool × Nat)) :
    rowChoices r ((ok, 0) :: cs) = (rowChoices r cs).map (List.cons 0) := by
  cases ok <;> simp [rowChoices]

/-- At zero demand the row call bound is exact, regardless of compatibility or capacity. -/
theorem rowSearchCalls_zero_demand (cs : List (Bool × Nat)) :
    rowSearchCalls 0 cs = cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨ok, cap⟩
    cases ok <;> simp [rowSearchCalls, ih, Nat.add_comm]

namespace SearchBoundRegressions
open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

theorem inserted_zero_column :
    let old := tableChoicesCounted (fun _ _ : Unit => true) [()] [((), 1)] [1]
    let new := tableChoicesCounted (fun _ _ : Unit => true) [(), ()] [((), 1)] [0, 1]
    old.1.length = 1 ∧ new.1.length = 1 ∧
      old.2.tableCalls = 2 ∧ new.2.tableCalls = 2 ∧
      old.2.rowCalls = 3 ∧ new.2.rowCalls = 4 ∧
      rowSearchBound 1 1 1 = 3 ∧ rowSearchBound 1 1 2 = 7 := by
  decide +kernel

theorem double_empty :
    (histJoinTablesCounted [] []).2.tableCalls = tableSearchBound 0 0 0 ∧
      (histJoinTablesCounted [] []).2.rowCalls = rowSearchBound 0 0 0 := by
  decide +kernel

theorem forbidden_cell :
    let st := (histJoinTablesCounted exForb_p exForb_c).2
    st.tablesEmitted = 0 ∧ st.tableCalls = 1 ∧ st.rowCalls = 2 ∧
      st.tableCalls ≤ tableSearchBound 1 1 1 ∧ st.rowCalls ≤ rowSearchBound 1 1 1 := by
  decide +kernel

theorem empty_root : rootSearchBudget depotOnly ![0] ![0] 0 .table = 0 ∧
    rootSearchBudget depotOnly ![0] ![0] 0 .row = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem deep_failure :
    let st := (solveOrbitOptCertSinglePassCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2
    0 < searchCalls st .row ∧
      searchCalls st .row ≤ rootSearchBudget pathFour ![0,1,0,1] ![0,0,0,1] 1 .row := by
  refine ⟨ForwardRegressions.deep_failure_work.2, ?_⟩
  simpa only [show ((childrenList pathFour pathFour.root).map ![0,1,0,1]).sum = 1
    from by decide +kernel, if_pos rfl] using
    solveOrbitOptCertSinglePassCounted_search_bound pathFour ![0,1,0,1] ![0,0,0,1] 1 .row

end SearchBoundRegressions

#print axioms searchLevels_step
#print axioms searchLevels_eq_sum
#print axioms searchLevels_mono
#print axioms sum_map_le_length_mul
#print axioms rowChoices_search_bounds
#print axioms rowChoicesCounted_search_bounds
#print axioms tableChoicesCountedAux_search_bounds
#print axioms tableChoicesCounted_search_bounds
#print axioms histJoinTablesCounted_search_bounds
#print axioms searchCalls_zero
#print axioms searchCalls_add
#print axioms collectStats_searchCalls
#print axioms joinDirectMeasured_search_bound
#print axioms advanceDirectMeasured_search_bound
#print axioms foldStats_search_bound
#print axioms nodeDirectMeasured_search_bound
#print axioms orbitTableDirectCounted_search_bound
#print axioms orbitTableSourcedCounted_search_bound
#print axioms directRootTablesCounted_search_bound
#print axioms solveOrbitOptCertSinglePassCounted_search_bound
#print axioms solveOrbitOptCertCounted_search_bound
#print axioms rowSearchCalls_zero_column
#print axioms rowChoices_zero_column
#print axioms rowSearchCalls_zero_demand
#print axioms SearchBoundRegressions.inserted_zero_column
#print axioms SearchBoundRegressions.double_empty
#print axioms SearchBoundRegressions.forbidden_cell
#print axioms SearchBoundRegressions.empty_root
#print axioms SearchBoundRegressions.deep_failure
end UAVProof.TreeBudgetOrbitPrototype


/-!
Round 21: exact direct-seed `enumTopDistsAux` invocation counts (`seedAuxCalls`),
both universal upper bounds (geometric `searchLevels` and tight binomial `(r + j + 1).choose j`),
and the exact three-regime formula `seedAuxPassTotal R H m` on both optimal-certificate solvers.
-/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable
set_option autoImplicit false

/-- Universal geometric search-tree bound on `enumTopDistsCalls` for `r ≤ M`. -/
theorem enumTopDistsCalls_le_searchLevels (M j r b : Nat) (hr : r ≤ M) :
    enumTopDistsCalls j r b ≤ searchLevels (M + 1) (j + 1) := by
  induction j generalizing r b with
  | zero =>
    simp [enumTopDistsCalls, searchLevels]
  | succ j ih =>
    let hi := min r (b / (j + 1))
    have hhi : hi ≤ M := by dsimp [hi]; omega
    have hc := sum_map_le_length_mul (List.range (hi + 1))
      (fun k => enumTopDistsCalls j (r - k) (b - (j + 1) * k))
      (searchLevels (M + 1) (j + 1))
      (fun k _ => ih (r - k) (b - (j + 1) * k) (by omega))
    simp only [List.length_range] at hc
    change 1 + ((List.range (hi + 1)).map fun k =>
        enumTopDistsCalls j (r - k) (b - (j + 1) * k)).sum ≤
      1 + (M + 1) * searchLevels (M + 1) (j + 1)
    exact Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_right _ (by omega))) 1

/-- Specialization at `M = r`: `C(j, r, b) ≤ ∑_{t=0}^j (r + 1)^t`. -/
theorem enumTopDistsCalls_le_geom_sum (j r b : Nat) :
    enumTopDistsCalls j r b ≤ ((List.range (j + 1)).map fun t => (r + 1) ^ t).sum := by
  rw [← searchLevels_eq_sum]
  exact enumTopDistsCalls_le_searchLevels r j r b (Nat.le_refl r)

/-- Stars-and-bars recurrence bounding `enumTopDistsCalls` uniformly in `b`. -/
def seedBinomRec : Nat → Nat → Nat
  | 0, _ => 1
  | j + 1, r => 1 + ∑ u ∈ Finset.range (r + 1), seedBinomRec j u

private theorem list_range_map_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem enumTopDistsCalls_le_seedBinomRec (j r b : Nat) :
    enumTopDistsCalls j r b ≤ seedBinomRec j r := by
  induction j generalizing r b with
  | zero => exact Nat.le_refl 1
  | succ j ih =>
    let hi := min r (b / (j + 1))
    have hhi : hi ≤ r := Nat.min_le_left r _
    simp only [enumTopDistsCalls, seedBinomRec]
    apply Nat.add_le_add_left
    have hstep1 :
        ((List.range (hi + 1)).map fun k => enumTopDistsCalls j (r - k) (b - (j + 1) * k)).sum ≤
          ((List.range (hi + 1)).map fun k => seedBinomRec j (r - k)).sum :=
      sum_map_le_sum_map (List.range (hi + 1)) _ _ (fun k _ => ih (r - k) (b - (j + 1) * k))
    refine hstep1.trans ?_
    rw [list_range_map_sum]
    have hinj : Set.InjOn (fun k => r - k) ↑(Finset.range (hi + 1)) := by
      intro k1 hk1 k2 hk2 heq
      simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
      dsimp only at heq
      omega
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
    simp only [Finset.mem_range] at hk ⊢
    omega

theorem seedBinomRec_eq_choose (j r : Nat) :
    seedBinomRec j r = Nat.choose (r + j + 1) j := by
  induction j generalizing r with
  | zero => simp [seedBinomRec]
  | succ j ih =>
    simp only [seedBinomRec, ih]
    induction r with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, Nat.zero_add]
      have hc := Nat.choose_succ_succ (j + 1) j
      have hself := Nat.choose_self (j + 1)
      simp only [Nat.succ_eq_add_one] at hc hself ⊢
      omega
    | succ r ihr =>
      rw [Finset.sum_range_succ, ← Nat.add_assoc, ihr]
      have h1 : r + (j + 1) + 1 = r + j + 2 := by omega
      have h2 : r + 1 + j + 1 = r + j + 2 := by omega
      have h3 : r + 1 + (j + 1) + 1 = (r + j + 2) + 1 := by omega
      have hc := Nat.choose_succ_succ (r + j + 2) j
      simp only [Nat.succ_eq_add_one] at hc
      rw [h1, h2, h3, hc]
      omega

/-- Tight universal binomial upper bound: `C(j, r, b) ≤ (r + j + 1).choose j`. -/
theorem enumTopDistsCalls_le_choose (j r b : Nat) :
    enumTopDistsCalls j r b ≤ Nat.choose (r + j + 1) j := by
  rw [← seedBinomRec_eq_choose]
  exact enumTopDistsCalls_le_seedBinomRec j r b

/-- Deep vertices: all vertices strictly below the root's direct children. -/
def deepVertices {N : Nat} (R : RootedTree (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun v => v ≠ R.root ∧ R.parent v ≠ R.root

/-- Exact `enumTopDistsAux` call count of one full tree table-build pass, depending only on `(R, H, m)`. -/
def seedAuxPassTotal {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat) (m : Nat) : Nat :=
  ∑ v ∈ deepVertices R, enumTopDistsCalls (H v) m (H v)

/-- Per-vertex contribution to `seedAuxCalls` during one full pass. -/
def nodeSeedAuxCost {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (m : Nat) (v : Fin N) : Nat :=
  if v = R.root ∨ R.parent v = R.root then 0 else enumTopDistsCalls (H v) m (H v)

theorem seedAuxPassTotal_eq_univ_sum {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (m : Nat) :
    seedAuxPassTotal R H m = ∑ v : Fin N, nodeSeedAuxCost R H m v := by
  unfold seedAuxPassTotal deepVertices nodeSeedAuxCost
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h1 : v = R.root <;> by_cases h2 : R.parent v = R.root <;> simp [h1, h2]

@[simp] theorem seedAuxCalls_zero : (0 : EntryStats).seedAuxCalls = 0 := rfl

@[simp] theorem seedAuxCalls_add (a b : EntryStats) :
    (a + b).seedAuxCalls = a.seedAuxCalls + b.seedAuxCalls := rfl

@[simp] theorem collectStats_seedAuxCalls {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).2.seedAuxCalls = (xs.map fun x => x.2.seedAuxCalls).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collectStats, seedAuxCalls_add, List.map_cons, List.sum_cons, ih]

@[simp] theorem joinDirectMeasured_seedAuxCalls (p c : HistEntries) :
    (joinDirectMeasured p c).2.seedAuxCalls = 0 := rfl

@[simp] theorem joinSourcedMeasured_seedAuxCalls {N : Nat} (p c : SourcedHist N) :
    (joinSourcedMeasured p c).2.seedAuxCalls = 0 := rfl

@[simp] theorem advanceDirectMeasured_seedAuxCalls (prev child : List HistEntries) :
    (advanceDirectMeasured prev child).2.seedAuxCalls = 0 := by
  change (collectStats (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)).2.seedAuxCalls + 0 = 0
  simp only [Nat.add_zero, collectStats_seedAuxCalls, List.map_flatMap, List.map_map, Function.comp_def,
    joinDirectMeasured_seedAuxCalls]
  induction prev with
  | nil => rfl
  | cons p ps ih => simpa [List.flatMap_cons, List.sum_append] using ih

@[simp] theorem advanceSourcedMeasured_seedAuxCalls {N : Nat} (prev child : List (SourcedHist N)) :
    (advanceSourcedMeasured prev child).2.seedAuxCalls = 0 := by
  change (collectStats (prev.flatMap fun p => child.map fun c => joinSourcedMeasured p c)).2.seedAuxCalls + 0 = 0
  simp only [Nat.add_zero, collectStats_seedAuxCalls, List.map_flatMap, List.map_map, Function.comp_def,
    joinSourcedMeasured_seedAuxCalls]
  induction prev with
  | nil => rfl
  | cons p ps ih => simpa [List.flatMap_cons, List.sum_append] using ih

theorem foldStats_seedAuxCalls_zero {α β : Type*} (f : α → β → α × EntryStats)
    (h : ∀ a b, (f a b).2.seedAuxCalls = 0) (xs : List β) (a : α) :
    (foldStats f xs a).2.seedAuxCalls = 0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [foldStats, seedAuxCalls_add, h, ih, Nat.add_zero]

@[simp] theorem nodeDirectMeasured_seedAuxCalls (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) :
    (nodeDirectMeasured m d b w children).2.seedAuxCalls =
      if b then 0 else enumTopDistsCalls d m d := by
  unfold nodeDirectMeasured
  dsimp only
  rw [seedAuxCalls_add, foldStats_seedAuxCalls_zero _ advanceDirectMeasured_seedAuxCalls,
    Nat.add_zero, directTopDistsCounted_snd]

@[simp] theorem nodeSourcedMeasured_seedAuxCalls {N : Nat} (v : Fin N) (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) :
    (nodeSourcedMeasured v m d b w children).2.seedAuxCalls =
      if b then 0 else enumTopDistsCalls d m d := by
  unfold nodeSourcedMeasured
  dsimp only
  rw [seedAuxCalls_add, foldStats_seedAuxCalls_zero _ advanceSourcedMeasured_seedAuxCalls,
    Nat.add_zero, directTopDistsCounted_snd]

theorem orbitTableDirectCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) (hv : v ≠ R.root) :
    (orbitTableDirectCounted R H s m v).2.seedAuxCalls =
      ∑ x ∈ subtree R v, nodeSeedAuxCost R H m x := by
  rw [orbitTableDirectCounted]
  simp only [seedAuxCalls_add, collectStats_seedAuxCalls, List.map_map, Function.comp_def,
    nodeDirectMeasured_seedAuxCalls]
  rw [show (0 : Nat) + ((childrenList R v).attach.map fun x =>
        (orbitTableDirectCounted R H s m x.val).2.seedAuxCalls).sum =
      ((childrenList R v).attach.map fun x =>
        (orbitTableDirectCounted R H s m x.val).2.seedAuxCalls).sum from Nat.zero_add _]
  have hchildren :
      ((childrenList R v).attach.map fun u =>
        (orbitTableDirectCounted R H s m u.val).2.seedAuxCalls) =
      (childrenList R v).map fun u => ∑ x ∈ subtree R u, nodeSeedAuxCost R H m x := by
    conv_rhs => rw [← List.attach_map_val]
    apply List.map_congr_left
    intro u _
    have hch : u.val ∈ R.children v := (mem_childrenList R v u.val).mp u.property
    exact orbitTableDirectCounted_seedAuxCalls R H s m u.val ((R.mem_children v u.val).mp hch).1
  have hself : (if decide (R.parent v = R.root) = true then 0 else enumTopDistsCalls (H v) m (H v)) =
      nodeSeedAuxCost R H m v := by
    by_cases hp : R.parent v = R.root <;> simp [nodeSeedAuxCost, hv, hp]
  rw [hchildren, childrenList_sum R v, hself, sum_subtree R v (nodeSeedAuxCost R H m)]
  omega
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem orbitTableSourcedCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) (hv : v ≠ R.root) :
    (orbitTableSourcedCounted R H s m v).2.seedAuxCalls =
      ∑ x ∈ subtree R v, nodeSeedAuxCost R H m x := by
  rw [orbitTableSourcedCounted]
  simp only [seedAuxCalls_add, collectStats_seedAuxCalls, List.map_map, Function.comp_def,
    nodeSourcedMeasured_seedAuxCalls]
  rw [show (0 : Nat) + ((childrenList R v).attach.map fun x =>
        (orbitTableSourcedCounted R H s m x.val).2.seedAuxCalls).sum =
      ((childrenList R v).attach.map fun x =>
        (orbitTableSourcedCounted R H s m x.val).2.seedAuxCalls).sum from Nat.zero_add _]
  have hchildren :
      ((childrenList R v).attach.map fun u =>
        (orbitTableSourcedCounted R H s m u.val).2.seedAuxCalls) =
      (childrenList R v).map fun u => ∑ x ∈ subtree R u, nodeSeedAuxCost R H m x := by
    conv_rhs => rw [← List.attach_map_val]
    apply List.map_congr_left
    intro u _
    have hch : u.val ∈ R.children v := (mem_childrenList R v u.val).mp u.property
    exact orbitTableSourcedCounted_seedAuxCalls R H s m u.val ((R.mem_children v u.val).mp hch).1
  have hself : (if decide (R.parent v = R.root) = true then 0 else enumTopDistsCalls (H v) m (H v)) =
      nodeSeedAuxCost R H m v := by
    by_cases hp : R.parent v = R.root <;> simp [nodeSeedAuxCost, hv, hp]
  rw [hchildren, childrenList_sum R v, hself, sum_subtree R v (nodeSeedAuxCost R H m)]
  omega
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

@[simp] theorem directRootTablesCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (directRootTablesCounted R H s m).2.seedAuxCalls = seedAuxPassTotal R H m := by
  simp only [directRootTablesCounted, collectStats_seedAuxCalls, List.map_map, Function.comp_def,
    seedAuxCalls_add, Nat.zero_add]
  have hmap :
      ((childrenList R R.root).map fun u => (orbitTableDirectCounted R H s m u).2.seedAuxCalls) =
      (childrenList R R.root).map fun u => ∑ x ∈ subtree R u, nodeSeedAuxCost R H m x := by
    apply List.map_congr_left
    intro u hu
    have hch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp hu
    exact orbitTableDirectCounted_seedAuxCalls R H s m u ((R.mem_children R.root u).mp hch).1
  have huniv : subtree R R.root = Finset.univ := by
    ext x; simp [mem_subtree, inSubtree_root_all R x]
  have hr0 : nodeSeedAuxCost R H m R.root = 0 := by simp [nodeSeedAuxCost]
  have htot := sum_subtree R R.root (nodeSeedAuxCost R H m)
  rw [huniv, hr0, Nat.zero_add] at htot
  rw [hmap, childrenList_sum R R.root, ← htot, seedAuxPassTotal_eq_univ_sum]

@[simp] theorem sourcedRootTablesCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (sourcedRootTablesCounted R H s m).2.seedAuxCalls = seedAuxPassTotal R H m := by
  simp only [sourcedRootTablesCounted, collectStats_seedAuxCalls, List.map_map, Function.comp_def,
    seedAuxCalls_add, Nat.zero_add]
  have hmap :
      ((childrenList R R.root).map fun u => (orbitTableSourcedCounted R H s m u).2.seedAuxCalls) =
      (childrenList R R.root).map fun u => ∑ x ∈ subtree R u, nodeSeedAuxCost R H m x := by
    apply List.map_congr_left
    intro u hu
    have hch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp hu
    exact orbitTableSourcedCounted_seedAuxCalls R H s m u ((R.mem_children R.root u).mp hch).1
  have huniv : subtree R R.root = Finset.univ := by
    ext x; simp [mem_subtree, inSubtree_root_all R x]
  have hr0 : nodeSeedAuxCost R H m R.root = 0 := by simp [nodeSeedAuxCost]
  have htot := sum_subtree R R.root (nodeSeedAuxCost R H m)
  rw [huniv, hr0, Nat.zero_add] at htot
  rw [hmap, childrenList_sum R R.root, ← htot, seedAuxPassTotal_eq_univ_sum]

@[simp] theorem assembleMeasured_seedAuxCalls {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    (assembleMeasured R s T tables).2.seedAuxCalls = 0 := by
  unfold assembleMeasured
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> rfl

@[simp] theorem finishMeasured_seedAuxCalls {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (tables : List (Fin N × List (SourcedHist N))) (reg : BudgetRegion) :
    (finishMeasured R s tables reg).2.seedAuxCalls = 0 := by
  cases reg <;> simp [finishMeasured]

/-- Exact `seedAuxCalls` formula for the single-pass optimal solver: `0` on root mismatch, `S` otherwise. -/
theorem solveOrbitOptCertSinglePassCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertSinglePassCounted R H s m).2.seedAuxCalls =
      if ((childrenList R R.root).map H).sum = m then seedAuxPassTotal R H m else 0 := by
  unfold solveOrbitOptCertSinglePassCounted
  dsimp only
  split_ifs <;> simp

/-- Exact `seedAuxCalls` formula for the two-pass optimal solver:
`0` on root mismatch, `S` on compatible `emptyQ`, and `2 * S` when feasible (`allQ` or `lower q`). -/
theorem solveOrbitOptCertCounted_seedAuxCalls {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertCounted R H s m).2.seedAuxCalls =
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => seedAuxPassTotal R H m
        | .allQ | .lower _ => 2 * seedAuxPassTotal R H m
      else 0 := by
  unfold solveOrbitOptCertCounted
  dsimp only
  split_ifs with hm
  · have hreg : (directRootTablesCounted R H s m).1.foldl
        (fun z xs => interRegion z (branchRegion xs)) .allQ = orbitRegion R H s m := by
      simp [orbitRegion, hm, List.foldl_map]
    simp only [hreg]
    cases orbitRegion R H s m <;> simp [Nat.two_mul]
  · rfl

namespace SeedAuxRegressions
open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

/-- Terminal `j = 0`: both `b = 0` and `b > 0` enter once; the former emits 1 distribution, the latter 0. -/
theorem terminal_j_zero (r b : Nat) :
    enumTopDistsAuxCounted 0 r 0 = ([addDist 0 r []], 1) ∧
      enumTopDistsAuxCounted 0 r (b + 1) = ([], 1) :=
  ⟨rfl, rfl⟩

/-- Root child with `m = d = 0`: emits `[[]]`, `0` auxiliary calls. -/
theorem root_child_zero_zero :
    directTopDistsCounted 0 0 true = ([[]], 0) := by
  decide +kernel

/-- Root child with `d > m`: empty output list, `0` auxiliary calls. -/
theorem root_child_demand_gt_routes (m d : Nat) (h : m < d) :
    directTopDistsCounted m d true = ([], 0) := by
  have hnot : ¬ d ≤ m := by omega
  simp [directTopDistsCounted, directTopDists, hnot]

/-- Deep node with `m = 0` and `d > 0`: repeatedly tries `k = 0`, making `d + 1` calls and emitting `0` distributions. -/
theorem deep_zero_routes_pos_demand (d : Nat) (hd : 0 < d) :
    directTopDistsCounted 0 d false = ([], d + 1) := by
  have haux : ∀ j b : Nat, 0 < b →
      enumTopDistsAux j 0 b = [] ∧ enumTopDistsCalls j 0 b = j + 1 := by
    intro j
    induction j with
    | zero =>
      intro b hb
      have hne : b ≠ 0 := by omega
      exact ⟨by simp [enumTopDistsAux, hne], rfl⟩
    | succ j ih =>
      intro b hb
      obtain ⟨h1, h2⟩ := ih b hb
      exact ⟨by simp [enumTopDistsAux, h1], by simp [enumTopDistsCalls, h2, Nat.add_comm]⟩
  obtain ⟨h1, h2⟩ := haux d d hd
  exact Prod.ext (by simp [directTopDists, h1]) (by simp [h2])

/-- Deep node with `d = 0`: enters once and emits exactly one distribution, including when `m = 0`. -/
theorem deep_zero_demand (m : Nat) :
    directTopDistsCounted m 0 false = ([addDist 0 m []], 1) ∧
      directTopDistsCounted 0 0 false = ([[]], 1) :=
  ⟨rfl, rfl⟩

/-- Deep node with `m = d = 2`: `7` auxiliary calls and exact ordered output `[[(1, 2)], [(2, 1), (0, 1)]]`. -/
theorem deep_two_two :
    directTopDistsCounted 2 2 false = ([[(1, 2)], [(2, 1), (0, 1)]], 7) ∧
      7 ≤ Nat.choose (2 + 2 + 1) 2 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Compatible deep failure on `pathFour`: both solvers record the same positive `seedAuxCalls = 4`. -/
theorem deep_failure_pathFour :
    let one := (solveOrbitOptCertSinglePassCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2.seedAuxCalls
    let two := (solveOrbitOptCertCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2.seedAuxCalls
    orbitRegion pathFour ![0,1,0,1] ![0,0,0,1] 1 = .emptyQ ∧
      one = 4 ∧ two = 4 ∧ 0 < one := by
  decide +kernel

end SeedAuxRegressions

#print axioms enumTopDistsCalls_le_searchLevels
#print axioms enumTopDistsCalls_le_geom_sum
#print axioms enumTopDistsCalls_le_seedBinomRec
#print axioms seedBinomRec_eq_choose
#print axioms enumTopDistsCalls_le_choose
#print axioms seedAuxPassTotal_eq_univ_sum
#print axioms orbitTableDirectCounted_seedAuxCalls
#print axioms orbitTableSourcedCounted_seedAuxCalls
#print axioms directRootTablesCounted_seedAuxCalls
#print axioms sourcedRootTablesCounted_seedAuxCalls
#print axioms solveOrbitOptCertSinglePassCounted_seedAuxCalls
#print axioms solveOrbitOptCertCounted_seedAuxCalls
#print axioms SeedAuxRegressions.terminal_j_zero
#print axioms SeedAuxRegressions.root_child_zero_zero
#print axioms SeedAuxRegressions.root_child_demand_gt_routes
#print axioms SeedAuxRegressions.deep_zero_routes_pos_demand
#print axioms SeedAuxRegressions.deep_zero_demand
#print axioms SeedAuxRegressions.deep_two_two
#print axioms SeedAuxRegressions.deep_failure_pathFour
end UAVProof.TreeBudgetOrbitPrototype


/-!
Round 22: short-circuit canonical-key entry-pair comparisons (`keyEntryPairs`),
exact three-regime solver formulas `(0, 0)`, `(F, F)`, `(F, 2F)`, and the general
whole-run probed-key-only `E ≤ ∑ min(|x_i|, |y_i|) ≤ S * P` theorem via proof-only
comparison-pair traces (zero runtime overhead).
-/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable
set_option autoImplicit false

@[simp] theorem keyEntryPairs_zero : (0 : EntryStats).keyEntryPairs = 0 := rfl

@[simp] theorem keyEntryPairs_add (a b : EntryStats) :
    (a + b).keyEntryPairs = a.keyEntryPairs + b.keyEntryPairs := rfl

/-- Observe ordered data and `keyEntryPairs` together. -/
def entryPairsView {α β : Type*} (f : α → β) (run : α × EntryStats) : β × Nat :=
  (f run.1, run.2.keyEntryPairs)

theorem collectStats_keyEntryPairs {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).2.keyEntryPairs = (xs.map fun x => x.2.keyEntryPairs).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collectStats, keyEntryPairs_add, List.map_cons, List.sum_cons, ih]

theorem collectStats_entryPairs_congr {α β : Type*} (f : α → β)
    (xs : List (α × EntryStats)) (ys : List (β × EntryStats))
    (h : xs.map (entryPairsView f) = ys.map (entryPairsView id)) :
    entryPairsView (List.map f) (collectStats xs) = entryPairsView id (collectStats ys) := by
  apply Prod.ext
  · have hh := congrArg (List.map Prod.fst) h
    simpa only [List.map_map, entryPairsView, collectStats_fst, Function.comp_def, id_eq] using hh
  · have hh := congrArg (fun zs => (zs.map Prod.snd).sum) h
    simpa only [List.map_map, entryPairsView, collectStats_keyEntryPairs, Function.comp_def] using hh

theorem joinSourcedMeasured_keyEntryPairs {N : Nat} (p c : SourcedHist N) :
    entryPairsView (List.map SourcedHist.hist) (joinSourcedMeasured p c) =
      entryPairsView id (joinDirectMeasured p.hist c.hist) := by
  apply Prod.ext
  · simpa only [entryPairsView, joinSourcedMeasured_fst, joinDirectMeasured_fst, id_eq] using
      histJoinSourced_map_hist p c
  · unfold entryPairsView joinSourcedMeasured joinDirectMeasured
    dsimp only
    have hm := (Round22.dedupSourcedEntries_map_hist
      ((histJoinTablesCounted p.hist c.hist).1.map fun M =>
        (⟨tableToEntries (c.hist.map Prod.fst) (p.hist.map Prod.fst) M [],
          .join p.source c.source (p.hist.map Prod.fst) (c.hist.map Prod.fst)
            (tableToCoarseCells (p.hist.map Prod.fst) (c.hist.map Prod.fst) M)⟩ : SourcedHist N))).2.2.2
    simpa only [List.map_map, Function.comp_def] using hm

theorem advanceSourcedMeasured_keyEntryPairs {N : Nat} (prev child : List (SourcedHist N)) :
    entryPairsView (List.map SourcedHist.hist) (advanceSourcedMeasured prev child) =
      entryPairsView id (advanceDirectMeasured (prev.map SourcedHist.hist) (child.map SourcedHist.hist)) := by
  let ps := prev.flatMap fun p => child.map fun c => joinSourcedMeasured p c
  let pd := (prev.map SourcedHist.hist).flatMap fun p =>
    (child.map SourcedHist.hist).map fun c => joinDirectMeasured p c
  have hp : ps.map (entryPairsView (List.map SourcedHist.hist)) = pd.map (entryPairsView id) := by
    simp only [ps, pd, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
      joinSourcedMeasured_keyEntryPairs]
  have hc := collectStats_entryPairs_congr (List.map SourcedHist.hist) ps pd hp
  have hflat : (collectStats ps).1.flatten.map SourcedHist.hist = (collectStats pd).1.flatten := by
    have hh := congrArg (fun x => x.1.flatten) hc
    simpa only [entryPairsView, List.flatten_eq_flatMap, List.flatMap_map, List.map_flatMap,
      Function.comp_def, id_eq] using hh
  have hm := (Round22.dedupSourcedEntries_map_hist (collectStats ps).1.flatten).2.2.2
  rw [hflat] at hm
  apply Prod.ext
  · simpa only [entryPairsView, advanceSourcedMeasured_fst, advanceDirectMeasured_fst, id_eq] using
      advanceSourced_map_hist prev child
  · change (collectStats ps).2.keyEntryPairs + _ = (collectStats pd).2.keyEntryPairs + _
    have hs := congrArg Prod.snd hc
    change (collectStats ps).2.keyEntryPairs = (collectStats pd).2.keyEntryPairs at hs
    rw [hs, hm]

theorem foldStats_keyEntryPairs {N : Nat} (children : List (List (SourcedHist N)))
    (seeds : List (SourcedHist N)) :
    entryPairsView (List.map SourcedHist.hist) (foldStats advanceSourcedMeasured children seeds) =
      entryPairsView id (foldStats advanceDirectMeasured (children.map (List.map SourcedHist.hist))
        (seeds.map SourcedHist.hist)) := by
  induction children generalizing seeds with
  | nil => rfl
  | cons child rest ih =>
    have hs := advanceSourcedMeasured_keyEntryPairs seeds child
    have hv := congrArg Prod.fst hs
    have hw := congrArg Prod.snd hs
    change (advanceSourcedMeasured seeds child).1.map SourcedHist.hist =
      (advanceDirectMeasured (seeds.map SourcedHist.hist) (child.map SourcedHist.hist)).1 at hv
    have hr := ih (advanceSourcedMeasured seeds child).1
    simp only [entryPairsView] at hs hw hr
    rw [hv] at hr
    apply Prod.ext
    · have hh := congrArg Prod.fst hr
      exact hh
    · simpa only [entryPairsView, foldStats, List.map_cons, keyEntryPairs_add] using
        congrArg₂ (· + ·) hw (congrArg Prod.snd hr)

theorem nodeSourcedMeasured_keyEntryPairs {N : Nat} (v : Fin N) (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) :
    entryPairsView (List.map SourcedHist.hist) (nodeSourcedMeasured v m d b w children) =
      entryPairsView id (nodeDirectMeasured m d b w (children.map (List.map SourcedHist.hist))) := by
  let raw := (directTopDistsCounted m d b).1.map fun dist =>
    (⟨distToHistEntries w dist, .seed v dist⟩ : SourcedHist N)
  have hm := Round22.dedupSourcedEntries_map_hist raw
  have hr := foldStats_keyEntryPairs children (Round22.dedupSourcedEntries raw).kept
  simp only [entryPairsView, id_eq] at hr
  rw [hm.1] at hr
  simp only [raw, List.map_map, Function.comp_def] at hm hr
  apply Prod.ext
  · unfold entryPairsView nodeSourcedMeasured nodeDirectMeasured
    dsimp only
    exact congrArg Prod.fst hr
  · unfold entryPairsView nodeSourcedMeasured nodeDirectMeasured
    dsimp only
    rw [keyEntryPairs_add, keyEntryPairs_add]
    exact congrArg₂ (· + ·) hm.2.2.2 (congrArg Prod.snd hr)

theorem orbitTableSourcedCounted_keyEntryPairs {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    entryPairsView (List.map SourcedHist.hist) (orbitTableSourcedCounted R H s m v) =
      entryPairsView id (orbitTableDirectCounted R H s m v) := by
  let cs := (childrenList R v).attach.map fun u => orbitTableSourcedCounted R H s m u.val
  let cd := (childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val
  have hc := collectStats_entryPairs_congr (List.map SourcedHist.hist) cs cd (by
    simp only [cs, cd, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro u _
    exact orbitTableSourcedCounted_keyEntryPairs R H s m u.val)
  have hv := congrArg Prod.fst hc
  change (collectStats cs).1.map (List.map SourcedHist.hist) = (collectStats cd).1 at hv
  have hn := nodeSourcedMeasured_keyEntryPairs v m (H v) (decide (R.parent v = R.root))
    (linearWeight R s v) (collectStats cs).1
  simp only [entryPairsView, id_eq] at hn
  rw [hv] at hn
  have hdata := congrArg Prod.fst hn
  have hstats := congrArg Prod.snd hn
  dsimp only at hdata hstats
  rw [orbitTableSourcedCounted, orbitTableDirectCounted]
  apply Prod.ext
  · exact hdata
  · change 0 + (collectStats cs).2.keyEntryPairs + _ = 0 + (collectStats cd).2.keyEntryPairs + _
    rw [show (collectStats cs).2.keyEntryPairs = (collectStats cd).2.keyEntryPairs from
      congrArg Prod.snd hc, hstats]
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem sourcedRootTablesCounted_keyEntryPairs {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (sourcedRootTablesCounted R H s m).2.keyEntryPairs =
      (directRootTablesCounted R H s m).2.keyEntryPairs := by
  simp only [sourcedRootTablesCounted, directRootTablesCounted, collectStats_keyEntryPairs,
    List.map_map, Function.comp_def, keyEntryPairs_add, Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro u _
  exact congrArg Prod.snd (orbitTableSourcedCounted_keyEntryPairs R H s m u)

@[simp] theorem assembleMeasured_keyEntryPairs {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    (assembleMeasured R s T tables).2.keyEntryPairs = 0 := by
  unfold assembleMeasured
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> rfl

@[simp] theorem finishMeasured_keyEntryPairs {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (tables : List (Fin N × List (SourcedHist N))) (reg : BudgetRegion) :
    (finishMeasured R s tables reg).2.keyEntryPairs = 0 := by
  cases reg <;> simp [finishMeasured]

/-- Single forward-pass total canonical-key entry-pair comparisons `F`. -/
def keyEntryPairsPassTotal {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : Nat :=
  (directRootTablesCounted R H s m).2.keyEntryPairs

theorem keyEntryPairs_no_children {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (hc : childrenList R R.root = []) :
    keyEntryPairsPassTotal R H s m = 0 := by
  simp [keyEntryPairsPassTotal, directRootTablesCounted, hc, collectStats]

/-- Single-pass optimal solver `keyEntryPairs`: `0` on root mismatch, `F` otherwise. -/
theorem solveOrbitOptCertSinglePassCounted_keyEntryPairs {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertSinglePassCounted R H s m).2.keyEntryPairs =
      if ((childrenList R R.root).map H).sum = m then keyEntryPairsPassTotal R H s m else 0 := by
  unfold solveOrbitOptCertSinglePassCounted keyEntryPairsPassTotal
  dsimp only
  split_ifs <;> simp [sourcedRootTablesCounted_keyEntryPairs]

/-- Two-pass optimal solver `keyEntryPairs`: `0` on root mismatch, `F` on compatible `emptyQ`,
and `2 * F` when feasible (`allQ` or `lower q`). -/
theorem solveOrbitOptCertCounted_keyEntryPairs {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertCounted R H s m).2.keyEntryPairs =
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => keyEntryPairsPassTotal R H s m
        | .allQ | .lower _ => 2 * keyEntryPairsPassTotal R H s m
      else 0 := by
  unfold solveOrbitOptCertCounted keyEntryPairsPassTotal
  dsimp only
  split_ifs with hm
  · have hreg : (directRootTablesCounted R H s m).1.foldl
        (fun z xs => interRegion z (branchRegion xs)) .allQ = orbitRegion R H s m := by
      simp [orbitRegion, hm, List.foldl_map]
    simp only [hreg]
    cases orbitRegion R H s m <;> simp [sourcedRootTablesCounted_keyEntryPairs, Nat.two_mul]
  · rfl

/-! ### Proof-only whole-run comparison-pair traces and probed-key-only `S * P` theorems -/

def joinDirectProbeTrace (p c : HistEntries) : List (HistEntries × HistEntries) :=
  let raw := (histJoinTables p c).map fun M => tableToEntries (c.map Prod.fst) (p.map Prod.fst) M []
  Round22.dedupAuxPairs canonCounted [] raw

def advanceDirectProbeTrace (prev child : List HistEntries) : List (HistEntries × HistEntries) :=
  let inner := prev.flatMap fun p => child.flatMap fun c => joinDirectProbeTrace p c
  let outerRaw := prev.flatMap fun p => child.flatMap fun c => histJoinExecDedup p c
  inner ++ Round22.dedupAuxPairs canonCounted [] outerRaw

def foldDirectProbeTrace : List (List HistEntries) → List HistEntries → List (HistEntries × HistEntries)
  | [], _ => []
  | child :: rest, prev =>
    advanceDirectProbeTrace prev child ++ foldDirectProbeTrace rest (advanceExecDedup prev child)

def nodeDirectProbeTrace (m d : Nat) (rootChild : Bool) (w : ℚ)
    (children : List (List HistEntries)) : List (HistEntries × HistEntries) :=
  let raw := (directTopDists m d rootChild).map (distToHistEntries w)
  let seeds := dedupByKey canon raw
  Round22.dedupAuxPairs canonCounted [] raw ++ foldDirectProbeTrace children seeds

def orbitTableDirectProbeTrace {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (v : Fin N) : List (HistEntries × HistEntries) :=
  ((childrenList R v).attach.flatMap fun u => orbitTableDirectProbeTrace R H s m u.val) ++
    nodeDirectProbeTrace m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
      ((childrenList R v).map (orbitTableDirect R H s m))
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

def directRootProbeTrace {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : List (HistEntries × HistEntries) :=
  (childrenList R R.root).flatMap fun u => orbitTableDirectProbeTrace R H s m u

def singlePassProbeTrace {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : List (HistEntries × HistEntries) :=
  if ((childrenList R R.root).map H).sum = m then directRootProbeTrace R H s m else []

def twoPassProbeTrace {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : List (HistEntries × HistEntries) :=
  if ((childrenList R R.root).map H).sum = m then
    match orbitRegion R H s m with
    | .emptyQ => directRootProbeTrace R H s m
    | .allQ | .lower _ => directRootProbeTrace R H s m ++ directRootProbeTrace R H s m
  else []

private theorem joinDirectProbeTrace_spec (p c : HistEntries) :
    (joinDirectProbeTrace p c).length = (joinDirectMeasured p c).2.dedupProbes ∧
      ((joinDirectProbeTrace p c).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (joinDirectMeasured p c).2.keyEntryPairs := by
  unfold joinDirectProbeTrace joinDirectMeasured Round22.dedupHistEntries
  simp only [histJoinTablesCounted_fst]
  exact ⟨Round22.dedupAuxPairs_length _ _ _, Round22.dedupAuxPairs_entries _ _ _⟩

private theorem dedupProbes_collectStats {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).2.dedupProbes = (xs.map fun x => x.2.dedupProbes).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectStats, List.map_cons, List.sum_cons]
    change x.2.dedupProbes + (collectStats xs).2.dedupProbes = _
    rw [ih]

private theorem sum_map_flatMap {α β : Type*} (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem advanceDirectProbeTrace_spec (prev child : List HistEntries) :
    (advanceDirectProbeTrace prev child).length = (advanceDirectMeasured prev child).2.dedupProbes ∧
      ((advanceDirectProbeTrace prev child).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (advanceDirectMeasured prev child).2.keyEntryPairs := by
  unfold advanceDirectProbeTrace advanceDirectMeasured Round22.dedupHistEntries
  dsimp only
  have hflat : (collectStats (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)).1.flatten =
      prev.flatMap fun p => child.flatMap fun c => histJoinExecDedup p c := by
    simp only [collectStats_fst, List.map_flatMap, List.map_map, Function.comp_def,
      joinDirectMeasured_fst, List.flatten_eq_flatMap, List.flatMap_assoc, List.flatMap_map, id_eq]
  rw [hflat]
  have hinnerL : (prev.flatMap fun p => child.flatMap fun c => joinDirectProbeTrace p c).length =
      (collectStats (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)).2.dedupProbes := by
    rw [dedupProbes_collectStats, sum_map_flatMap]
    simp only [List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact (joinDirectProbeTrace_spec p c).1
  have hinnerE : ((prev.flatMap fun p => child.flatMap fun c => joinDirectProbeTrace p c).map
        fun q => (Round22.eqEntries q.1 q.2).2).sum =
      (collectStats (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)).2.keyEntryPairs := by
    rw [collectStats_keyEntryPairs, sum_map_flatMap, sum_map_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    rw [sum_map_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro c _
    exact (joinDirectProbeTrace_spec p c).2
  constructor
  · rw [List.length_append, hinnerL, Round22.dedupAuxPairs_length]
    rfl
  · rw [List.map_append, List.sum_append, hinnerE, Round22.dedupAuxPairs_entries]
    rfl

private theorem foldDirectProbeTrace_spec (children : List (List HistEntries)) (prev : List HistEntries) :
    (foldDirectProbeTrace children prev).length = (foldStats advanceDirectMeasured children prev).2.dedupProbes ∧
      ((foldDirectProbeTrace children prev).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (foldStats advanceDirectMeasured children prev).2.keyEntryPairs := by
  induction children generalizing prev with
  | nil => exact ⟨rfl, rfl⟩
  | cons child rest ih =>
    have hstep := advanceDirectProbeTrace_spec prev child
    have hrest := ih (advanceDirectMeasured prev child).1
    rw [advanceDirectMeasured_fst] at hrest
    constructor
    · simp only [foldDirectProbeTrace, foldStats, List.length_append, advanceDirectMeasured_fst, hstep.1, hrest.1]; rfl
    · simp only [foldDirectProbeTrace, foldStats, List.map_append, List.sum_append, advanceDirectMeasured_fst, hstep.2, hrest.2]; rfl

private theorem nodeDirectProbeTrace_spec (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) :
    (nodeDirectProbeTrace m d b w children).length =
        (nodeDirectMeasured m d b w children).2.dedupProbes ∧
      ((nodeDirectProbeTrace m d b w children).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (nodeDirectMeasured m d b w children).2.keyEntryPairs := by
  unfold nodeDirectProbeTrace nodeDirectMeasured Round22.dedupHistEntries
  dsimp only
  simp only [directTopDistsCounted_fst]
  have hkept : (Round22.dedupAux canonCounted [] ((directTopDists m d b).map (distToHistEntries w))).kept =
      dedupByKey canon ((directTopDists m d b).map (distToHistEntries w)) := by
    have h1 := (Round22.dedupHistEntries_old ((directTopDists m d b).map (distToHistEntries w))).1
    simpa [Round22.dedupHistEntries, dedupHistCounted_fst] using h1
  rw [hkept]
  have hfold := foldDirectProbeTrace_spec children (dedupByKey canon ((directTopDists m d b).map (distToHistEntries w)))
  constructor
  · rw [List.length_append, Round22.dedupAuxPairs_length, hfold.1]; rfl
  · rw [List.map_append, List.sum_append, Round22.dedupAuxPairs_entries, hfold.2]; rfl

private theorem orbitTableDirectProbeTrace_spec {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    (orbitTableDirectProbeTrace R H s m v).length =
        (orbitTableDirectCounted R H s m v).2.dedupProbes ∧
      ((orbitTableDirectProbeTrace R H s m v).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (orbitTableDirectCounted R H s m v).2.keyEntryPairs := by
  rw [orbitTableDirectProbeTrace, orbitTableDirectCounted]
  have hchL : ((childrenList R v).attach.flatMap fun u => orbitTableDirectProbeTrace R H s m u.val).length =
      (collectStats ((childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val)).2.dedupProbes := by
    rw [dedupProbes_collectStats]
    simp only [List.length_flatMap, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro u _
    exact (orbitTableDirectProbeTrace_spec R H s m u.val).1
  have hchE : (((childrenList R v).attach.flatMap fun u => orbitTableDirectProbeTrace R H s m u.val).map
        fun q => (Round22.eqEntries q.1 q.2).2).sum =
      (collectStats ((childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val)).2.keyEntryPairs := by
    rw [collectStats_keyEntryPairs, sum_map_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    exact (orbitTableDirectProbeTrace_spec R H s m u.val).2
  have hchList : (collectStats ((childrenList R v).attach.map fun u => orbitTableDirectCounted R H s m u.val)).1 =
      (childrenList R v).map (orbitTableDirect R H s m) := by
    simp only [collectStats_fst, List.map_map, Function.comp_def, orbitTableDirectCounted_fst,
      List.attach_map_val]
  have hnode := nodeDirectProbeTrace_spec m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
    ((childrenList R v).map (orbitTableDirect R H s m))
  constructor
  · rw [List.length_append, hchL, hnode.1, ← hchList]
    change _ = 0 + _ + _
    rw [Nat.zero_add]
  · rw [List.map_append, List.sum_append, hchE, hnode.2, ← hchList]
    change _ = 0 + _ + _
    rw [Nat.zero_add]
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem directRootProbeTrace_spec {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) :
    (directRootProbeTrace R H s m).length = (directRootTablesCounted R H s m).2.dedupProbes ∧
      ((directRootProbeTrace R H s m).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (directRootTablesCounted R H s m).2.keyEntryPairs := by
  unfold directRootProbeTrace directRootTablesCounted
  constructor
  · rw [dedupProbes_collectStats]
    simp only [List.length_flatMap, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro u _
    change (orbitTableDirectProbeTrace R H s m u).length = 0 + (orbitTableDirectCounted R H s m u).2.dedupProbes
    rw [Nat.zero_add, (orbitTableDirectProbeTrace_spec R H s m u).1]
  · rw [collectStats_keyEntryPairs, sum_map_flatMap, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    change ((orbitTableDirectProbeTrace R H s m u).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
      0 + (orbitTableDirectCounted R H s m u).2.keyEntryPairs
    rw [Nat.zero_add, (orbitTableDirectProbeTrace_spec R H s m u).2]

theorem singlePassProbeTrace_spec {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) :
    (singlePassProbeTrace R H s m).length = (solveOrbitOptCertSinglePassCounted R H s m).2.dedupProbes ∧
      ((singlePassProbeTrace R H s m).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (solveOrbitOptCertSinglePassCounted R H s m).2.keyEntryPairs := by
  have hP : (solveOrbitOptCertSinglePassCounted R H s m).2.dedupProbes =
      if ((childrenList R R.root).map H).sum = m then
        (directRootTablesCounted R H s m).2.dedupProbes
      else 0 := by
    have hf := congrFun (solveOrbitOptCertSinglePassCounted_forward R H s m) .dedupProbes
    change (solveOrbitOptCertSinglePassCounted R H s m).2.dedupProbes = _ at hf
    rw [hf]
    split_ifs <;> rfl
  have hE := solveOrbitOptCertSinglePassCounted_keyEntryPairs R H s m
  unfold keyEntryPairsPassTotal at hE
  unfold singlePassProbeTrace
  split_ifs with hm
  · rw [if_pos hm] at hP hE
    rw [hP, hE]
    exact directRootProbeTrace_spec R H s m
  · rw [if_neg hm] at hP hE
    simp [hP, hE]

theorem twoPassProbeTrace_spec {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) :
    (twoPassProbeTrace R H s m).length = (solveOrbitOptCertCounted R H s m).2.dedupProbes ∧
      ((twoPassProbeTrace R H s m).map fun q => (Round22.eqEntries q.1 q.2).2).sum =
        (solveOrbitOptCertCounted R H s m).2.keyEntryPairs := by
  have hP : (solveOrbitOptCertCounted R H s m).2.dedupProbes =
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => (directRootTablesCounted R H s m).2.dedupProbes
        | .allQ | .lower _ => 2 * (directRootTablesCounted R H s m).2.dedupProbes
      else 0 := by
    have hf := congrFun (solveOrbitOptCertCounted_forward R H s m) .dedupProbes
    change (solveOrbitOptCertCounted R H s m).2.dedupProbes = _ at hf
    rw [hf]
    split_ifs
    · cases orbitRegion R H s m
      · rfl
      · change (directRootTablesCounted R H s m).2.dedupProbes +
          (directRootTablesCounted R H s m).2.dedupProbes = _
        rw [Nat.two_mul]
      · change (directRootTablesCounted R H s m).2.dedupProbes +
          (directRootTablesCounted R H s m).2.dedupProbes = _
        rw [Nat.two_mul]
    · rfl
  have hE := solveOrbitOptCertCounted_keyEntryPairs R H s m
  have hd := directRootProbeTrace_spec R H s m
  unfold keyEntryPairsPassTotal at hE
  unfold twoPassProbeTrace
  split_ifs with hm
  · rw [if_pos hm] at hP hE
    rw [hP, hE]
    cases orbitRegion R H s m
    · exact hd
    · constructor
      · rw [List.length_append, hd.1, Nat.two_mul]
      · rw [List.map_append, List.sum_append, hd.2, Nat.two_mul]
    · constructor
      · rw [List.length_append, hd.1, Nat.two_mul]
      · rw [List.map_append, List.sum_append, hd.2, Nat.two_mul]
  · rw [if_neg hm] at hP hE
    simp [hP, hE]

/-- Whole-run probed-key-only `E ≤ ∑ min(|x_i|, |y_i|)` and `E ≤ S * P` for the single-pass solver. -/
theorem solveOrbitOptCertSinglePassCounted_keyEntryPairs_bounds {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m S : Nat) :
    let st := (solveOrbitOptCertSinglePassCounted R H s m).2
    st.keyEntryPairs ≤ ((singlePassProbeTrace R H s m).map fun p => min p.1.length p.2.length).sum ∧
    ((∀ p ∈ singlePassProbeTrace R H s m, min p.1.length p.2.length ≤ S) →
      st.keyEntryPairs ≤ S * st.dedupProbes) := by
  have hsp := singlePassProbeTrace_spec R H s m
  dsimp only
  rw [← hsp.1, ← hsp.2]
  exact ⟨Round22.sum_eqEntries_le_sum_min _, Round22.sum_eqEntries_le_mul_length _ S⟩

/-- Whole-run probed-key-only `E ≤ ∑ min(|x_i|, |y_i|)` and `E ≤ S * P` for the two-pass solver. -/
theorem solveOrbitOptCertCounted_keyEntryPairs_bounds {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m S : Nat) :
    let st := (solveOrbitOptCertCounted R H s m).2
    st.keyEntryPairs ≤ ((twoPassProbeTrace R H s m).map fun p => min p.1.length p.2.length).sum ∧
    ((∀ p ∈ twoPassProbeTrace R H s m, min p.1.length p.2.length ≤ S) →
      st.keyEntryPairs ≤ S * st.dedupProbes) := by
  have htp := twoPassProbeTrace_spec R H s m
  dsimp only
  rw [← htp.1, ← htp.2]
  exact ⟨Round22.sum_eqEntries_le_sum_min _, Round22.sum_eqEntries_le_mul_length _ S⟩

namespace KeyEntryPairsRegressions
open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

theorem root_mismatch :
    (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.keyEntryPairs = 0 ∧
      (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.keyEntryPairs = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem deep_failure_pathFour :
    let one := (solveOrbitOptCertSinglePassCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2
    let two := (solveOrbitOptCertCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2
    orbitRegion pathFour ![0,1,0,1] ![0,0,0,1] 1 = .emptyQ ∧
      one.keyEntryPairs = two.keyEntryPairs := by
  refine ⟨ForwardRegressions.deep_failure_work.1, ?_⟩
  rw [solveOrbitOptCertSinglePassCounted_keyEntryPairs, solveOrbitOptCertCounted_keyEntryPairs,
    if_pos (by decide +kernel), if_pos (by decide +kernel), ForwardRegressions.deep_failure_work.1]

theorem feasible_negative_budget :
    (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 2).2.keyEntryPairs =
      2 * (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 2).2.keyEntryPairs := by
  rw [solveOrbitOptCertCounted_keyEntryPairs, solveOrbitOptCertSinglePassCounted_keyEntryPairs,
    if_pos (by decide +kernel), if_pos (by decide +kernel)]
  have hr : orbitRegion centerThree ![1,0,1] ![-3,0,-2] 2 = .lower (-2) := by decide +kernel
  rw [hr]

end KeyEntryPairsRegressions

#print axioms joinSourcedMeasured_keyEntryPairs
#print axioms advanceSourcedMeasured_keyEntryPairs
#print axioms foldStats_keyEntryPairs
#print axioms nodeSourcedMeasured_keyEntryPairs
#print axioms orbitTableSourcedCounted_keyEntryPairs
#print axioms sourcedRootTablesCounted_keyEntryPairs
#print axioms keyEntryPairs_no_children
#print axioms solveOrbitOptCertSinglePassCounted_keyEntryPairs
#print axioms solveOrbitOptCertCounted_keyEntryPairs
#print axioms directRootProbeTrace_spec
#print axioms singlePassProbeTrace_spec
#print axioms twoPassProbeTrace_spec
#print axioms solveOrbitOptCertSinglePassCounted_keyEntryPairs_bounds
#print axioms solveOrbitOptCertCounted_keyEntryPairs_bounds
#print axioms KeyEntryPairsRegressions.root_mismatch
#print axioms KeyEntryPairsRegressions.deep_failure_pathFour
#print axioms KeyEntryPairsRegressions.feasible_negative_budget

/-! ## Round 23: Replay filter visits & pattern probes on both real solvers -/

section Round23ReplaySolvers

@[simp] theorem collectStats_replayFilterVisits {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).2.replayFilterVisits = (xs.map fun x => x.2.replayFilterVisits).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectStats, List.map_cons, List.sum_cons]
    change x.2.replayFilterVisits + (collectStats xs).2.replayFilterVisits = _
    rw [ih]

@[simp] theorem collectStats_replayPatternProbes {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).2.replayPatternProbes = (xs.map fun x => x.2.replayPatternProbes).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [collectStats, List.map_cons, List.sum_cons]
    change x.2.replayPatternProbes + (collectStats xs).2.replayPatternProbes = _
    rw [ih]

private theorem list_sum_zero_of_all_zero {α : Type*} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.zero_add]

@[simp] theorem joinDirectMeasured_replay_zero (p c : HistEntries) :
    (joinDirectMeasured p c).2.replayFilterVisits = 0 ∧
      (joinDirectMeasured p c).2.replayPatternProbes = 0 := ⟨rfl, rfl⟩

@[simp] theorem joinSourcedMeasured_replay_zero {N : Nat} (p c : SourcedHist N) :
    (joinSourcedMeasured p c).2.replayFilterVisits = 0 ∧
      (joinSourcedMeasured p c).2.replayPatternProbes = 0 := ⟨rfl, rfl⟩

@[simp] theorem advanceDirectMeasured_replay_zero (prev child : List HistEntries) :
    (advanceDirectMeasured prev child).2.replayFilterVisits = 0 ∧
      (advanceDirectMeasured prev child).2.replayPatternProbes = 0 := by
  unfold advanceDirectMeasured
  dsimp only
  constructor
  · change (collectStats _).2.replayFilterVisits + 0 = 0
    rw [Nat.add_zero, collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨c, _, rfl⟩
    rfl
  · change (collectStats _).2.replayPatternProbes + 0 = 0
    rw [Nat.add_zero, collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨c, _, rfl⟩
    rfl

@[simp] theorem advanceSourcedMeasured_replay_zero {N : Nat} (prev child : List (SourcedHist N)) :
    (advanceSourcedMeasured prev child).2.replayFilterVisits = 0 ∧
      (advanceSourcedMeasured prev child).2.replayPatternProbes = 0 := by
  unfold advanceSourcedMeasured
  dsimp only
  constructor
  · change (collectStats _).2.replayFilterVisits + 0 = 0
    rw [Nat.add_zero, collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨c, _, rfl⟩
    rfl
  · change (collectStats _).2.replayPatternProbes + 0 = 0
    rw [Nat.add_zero, collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨p, _, hx'⟩
    rcases List.mem_map.mp hx' with ⟨c, _, rfl⟩
    rfl

private theorem foldStats_replay_zero {α β : Type*} (f : α → β → α × EntryStats)
    (hf : ∀ a b, (f a b).2.replayFilterVisits = 0 ∧ (f a b).2.replayPatternProbes = 0)
    (xs : List β) (a : α) :
    (foldStats f xs a).2.replayFilterVisits = 0 ∧
      (foldStats f xs a).2.replayPatternProbes = 0 := by
  induction xs generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have h1 := hf a x
    have h2 := ih (f a x).1
    constructor
    · change (f a x).2.replayFilterVisits + (foldStats f xs (f a x).1).2.replayFilterVisits = 0
      rw [h1.1, h2.1]
    · change (f a x).2.replayPatternProbes + (foldStats f xs (f a x).1).2.replayPatternProbes = 0
      rw [h1.2, h2.2]

@[simp] theorem nodeDirectMeasured_replay_zero (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) :
    (nodeDirectMeasured m d b w children).2.replayFilterVisits = 0 ∧
      (nodeDirectMeasured m d b w children).2.replayPatternProbes = 0 := by
  unfold nodeDirectMeasured
  dsimp only
  exact ⟨by
      change 0 + (foldStats advanceDirectMeasured children _).2.replayFilterVisits = 0
      rw [Nat.zero_add, (foldStats_replay_zero advanceDirectMeasured advanceDirectMeasured_replay_zero children _).1],
    by
      change 0 + (foldStats advanceDirectMeasured children _).2.replayPatternProbes = 0
      rw [Nat.zero_add, (foldStats_replay_zero advanceDirectMeasured advanceDirectMeasured_replay_zero children _).2]⟩

@[simp] theorem nodeSourcedMeasured_replay_zero {N : Nat} (v : Fin N) (m d : Nat) (b : Bool)
    (w : ℚ) (children : List (List (SourcedHist N))) :
    (nodeSourcedMeasured v m d b w children).2.replayFilterVisits = 0 ∧
      (nodeSourcedMeasured v m d b w children).2.replayPatternProbes = 0 := by
  unfold nodeSourcedMeasured
  dsimp only
  exact ⟨by
      change 0 + (foldStats advanceSourcedMeasured children _).2.replayFilterVisits = 0
      rw [Nat.zero_add, (foldStats_replay_zero advanceSourcedMeasured advanceSourcedMeasured_replay_zero children _).1],
    by
      change 0 + (foldStats advanceSourcedMeasured children _).2.replayPatternProbes = 0
      rw [Nat.zero_add, (foldStats_replay_zero advanceSourcedMeasured advanceSourcedMeasured_replay_zero children _).2]⟩

@[simp] theorem orbitTableDirectCounted_replay_zero {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    (orbitTableDirectCounted R H s m v).2.replayFilterVisits = 0 ∧
      (orbitTableDirectCounted R H s m v).2.replayPatternProbes = 0 := by
  rw [orbitTableDirectCounted]
  have hc1 : (collectStats ((childrenList R v).attach.map fun u =>
      orbitTableDirectCounted R H s m u.val)).2.replayFilterVisits = 0 := by
    rw [collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact (orbitTableDirectCounted_replay_zero R H s m u.val).1
  have hc2 : (collectStats ((childrenList R v).attach.map fun u =>
      orbitTableDirectCounted R H s m u.val)).2.replayPatternProbes = 0 := by
    rw [collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact (orbitTableDirectCounted_replay_zero R H s m u.val).2
  constructor
  · change 0 + _ + _ = 0
    rw [Nat.zero_add, hc1, (nodeDirectMeasured_replay_zero ..).1]
  · change 0 + _ + _ = 0
    rw [Nat.zero_add, hc2, (nodeDirectMeasured_replay_zero ..).2]
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

@[simp] theorem orbitTableSourcedCounted_replay_zero {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    (orbitTableSourcedCounted R H s m v).2.replayFilterVisits = 0 ∧
      (orbitTableSourcedCounted R H s m v).2.replayPatternProbes = 0 := by
  rw [orbitTableSourcedCounted]
  have hc1 : (collectStats ((childrenList R v).attach.map fun u =>
      orbitTableSourcedCounted R H s m u.val)).2.replayFilterVisits = 0 := by
    rw [collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact (orbitTableSourcedCounted_replay_zero R H s m u.val).1
  have hc2 : (collectStats ((childrenList R v).attach.map fun u =>
      orbitTableSourcedCounted R H s m u.val)).2.replayPatternProbes = 0 := by
    rw [collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    exact (orbitTableSourcedCounted_replay_zero R H s m u.val).2
  constructor
  · change 0 + _ + _ = 0
    rw [Nat.zero_add, hc1, (nodeSourcedMeasured_replay_zero ..).1]
  · change 0 + _ + _ = 0
    rw [Nat.zero_add, hc2, (nodeSourcedMeasured_replay_zero ..).2]
termination_by R.rank v
decreasing_by all_goals exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

@[simp] theorem directRootTablesCounted_replay_zero {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (directRootTablesCounted R H s m).2.replayFilterVisits = 0 ∧
      (directRootTablesCounted R H s m).2.replayPatternProbes = 0 := by
  unfold directRootTablesCounted
  constructor
  · rw [collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    change 0 + (orbitTableDirectCounted R H s m u).2.replayFilterVisits = 0
    rw [Nat.zero_add, (orbitTableDirectCounted_replay_zero R H s m u).1]
  · rw [collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    change 0 + (orbitTableDirectCounted R H s m u).2.replayPatternProbes = 0
    rw [Nat.zero_add, (orbitTableDirectCounted_replay_zero R H s m u).2]

@[simp] theorem sourcedRootTablesCounted_replay_zero {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (sourcedRootTablesCounted R H s m).2.replayFilterVisits = 0 ∧
      (sourcedRootTablesCounted R H s m).2.replayPatternProbes = 0 := by
  unfold sourcedRootTablesCounted
  constructor
  · rw [collectStats_replayFilterVisits]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    change 0 + (orbitTableSourcedCounted R H s m u).2.replayFilterVisits = 0
    rw [Nat.zero_add, (orbitTableSourcedCounted_replay_zero R H s m u).1]
  · rw [collectStats_replayPatternProbes]
    apply list_sum_zero_of_all_zero
    intro x hx
    rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
    change 0 + (orbitTableSourcedCounted R H s m u).2.replayPatternProbes = 0
    rw [Nat.zero_add, (orbitTableSourcedCounted_replay_zero R H s m u).2]

/-- Single-assembly replay statistics for the canonical sourced root tables at budget `T`. -/
def replayAssemblyStats {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (T : ℚ) : Round23.ReplayStats :=
  (Round23.assembleCertFromTablesMeasured R s T
    ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u))).2

private theorem assembleMeasured_replay {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    (assembleMeasured R s T tables).2.replayFilterVisits =
        (Round23.assembleCertFromTablesMeasured R s T tables).2.filterVisits ∧
      (assembleMeasured R s T tables).2.replayPatternProbes =
        (Round23.assembleCertFromTablesMeasured R s T tables).2.patternProbes := by
  unfold assembleMeasured
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> exact ⟨rfl, rfl⟩

/-- Single-pass optimal solver replay counts: `(0, 0)` on mismatch or `emptyQ`,
and `replayAssemblyStats` on `allQ` (`T = 0`) or `lower q` (`T = q`). -/
theorem solveOrbitOptCertSinglePassCounted_replay {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    let st := (solveOrbitOptCertSinglePassCounted R H s m).2
    let target :=
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => (0 : Round23.ReplayStats)
        | .allQ => replayAssemblyStats R H s m 0
        | .lower q => replayAssemblyStats R H s m q
      else 0
    st.replayFilterVisits = target.filterVisits ∧
      st.replayPatternProbes = target.patternProbes := by
  unfold solveOrbitOptCertSinglePassCounted replayAssemblyStats
  dsimp only
  split_ifs with hm
  · have hreg : (sourcedRootTablesCounted R H s m).1.foldl
        (fun z ut => interRegion z (branchRegion (ut.2.map SourcedHist.hist))) .allQ =
        orbitRegion R H s m := by
      simp [orbitRegion, hm, List.foldl_map, orbitTableSourced_map_hist]
    rw [hreg]
    have h0 := sourcedRootTablesCounted_replay_zero R H s m
    cases orbitRegion R H s m with
    | emptyQ =>
      exact ⟨by change _ + 0 = 0; rw [h0.1], by change _ + 0 = 0; rw [h0.2]⟩
    | allQ =>
      have ha := assembleMeasured_replay R s 0 (sourcedRootTablesCounted R H s m).1
      rw [sourcedRootTablesCounted_fst] at ha
      exact ⟨by change _ + _ = _; rw [h0.1, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.1,
             by change _ + _ = _; rw [h0.2, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.2⟩
    | lower q =>
      have ha := assembleMeasured_replay R s q (sourcedRootTablesCounted R H s m).1
      rw [sourcedRootTablesCounted_fst] at ha
      exact ⟨by change _ + _ = _; rw [h0.1, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.1,
             by change _ + _ = _; rw [h0.2, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.2⟩
  · exact ⟨rfl, rfl⟩

/-- Two-pass optimal solver replay counts: identical `(F, F)` to single-pass on every regime. -/
theorem solveOrbitOptCertCounted_replay {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    let st := (solveOrbitOptCertCounted R H s m).2
    let target :=
      if ((childrenList R R.root).map H).sum = m then
        match orbitRegion R H s m with
        | .emptyQ => (0 : Round23.ReplayStats)
        | .allQ => replayAssemblyStats R H s m 0
        | .lower q => replayAssemblyStats R H s m q
      else 0
    st.replayFilterVisits = target.filterVisits ∧
      st.replayPatternProbes = target.patternProbes := by
  unfold solveOrbitOptCertCounted replayAssemblyStats
  dsimp only
  split_ifs with hm
  · have hreg : (directRootTablesCounted R H s m).1.foldl
        (fun z xs => interRegion z (branchRegion xs)) .allQ = orbitRegion R H s m := by
      simp [orbitRegion, hm, List.foldl_map]
    rw [hreg]
    have hd := directRootTablesCounted_replay_zero R H s m
    have hs := sourcedRootTablesCounted_replay_zero R H s m
    cases orbitRegion R H s m with
    | emptyQ => exact hd
    | allQ =>
      have ha := assembleMeasured_replay R s 0 (sourcedRootTablesCounted R H s m).1
      rw [sourcedRootTablesCounted_fst] at ha
      exact ⟨by change _ + _ + _ = _; rw [hd.1, hs.1, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.1,
             by change _ + _ + _ = _; rw [hd.2, hs.2, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.2⟩
    | lower q =>
      have ha := assembleMeasured_replay R s q (sourcedRootTablesCounted R H s m).1
      rw [sourcedRootTablesCounted_fst] at ha
      exact ⟨by change _ + _ + _ = _; rw [hd.1, hs.1, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.1,
             by change _ + _ + _ = _; rw [hd.2, hs.2, Nat.zero_add]; simpa [finishMeasured, sourcedRootTablesCounted_fst] using ha.2⟩
  · exact ⟨rfl, rfl⟩

/-- Both real solvers incur the exact same `(F, F)` replay filter visits and pattern probes
on every input `(R, H, s, m)`. -/
theorem solveOrbitOptCert_replay_eq {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertCounted R H s m).2.replayFilterVisits =
        (solveOrbitOptCertSinglePassCounted R H s m).2.replayFilterVisits ∧
      (solveOrbitOptCertCounted R H s m).2.replayPatternProbes =
        (solveOrbitOptCertSinglePassCounted R H s m).2.replayPatternProbes := by
  have h1 := solveOrbitOptCertSinglePassCounted_replay R H s m
  have h2 := solveOrbitOptCertCounted_replay R H s m
  exact ⟨h2.1.trans h1.1.symm, h2.2.trans h1.2.symm⟩

end Round23ReplaySolvers

namespace ReplayCostRegressions
open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

theorem root_mismatch :
    (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.replayFilterVisits = 0 ∧
      (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.replayFilterVisits = 0 ∧
      (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.replayPatternProbes = 0 ∧
      (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 3).2.replayPatternProbes = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem deep_failure_pathFour :
    let one := (solveOrbitOptCertSinglePassCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2
    let two := (solveOrbitOptCertCounted pathFour ![0,1,0,1] ![0,0,0,1] 1).2
    orbitRegion pathFour ![0,1,0,1] ![0,0,0,1] 1 = .emptyQ ∧
      one.replayFilterVisits = 0 ∧ two.replayFilterVisits = 0 ∧
      one.replayPatternProbes = 0 ∧ two.replayPatternProbes = 0 := by
  have h1 := solveOrbitOptCertSinglePassCounted_replay pathFour ![0,1,0,1] ![0,0,0,1] 1
  have h2 := solveOrbitOptCertCounted_replay pathFour ![0,1,0,1] ![0,0,0,1] 1
  have hr := ForwardRegressions.deep_failure_work.1
  have hm : ((childrenList pathFour pathFour.root).map ![0,1,0,1]).sum = 1 := by decide +kernel
  simp only [hm, ↓reduceIte, hr] at h1 h2
  exact ⟨hr, h1.1, h2.1, h1.2, h2.2⟩

theorem feasible_negative_budget_equal :
    let one := (solveOrbitOptCertSinglePassCounted centerThree ![1,0,1] ![-3,0,-2] 2).2
    let two := (solveOrbitOptCertCounted centerThree ![1,0,1] ![-3,0,-2] 2).2
    one.replayFilterVisits = two.replayFilterVisits ∧
      one.replayPatternProbes = two.replayPatternProbes := by
  have h := solveOrbitOptCert_replay_eq centerThree ![1,0,1] ![-3,0,-2] 2
  exact ⟨h.1.symm, h.2.symm⟩

end ReplayCostRegressions

#print axioms directRootTablesCounted_replay_zero
#print axioms sourcedRootTablesCounted_replay_zero
#print axioms solveOrbitOptCertSinglePassCounted_replay
#print axioms solveOrbitOptCertCounted_replay
#print axioms solveOrbitOptCert_replay_eq
#print axioms ReplayCostRegressions.root_mismatch
#print axioms ReplayCostRegressions.deep_failure_pathFour
#print axioms ReplayCostRegressions.feasible_negative_budget_equal
end UAVProof.TreeBudgetOrbitPrototype
