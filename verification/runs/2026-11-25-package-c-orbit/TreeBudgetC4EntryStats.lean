import TreeBudgetC4ReplayForest
import TreeBudgetC4TransportStats
import Round22Core
import Round23Core

/-! Single-traversal instrumentation. Statistics live outside `Option`, including on failure.
The two timed entry points remain the original uninstrumented functions. -/
namespace UAVProof.TreeBudgetOrbitPrototype
open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetCertificate
open UAVProof.TreeBudgetSubtreeState UAVProof.TreeBudgetSubtreeExecutable

/-- Exact recursive invocation count of `enumTopDistsAux`, including failed leaves. -/
def enumTopDistsCalls : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | j + 1, r, b =>
    let hi := min r (b / (j + 1))
    1 + ((List.range (hi + 1)).map fun k =>
      enumTopDistsCalls j (r - k) (b - (j + 1) * k)).sum

/-- Single-pass counted refinement of `enumTopDistsAux`: returns `(distributions, calls)`. -/
def enumTopDistsAuxCounted : Nat → Nat → Nat → List TopDist × Nat
  | 0, r, b =>
    (if b = 0 then [addDist 0 r []] else [], 1)
  | j + 1, r, b =>
    let hi := min r (b / (j + 1))
    let chunks := (List.range (hi + 1)).map fun k =>
      let child := enumTopDistsAuxCounted j (r - k) (b - (j + 1) * k)
      (child.1.map (addDist (j + 1) k), child.2)
    (chunks.flatMap Prod.fst, 1 + (chunks.map Prod.snd).sum)

/-- Single-pass counted refinement of `directTopDists`: root children bypass `enumTopDistsAux`
(`0` auxiliary calls, even when `d > m`), while deeper nodes invoke `enumTopDistsAuxCounted`. -/
def directTopDistsCounted (m d : Nat) (isRootChild : Bool) : List TopDist × Nat :=
  if isRootChild then (directTopDists m d true, 0)
  else enumTopDistsAuxCounted d m d

@[simp] theorem enumTopDistsAuxCounted_fst (j r b : Nat) :
    (enumTopDistsAuxCounted j r b).1 = enumTopDistsAux j r b := by
  induction j generalizing r b with
  | zero => rfl
  | succ j ih =>
    simp only [enumTopDistsAuxCounted, enumTopDistsAux, List.flatMap_map]
    congr 1
    funext k
    rw [ih]

@[simp] theorem enumTopDistsAuxCounted_snd (j r b : Nat) :
    (enumTopDistsAuxCounted j r b).2 = enumTopDistsCalls j r b := by
  induction j generalizing r b with
  | zero => rfl
  | succ j ih =>
    simp only [enumTopDistsAuxCounted, enumTopDistsCalls, List.map_map, Function.comp_def]
    congr 1
    congr 1
    apply List.map_congr_left
    intro k _
    exact ih (r - k) (b - (j + 1) * k)

@[simp] theorem directTopDistsCounted_fst (m d : Nat) (isRootChild : Bool) :
    (directTopDistsCounted m d isRootChild).1 = directTopDists m d isRootChild := by
  cases isRootChild <;> simp [directTopDistsCounted, directTopDists]

@[simp] theorem directTopDistsCounted_snd (m d : Nat) (isRootChild : Bool) :
    (directTopDistsCounted m d isRootChild).2 =
      if isRootChild then 0 else enumTopDistsCalls d m d := by
  cases isRootChild <;> simp [directTopDistsCounted]

structure EntryStats where
  rootDirectCalls : Nat := 0
  rootSourcedCalls : Nat := 0
  nodeDirectCalls : Nat := 0
  nodeSourcedCalls : Nat := 0
  seedAuxCalls : Nat := 0
  seedsRaw : Nat := 0
  seedsUnique : Nat := 0
  enumeration : EnumStats := 0
  rawA : Nat := 0
  pairUniqueB : Nat := 0
  prefixUniqueD : Nat := 0
  canonComps : Nat := 0
  dedupProbes : Nat := 0
  keyEntryPairs : Nat := 0
  sourcedNodesCreated : Nat := 0
  summedSourcedEntriesAtReturn : Nat := 0
  summedUnfoldedSourceNodesAtReturn : Nat := 0
  replayRawSegments : Nat := 0
  replayFilterVisits : Nat := 0
  replayPatternProbes : Nat := 0
  certRows : Nat := 0
  selectedSeedCount : Nat := 0
  selectedJoinCount : Nat := 0
  selectedSeedEntries : Nat := 0
  selectedPosCells : Nat := 0
  selectedPosAxes : Nat := 0
  selectedDepthSeedEntries : Nat := 0
  selectedDepthCells : Nat := 0
  selectedDepthAxes : Nat := 0
  deriving Repr, DecidableEq

instance : Zero EntryStats := ⟨{}⟩
instance : Add EntryStats := ⟨fun a b => {
  rootDirectCalls := a.rootDirectCalls + b.rootDirectCalls
  rootSourcedCalls := a.rootSourcedCalls + b.rootSourcedCalls
  nodeDirectCalls := a.nodeDirectCalls + b.nodeDirectCalls
  nodeSourcedCalls := a.nodeSourcedCalls + b.nodeSourcedCalls
  seedAuxCalls := a.seedAuxCalls + b.seedAuxCalls
  seedsRaw := a.seedsRaw + b.seedsRaw
  seedsUnique := a.seedsUnique + b.seedsUnique
  enumeration := a.enumeration + b.enumeration
  rawA := a.rawA + b.rawA
  pairUniqueB := a.pairUniqueB + b.pairUniqueB
  prefixUniqueD := a.prefixUniqueD + b.prefixUniqueD
  canonComps := a.canonComps + b.canonComps
  dedupProbes := a.dedupProbes + b.dedupProbes
  keyEntryPairs := a.keyEntryPairs + b.keyEntryPairs
  sourcedNodesCreated := a.sourcedNodesCreated + b.sourcedNodesCreated
  summedSourcedEntriesAtReturn := a.summedSourcedEntriesAtReturn + b.summedSourcedEntriesAtReturn
  summedUnfoldedSourceNodesAtReturn := a.summedUnfoldedSourceNodesAtReturn + b.summedUnfoldedSourceNodesAtReturn
  replayRawSegments := a.replayRawSegments + b.replayRawSegments
  replayFilterVisits := a.replayFilterVisits + b.replayFilterVisits
  replayPatternProbes := a.replayPatternProbes + b.replayPatternProbes
  certRows := a.certRows + b.certRows
  selectedSeedCount := a.selectedSeedCount + b.selectedSeedCount
  selectedJoinCount := a.selectedJoinCount + b.selectedJoinCount
  selectedSeedEntries := a.selectedSeedEntries + b.selectedSeedEntries
  selectedPosCells := a.selectedPosCells + b.selectedPosCells
  selectedPosAxes := a.selectedPosAxes + b.selectedPosAxes
  selectedDepthSeedEntries := a.selectedDepthSeedEntries + b.selectedDepthSeedEntries
  selectedDepthCells := a.selectedDepthCells + b.selectedDepthCells
  selectedDepthAxes := a.selectedDepthAxes + b.selectedDepthAxes }⟩

def collectStats {α : Type*} : List (α × EntryStats) → List α × EntryStats
  | [] => ([], 0)
  | x :: xs => let rest := collectStats xs; (x.1 :: rest.1, x.2 + rest.2)

@[simp] theorem collectStats_fst {α : Type*} (xs : List (α × EntryStats)) :
    (collectStats xs).1 = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collectStats, ih]

def foldStats {α β : Type*} (f : α → β → α × EntryStats) :
    List β → α → α × EntryStats
  | [], a => (a, 0)
  | x :: xs, a => let step := f a x; let rest := foldStats f xs step.1
                 (rest.1, step.2 + rest.2)

theorem foldStats_fst {α β : Type*} (f : α → β → α × EntryStats)
    (g : α → β → α) (h : ∀ a b, (f a b).1 = g a b) (xs : List β) (a : α) :
    (foldStats f xs a).1 = xs.foldl g a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [foldStats, ih, h]

def joinDirectMeasured (p c : HistEntries) : List HistEntries × EntryStats :=
  let tables := histJoinTablesCounted p c
  let raw := tables.1.map fun M => tableToEntries (c.map Prod.fst) (p.map Prod.fst) M []
  let out := Round22.dedupHistEntries raw
  (out.kept, { enumeration := tables.2, rawA := raw.length, pairUniqueB := out.kept.length
               canonComps := out.canonComps, dedupProbes := out.probes,
               keyEntryPairs := out.entries })

def joinSourcedMeasured {N : Nat} (p c : SourcedHist N) : List (SourcedHist N) × EntryStats :=
  let tables := histJoinTablesCounted p.hist c.hist
  let rows := p.hist.map Prod.fst
  let cols := c.hist.map Prod.fst
  let raw := tables.1.map fun M =>
    (⟨tableToEntries cols rows M [],
      .join p.source c.source rows cols (tableToCoarseCells rows cols M)⟩ : SourcedHist N)
  let out := Round22.dedupSourcedEntries raw
  (out.kept, { enumeration := tables.2, rawA := raw.length, pairUniqueB := out.kept.length
               canonComps := out.canonComps, dedupProbes := out.probes,
               keyEntryPairs := out.entries, sourcedNodesCreated := raw.length })

@[simp] theorem joinDirectMeasured_fst (p c : HistEntries) :
    (joinDirectMeasured p c).1 = histJoinExecDedup p c := by
  simp [joinDirectMeasured, (Round22.dedupHistEntries_old _).1, dedupHistCounted_fst,
    histJoinTablesCounted_fst, histJoinExecDedup, histJoinExec]

@[simp] theorem joinSourcedMeasured_fst {N : Nat} (p c : SourcedHist N) :
    (joinSourcedMeasured p c).1 = histJoinSourced p c := by
  simp [joinSourcedMeasured, (Round22.dedupSourcedEntries_old _).1, dedupSourcedCounted_fst,
    histJoinTablesCounted_fst, histJoinSourced]

def advanceDirectMeasured (prev child : List HistEntries) : List HistEntries × EntryStats :=
  let pairs := collectStats (prev.flatMap fun p => child.map fun c => joinDirectMeasured p c)
  let out := Round22.dedupHistEntries pairs.1.flatten
  (out.kept, pairs.2 + {
    prefixUniqueD := out.kept.length
    canonComps := out.canonComps
    dedupProbes := out.probes
    keyEntryPairs := out.entries })

def advanceSourcedMeasured {N : Nat} (prev child : List (SourcedHist N)) :
    List (SourcedHist N) × EntryStats :=
  let pairs := collectStats (prev.flatMap fun p => child.map fun c => joinSourcedMeasured p c)
  let out := Round22.dedupSourcedEntries pairs.1.flatten
  (out.kept, pairs.2 + {
    prefixUniqueD := out.kept.length
    canonComps := out.canonComps
    dedupProbes := out.probes
    keyEntryPairs := out.entries })

@[simp] theorem advanceDirectMeasured_fst (prev child : List HistEntries) :
    (advanceDirectMeasured prev child).1 = advanceExecDedup prev child := by
  simp [advanceDirectMeasured, (Round22.dedupHistEntries_old _).1, dedupHistCounted_fst,
    advanceExecDedup, List.map_flatMap, List.map_map, List.flatten_eq_flatMap, List.flatMap_assoc,
    List.flatMap_map]

@[simp] theorem advanceSourcedMeasured_fst {N : Nat} (prev child : List (SourcedHist N)) :
    (advanceSourcedMeasured prev child).1 = advanceSourced prev child := by
  simp [advanceSourcedMeasured, (Round22.dedupSourcedEntries_old _).1, dedupSourcedCounted_fst,
    advanceSourced, List.map_flatMap, List.map_map, List.flatten_eq_flatMap, List.flatMap_assoc,
    List.flatMap_map]

def nodeDirectMeasured (m d : Nat) (rootChild : Bool) (w : ℚ)
    (children : List (List HistEntries)) : List HistEntries × EntryStats :=
  let dists := directTopDistsCounted m d rootChild
  let raw := dists.1.map (distToHistEntries w)
  let seeds := Round22.dedupHistEntries raw
  let out := foldStats advanceDirectMeasured children seeds.kept
  (out.1, { seedAuxCalls := dists.2, seedsRaw := raw.length, seedsUnique := seeds.kept.length
            canonComps := seeds.canonComps, dedupProbes := seeds.probes,
            keyEntryPairs := seeds.entries } + out.2)

def nodeSourcedMeasured {N : Nat} (v : Fin N) (m d : Nat) (rootChild : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) : List (SourcedHist N) × EntryStats :=
  let dists := directTopDistsCounted m d rootChild
  let raw := dists.1.map fun dist =>
    (⟨distToHistEntries w dist, .seed v dist⟩ : SourcedHist N)
  let seeds := Round22.dedupSourcedEntries raw
  let out := foldStats advanceSourcedMeasured children seeds.kept
  (out.1, { seedAuxCalls := dists.2, seedsRaw := raw.length, seedsUnique := seeds.kept.length
            canonComps := seeds.canonComps, dedupProbes := seeds.probes,
            keyEntryPairs := seeds.entries, sourcedNodesCreated := raw.length } + out.2)

@[simp] theorem nodeDirectMeasured_fst (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List HistEntries)) :
    (nodeDirectMeasured m d b w children).1 = nodeExecListDirect m d b w children := by
  simp [nodeDirectMeasured, foldStats_fst _ _ advanceDirectMeasured_fst,
    (Round22.dedupHistEntries_old _).1, dedupHistCounted_fst, nodeExecListDirect]

@[simp] theorem nodeSourcedMeasured_fst {N : Nat} (v : Fin N) (m d : Nat) (b : Bool) (w : ℚ)
    (children : List (List (SourcedHist N))) :
    (nodeSourcedMeasured v m d b w children).1 = nodeExecListSourced v m d b w children := by
  simp [nodeSourcedMeasured, foldStats_fst _ _ advanceSourcedMeasured_fst,
    (Round22.dedupSourcedEntries_old _).1, dedupSourcedCounted_fst, nodeExecListSourced]

/-- One event at each actual recursive table-builder entry. -/
def orbitTableDirectCounted {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (v : Fin N) : List HistEntries × EntryStats :=
  let children := collectStats ((childrenList R v).attach.map fun u =>
    orbitTableDirectCounted R H s m u.val)
  let out := nodeDirectMeasured m (H v) (decide (R.parent v = R.root))
    (linearWeight R s v) children.1
  (out.1, { nodeDirectCalls := 1 } + children.2 + out.2)
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

def orbitTableSourcedCounted {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (v : Fin N) : List (SourcedHist N) × EntryStats :=
  let children := collectStats ((childrenList R v).attach.map fun u =>
    orbitTableSourcedCounted R H s m u.val)
  let out := nodeSourcedMeasured v m (H v) (decide (R.parent v = R.root))
    (linearWeight R s v) children.1
  (out.1, { nodeSourcedCalls := 1, summedSourcedEntriesAtReturn := out.1.length
            summedUnfoldedSourceNodesAtReturn := (out.1.map fun sh =>
              sourceSeedCount sh.source + sourceJoinCount sh.source).sum } + children.2 + out.2)
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

@[simp] theorem orbitTableDirectCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    (orbitTableDirectCounted R H s m v).1 = orbitTableDirect R H s m v := by
  rw [orbitTableDirectCounted, orbitTableDirect]
  simp only [nodeDirectMeasured_fst, collectStats_fst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  exact orbitTableDirectCounted_fst R H s m u.val
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

@[simp] theorem orbitTableSourcedCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) (v : Fin N) :
    (orbitTableSourcedCounted R H s m v).1 = orbitTableSourced R H s m v := by
  rw [orbitTableSourcedCounted, orbitTableSourced]
  simp only [nodeSourcedMeasured_fst, collectStats_fst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  exact orbitTableSourcedCounted_fst R H s m u.val
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

def directRootTablesCounted {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : List (List HistEntries) × EntryStats :=
  collectStats ((childrenList R R.root).map fun u =>
    let out := orbitTableDirectCounted R H s m u
    (out.1, { rootDirectCalls := 1 } + out.2))

def sourcedRootTablesCounted {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : List (Fin N × List (SourcedHist N)) × EntryStats :=
  collectStats ((childrenList R R.root).map fun u =>
    let out := orbitTableSourcedCounted R H s m u
    ((u, out.1), { rootSourcedCalls := 1 } + out.2))

@[simp] theorem directRootTablesCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (directRootTablesCounted R H s m).1 =
      (childrenList R R.root).map (orbitTableDirect R H s m) := by
  simp [directRootTablesCounted, List.map_map]

@[simp] theorem sourcedRootTablesCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (sourcedRootTablesCounted R H s m).1 =
      (childrenList R R.root).map (fun u => (u, orbitTableSourced R H s m u)) := by
  simp [sourcedRootTablesCounted, List.map_map]

def assembleMeasured {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (tables : List (Fin N × List (SourcedHist N))) : Option (Certificate (Fin N)) × EntryStats :=
  match Round23.assembleCertFromTablesMeasured R s T tables with
  | (none, rst) => (none, {
      replayFilterVisits := rst.filterVisits
      replayPatternProbes := rst.patternProbes })
  | (some (C, sources, raw), rst) => (some C, {
      certRows := C.size, replayRawSegments := raw
      replayFilterVisits := rst.filterVisits
      replayPatternProbes := rst.patternProbes
      selectedSeedCount := forestSeedCount sources, selectedJoinCount := forestJoinCount sources
      selectedSeedEntries := forestSeedEntries sources, selectedPosCells := forestPosCells sources
      selectedPosAxes := forestPosAxes sources
      selectedDepthSeedEntries := forestDepthSeedEntries 0 sources
      selectedDepthCells := forestDepthCells 0 sources, selectedDepthAxes := forestDepthAxes 0 sources })

@[simp] theorem assembleMeasured_fst {N : Nat} (R : RootedTree (Fin N))
    (s : Fin N → ℚ) (T : ℚ) (tables : List (Fin N × List (SourcedHist N))) :
    (assembleMeasured R s T tables).1 = assembleCertFromTables R s T tables := by
  rw [← assembleCertFromTablesCounted_map_fst, ← Round23.assembleCertFromTablesMeasured_fst]
  unfold assembleMeasured
  cases Round23.assembleCertFromTablesMeasured R s T tables with
  | mk o rst => cases o <;> rfl

def finishMeasured {N : Nat} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (tables : List (Fin N × List (SourcedHist N))) (reg : BudgetRegion) :
    (BudgetRegion × Option (Certificate (Fin N))) × EntryStats :=
  match reg with
  | .emptyQ => ((.emptyQ, none), 0)
  | .allQ => let out := assembleMeasured R s 0 tables; ((.allQ, out.1), out.2)
  | .lower q => let out := assembleMeasured R s q tables; ((.lower q, out.1), out.2)

def solveOrbitOptCertSinglePassCounted {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (BudgetRegion × Option (Certificate (Fin N))) × EntryStats :=
  if ((childrenList R R.root).map H).sum = m then
    let tables := sourcedRootTablesCounted R H s m
    let reg := tables.1.foldl
      (fun z ut => interRegion z (branchRegion (ut.2.map SourcedHist.hist))) .allQ
    let out := finishMeasured R s tables.1 reg
    (out.1, tables.2 + out.2)
  else ((.emptyQ, none), 0)

def solveOrbitOptCertCounted {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (BudgetRegion × Option (Certificate (Fin N))) × EntryStats :=
  if ((childrenList R R.root).map H).sum = m then
    let direct := directRootTablesCounted R H s m
    let reg := direct.1.foldl (fun z xs => interRegion z (branchRegion xs)) .allQ
    match reg with
    | .emptyQ => ((.emptyQ, none), direct.2)
    | .allQ =>
      let tables := sourcedRootTablesCounted R H s m
      let out := finishMeasured R s tables.1 .allQ
      (out.1, direct.2 + tables.2 + out.2)
    | .lower q =>
      let tables := sourcedRootTablesCounted R H s m
      let out := finishMeasured R s tables.1 (.lower q)
      (out.1, direct.2 + tables.2 + out.2)
  else ((.emptyQ, none), 0)

theorem solveOrbitOptCertSinglePassCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertSinglePassCounted R H s m).1 = solveOrbitOptCertSinglePass R H s m := by
  unfold solveOrbitOptCertSinglePassCounted solveOrbitOptCertSinglePass
  dsimp only
  split_ifs
  · simp only [sourcedRootTablesCounted_fst]
    generalize ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) = ts
    cases ts.foldl (fun z ut => interRegion z (branchRegion (ut.2.map SourcedHist.hist))) .allQ <;>
      simp [finishMeasured]
  · rfl

theorem solveOrbitOptCertCounted_fst {N : Nat} (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) :
    (solveOrbitOptCertCounted R H s m).1 = solveOrbitOptCert R H s m := by
  unfold solveOrbitOptCertCounted solveOrbitOptCert orbitRegion
  dsimp only
  split_ifs with hm
  · simp only [directRootTablesCounted_fst, List.foldl_map, sourcedRootTablesCounted_fst]
    have ha : ∀ T, assembleCertFromTables R s T
        ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        solveOrbitCert R H s m T := by
      intro T
      simp [assembleCertFromTables, solveOrbitCert, hm, optFlatMap_map_arg]
    generalize (childrenList R R.root).foldl
      (fun z u => interRegion z (branchRegion (orbitTableDirect R H s m u))) .allQ = reg
    cases reg <;> simp [finishMeasured, ha]
  · rfl

#print axioms enumTopDistsAuxCounted_fst
#print axioms enumTopDistsAuxCounted_snd
#print axioms directTopDistsCounted_fst
#print axioms directTopDistsCounted_snd
#print axioms solveOrbitOptCertCounted_fst
#print axioms solveOrbitOptCertSinglePassCounted_fst
end UAVProof.TreeBudgetOrbitPrototype
