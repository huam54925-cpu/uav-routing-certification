import TreeBudgetOrbitCert
import TreeBudgetC4Bounds
import LeanCompletion.UAV.TreeBudgetBranchExamples

/-!
# Package C (Issue #26) — Track R (Round 17–18): Whole-Tree Replay Bounds & Counted Assembly

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitCert`, `TreeBudgetC4Bounds`, and
`LeanCompletion.UAV.TreeBudgetBranchExamples`.

Contents:
1. `PatternQueue` length bounds (`addPattern_length_le`, `mergePatterns_length_le`).
2. Structural and depth-offset functionals on `HistSource N` and forests `List (HistSource N)`.
3. Counted replay (`replaySourceCounted`, `assembleCertFromTablesCounted`) with exact erasure
   to `replaySource` and `assembleCertFromTables`.
4. Inductive `ReplayTrace` and automatic trace + seed/join count construction for every entry of
   `orbitTableSourced R H s m v` (`v ≠ R.root`).
5. Whole-tree certificate size bound (Eq. 2), cumulative raw replay segments bound (Eq. 3),
   uneliminated join bound, original-tree seed/join counts (`N - 1` seeds, `N - 1 - k` joins),
   coarse mass bound `totalRawSegs ≤ m * (N - 1 - k)`, and corollaries for `solveOrbitCert`,
   `solveOrbitOptCertSinglePass`, and `solveOrbitOptCert`.
6. Kernel-checked regressions: empty forest (`depotOnly`), single seed (`twoNodeTree`),
   unbalanced wide-node fold (`hubTree`, where `sourceJoinDepth = 3 > 2 = hubTree.rank root`),
   and multi-root-child forest (`centerThree` with negative optimal budget `-2`).
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable UAVProof.TreeBudgetPatterns UAVProof.TreeBudgetCertificate

/-! ## 1. PatternQueue Length Lemmas -/

section PatternQueueLength

/-- Inserting a weighted pattern into `acc` increases the queue length by at most `1`. -/
theorem addPattern_length_le {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) :
    (addPattern p k acc).length ≤ acc.length + 1 := by
  induction acc with
  | nil =>
    unfold addPattern
    split_ifs <;> simp
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern
    split_ifs <;> simp
    all_goals omega

/-- Merging identical patterns never increases the length of a pattern queue. -/
theorem mergePatterns_length_le {N : ℕ} (qs : PatternQueue N) :
    (mergePatterns qs).length ≤ qs.length := by
  induction qs with
  | nil => simp [mergePatterns]
  | cons pk rest ih =>
    change (addPattern pk.1 pk.2 (mergePatterns rest)).length ≤ rest.length + 1
    have h1 := addPattern_length_le pk.1 pk.2 (mergePatterns rest)
    omega

/-- Any weighted list with strictly positive multiplicities has length bounded by its `massSum`. -/
theorem length_le_massSum_of_pos {α : Type*} (xs : List (α × ℕ))
    (hpos : ∀ pk ∈ xs, 0 < pk.2) : xs.length ≤ massSum xs := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    have hhd : 0 < hd.2 := hpos hd (List.mem_cons_self ..)
    have htl : tl.length ≤ massSum tl := ih (fun pk hpk => hpos pk (List.mem_cons_of_mem hd hpk))
    change tl.length + 1 ≤ hd.2 + massSum tl
    omega

end PatternQueueLength

/-! ## 2. Structural & Depth-Offset Functionals on `HistSource` and Forests -/

section SourceFunctionals

/-- Count of row keys with strictly positive coarse row marginal mass. -/
def posRowCount (rowKeys : List JointType) (cells : CoarseCells) : ℕ :=
  (rowKeys.filter fun x => decide (0 < coarseRowMass cells x)).length

/-- Count of column keys with strictly positive coarse column marginal mass. -/
def posColCount (colKeys : List JointType) (cells : CoarseCells) : ℕ :=
  (colKeys.filter fun y => decide (0 < coarseColMass cells y)).length

/-- Total number of `TopDist` seed records across all `.seed` leaves of a `HistSource`. -/
def sourceSeedEntries {N : ℕ} : HistSource N → ℕ
  | .seed _ dist => dist.length
  | .join l r _ _ _ => sourceSeedEntries l + sourceSeedEntries r

/-- Total number of positive coarse transport cells across all `.join` nodes of a `HistSource`. -/
def sourcePosCells {N : ℕ} : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r _ _ cells => cells.length + sourcePosCells l + sourcePosCells r

/-- Total positive row and column axis counts across all `.join` nodes of a `HistSource`. -/
def sourcePosAxes {N : ℕ} : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r rk ck cells =>
    (posRowCount rk cells + posColCount ck cells) + sourcePosAxes l + sourcePosAxes r

/-- Number of `.seed` occurrences in a `HistSource` tree. -/
def sourceSeedCount {N : ℕ} : HistSource N → ℕ
  | .seed _ _ => 1
  | .join l r _ _ _ => sourceSeedCount l + sourceSeedCount r

/-- Number of `.join` occurrences in a `HistSource` tree. -/
def sourceJoinCount {N : ℕ} : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r _ _ _ => 1 + sourceJoinCount l + sourceJoinCount r

/-- Maximum strict `.join` depth of a `HistSource` tree. -/
def sourceJoinDepth {N : ℕ} : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r _ _ _ => 1 + max (sourceJoinDepth l) (sourceJoinDepth r)

/-- Depth-weighted seed entries (`k` = number of strict `.join` ancestors above current node). -/
def sourceDepthSeedEntries {N : ℕ} (k : ℕ) : HistSource N → ℕ
  | .seed _ dist => k * dist.length
  | .join l r _ _ _ => sourceDepthSeedEntries (k + 1) l + sourceDepthSeedEntries (k + 1) r

/-- Depth-weighted positive coarse cell count (`k` = strict `.join` ancestors above current node). -/
def sourceDepthCells {N : ℕ} (k : ℕ) : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r _ _ cells =>
    (k + 1) * cells.length + sourceDepthCells (k + 1) l + sourceDepthCells (k + 1) r

/-- Depth-weighted positive axis count (`k` = strict `.join` ancestors above current node). -/
def sourceDepthAxes {N : ℕ} (k : ℕ) : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r rk ck cells =>
    (k + 1) * (posRowCount rk cells + posColCount ck cells) +
      sourceDepthAxes (k + 1) l + sourceDepthAxes (k + 1) r

/-- Forest sum of `sourceSeedEntries`. -/
def forestSeedEntries {N : ℕ} (srcs : List (HistSource N)) : ℕ :=
  (srcs.map sourceSeedEntries).sum

/-- Forest sum of `sourcePosCells`. -/
def forestPosCells {N : ℕ} (srcs : List (HistSource N)) : ℕ :=
  (srcs.map sourcePosCells).sum

/-- Forest sum of `sourcePosAxes`. -/
def forestPosAxes {N : ℕ} (srcs : List (HistSource N)) : ℕ :=
  (srcs.map sourcePosAxes).sum

/-- Forest sum of `sourceSeedCount`. -/
def forestSeedCount {N : ℕ} (srcs : List (HistSource N)) : ℕ :=
  (srcs.map sourceSeedCount).sum

/-- Forest sum of `sourceJoinCount`. -/
def forestJoinCount {N : ℕ} (srcs : List (HistSource N)) : ℕ :=
  (srcs.map sourceJoinCount).sum

/-- Forest sum of `sourceDepthSeedEntries k`. -/
def forestDepthSeedEntries {N : ℕ} (k : ℕ) (srcs : List (HistSource N)) : ℕ :=
  (srcs.map (sourceDepthSeedEntries k)).sum

/-- Forest sum of `sourceDepthCells k`. -/
def forestDepthCells {N : ℕ} (k : ℕ) (srcs : List (HistSource N)) : ℕ :=
  (srcs.map (sourceDepthCells k)).sum

/-- Forest sum of `sourceDepthAxes k`. -/
def forestDepthAxes {N : ℕ} (k : ℕ) (srcs : List (HistSource N)) : ℕ :=
  (srcs.map (sourceDepthAxes k)).sum

/-- Binary-tree identity: every `HistSource` has `sourceSeedCount src = sourceJoinCount src + 1`. -/
theorem sourceSeedCount_eq_joinCount_succ {N : ℕ} (src : HistSource N) :
    sourceSeedCount src = sourceJoinCount src + 1 := by
  induction src with
  | seed _ _ => rfl
  | join l r _ _ _ ihl ihr =>
    simp only [sourceSeedCount, sourceJoinCount]
    omega

/-- Forest binary-tree identity: `forestSeedCount srcs = forestJoinCount srcs + srcs.length`. -/
theorem forestSeedCount_eq_joinCount_add_length {N : ℕ} (srcs : List (HistSource N)) :
    forestSeedCount srcs = forestJoinCount srcs + srcs.length := by
  induction srcs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [forestSeedCount, forestJoinCount, List.map_cons, List.sum_cons, List.length_cons]
    have hhd := sourceSeedCount_eq_joinCount_succ hd
    unfold forestSeedCount forestJoinCount at ih
    omega

end SourceFunctionals

/-! ## 3. Counted Replay & Counted Root Certificate Assembly -/

section CountedReplay

/-- Recursive compressed-pattern replay paired with cumulative raw `refineTransport` segment count. -/
def replaySourceCounted {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) :
    HistSource N → Option (PatternQueue N × ℕ)
  | .seed v dist =>
    some (mergePatterns (dist.map fun jk => (fun x => if x = v then jk.1 else 0, jk.2)), 0)
  | .join left right rowKeys colKeys cells => do
    let (lQ, rawSegsL) ← replaySourceCounted R s left
    let (rQ, rawSegsR) ← replaySourceCounted R s right
    let W ← refineTransport
      (patternJointType R s left.rootVertex)
      (patternJointType R s right.rootVertex)
      rowKeys colKeys cells lQ rQ
    return (mergePatterns (W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2)),
      W.length + rawSegsL + rawSegsR)

/-- Exact erasure of `replaySourceCounted` to `replaySource`. -/
theorem replaySourceCounted_map_fst {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (src : HistSource N) :
    (replaySourceCounted R s src).map Prod.fst = replaySource R s src := by
  induction src with
  | seed v dist => rfl
  | join left right rowKeys colKeys cells ihl ihr =>
    unfold replaySourceCounted replaySource
    rw [← ihl, ← ihr]
    cases replaySourceCounted R s left with
    | none => rfl
    | some lRes =>
      cases replaySourceCounted R s right with
      | none => rfl
      | some rRes =>
        dsimp only [Option.map, Option.bind_eq_bind, Option.bind]
        cases refineTransport
            (patternJointType R s left.rootVertex)
            (patternJointType R s right.rootVertex)
            rowKeys colKeys cells lRes.1 rRes.1 with
        | none => rfl
        | some W => rfl

/-- Sum of `q_L + q_R` over all `.join` nodes of a `HistSource`, for the uneliminated C4 sum. -/
def sourceJoinChildQueues {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) : HistSource N → ℕ
  | .seed _ _ => 0
  | .join l r _ _ _ =>
    ((replaySource R s l).elim 0 List.length) +
      ((replaySource R s r).elim 0 List.length) +
      sourceJoinChildQueues R s l +
      sourceJoinChildQueues R s r

/-- Forest sum of `sourceJoinChildQueues R s`. -/
def forestJoinChildQueues {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (srcs : List (HistSource N)) : ℕ :=
  (srcs.map (sourceJoinChildQueues R s)).sum

/-- Total `Option`-collecting map over a list. -/
def optMap {α β : Type*} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let y ← f x
    let ys ← optMap f xs
    return y :: ys

theorem optMap_flatMap_eq_optFlatMap {α β γ : Type*} (f : α → Option β) (g : β → List γ)
    (xs : List α) :
    (optMap f xs).map (fun ys => ys.flatMap g) =
      optFlatMap (fun x => (f x).map g) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold optMap optFlatMap
    rw [← ih]
    cases f x with
    | none => rfl
    | some y =>
      cases optMap f rest with
      | none => rfl
      | some ys => rfl

/-- Single root-branch selection and counted replay helper. -/
def replayBranchEntryCounted {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (ut : Fin N × List (SourcedHist N)) : Option (PatternQueue N × HistSource N × ℕ) := do
  let sh ← ut.2.find? (fun sh => histActiveBudgetOk T sh.hist)
  let (q, rawSegs) ← replaySourceCounted R s sh.source
  return (q.filter fun pk => decide (0 < pk.1 ut.1), sh.source, rawSegs)

/-- Counted root assembly from already-built branch tables: returns
`(C, selectedSources, totalRawSegs)` while preserving `assembleCertFromTables` identically. -/
def assembleCertFromTablesCounted {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (branchTables : List (Fin N × List (SourcedHist N))) :
    Option (Certificate (Fin N) × List (HistSource N) × ℕ) :=
  match optMap (replayBranchEntryCounted R s T) branchTables with
  | none => none
  | some branchRes =>
    let allActive := branchRes.flatMap Prod.fst
    let selectedSources := branchRes.map fun x => x.2.1
    let totalRawSegs := (branchRes.map fun x => x.2.2).sum
    let finalQ := mergePatterns allActive
    some (⟨finalQ.length, fun i => (finalQ.get i).1, fun i => (finalQ.get i).2⟩,
      selectedSources, totalRawSegs)

/-- Exact erasure of `assembleCertFromTablesCounted` to `assembleCertFromTables`. -/
theorem assembleCertFromTablesCounted_map_fst {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (T : ℚ) (branchTables : List (Fin N × List (SourcedHist N))) :
    (assembleCertFromTablesCounted R s T branchTables).map Prod.fst =
      assembleCertFromTables R s T branchTables := by
  have hstep : ∀ ut : Fin N × List (SourcedHist N),
      (replayBranchEntryCounted R s T ut).map Prod.fst =
        (do
          let sh ← ut.2.find? (fun sh => histActiveBudgetOk T sh.hist)
          let q ← replaySource R s sh.source
          return q.filter fun pk => decide (0 < pk.1 ut.1)) := by
    intro ut
    unfold replayBranchEntryCounted
    cases ut.2.find? (fun sh => histActiveBudgetOk T sh.hist) with
    | none => rfl
    | some sh =>
      dsimp only [Option.bind_eq_bind, Option.bind]
      rw [← replaySourceCounted_map_fst R s sh.source]
      cases replaySourceCounted R s sh.source with
      | none => rfl
      | some qr => rfl
  have hflat := optMap_flatMap_eq_optFlatMap (replayBranchEntryCounted R s T) Prod.fst branchTables
  have hcongr :
      optFlatMap (fun ut => (replayBranchEntryCounted R s T ut).map Prod.fst) branchTables =
        optFlatMap (fun ut => do
          let sh ← ut.2.find? (fun sh => histActiveBudgetOk T sh.hist)
          let q ← replaySource R s sh.source
          return q.filter fun pk => decide (0 < pk.1 ut.1)) branchTables := by
    congr 1
    funext ut
    exact hstep ut
  rw [hcongr] at hflat
  unfold assembleCertFromTablesCounted assembleCertFromTables
  rw [← hflat]
  cases optMap (replayBranchEntryCounted R s T) branchTables with
  | none => rfl
  | some branchRes => rfl

end CountedReplay

/-! ## 4. Constructive `InSubtree` Decidability, Inductive `ReplayTrace`, & `orbitTableSourced` Trace -/

section ReplayTraceAndSubtreeCounts

/-- Executable ancestor walk deciding `InSubtree R v x` on `RootedTree (Fin N)`. -/
def inSubtreeBool {N : ℕ} (R : RootedTree (Fin N)) (v x : Fin N) : Bool :=
  if x = v then true
  else if _hr : x = R.root then false
  else inSubtreeBool R v (R.parent x)
termination_by Finset.univ.sup R.rank - R.rank x
decreasing_by
  have h1 : R.rank x < R.rank (R.parent x) := R.parent_rank x _hr
  have h2 : R.rank (R.parent x) ≤ Finset.univ.sup R.rank := Finset.le_sup (Finset.mem_univ _)
  omega

theorem inSubtreeBool_eq_true_iff {N : ℕ} (R : RootedTree (Fin N)) (v x : Fin N) :
    inSubtreeBool R v x = true ↔ InSubtree R v x := by
  rw [inSubtreeBool]
  split_ifs with hxv hxr
  · subst hxv
    exact ⟨fun _ => .self, fun _ => rfl⟩
  · constructor
    · intro h
      cases h
    intro h
    subst hxr
    exact (root_not_inSubtree R (Ne.symm hxv) h).elim
  · rw [inSubtreeBool_eq_true_iff R v (R.parent x)]
    exact ⟨fun hp => .step hxr hp, fun hx => parent_mem_subtree_of_ne_top hx hxv⟩
termination_by Finset.univ.sup R.rank - R.rank x
decreasing_by
  have h1 : R.rank x < R.rank (R.parent x) := R.parent_rank x hxr
  have h2 : R.rank (R.parent x) ≤ Finset.univ.sup R.rank := Finset.le_sup (Finset.mem_univ _)
  omega

instance instDecidableInSubtree {N : ℕ} (R : RootedTree (Fin N)) (v : Fin N) :
    DecidablePred (InSubtree R v) :=
  fun x => decidable_of_iff (inSubtreeBool R v x = true) (inSubtreeBool_eq_true_iff R v x)

theorem filter_inSubtree_eq_subtree {N : ℕ} (R : RootedTree (Fin N)) (v : Fin N)
    [DecidablePred (InSubtree R v)] :
    Finset.univ.filter (InSubtree R v) = subtree R v := by
  ext x
  simp [mem_subtree]

/-- Inductive witness for a valid counted replay of `src : HistSource N`, recording
intermediate queue bounds `q_s ≤ d_s`, `q_j ≤ w_j`, `w_j ≤ m`, and the local C4 inequality
`w_j + a_j + b_j ≤ q_L + q_R + z_j` at every `.join`. -/
inductive ReplayTrace {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (m : ℕ) :
    HistSource N → PatternQueue N → ℕ → Prop where
  | seed (v : Fin N) (dist : TopDist) (q : PatternQueue N)
      (hrep : replaySourceCounted R s (.seed v dist) = some (q, 0))
      (hq_le : q.length ≤ dist.length)
      (hq_pos : ∀ pk ∈ q, 0 < pk.2)
      (hq_mass : massSum q = m) :
      ReplayTrace R s m (.seed v dist) q 0
  | join (left right : HistSource N) (rk ck : List JointType) (cells : CoarseCells)
      (lQ rQ q : PatternQueue N) (wL wR w : ℕ)
      (htraceL : ReplayTrace R s m left lQ wL)
      (htraceR : ReplayTrace R s m right rQ wR)
      (hrep : replaySourceCounted R s (.join left right rk ck cells) = some (q, w + wL + wR))
      (hq_le_w : q.length ≤ w)
      (hw_le_m : w ≤ m)
      (hc4 : w + posRowCount rk cells + posColCount ck cells ≤
        lQ.length + rQ.length + cells.length)
      (hq_pos : ∀ pk ∈ q, 0 < pk.2)
      (hq_mass : massSum q = m) :
      ReplayTrace R s m (.join left right rk ck cells) q (w + wL + wR)

/-- Every `ReplayTrace` witnesses an exact `replaySourceCounted` output `(q, wTot)`. -/
theorem ReplayTrace.replayCounted_eq {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    replaySourceCounted R s src = some (q, wTot) := by
  cases ht with
  | seed _ _ _ hrep _ _ _ => exact hrep
  | join _ _ _ _ _ _ _ _ _ _ _ _ _ hrep _ _ _ _ _ => exact hrep

/-- Every `ReplayTrace` also witnesses `replaySource R s src = some q`. -/
theorem ReplayTrace.replay_eq {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    replaySource R s src = some q := by
  rw [← replaySourceCounted_map_fst R s src, ht.replayCounted_eq]
  rfl

/-- Every `ReplayTrace` queue has strictly positive multiplicities and total mass `m`. -/
theorem ReplayTrace.pos_and_mass {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    (∀ pk ∈ q, 0 < pk.2) ∧ massSum q = m := by
  cases ht with
  | seed _ _ _ _ _ hpos hmass => exact ⟨hpos, hmass⟩
  | join _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpos hmass => exact ⟨hpos, hmass⟩

/-- Base step: every seed generated by `directTopDists` at `v ≠ R.root` admits a `ReplayTrace`. -/
theorem replayTrace_seed_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (dist : TopDist)
    (hdist : dist ∈ directTopDists m (H v) (decide (R.parent v = R.root))) :
    ∃ q, ReplayTrace R s m (.seed v dist) q 0 ∧
      ValidPatternQueue R H s m v ∅ q (distToHistEntries (linearWeight R s v) dist) := by
  obtain ⟨q, hqRep, hqVal⟩ := replaySource_seed_valid R H s m v hv dist hdist
  have hqEq : q = mergePatterns (dist.map fun jk => (fun x => if x = v then jk.1 else 0, jk.2)) := by
    unfold replaySource at hqRep
    exact (Option.some.inj hqRep).symm
  have hrepC : replaySourceCounted R s (.seed v dist) = some (q, 0) := by
    unfold replaySourceCounted
    rw [hqEq]
  have hq_le : q.length ≤ dist.length := by
    rw [hqEq]
    exact (mergePatterns_length_le _).trans (by simp)
  exact ⟨q, .seed v dist q hrepC hq_le hqVal.pos hqVal.totalMass, hqVal⟩

/-- Inductive join step: combining two valid `ReplayTrace`s along `M ∈ histJoinTables p.hist c.hist`
produces a valid `ReplayTrace` satisfying `q_j ≤ w_j`, `w_j ≤ m`, and C4's
`w_j + a_j + b_j ≤ q_L + q_R + z_j`. -/
theorem replayTrace_join_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v u : Fin N) (hv : v ≠ R.root)
    (S : Finset (Fin N)) (hS : S ⊆ R.children v) (hu : u ∈ R.children v) (hfresh : u ∉ S)
    (p c : SourcedHist N) (hpV : ValidHistEntries p.hist) (hcV : ValidHistEntries c.hist)
    (hpl : p.source.rootVertex = v) (hcr : c.source.rootVertex = u)
    (lQ rQ : PatternQueue N) (wL wR : ℕ)
    (htraceL : ReplayTrace R s m p.source lQ wL)
    (htraceR : ReplayTrace R s m c.source rQ wR)
    (hlVal : ValidPatternQueue R H s m v S lQ p.hist)
    (hrVal : ValidPatternQueue R H s m u (R.children u) rQ c.hist)
    (M : List (List ℕ)) (hM : M ∈ histJoinTables p.hist c.hist) :
    let rowKeys := p.hist.map Prod.fst
    let colKeys := c.hist.map Prod.fst
    let cells := tableToCoarseCells rowKeys colKeys M
    let outHist := tableToEntries colKeys rowKeys M []
    ∃ outQ w,
      ReplayTrace R s m (.join p.source c.source rowKeys colKeys cells) outQ (w + wL + wR) ∧
      ValidPatternQueue R H s m v (insert u S) outQ outHist := by
  intro rowKeys colKeys cells outHist
  have hlRep : replaySource R s p.source = some lQ := htraceL.replay_eq
  have hrRep : replaySource R s c.source = some rQ := htraceR.replay_eq
  obtain ⟨outQ, houtRep, houtVal⟩ :=
    replaySource_join_valid R H s m v u hv S hS hu hfresh p c hpV hcV hpl hcr
      lQ rQ hlRep hrRep hlVal hrVal M hM
  obtain ⟨hcellsNodup, hcellsPos, hcellsMem, hrowMass, hcolMass, _⟩ :=
    tableToCoarseCells_props p.hist c.hist hpV hcV M hM
  have hleftKeys : ∀ pk ∈ lQ, patternJointType R s v pk.1 ∈ rowKeys := by
    intro pk hpk
    have hmass_pos := massOf_proj_pos_of_mem (patternJointType R s v) lQ pk hpk (hlVal.pos pk hpk)
    rw [hlVal.histMatch] at hmass_pos
    have hmem : patternJointType R s v pk.1 ∈ (denoteHist p.hist).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hmass_pos)
    rw [denoteHist_toFinset p.hist hpV, List.mem_toFinset] at hmem
    exact hmem
  have hrightKeys : ∀ pk ∈ rQ, patternJointType R s u pk.1 ∈ colKeys := by
    intro pk hpk
    have hmass_pos := massOf_proj_pos_of_mem (patternJointType R s u) rQ pk hpk (hrVal.pos pk hpk)
    rw [hrVal.histMatch] at hmass_pos
    have hmem : patternJointType R s u pk.1 ∈ (denoteHist c.hist).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hmass_pos)
    rw [denoteHist_toFinset c.hist hcV, List.mem_toFinset] at hmem
    exact hmem
  have hrowMatch : ∀ a ∈ rowKeys,
      massOf (lQ.map fun pk => (patternJointType R s v pk.1, pk.2)) a = coarseRowMass cells a :=
    fun a ha => (hlVal.histMatch a).trans (hrowMass a ha).symm
  have hcolMatch : ∀ b ∈ colKeys,
      massOf (rQ.map fun pk => (patternJointType R s u pk.1, pk.2)) b = coarseColMass cells b :=
    fun b hb => (hrVal.histMatch b).trans (hcolMass b hb).symm
  obtain ⟨W, hW, hWpos, _, hWleft, _, _⟩ :=
    refineTransport_spec (patternJointType R s v) (patternJointType R s u)
      rowKeys colKeys cells lQ rQ hpV.1 hcV.1 hcellsNodup hcellsPos
      (fun t ht => (hcellsMem t ht).1)
      (fun t ht => (hcellsMem t ht).2.1)
      hlVal.pos hrVal.pos hleftKeys hrightKeys hrowMatch hcolMatch
  -- Identify `outQ` with `mergePatterns (W.map ...)`.
  have houtEq : outQ = mergePatterns (W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2)) := by
    have h1 : replaySource R s (.join p.source c.source rowKeys colKeys cells) =
        some (mergePatterns (W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2))) := by
      unfold replaySource
      simp only [Option.bind_eq_bind, hpl, hcr]
      rw [hlRep]; dsimp only [Option.bind]
      rw [hrRep]; dsimp only [Option.bind]
      rw [hW]; rfl
    rw [houtRep] at h1
    exact Option.some.inj h1
  have hrepC :
      replaySourceCounted R s (.join p.source c.source rowKeys colKeys cells) =
        some (outQ, W.length + wL + wR) := by
    unfold replaySourceCounted
    simp only [Option.bind_eq_bind, hpl, hcr]
    rw [htraceL.replayCounted_eq]; dsimp only [Option.bind]
    rw [htraceR.replayCounted_eq]; dsimp only [Option.bind]
    rw [hW, houtEq]; rfl
  have hq_le_w : outQ.length ≤ W.length := by
    rw [houtEq]
    exact (mergePatterns_length_le _).trans (by simp)
  have hw_mass : massSum W = m := by
    have hms1 : massSum W = massSum (W.map fun t => (t.1.1, t.2)) := by
      simp [massSum, List.map_map, Function.comp_def]
    have hms2 : massSum (W.map fun t => (t.1.1, t.2)) = massSum lQ := by
      have hmul1 : ∀ (xs : List ((Fin N → ℕ) × ℕ)), massSum xs = (xs.map fun pk => pk.2 * 1).sum := by
        intro xs; simp [massSum]
      rw [hmul1, hmul1]
      exact weighted_sum_eq_of_massOf_eq (fun _ => 1) _ lQ hWleft
    rw [hms1, hms2, hlVal.totalMass]
  have hw_le_m : W.length ≤ m := by
    rw [← hw_mass]
    exact length_le_massSum_of_pos W hWpos
  have hc4 :
      W.length + posRowCount rowKeys cells + posColCount colKeys cells ≤
        lQ.length + rQ.length + cells.length :=
    refineTransport_length_bound (patternJointType R s v) (patternJointType R s u)
      rowKeys colKeys cells lQ rQ W hpV.1 hcV.1 hcellsNodup hcellsPos
      (fun t ht => (hcellsMem t ht).1)
      (fun t ht => (hcellsMem t ht).2.1)
      hleftKeys hrightKeys hrowMatch hW
  exact ⟨outQ, W.length,
    .join p.source c.source rowKeys colKeys cells lQ rQ outQ wL wR W.length
      htraceL htraceR hrepC hq_le_w hw_le_m hc4 houtVal.pos houtVal.totalMass,
    houtVal⟩

/-- **Main Subtree Trace & Seed/Join Count Theorem**:
Every provenance entry `sh ∈ orbitTableSourced R H s m v` (`v ≠ R.root`) admits a valid
`ReplayTrace` and has exact seed count `|subtree(v)|` and join count `|subtree(v)| - 1`. -/
theorem orbitTableSourced_replayTrace {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root)
    [DecidablePred (InSubtree R v)] :
    ∀ sh ∈ orbitTableSourced R H s m v,
      sh.source.rootVertex = v ∧
      (∃ q wTot, ReplayTrace R s m sh.source q wTot ∧
        ValidPatternQueue R H s m v (R.children v) q sh.hist) ∧
      sourceSeedCount sh.source = (Finset.univ.filter (InSubtree R v)).card ∧
      sourceJoinCount sh.source = (Finset.univ.filter (InSubtree R v)).card - 1 := by
  -- Internal rank recursion using canonical `(subtree R v).card` without decidability parameters.
  suffices haux : ∀ (w : Fin N), w ≠ R.root →
      ∀ sh ∈ orbitTableSourced R H s m w,
        sh.source.rootVertex = w ∧
        (∃ q wTot, ReplayTrace R s m sh.source q wTot ∧
          ValidPatternQueue R H s m w (R.children w) q sh.hist) ∧
        sourceSeedCount sh.source = (subtree R w).card by
    intro sh hsh
    obtain ⟨hroot, htr, hseed⟩ := haux v hv sh hsh
    rw [← filter_inSubtree_eq_subtree R v] at hseed
    have hjoin : sourceJoinCount sh.source = (Finset.univ.filter (InSubtree R v)).card - 1 := by
      have hsucc := sourceSeedCount_eq_joinCount_succ sh.source
      omega
    exact ⟨hroot, htr, hseed, hjoin⟩
  intro w
  -- Well-founded induction on `R.rank w`.
  induction hw_rank : R.rank w using Nat.strongRecOn generalizing w with
  | ind rk ih_rk =>
    intro hw sh hsh
    have hfold :
        ∀ (us : List (Fin N)) (S : Finset (Fin N)) (init : List (SourcedHist N)),
          us.Nodup →
          (∀ u ∈ us, u ∈ R.children w) →
          (∀ u ∈ us, u ∉ S) →
          S ⊆ R.children w →
          (∀ sh0 ∈ init, ValidHistEntries sh0.hist ∧ sh0.source.rootVertex = w ∧
            (∃ q wTot, ReplayTrace R s m sh0.source q wTot ∧
              ValidPatternQueue R H s m w S q sh0.hist) ∧
            sourceSeedCount sh0.source = 1 + ∑ z ∈ S, (subtree R z).card) →
          (∀ u ∈ us, ∀ shc ∈ orbitTableSourced R H s m u,
            ValidHistEntries shc.hist ∧ shc.source.rootVertex = u ∧
            (∃ q wTot, ReplayTrace R s m shc.source q wTot ∧
              ValidPatternQueue R H s m u (R.children u) q shc.hist) ∧
            sourceSeedCount shc.source = (subtree R u).card) →
          ∀ shf ∈ (us.map (orbitTableSourced R H s m)).foldl advanceSourced init,
            ValidHistEntries shf.hist ∧ shf.source.rootVertex = w ∧
            (∃ q wTot, ReplayTrace R s m shf.source q wTot ∧
              ValidPatternQueue R H s m w (S ∪ us.toFinset) q shf.hist) ∧
            sourceSeedCount shf.source = 1 + ∑ z ∈ S ∪ us.toFinset, (subtree R z).card := by
      intro us
      induction us with
      | nil =>
        intro S init _ _ _ _ hinit _ shf hshf
        simpa using hinit shf hshf
      | cons u rest ih =>
        intro S init hnd hch hfresh hS hinit hchild shf hshf
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.foldl_cons] at hshf
        have hu_ch : u ∈ R.children w := hch u (List.mem_cons_self ..)
        have hu_fr : u ∉ S := hfresh u (List.mem_cons_self ..)
        have hS' : insert u S ⊆ R.children w := Finset.insert_subset hu_ch hS
        have hnext : ∀ sh' ∈ advanceSourced init (orbitTableSourced R H s m u),
            ValidHistEntries sh'.hist ∧ sh'.source.rootVertex = w ∧
            (∃ q wTot, ReplayTrace R s m sh'.source q wTot ∧
              ValidPatternQueue R H s m w (insert u S) q sh'.hist) ∧
            sourceSeedCount sh'.source = 1 + ∑ z ∈ insert u S, (subtree R z).card := by
          intro sh' hsh'
          have hm1 := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hsh'
          rcases List.mem_flatMap.mp hm1 with ⟨p, hp, hp1⟩
          rcases List.mem_flatMap.mp hp1 with ⟨c, hc, hc1⟩
          have hm2 := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hc1
          rcases List.mem_map.mp hm2 with ⟨M, hM, rfl⟩
          obtain ⟨hpV, hpl, ⟨lQ, wL, htrL, hlVal⟩, hseedL⟩ := hinit p hp
          obtain ⟨hcV, hcr, ⟨rQ, wR, htrR, hrVal⟩, hseedR⟩ := hchild u (List.mem_cons_self ..) c hc
          have houtV : ValidHistEntries (tableToEntries (c.hist.map Prod.fst) (p.hist.map Prod.fst) M []) :=
            validHistEntries_tableToEntries _ _ M [] ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
          obtain ⟨outQ, wJ, htrOut, houtVal⟩ :=
            replayTrace_join_valid R H s m w u hw S hS hu_ch hu_fr p c hpV hcV hpl hcr
              lQ rQ wL wR htrL htrR hlVal hrVal M hM
          have hseedOut :
              sourceSeedCount (.join p.source c.source (p.hist.map Prod.fst) (c.hist.map Prod.fst)
                (tableToCoarseCells (p.hist.map Prod.fst) (c.hist.map Prod.fst) M)) =
                1 + ∑ z ∈ insert u S, (subtree R z).card := by
            simp only [sourceSeedCount, hseedL, hseedR, Finset.sum_insert hu_fr]
            omega
          exact ⟨houtV, hpl, ⟨outQ, wJ + wL + wR, htrOut, houtVal⟩, hseedOut⟩
        have hres := ih (insert u S) (advanceSourced init (orbitTableSourced R H s m u))
          hnd.2
          (fun z hz => hch z (List.mem_cons_of_mem u hz))
          (fun z hz => by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun heq => hnd.1 (heq ▸ hz), hfresh z (List.mem_cons_of_mem u hz)⟩)
          hS' hnext
          (fun z hz => hchild z (List.mem_cons_of_mem u hz))
          shf hshf
        have hunion : insert u S ∪ rest.toFinset = S ∪ (u :: rest).toFinset := by
          ext x; simp
        rw [hunion] at hres
        exact hres
    rw [orbitTableSourced] at hsh
    unfold nodeExecListSourced at hsh
    simp only [List.attach_map_val] at hsh
    have hseeds_ok : ∀ sh0 ∈ dedupByKey (fun (x : SourcedHist N) => canon x.hist)
        ((directTopDists m (H w) (decide (R.parent w = R.root))).map fun dist =>
          SourcedHist.mk (distToHistEntries (linearWeight R s w) dist) (HistSource.seed w dist)),
        ValidHistEntries sh0.hist ∧ sh0.source.rootVertex = w ∧
        (∃ q wTot, ReplayTrace R s m sh0.source q wTot ∧
          ValidPatternQueue R H s m w ∅ q sh0.hist) ∧
        sourceSeedCount sh0.source = 1 + ∑ z ∈ (∅ : Finset (Fin N)), (subtree R z).card := by
      intro sh0 hsh0
      have hm := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hsh0
      rcases List.mem_map.mp hm with ⟨dist, hdist, rfl⟩
      obtain ⟨q, htr, hqVal⟩ := replayTrace_seed_valid R H s m w hw dist hdist
      exact ⟨validHistEntries_distToHistEntries _ dist, rfl, ⟨q, 0, htr, hqVal⟩, by simp [sourceSeedCount]⟩
    have hres := hfold (childrenList R w) ∅ _
      (childrenList_nodup R w)
      (fun u hu => (mem_childrenList R w u).mp hu)
      (fun _ _ => Finset.notMem_empty _)
      (Finset.empty_subset _)
      hseeds_ok
      (fun u hu shc hshc => by
        have hch : u ∈ R.children w := (mem_childrenList R w u).mp hu
        have hune : u ≠ R.root := ((R.mem_children w u).mp hch).1
        have hlt : R.rank u < rk := by
          rw [← hw_rank]
          exact R.child_rank hch
        have ihu := ih_rk (R.rank u) hlt u rfl hune shc hshc
        exact ⟨orbitTableSourced_valid R H s m u shc hshc, ihu.1, ihu.2.1, ihu.2.2⟩)
      sh hsh
    rw [Finset.empty_union, childrenList_toFinset_eq R w] at hres
    have hcard_eq : (subtree R w).card = 1 + ∑ z ∈ R.children w, (subtree R z).card := by
      have hsum1 := sum_subtree R w (fun _ => (1 : ℕ))
      simpa using hsum1
    exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2.trans hcard_eq.symm⟩

end ReplayTraceAndSubtreeCounts

/-! ## 5. Single-Source & Whole-Tree Replay Bounds -/

section WholeTreeReplayBounds

/-- **Single-Source Queue Bound**: for any traced replay `(q, wTot)` of `src`,
`q.length + sourcePosAxes src ≤ sourceSeedEntries src + sourcePosCells src`. -/
theorem ReplayTrace.queue_length_bound {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    q.length + sourcePosAxes src ≤ sourceSeedEntries src + sourcePosCells src := by
  induction ht with
  | seed _ _ _ _ hq_le _ _ =>
    simp only [sourcePosAxes, sourceSeedEntries, sourcePosCells]
    omega
  | join _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq_le_w _ hc4 _ _ ihL ihR =>
    simp only [sourcePosAxes, sourceSeedEntries, sourcePosCells]
    omega

/-- **Single-Source Depth-Offset Bound**: for any traced replay `(q, wTot)` of `src` at strict
join-ancestor offset `k : ℕ`,
`wTot + k * q.length + sourceDepthAxes k src ≤ sourceDepthSeedEntries k src + sourceDepthCells k src`. -/
theorem ReplayTrace.depth_offset_bound {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) (k : ℕ) :
    wTot + k * q.length + sourceDepthAxes k src ≤
      sourceDepthSeedEntries k src + sourceDepthCells k src := by
  induction ht generalizing k with
  | seed _ dist q _ hq_le _ _ =>
    simp only [sourceDepthAxes, sourceDepthSeedEntries, sourceDepthCells, zero_add, add_zero]
    exact Nat.mul_le_mul_left k hq_le
  | join left right rk ck cells lQ rQ q wL wR w _ _ _ hq_le_w _ hc4 _ _ ihL ihR =>
    simp only [sourceDepthAxes, sourceDepthSeedEntries, sourceDepthCells]
    have h1 : k * q.length ≤ k * w := Nat.mul_le_mul_left k hq_le_w
    have hkw : (k + 1) * w = k * w + w := Nat.succ_mul k w
    have h2 : (k + 1) * (w + posRowCount rk cells + posColCount ck cells) ≤
        (k + 1) * (lQ.length + rQ.length + cells.length) :=
      Nat.mul_le_mul_left (k + 1) hc4
    have h2L : (k + 1) * (w + posRowCount rk cells + posColCount ck cells) =
        (k + 1) * w + (k + 1) * (posRowCount rk cells + posColCount ck cells) := by
      rw [Nat.add_assoc, Nat.mul_add]
    have h2R : (k + 1) * (lQ.length + rQ.length + cells.length) =
        (k + 1) * lQ.length + (k + 1) * rQ.length + (k + 1) * cells.length := by
      rw [Nat.mul_add, Nat.mul_add]
    have hL := ihL (k + 1)
    have hR := ihR (k + 1)
    omega

/-- Single-source cumulative raw segments bound (`k = 0` specialization of `depth_offset_bound`). -/
theorem ReplayTrace.rawSegs_bound {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ} {m : ℕ}
    {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    wTot + sourceDepthAxes 0 src ≤ sourceDepthSeedEntries 0 src + sourceDepthCells 0 src := by
  have h0 := ht.depth_offset_bound 0
  simpa using h0

/-- Single-source uneliminated intermediate join sum bound:
`wTot + sourcePosAxes src ≤ sourceJoinChildQueues R s src + sourcePosCells src`. -/
theorem ReplayTrace.uneliminated_join_bound {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ}
    {m : ℕ} {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    wTot + sourcePosAxes src ≤ sourceJoinChildQueues R s src + sourcePosCells src := by
  induction ht with
  | seed _ _ _ _ _ _ _ =>
    simp [sourcePosAxes, sourceJoinChildQueues, sourcePosCells]
  | join left right rk ck cells lQ rQ q wL wR w htraceL htraceR _ _ _ hc4 _ _ ihL ihR =>
    simp only [sourcePosAxes, sourceJoinChildQueues, sourcePosCells,
      htraceL.replay_eq, htraceR.replay_eq, Option.elim_some]
    omega

/-- Single-source coarse multiplicity bound: `wTot ≤ m * sourceJoinCount src`. -/
theorem ReplayTrace.rawSegs_le_mul_joinCount {N : ℕ} {R : RootedTree (Fin N)} {s : Fin N → ℚ}
    {m : ℕ} {src : HistSource N} {q : PatternQueue N} {wTot : ℕ}
    (ht : ReplayTrace R s m src q wTot) :
    wTot ≤ m * sourceJoinCount src := by
  induction ht with
  | seed _ _ _ _ _ _ _ =>
    simp [sourceJoinCount]
  | join left right _ _ _ _ _ _ wL wR w _ _ _ _ hw_le_m _ _ _ ihL ihR =>
    simp only [sourceJoinCount]
    have hmul : m * (1 + sourceJoinCount left + sourceJoinCount right) =
        m + m * sourceJoinCount left + m * sourceJoinCount right := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- Direct `orbitTableSourced` single-source queue and depth-offset bounds. -/
theorem orbitTableSourced_single_source_bounds {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root)
    (sh : SourcedHist N) (hsh : sh ∈ orbitTableSourced R H s m v)
    (q : PatternQueue N) (wTot : ℕ)
    (hrep : replaySourceCounted R s sh.source = some (q, wTot)) :
    q.length + sourcePosAxes sh.source ≤
      sourceSeedEntries sh.source + sourcePosCells sh.source ∧
    (∀ k : ℕ, wTot + k * q.length + sourceDepthAxes k sh.source ≤
      sourceDepthSeedEntries k sh.source + sourceDepthCells k sh.source) ∧
    wTot + sourcePosAxes sh.source ≤
      sourceJoinChildQueues R s sh.source + sourcePosCells sh.source ∧
    wTot ≤ m * sourceJoinCount sh.source := by
  obtain ⟨_, ⟨q', wTot', htr, _⟩, _, _⟩ := orbitTableSourced_replayTrace R H s m v hv sh hsh
  have heq : (q', wTot') = (q, wTot) := by
    have h1 := htr.replayCounted_eq
    rw [hrep] at h1
    exact Option.some.inj h1.symm
  cases heq
  exact ⟨htr.queue_length_bound, htr.depth_offset_bound,
    htr.uneliminated_join_bound, htr.rawSegs_le_mul_joinCount⟩

/-- Auxiliary list-level invariant extracted from `optMap (replayBranchEntryCounted R s T)`
over a list of root children `us`. -/
private theorem optMap_rootBranches_props {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (us : List (Fin N))
    (hus : ∀ u ∈ us, u ∈ R.children R.root)
    (branchRes : List (PatternQueue N × HistSource N × ℕ))
    (hmap : optMap (replayBranchEntryCounted R s T)
      (us.map fun u => (u, orbitTableSourced R H s m u)) = some branchRes) :
    let allActive := branchRes.flatMap Prod.fst
    let srcs := branchRes.map fun x => x.2.1
    let totalRawSegs := (branchRes.map fun x => x.2.2).sum
    srcs.length = us.length ∧
    massSum allActive = (us.map H).sum ∧
    allActive.length + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧
    totalRawSegs + forestDepthAxes 0 srcs ≤
      forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs ∧
    totalRawSegs + forestPosAxes srcs ≤
      forestJoinChildQueues R s srcs + forestPosCells srcs ∧
    forestSeedCount srcs = (us.map fun u => (subtree R u).card).sum ∧
    totalRawSegs ≤ m * forestJoinCount srcs := by
  induction us generalizing branchRes with
  | nil =>
    simp only [List.map_nil, optMap, Option.some.injEq] at hmap
    subst hmap
    simp [forestPosAxes, forestSeedEntries, forestPosCells, forestDepthAxes,
      forestDepthSeedEntries, forestDepthCells, forestJoinChildQueues,
      forestSeedCount, forestJoinCount]
  | cons u rest ih =>
    simp only [List.map_cons, optMap, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at hmap
    rcases hmap with ⟨y, hy, ys, hys, rfl⟩
    have hu_ch : u ∈ R.children R.root := hus u (List.mem_cons_self ..)
    have hune : u ≠ R.root := ((R.mem_children R.root u).mp hu_ch).1
    have hpar : R.parent u = R.root := ((R.mem_children R.root u).mp hu_ch).2
    -- Unpack `replayBranchEntryCounted` at `u`.
    unfold replayBranchEntryCounted at hy
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hy
    rcases hy with ⟨sh, hfind, ⟨q, wTot⟩, hrep, rfl⟩
    have hsh_mem : sh ∈ orbitTableSourced R H s m u := List.mem_of_find?_eq_some hfind
    obtain ⟨_, ⟨q', wTot', htr, hqVal⟩, hseed, _⟩ :=
      orbitTableSourced_replayTrace R H s m u hune sh hsh_mem
    rw [filter_inSubtree_eq_subtree R u] at hseed
    have heq : (q', wTot') = (q, wTot) := by
      have h1 := htr.replayCounted_eq
      rw [hrep] at h1
      exact Option.some.inj h1.symm
    cases heq
    -- Inductive hypothesis on `rest`.
    obtain ⟨hlen_tl, hmass_tl, hq_tl, hd_tl, hunelim_tl, hseed_tl, hmul_tl⟩ :=
      ih (fun z hz => hus z (List.mem_cons_of_mem u hz)) ys hys
    -- Local facts for `u`.
    have hfilt_le : (q.filter fun pk => decide (0 < pk.1 u)).length ≤ q.length :=
      List.length_filter_le (fun pk : (Fin N → ℕ) × ℕ => decide (0 < pk.1 u)) q
    have hmass_hd : massSum (q.filter fun pk : (Fin N → ℕ) × ℕ => decide (0 < pk.1 u)) = H u := by
      rw [massSum_filter_active_eq_colSum u q (hqVal.cap hpar)]
      exact hqVal.colSum u (Or.inl rfl)
    have hq_hd := htr.queue_length_bound
    have hd_hd := htr.rawSegs_bound
    have hunelim_hd := htr.uneliminated_join_bound
    have hmul_hd := htr.rawSegs_le_mul_joinCount
    -- Combine head and tail!
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons,
      List.length_append, massSum_append, forestPosAxes, forestSeedEntries, forestPosCells,
      forestDepthAxes, forestDepthSeedEntries, forestDepthCells, forestJoinChildQueues,
      forestSeedCount, forestJoinCount] at hlen_tl hmass_tl hq_tl hd_tl hunelim_tl hseed_tl hmul_tl ⊢
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    rw [Nat.mul_add]
    omega

/-- Sum of `|subtree(u)|` over all root children `u ∈ childrenList R R.root` equals `N - 1`. -/
theorem sum_rootChildren_subtree_card {N : ℕ} (R : RootedTree (Fin N)) :
    ((childrenList R R.root).map fun u => (subtree R u).card).sum = N - 1 := by
  have huniv : subtree R R.root = Finset.univ := by
    ext x
    simp [mem_subtree, inSubtree_root_all R x]
  have hroot_card : (subtree R R.root).card = N := by
    rw [huniv]
    simp
  have hsum := sum_subtree R R.root (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hroot_card, ← childrenList_sum R R.root (fun u => (subtree R u).card)] at hsum
  omega

/-- **Whole-Tree Theorem 1 (Raw Form — without root demand guard)**:
Whenever `assembleCertFromTablesCounted` succeeds on `orbitTableSourced` root-child tables,
Eq. (2) holds together with `C.size ≤ ((childrenList R R.root).map H).sum`. -/
theorem wholeTree_cert_size_bound_raw {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ)
    (C : Certificate (Fin N)) (srcs : List (HistSource N)) (totalRawSegs : ℕ)
    (hasm : assembleCertFromTablesCounted R s T
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        some (C, srcs, totalRawSegs)) :
    C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧
      C.size ≤ ((childrenList R R.root).map H).sum := by
  unfold assembleCertFromTablesCounted at hasm
  cases hmap : optMap (replayBranchEntryCounted R s T)
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) with
  | none => rw [hmap] at hasm; cases hasm
  | some branchRes =>
    rw [hmap] at hasm
    simp only [Option.some.injEq, Prod.mk.injEq] at hasm
    rcases hasm with ⟨rfl, rfl, rfl⟩
    obtain ⟨_, hmass, hq, _, _, _, _⟩ :=
      optMap_rootBranches_props R H s m T (childrenList R R.root)
        (fun u hu => (mem_childrenList R R.root u).mp hu) branchRes hmap
    have hmerge_le := mergePatterns_length_le (branchRes.flatMap Prod.fst)
    obtain ⟨_, hposF⟩ := nodup_and_pos_mergePatterns (branchRes.flatMap Prod.fst)
    have hsz_mass : (mergePatterns (branchRes.flatMap Prod.fst)).length ≤
        massSum (mergePatterns (branchRes.flatMap Prod.fst)) :=
      length_le_massSum_of_pos _ hposF
    rw [massSum_mergePatterns, hmass] at hsz_mass
    exact ⟨by dsimp only; omega, hsz_mass⟩

/-- **Whole-Tree Theorem 1 (Eq. 2 — Final Certificate Size Bound)**:
When `((childrenList R R.root).map H).sum = m` and `assembleCertFromTablesCounted` succeeds on
`orbitTableSourced` root-child tables,
`C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧ C.size ≤ m`. -/
theorem wholeTree_cert_size_bound {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ)
    (hsum : ((childrenList R R.root).map H).sum = m)
    (C : Certificate (Fin N)) (srcs : List (HistSource N)) (totalRawSegs : ℕ)
    (hasm : assembleCertFromTablesCounted R s T
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        some (C, srcs, totalRawSegs)) :
    C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧
      C.size ≤ m := by
  obtain ⟨heq2, hsz⟩ := wholeTree_cert_size_bound_raw R H s m T C srcs totalRawSegs hasm
  exact ⟨heq2, hsum ▸ hsz⟩

/-- **Whole-Tree Theorem 2 (Eq. 3 — Cumulative Replay Segments Bound)**:
Whenever `assembleCertFromTablesCounted` succeeds on `orbitTableSourced` root-child tables,
`totalRawSegs + forestDepthAxes 0 srcs ≤ forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs`. -/
theorem wholeTree_rawSegs_bound {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ)
    (C : Certificate (Fin N)) (srcs : List (HistSource N)) (totalRawSegs : ℕ)
    (hasm : assembleCertFromTablesCounted R s T
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        some (C, srcs, totalRawSegs)) :
    totalRawSegs + forestDepthAxes 0 srcs ≤
      forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs := by
  unfold assembleCertFromTablesCounted at hasm
  cases hmap : optMap (replayBranchEntryCounted R s T)
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) with
  | none => rw [hmap] at hasm; cases hasm
  | some branchRes =>
    rw [hmap] at hasm
    simp only [Option.some.injEq, Prod.mk.injEq] at hasm
    rcases hasm with ⟨rfl, rfl, rfl⟩
    exact (optMap_rootBranches_props R H s m T (childrenList R R.root)
      (fun u hu => (mem_childrenList R R.root u).mp hu) branchRes hmap).2.2.2.1

/-- **Whole-Tree Uneliminated Intermediate Join Bound**:
`totalRawSegs + forestPosAxes srcs ≤ forestJoinChildQueues R s srcs + forestPosCells srcs`. -/
theorem wholeTree_uneliminated_join_bound {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ)
    (C : Certificate (Fin N)) (srcs : List (HistSource N)) (totalRawSegs : ℕ)
    (hasm : assembleCertFromTablesCounted R s T
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        some (C, srcs, totalRawSegs)) :
    totalRawSegs + forestPosAxes srcs ≤
      forestJoinChildQueues R s srcs + forestPosCells srcs := by
  unfold assembleCertFromTablesCounted at hasm
  cases hmap : optMap (replayBranchEntryCounted R s T)
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) with
  | none => rw [hmap] at hasm; cases hasm
  | some branchRes =>
    rw [hmap] at hasm
    simp only [Option.some.injEq, Prod.mk.injEq] at hasm
    rcases hasm with ⟨rfl, rfl, rfl⟩
    exact (optMap_rootBranches_props R H s m T (childrenList R R.root)
      (fun u hu => (mem_childrenList R R.root u).mp hu) branchRes hmap).2.2.2.2.1

/-- **Whole-Tree Theorem 3 (Original-Tree Seed/Join Counts & Coarse Mass Bound)**:
Let `k := (childrenList R R.root).length`. Whenever `assembleCertFromTablesCounted` succeeds on
`orbitTableSourced` root-child tables, the selected source forest `srcs` satisfies:
`srcs.length = k ∧ forestSeedCount srcs = N - 1 ∧ forestJoinCount srcs = N - 1 - k ∧ totalRawSegs ≤ m * (N - 1 - k)`. -/
theorem wholeTree_seed_join_counts_and_coarse_bound {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (T : ℚ)
    (C : Certificate (Fin N)) (srcs : List (HistSource N)) (totalRawSegs : ℕ)
    (hasm : assembleCertFromTablesCounted R s T
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        some (C, srcs, totalRawSegs)) :
    let k := (childrenList R R.root).length
    srcs.length = k ∧
      forestSeedCount srcs = N - 1 ∧
      forestJoinCount srcs = N - 1 - k ∧
      totalRawSegs ≤ m * (N - 1 - k) := by
  intro k
  unfold assembleCertFromTablesCounted at hasm
  cases hmap : optMap (replayBranchEntryCounted R s T)
      ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) with
  | none => rw [hmap] at hasm; cases hasm
  | some branchRes =>
    rw [hmap] at hasm
    simp only [Option.some.injEq, Prod.mk.injEq] at hasm
    rcases hasm with ⟨rfl, rfl, rfl⟩
    obtain ⟨hlen, _, _, _, _, hseed, hmul⟩ :=
      optMap_rootBranches_props R H s m T (childrenList R R.root)
        (fun u hu => (mem_childrenList R R.root u).mp hu) branchRes hmap
    have hseed_eq : forestSeedCount (branchRes.map fun x => x.2.1) = N - 1 :=
      hseed.trans (sum_rootChildren_subtree_card R)
    have hrel := forestSeedCount_eq_joinCount_add_length (branchRes.map fun x => x.2.1)
    have hjoin_eq : forestJoinCount (branchRes.map fun x => x.2.1) = N - 1 - k := by
      dsimp only [k] at hlen ⊢
      omega
    rw [hjoin_eq] at hmul
    exact ⟨hlen, hseed_eq, hjoin_eq, hmul⟩

/-- **Corollary for `solveOrbitCert`**:
Every certificate `C` returned by `solveOrbitCert R H s m T = some C` arises from a unique
counted assembly `(C, srcs, totalRawSegs)` satisfying Eq. (2), Eq. (3), and Theorem 3. -/
theorem solveOrbitCert_replay_forest_bounds {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (C : Certificate (Fin N))
    (hC : solveOrbitCert R H s m T = some C) :
    let branchTables := (childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)
    let k := (childrenList R R.root).length
    ∃ srcs totalRawSegs,
      assembleCertFromTablesCounted R s T branchTables = some (C, srcs, totalRawSegs) ∧
      (C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧ C.size ≤ m) ∧
      totalRawSegs + forestDepthAxes 0 srcs ≤
        forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs ∧
      srcs.length = k ∧
      forestSeedCount srcs = N - 1 ∧
      forestJoinCount srcs = N - 1 - k ∧
      totalRawSegs ≤ m * (N - 1 - k) := by
  intro branchTables k
  have hsum_and_asm :
      ((childrenList R R.root).map H).sum = m ∧
        assembleCertFromTables R s T branchTables = some C := by
    unfold solveOrbitCert at hC
    dsimp only at hC
    split_ifs at hC with hsum
    · refine ⟨hsum, ?_⟩
      unfold assembleCertFromTables
      dsimp only [branchTables]
      rw [optFlatMap_map_arg]
      exact hC
  rcases hsum_and_asm with ⟨hsum, hasm0⟩
  rw [← assembleCertFromTablesCounted_map_fst] at hasm0
  cases hasm : assembleCertFromTablesCounted R s T branchTables with
  | none => rw [hasm] at hasm0; cases hasm0
  | some triple =>
    rcases triple with ⟨C', srcs, totalRawSegs⟩
    rw [hasm, Option.map_some, Option.some.injEq] at hasm0
    dsimp only at hasm0
    subst C'
    exact ⟨srcs, totalRawSegs, rfl,
      wholeTree_cert_size_bound R H s m T hsum C srcs totalRawSegs hasm,
      wholeTree_rawSegs_bound R H s m T C srcs totalRawSegs hasm,
      wholeTree_seed_join_counts_and_coarse_bound R H s m T C srcs totalRawSegs hasm⟩

/-- **Corollary for `solveOrbitOptCertSinglePass`**:
Every optimal certificate `C` returned by `(solveOrbitOptCertSinglePass R H s m).2 = some C`
arises from `assembleCertFromTablesCounted` at a budget `T` (`0` or optimal `q`) and satisfies
Eq. (2), Eq. (3), and Theorem 3. -/
theorem solveOrbitOptCertSinglePass_replay_forest_bounds {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (C : Certificate (Fin N))
    (hC : (solveOrbitOptCertSinglePass R H s m).2 = some C) :
    let branchTables := (childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)
    let k := (childrenList R R.root).length
    ∃ T srcs totalRawSegs,
      assembleCertFromTablesCounted R s T branchTables = some (C, srcs, totalRawSegs) ∧
      (C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧ C.size ≤ m) ∧
      totalRawSegs + forestDepthAxes 0 srcs ≤
        forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs ∧
      srcs.length = k ∧
      forestSeedCount srcs = N - 1 ∧
      forestJoinCount srcs = N - 1 - k ∧
      totalRawSegs ≤ m * (N - 1 - k) := by
  rw [solveOrbitOptCertSinglePass_eq_solveOrbitOptCert] at hC
  unfold solveOrbitOptCert at hC
  dsimp only at hC
  cases hreg : orbitRegion R H s m with
  | emptyQ =>
    rw [hreg] at hC
    cases hC
  | allQ =>
    rw [hreg] at hC
    obtain ⟨srcs, totalRawSegs, hasm, hb1, hb2, hb3⟩ :=
      solveOrbitCert_replay_forest_bounds R H s m 0 C hC
    exact ⟨0, srcs, totalRawSegs, hasm, hb1, hb2, hb3⟩
  | lower q =>
    rw [hreg] at hC
    obtain ⟨srcs, totalRawSegs, hasm, hb1, hb2, hb3⟩ :=
      solveOrbitCert_replay_forest_bounds R H s m q C hC
    exact ⟨q, srcs, totalRawSegs, hasm, hb1, hb2, hb3⟩

/-- **Corollary for `solveOrbitOptCert`**:
Every optimal certificate `C` returned by `(solveOrbitOptCert R H s m).2 = some C`
satisfies the full whole-tree replay forest bounds (Eq. 2, Eq. 3, and Theorem 3). -/
theorem solveOrbitOptCert_replay_forest_bounds {N : ℕ} (R : RootedTree (Fin N))
    (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) (C : Certificate (Fin N))
    (hC : (solveOrbitOptCert R H s m).2 = some C) :
    let branchTables := (childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)
    let k := (childrenList R R.root).length
    ∃ T srcs totalRawSegs,
      assembleCertFromTablesCounted R s T branchTables = some (C, srcs, totalRawSegs) ∧
      (C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧ C.size ≤ m) ∧
      totalRawSegs + forestDepthAxes 0 srcs ≤
        forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs ∧
      srcs.length = k ∧
      forestSeedCount srcs = N - 1 ∧
      forestJoinCount srcs = N - 1 - k ∧
      totalRawSegs ≤ m * (N - 1 - k) := by
  rw [← solveOrbitOptCertSinglePass_eq_solveOrbitOptCert] at hC
  exact solveOrbitOptCertSinglePass_replay_forest_bounds R H s m C hC

end WholeTreeReplayBounds

/-! ## 6. Kernel-Checked Regressions -/

section Regressions

set_option maxSynthPendingDepth 64
set_option synthInstance.maxSize 2048

open UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetCheckerExamples UAVProof.TreeBudgetExamples

/-- Two-node rooted tree (`0` = depot root, `1` = single leaf child) for the single-seed regression. -/
def twoNodeTree : RootedTree (Fin 2) where
  graph := SimpleGraph.pathGraph 2
  isTree := by
    classical
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨SimpleGraph.pathGraph_connected 1, ?_⟩
    simp only [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    have he : (SimpleGraph.pathGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
      ext e
      induction e using Sym2.inductionOn with
      | hf u v =>
        fin_cases u <;> fin_cases v <;>
          simp [SimpleGraph.mem_edgeFinset, SimpleGraph.pathGraph_adj, Sym2.eq]
    rw [he]
    decide +kernel
  root := 0
  parent := ![0, 0]
  parent_root := rfl
  rank := ![1, 0]
  parent_rank := by decide +kernel
  adj_iff := by
    intro u v
    rw [SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- **Regression 1 (Empty Forest)**: `depotOnly` (`N = 1, k = 0`) yields `srcs = []`,
`C.size = 0`, `totalRawSegs = 0`, `0` seeds, and `0` joins. -/
theorem exReplayForest_empty_depotOnly :
    let H : Fin 1 → ℕ := ![0]
    let s : Fin 1 → ℚ := ![0]
    let bt := (childrenList depotOnly depotOnly.root).map fun u =>
      (u, orbitTableSourced depotOnly H s 0 u)
    (assembleCertFromTablesCounted depotOnly s 0 bt).map
      (fun res => (res.1.size, res.2.1.length, res.2.2,
        forestSeedCount res.2.1, forestJoinCount res.2.1)) =
      some (0, 0, 0, 0, 0) := by
  decide +kernel

/-- **Regression 2 (Single Seed)**: `twoNodeTree` (`N = 2, k = 1, m = 3`) consolidates `3` routes
into `C.size = 1` row with `1` seed, `0` joins, and `totalRawSegs = 0`. -/
theorem exReplayForest_single_seed :
    let H : Fin 2 → ℕ := ![0, 3]
    let s : Fin 2 → ℚ := ![0, 4]
    let bt := (childrenList twoNodeTree twoNodeTree.root).map fun u =>
      (u, orbitTableSourced twoNodeTree H s 3 u)
    (assembleCertFromTablesCounted twoNodeTree s 4 bt).map
      (fun res => (res.1.size, checkCertificate twoNodeTree H 3 s 4 res.1,
        res.2.1.length, res.2.2, forestSeedCount res.2.1, forestJoinCount res.2.1,
        decide (res.1.size + forestPosAxes res.2.1 ≤ forestSeedEntries res.2.1 + forestPosCells res.2.1))) =
      some (1, true, 1, 0, 1, 0, true) := by
  decide +kernel

/-- **Regression 3 (Unbalanced Wide-Node Fold on `hubTree`)**:
On `hubTree` (`N = 5, k = 1`, `H = ![0, 4, 2, 2, 2]`, `s = ![0, 0, 5, 5, 5]`, `m = 4`),
hub `1` sequentially folds 3 leaf children `2, 3, 4`, so the selected `HistSource` has
`sourceJoinDepth = 3` whereas `hubTree.rank hubTree.root = 2` (source depth strictly exceeds
original tree depth!), `4` seeds, `3` joins, and both Eq. (2) and Eq. (3) hold. -/
theorem exReplayForest_hubTree_unbalanced_depth :
    let H : Fin 5 → ℕ := ![0, 4, 2, 2, 2]
    let s : Fin 5 → ℚ := ![0, 0, 5, 5, 5]
    let bt := (childrenList hubTree hubTree.root).map fun u =>
      (u, orbitTableSourced hubTree H s 4 u)
    hubTree.rank hubTree.root = 2 ∧
    (assembleCertFromTablesCounted hubTree s 20 bt).map
      (fun res =>
        let C := res.1
        let srcs := res.2.1
        let wTot := res.2.2
        (checkCertificate hubTree H 4 s 20 C,
          srcs.map sourceJoinDepth,
          forestSeedCount srcs,
          forestJoinCount srcs,
          decide (C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧
            C.size ≤ 4),
          decide (wTot + forestDepthAxes 0 srcs ≤
            forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs))) =
      some (true, [3], 4, 3, true, true) := by
  decide +kernel

/-- **Regression 4 (Multi-Root-Child Forest on `centerThree`)**:
On `centerThree` (`N = 3, k = 2`, `H = ![1, 0, 1]`, `s = ![-3, 0, -2]`, `m = 2`) at optimal
negative budget `T = -2`, the selected forest has `2` root-child trees, `2` seeds, `0` joins,
`C.size = 2`, `totalRawSegs = 0`, passes `checkCertificate`, and satisfies Eq. (2) & Eq. (3). -/
theorem exReplayForest_centerThree_multi_root_child :
    let H : Fin 3 → ℕ := ![1, 0, 1]
    let s : Fin 3 → ℚ := ![-3, 0, -2]
    let bt := (childrenList centerThree centerThree.root).map fun u =>
      (u, orbitTableSourced centerThree H s 2 u)
    orbitRegion centerThree H s 2 = .lower (-2) ∧
    (assembleCertFromTablesCounted centerThree s (-2) bt).map
      (fun res =>
        let C := res.1
        let srcs := res.2.1
        let wTot := res.2.2
        (C.size, wTot, checkCertificate centerThree H 2 s (-2) C,
          srcs.length, forestSeedCount srcs, forestJoinCount srcs,
          decide (C.size + forestPosAxes srcs ≤ forestSeedEntries srcs + forestPosCells srcs ∧
            C.size ≤ 2),
          decide (wTot + forestDepthAxes 0 srcs ≤
            forestDepthSeedEntries 0 srcs + forestDepthCells 0 srcs))) =
      some (2, 0, true, 2, 2, 0, true, true) := by
  dsimp only
  constructor <;> decide +kernel

end Regressions

#print axioms addPattern_length_le
#print axioms mergePatterns_length_le
#print axioms replaySourceCounted_map_fst
#print axioms assembleCertFromTablesCounted_map_fst
#print axioms orbitTableSourced_replayTrace
#print axioms ReplayTrace.queue_length_bound
#print axioms ReplayTrace.depth_offset_bound
#print axioms ReplayTrace.rawSegs_bound
#print axioms ReplayTrace.uneliminated_join_bound
#print axioms ReplayTrace.rawSegs_le_mul_joinCount
#print axioms orbitTableSourced_single_source_bounds
#print axioms wholeTree_cert_size_bound_raw
#print axioms wholeTree_cert_size_bound
#print axioms wholeTree_rawSegs_bound
#print axioms wholeTree_uneliminated_join_bound
#print axioms wholeTree_seed_join_counts_and_coarse_bound
#print axioms solveOrbitCert_replay_forest_bounds
#print axioms solveOrbitOptCertSinglePass_replay_forest_bounds
#print axioms solveOrbitOptCert_replay_forest_bounds
#print axioms exReplayForest_empty_depotOnly
#print axioms exReplayForest_single_seed
#print axioms exReplayForest_hubTree_unbalanced_depth
#print axioms exReplayForest_centerThree_multi_root_child

end UAVProof.TreeBudgetOrbitPrototype
