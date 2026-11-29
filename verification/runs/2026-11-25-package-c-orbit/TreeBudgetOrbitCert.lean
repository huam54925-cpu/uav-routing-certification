import LeanCompletion.UAV.TreeBudgetCertificate
import TreeBudgetOrbitRegion
import TreeBudgetOrbitReplay

/-!
# Package C (Issue #26) — W3 & Integration: Multiplicity-Preserving Compressed Certificate Replay (`solveOrbitCert`)

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `LeanCompletion.UAV.TreeBudgetCertificate`, `TreeBudgetOrbitRegion`, and `TreeBudgetOrbitReplay`.

Contents:
1. Compressed pattern queues `PatternQueue N := List ((Fin N → ℕ) × ℕ)` with multiplicity-merging
   `addPattern` / `mergePatterns` (distinct full patterns, strictly positive counts).
2. Provenance-carrying deduplicated orbit DP (`HistSource`, `SourcedHist`, `orbitTableSourced`)
   with exact projection `(orbitTableSourced R H s m v).map SourcedHist.hist = orbitTableDirect R H s m v`.
3. Recursive compressed-pattern replay `replaySource` backed by `refineTransport` (never expanding
   the `m × N` matrix), preserving `ValidPatternQueue` across seeds, joins, and whole subtrees.
4. Root branch assembly `solveOrbitCert` & optimal-budget `solveOrbitOptCert`:
   - `solveOrbitCert_isSome_iff : (solveOrbitCert R H s m T).isSome = true ↔ MatrixFeasible R H m s T`;
   - `solveOrbitCert_eq_none_iff : solveOrbitCert R H s m T = none ↔ ¬ MatrixFeasible R H m s T`;
   - `solveOrbitCert_checkCertificate : solveOrbitCert R H s m T = some C → checkCertificate R H m s T C = true`;
   - `solveOrbitCert_pos_and_nodup : solveOrbitCert R H s m T = some C → (∀ i, 0 < C.count i) ∧ Function.Injective C.row`;
   - `solveOrbitOptCert_spec`: optimal-budget certificate across all three `BudgetRegion` cases.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable UAVProof.TreeBudgetPatterns UAVProof.TreeBudgetCertificate

section PatternQueues

/-- Compressed pattern queue: list of `(full_pattern, multiplicity)` pairs. -/
abbrev PatternQueue (N : ℕ) := List ((Fin N → ℕ) × ℕ)

/-- Insert `k` copies of pattern `p`, merging multiplicities on identical patterns and skipping `k = 0`. -/
def addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) : PatternQueue N → PatternQueue N
  | [] => if k = 0 then [] else [(p, k)]
  | (p', m) :: rest =>
    if p = p' then (p', m + k) :: rest
    else (p', m) :: addPattern p k rest

/-- Consolidate a pattern queue so all patterns are distinct and all multiplicities are positive. -/
def mergePatterns {N : ℕ} (qs : PatternQueue N) : PatternQueue N :=
  qs.foldr (fun pk acc => addPattern pk.1 pk.2 acc) []

/-- Weighted column sum of a pattern queue at vertex `x`. -/
def patternColSum {N : ℕ} (qs : PatternQueue N) (x : Fin N) : ℕ :=
  (qs.map fun pk => pk.2 * pk.1 x).sum

/-- Linear cost of a full pattern `p` (equals `rowCost R p s` and `cost R p s`). -/
def patternLinearCost {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (p : Fin N → ℕ) : ℚ :=
  ∑ x : Fin N, if x = R.root then 0 else linearWeight R s x * (p x : ℚ)

/-- Joint type of a partial pattern `p` rooted at vertex `v`. -/
def patternJointType {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (v : Fin N)
    (p : Fin N → ℕ) : JointType :=
  (decide (0 < p v), patternLinearCost R s p)

theorem patternLinearCost_eq_rowCost {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (p : Fin N → ℕ) : patternLinearCost R s p = rowCost R p s := by
  rw [rowCost_linear]
  rfl

theorem patternLinearCost_eq_cost {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (p : Fin N → ℕ) : patternLinearCost R s p = cost R p s := by
  rw [patternLinearCost_eq_rowCost, cost_eq]

theorem patternColSum_append {N : ℕ} (qs₁ qs₂ : PatternQueue N) (x : Fin N) :
    patternColSum (qs₁ ++ qs₂) x = patternColSum qs₁ x + patternColSum qs₂ x := by
  simp [patternColSum, List.map_append, List.sum_append]

theorem mem_fst_addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N)
    (q : Fin N → ℕ) (hq : q ∈ (addPattern p k acc).map Prod.fst) :
    q = p ∨ q ∈ acc.map Prod.fst := by
  induction acc with
  | nil =>
    unfold addPattern at hq
    split_ifs at hq <;> simp at hq
    exact Or.inl hq
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern at hq
    split_ifs at hq with heq
    · exact Or.inr hq
    · simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | htl
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih htl with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem p' hmem)

theorem mem_fst_mergePatterns {N : ℕ} (qs : PatternQueue N) (q : Fin N → ℕ)
    (hq : q ∈ (mergePatterns qs).map Prod.fst) : q ∈ qs.map Prod.fst := by
  induction qs with
  | nil => simp [mergePatterns] at hq
  | cons hd tl ih =>
    rcases mem_fst_addPattern hd.1 hd.2 (mergePatterns tl) q hq with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem hd.1 (ih hrest)

theorem nodup_and_pos_addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N)
    (hnodup : (acc.map Prod.fst).Nodup) (hpos : ∀ pk ∈ acc, 0 < pk.2) :
    ((addPattern p k acc).map Prod.fst).Nodup ∧ ∀ pk ∈ addPattern p k acc, 0 < pk.2 := by
  induction acc with
  | nil =>
    unfold addPattern
    split_ifs with hk
    · exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
    · refine ⟨List.nodup_singleton p, ?_⟩
      intro pk hpk
      simp only [List.mem_singleton] at hpk
      subst hpk
      exact Nat.pos_of_ne_zero hk
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have htlPos : ∀ pk ∈ tl, 0 < pk.2 := fun pk hpk => hpos pk (List.mem_cons_of_mem _ hpk)
    unfold addPattern
    split_ifs with heq
    · refine ⟨by simp [hnodup.1, hnodup.2], ?_⟩
      intro pk hpk
      rcases List.mem_cons.mp hpk with rfl | hmem
      · have hm : 0 < m := hpos (p', m) (List.mem_cons_self ..)
        dsimp only; omega
      · exact htlPos pk hmem
    · obtain ⟨hN, hP⟩ := ih hnodup.2 htlPos
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, hN⟩
        intro hin
        rcases mem_fst_addPattern p k tl p' hin with rfl | hmem
        · exact heq rfl
        · exact hnodup.1 hmem
      · intro pk hpk
        rcases List.mem_cons.mp hpk with rfl | hmem
        · exact hpos (p', m) (List.mem_cons_self ..)
        · exact hP pk hmem

theorem nodup_and_pos_mergePatterns {N : ℕ} (qs : PatternQueue N) :
    ((mergePatterns qs).map Prod.fst).Nodup ∧ ∀ pk ∈ mergePatterns qs, 0 < pk.2 := by
  induction qs with
  | nil => exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons pk rest ih =>
    exact nodup_and_pos_addPattern pk.1 pk.2 (mergePatterns rest) ih.1 ih.2

theorem massOf_addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) (q : Fin N → ℕ) :
    massOf (addPattern p k acc) q = (if p = q then k else 0) + massOf acc q := by
  induction acc with
  | nil =>
    unfold addPattern
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, massOf_cons, massOf_nil]
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern
    by_cases heq : p = p'
    · subst heq
      rw [if_pos rfl, massOf_cons, massOf_cons]
      by_cases hpq : p = q
      · simp [hpq]; omega
      · simp [hpq]
    · rw [if_neg heq, massOf_cons, massOf_cons, ih]
      omega

theorem massOf_mergePatterns {N : ℕ} (qs : PatternQueue N) (q : Fin N → ℕ) :
    massOf (mergePatterns qs) q = massOf qs q := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩
    simp only [mergePatterns, List.foldr_cons, massOf_addPattern, massOf_cons]
    exact congrArg ((if p = q then k else 0) + ·) ih

theorem massSum_addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) :
    massSum (addPattern p k acc) = k + massSum acc := by
  induction acc with
  | nil =>
    unfold addPattern
    split_ifs with hk <;> simp [hk]
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern
    split_ifs <;> simp only [massSum_cons, ih] <;> omega

theorem massSum_mergePatterns {N : ℕ} (qs : PatternQueue N) :
    massSum (mergePatterns qs) = massSum qs := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩
    simp only [mergePatterns, List.foldr_cons, massSum_addPattern, massSum_cons]
    exact congrArg (k + ·) ih

theorem patternColSum_addPattern {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) (x : Fin N) :
    patternColSum (addPattern p k acc) x = k * p x + patternColSum acc x := by
  induction acc with
  | nil =>
    unfold addPattern
    split_ifs with hk
    · subst hk; simp [patternColSum]
    · simp [patternColSum]
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern
    split_ifs with heq
    · subst heq
      simp only [patternColSum, List.map_cons, List.sum_cons, Nat.add_mul]
      omega
    · simp only [patternColSum, List.map_cons, List.sum_cons] at ih ⊢
      omega

theorem patternColSum_mergePatterns {N : ℕ} (qs : PatternQueue N) (x : Fin N) :
    patternColSum (mergePatterns qs) x = patternColSum qs x := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩
    change patternColSum (addPattern p k (mergePatterns tl)) x = k * p x + patternColSum tl x
    rw [patternColSum_addPattern, ih]

theorem massOf_proj_addPattern {N : ℕ} {γ : Type*} [DecidableEq γ]
    (proj : (Fin N → ℕ) → γ) (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) (t : γ) :
    massOf ((addPattern p k acc).map fun pk => (proj pk.1, pk.2)) t =
      (if proj p = t then k else 0) + massOf (acc.map fun pk => (proj pk.1, pk.2)) t := by
  induction acc with
  | nil =>
    unfold addPattern
    by_cases hk : k = 0
    · subst hk; simp
    · rw [if_neg hk, List.map_singleton, massOf_cons, List.map_nil, massOf_nil]
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPattern
    by_cases heq : p = p'
    · subst heq
      rw [if_pos rfl, List.map_cons, List.map_cons, massOf_cons, massOf_cons]
      by_cases hpt : proj p = t
      · simp [hpt]; omega
      · simp [hpt]
    · rw [if_neg heq, List.map_cons, List.map_cons, massOf_cons, massOf_cons, ih]
      omega

theorem massOf_proj_pos_of_mem {α γ : Type*} [DecidableEq γ]
    (proj : α → γ) (l : List (α × ℕ)) (pk : α × ℕ) (hpk : pk ∈ l) (hpos : 0 < pk.2) :
    0 < massOf (l.map fun x => (proj x.1, x.2)) (proj pk.1) := by
  induction l with
  | nil => cases hpk
  | cons hd tl ih =>
    rcases List.mem_cons.mp hpk with rfl | htl
    · rw [List.map_cons, massOf_cons, if_pos rfl]; omega
    · rw [List.map_cons, massOf_cons]
      have := ih htl
      omega

theorem optFlatMap_cons_eq_some {α β : Type*} (f : α → Option (List β))
    (x : α) (rest : List α) (out : List β) :
    optFlatMap f (x :: rest) = some out ↔
      ∃ hx ht, f x = some hx ∧ optFlatMap f rest = some ht ∧ hx ++ ht = out := by
  rw [optFlatMap]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨hx, hfx, ht, hft, rfl⟩; exact ⟨hx, ht, hfx, hft, rfl⟩
  · rintro ⟨hx, ht, hfx, hft, rfl⟩; exact ⟨hx, hfx, ht, hft, rfl⟩

theorem massOf_proj_mergePatterns {N : ℕ} {γ : Type*} [DecidableEq γ]
    (proj : (Fin N → ℕ) → γ) (qs : PatternQueue N) (t : γ) :
    massOf ((mergePatterns qs).map fun pk => (proj pk.1, pk.2)) t =
      massOf (qs.map fun pk => (proj pk.1, pk.2)) t := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩
    simp only [mergePatterns, List.foldr_cons, massOf_proj_addPattern, List.map_cons, massOf_cons]
    exact congrArg ((if proj p = t then k else 0) + ·) ih

theorem weighted_sum_eq_of_massOf_eq {α : Type*} [DecidableEq α]
    (f : α → ℕ) (xs ys : List (α × ℕ)) (h : ∀ a, massOf xs a = massOf ys a) :
    (xs.map fun pk => pk.2 * f pk.1).sum = (ys.map fun pk => pk.2 * f pk.1).sum := by
  have aux : ∀ (l : List (α × ℕ)) (S : Finset α),
      (∀ p ∈ l, p.1 ∈ S) →
      (l.map fun pk => pk.2 * f pk.1).sum = ∑ a ∈ S, massOf l a * f a := by
    intro l S hS
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨a0, k0⟩
      have ha0 : a0 ∈ S := hS (a0, k0) (List.mem_cons_self ..)
      have htl : ∀ p ∈ tl, p.1 ∈ S := fun p hp => hS p (List.mem_cons_of_mem _ hp)
      simp only [List.map_cons, List.sum_cons, ih htl]
      have hsplit : (∑ a ∈ S, massOf ((a0, k0) :: tl) a * f a) =
          (∑ a ∈ S, (if a0 = a then k0 else 0) * f a) + ∑ a ∈ S, massOf tl a * f a := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [massOf_cons, Nat.add_mul]
      rw [hsplit]
      congr 1
      have hsingle : (∑ a ∈ S, (if a0 = a then k0 else 0) * f a) = k0 * f a0 := by
        rw [Finset.sum_eq_single a0]
        · simp
        · intro a _ hne
          simp [Ne.symm hne]
        · intro hnot; exact (hnot ha0).elim
      exact hsingle.symm
  let S : Finset α := (xs.map Prod.fst).toFinset ∪ (ys.map Prod.fst).toFinset
  rw [aux xs S (fun p hp => Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))),
      aux ys S (fun p hp => Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [h a]

end PatternQueues

section SourcedOrbitDP

/-- Immutable replayable provenance tree for a deduplicated histogram entry. -/
inductive HistSource (N : ℕ) where
  | seed (v : Fin N) (dist : TopDist)
  | join (left right : HistSource N) (rowKeys colKeys : List JointType) (cells : CoarseCells)

/-- Root vertex of a provenance tree. -/
def HistSource.rootVertex {N : ℕ} : HistSource N → Fin N
  | .seed v _ => v
  | .join left _ _ _ _ => left.rootVertex

/-- Histogram paired with its replayable provenance. -/
structure SourcedHist (N : ℕ) where
  hist : HistEntries
  source : HistSource N

/-- Deduplicated single-pair join carrying explicit coarse transport cells. -/
def histJoinSourced {N : ℕ} (p c : SourcedHist N) : List (SourcedHist N) :=
  let rowKeys := p.hist.map Prod.fst
  let colKeys := c.hist.map Prod.fst
  dedupByKey (fun sh => canon sh.hist) <|
    (histJoinTables p.hist c.hist).map fun M =>
      let out := tableToEntries colKeys rowKeys M []
      let cells := tableToCoarseCells rowKeys colKeys M
      ⟨out, .join p.source c.source rowKeys colKeys cells⟩

/-- Deduplicated prefix-advance step carrying provenance. -/
def advanceSourced {N : ℕ} (prev child : List (SourcedHist N)) : List (SourcedHist N) :=
  dedupByKey (fun sh => canon sh.hist)
    (prev.flatMap fun p => child.flatMap fun c => histJoinSourced p c)

/-- Complete non-root node generator carrying provenance. -/
def nodeExecListSourced {N : ℕ} (v : Fin N) (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List (SourcedHist N))) : List (SourcedHist N) :=
  let seeds := dedupByKey (fun sh => canon sh.hist)
    ((directTopDists m d isRootChild).map fun dist =>
      ⟨distToHistEntries w dist, .seed v dist⟩)
  childTables.foldl advanceSourced seeds

/-- Whole-tree provenance-carrying orbit table generator. -/
def orbitTableSourced {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) : List (SourcedHist N) :=
  let childTables := (childrenList R v).attach.map fun u => orbitTableSourced R H s m u.val
  nodeExecListSourced v m (H v) (decide (R.parent v = R.root)) (linearWeight R s v) childTables
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem dedupByKeyAux_map {α β κ : Type*} [DecidableEq κ] (f : α → β) (key : β → κ)
    (seen : List κ) (xs : List α) :
    (dedupByKeyAux (fun x => key (f x)) seen xs).map f =
      dedupByKeyAux key seen (xs.map f) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, dedupByKeyAux]
    split_ifs
    · exact ih seen
    · simp only [List.map_cons, ih (key (f hd) :: seen)]

theorem dedupByKey_map {α β κ : Type*} [DecidableEq κ] (f : α → β) (key : β → κ) (xs : List α) :
    (dedupByKey (fun x => key (f x)) xs).map f = dedupByKey key (xs.map f) :=
  dedupByKeyAux_map f key [] xs

theorem histJoinSourced_map_hist {N : ℕ} (p c : SourcedHist N) :
    (histJoinSourced p c).map SourcedHist.hist = histJoinExecDedup p.hist c.hist := by
  unfold histJoinSourced histJoinExecDedup histJoinExec
  rw [dedupByKey_map, List.map_map]
  rfl

theorem advanceSourced_map_hist {N : ℕ} (prev child : List (SourcedHist N)) :
    (advanceSourced prev child).map SourcedHist.hist =
      advanceExecDedup (prev.map SourcedHist.hist) (child.map SourcedHist.hist) := by
  unfold advanceSourced advanceExecDedup
  rw [dedupByKey_map]
  congr 1
  simp only [List.map_flatMap, List.flatMap_map, histJoinSourced_map_hist]

theorem foldl_advanceSourced_map_hist {N : ℕ}
    (childTables : List (List (SourcedHist N))) (init : List (SourcedHist N)) :
    (childTables.foldl advanceSourced init).map SourcedHist.hist =
      (childTables.map (List.map SourcedHist.hist)).foldl advanceExecDedup
        (init.map SourcedHist.hist) := by
  induction childTables generalizing init with
  | nil => rfl
  | cons ct rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, advanceSourced_map_hist]

/-- Exact projection: erasing provenance from `orbitTableSourced` recovers `orbitTableDirect`. -/
theorem orbitTableSourced_map_hist {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) :
    (orbitTableSourced R H s m v).map SourcedHist.hist = orbitTableDirect R H s m v := by
  rw [orbitTableSourced, orbitTableDirect]
  unfold nodeExecListSourced nodeExecListDirect
  rw [foldl_advanceSourced_map_hist, dedupByKey_map, List.map_map]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact orbitTableSourced_map_hist R H s m u.val
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

theorem orbitTableSourced_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (sh : SourcedHist N)
    (hsh : sh ∈ orbitTableSourced R H s m v) : ValidHistEntries sh.hist := by
  apply orbitTableDirect_valid R H s m v sh.hist
  rw [← orbitTableSourced_map_hist R H s m v]
  exact List.mem_map.mpr ⟨sh, hsh, rfl⟩

theorem orbitTableSourced_spec {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (h : OrbitHist) :
    (∃ sh ∈ orbitTableSourced R H s m v, denoteHist sh.hist = h) ↔ ChildHist R H m s v h := by
  rw [← orbitTableDirect_spec R H s m v hv h, ← orbitTableSourced_map_hist R H s m v]
  simp only [List.mem_map]
  constructor
  · rintro ⟨sh, hsh, rfl⟩; exact ⟨sh.hist, ⟨sh, hsh, rfl⟩, rfl⟩
  · rintro ⟨e, ⟨sh, hsh, rfl⟩, rfl⟩; exact ⟨sh, hsh, rfl⟩

end SourcedOrbitDP

section CompressedReplay

/-- Recursive compressed-pattern replay: never expands the `m × N` matrix. -/
def replaySource {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) :
    HistSource N → Option (PatternQueue N)
  | .seed v dist =>
    some (mergePatterns (dist.map fun jk => (fun x => if x = v then jk.1 else 0, jk.2)))
  | .join left right rowKeys colKeys cells => do
    let lQ ← replaySource R s left
    let rQ ← replaySource R s right
    let W ← refineTransport
      (patternJointType R s left.rootVertex)
      (patternJointType R s right.rootVertex)
      rowKeys colKeys cells lQ rQ
    return mergePatterns (W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2))

/-- Prefix coordinate domain `{v} ∪ ⋃ u ∈ S, subtree R u`. -/
def InPrefix {N : ℕ} (R : RootedTree (Fin N)) (v : Fin N) (S : Finset (Fin N)) (x : Fin N) : Prop :=
  x = v ∨ ∃ u ∈ S, InSubtree R u x

/-- Pattern-queue invariant for a vertex `v ≠ R.root` after folding child subset `S ⊆ R.children v`. -/
structure ValidPatternQueue {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (S : Finset (Fin N))
    (q : PatternQueue N) (e : HistEntries) : Prop where
  pos : ∀ pk ∈ q, 0 < pk.2
  nodup : (q.map Prod.fst).Nodup
  outside : ∀ pk ∈ q, ∀ x, ¬ InPrefix R v S x → pk.1 x = 0
  colSum : ∀ x, InPrefix R v S x → patternColSum q x = H x
  anc : ∀ pk ∈ q, ∀ x, InPrefix R v S x → x ≠ v → 0 < pk.1 x → 0 < pk.1 (R.parent x)
  cap : R.parent v = R.root → ∀ pk ∈ q, pk.1 v ≤ 1
  histMatch : ∀ t : JointType,
    massOf (q.map fun pk => (patternJointType R s v pk.1, pk.2)) t = (denoteHist e).count t
  totalMass : massSum q = m

theorem inPrefix_full_iff {N : ℕ} (R : RootedTree (Fin N)) (v x : Fin N) :
    InPrefix R v (R.children v) x ↔ InSubtree R v x := by
  unfold InPrefix
  constructor
  · rintro (rfl | ⟨u, hu, hx⟩)
    · exact .self
    · exact InSubtree.trans (InSubtree.step ((R.mem_children v u).mp hu).1
        (by rw [((R.mem_children v u).mp hu).2]; exact .self)) hx
  · intro hx
    induction hx with
    | self => exact Or.inl rfl
    | @step y hne hp ih =>
      rcases ih with heq | ⟨u, hu, hux⟩
      · exact Or.inr ⟨y, (R.mem_children v y).mpr ⟨hne, heq⟩, .self⟩
      · exact Or.inr ⟨u, hu, .step hne hux⟩

theorem inSubtree_children_eq {N : ℕ} (R : RootedTree (Fin N)) {v u w x : Fin N}
    (hu : u ∈ R.children v) (hw : w ∈ R.children v)
    (hux : InSubtree R u x) (hwx : InSubtree R w x) : u = w := by
  induction hux with
  | self =>
    cases hwx with
    | self => rfl
    | step hne hp =>
      have h1 : R.rank (R.parent u) ≤ R.rank w := hp.rank_le
      have h2 : R.parent u = v := ((R.mem_children v u).mp hu).2
      have h3 : R.rank w < R.rank v := R.child_rank hw
      rw [h2] at h1; omega
  | step hne hp ih =>
    cases hwx with
    | self =>
      have h1 : R.rank (R.parent w) ≤ R.rank u := hp.rank_le
      have h2 : R.parent w = v := ((R.mem_children v w).mp hw).2
      have h3 : R.rank u < R.rank v := R.child_rank hu
      rw [h2] at h1; omega
    | step _ hp' =>
      exact ih hp'

theorem inPrefix_disjoint_child {N : ℕ} (R : RootedTree (Fin N)) {v u : Fin N}
    {S : Finset (Fin N)} (hS : S ⊆ R.children v) (hu : u ∈ R.children v) (hfresh : u ∉ S)
    (x : Fin N) : ¬ (InPrefix R v S x ∧ InSubtree R u x) := by
  rintro ⟨hp, hu_x⟩
  rcases hp with rfl | ⟨w, hw, hwx⟩
  · have h1 : R.rank x ≤ R.rank u := hu_x.rank_le
    have h2 : R.rank u < R.rank x := R.child_rank hu
    omega
  · have heq := inSubtree_children_eq R hu (hS hw) hu_x hwx
    exact hfresh (heq ▸ hw)

theorem inPrefix_insert_iff {N : ℕ} (R : RootedTree (Fin N)) (v u : Fin N)
    (S : Finset (Fin N)) (x : Fin N) :
    InPrefix R v (insert u S) x ↔ InPrefix R v S x ∨ InSubtree R u x := by
  unfold InPrefix
  simp only [Finset.mem_insert]
  constructor
  · rintro (rfl | ⟨w, rfl | hw, hwx⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr hwx
    · exact Or.inl (Or.inr ⟨w, hw, hwx⟩)
  · rintro ((rfl | ⟨w, hw, hwx⟩) | hux)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, Or.inr hw, hwx⟩
    · exact Or.inr ⟨u, Or.inl rfl, hux⟩

theorem root_not_inSubtree {N : ℕ} (R : RootedTree (Fin N)) {v : Fin N} (hv : v ≠ R.root) :
    ¬ InSubtree R v R.root := by
  intro h
  cases h with
  | self => exact hv rfl
  | step hne _ => exact hne rfl

theorem root_not_inPrefix {N : ℕ} (R : RootedTree (Fin N)) {v : Fin N} (hv : v ≠ R.root)
    {S : Finset (Fin N)} (hS : S ⊆ R.children v) : ¬ InPrefix R v S R.root := by
  rintro (heq | ⟨u, hu, hru⟩)
  · exact hv heq.symm
  · exact root_not_inSubtree R ((R.mem_children v u).mp (hS hu)).1 hru

theorem inSubtree_root_all {N : ℕ} (R : RootedTree (Fin N)) (x : Fin N) :
    InSubtree R R.root x := by
  by_cases hx : x = R.root
  · subst hx; exact .self
  · exact .step hx (inSubtree_root_all R (R.parent x))
termination_by Finset.univ.sup R.rank - R.rank x
decreasing_by
  have h1 : R.rank x < R.rank (R.parent x) := R.parent_rank x hx
  have h2 : R.rank (R.parent x) ≤ Finset.univ.sup R.rank := Finset.le_sup (Finset.mem_univ _)
  omega

theorem inSubtree_root_child_exists {N : ℕ} (R : RootedTree (Fin N)) (x : Fin N)
    (hx : x ≠ R.root) : ∃ u ∈ R.children R.root, InSubtree R u x := by
  have hsub : InSubtree R R.root x := inSubtree_root_all R x
  rcases (inPrefix_full_iff R R.root x).mpr hsub with rfl | ⟨u, hu, hux⟩
  · exact (hx rfl).elim
  · exact ⟨u, hu, hux⟩

theorem patternLinearCost_add {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (p r : Fin N → ℕ) :
    patternLinearCost R s (fun x => p x + r x) =
      patternLinearCost R s p + patternLinearCost R s r := by
  unfold patternLinearCost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · simp
  · simp [Nat.cast_add, mul_add]

theorem patternLinearCost_single {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    {v : Fin N} (hv : v ≠ R.root) (j : ℕ) :
    patternLinearCost R s (fun x => if x = v then j else 0) = linearWeight R s v * (j : ℚ) := by
  unfold patternLinearCost
  rw [Finset.sum_eq_single v]
  · simp [hv]
  · intro x _ hne
    simp [hne]
  · intro h; exact (h (Finset.mem_univ v)).elim

theorem forall₂_getElem {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) (i : ℕ) (h1 : i < l₁.length) (h2 : i < l₂.length) :
    P l₁[i] l₂[i] := by
  induction h generalizing i with
  | nil => simp at h1
  | cons hab _ ih =>
    cases i with
    | zero => exact hab
    | succ i' => exact ih i' (by simpa using h1) (by simpa using h2)

theorem sum_map_zip_ite {α : Type*} [DecidableEq α] (as : List α) (ms : List (List ℕ))
    (hnd : as.Nodup) (hlen : ms.length = as.length) (i : ℕ) (hi : i < as.length) :
    ((as.zip ms).map fun x => if x.1 = as[i] then x.2.sum else 0).sum = (ms[i]'(by omega)).sum := by
  induction as generalizing ms i with
  | nil => simp at hi
  | cons a0 as0 ih =>
    cases ms with
    | nil => simp at hlen
    | cons r0 rs0 =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero, ↓reduceIte]
        have h0 : ((as0.zip rs0).map fun x => if x.1 = a0 then x.2.sum else 0).sum = 0 := by
          rw [List.sum_eq_zero_iff]
          intro n hn
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          have hne : x.1 ≠ a0 := fun h => hnd.1 (h ▸ (List.of_mem_zip hx).1)
          simp [hne]
        exact (congrArg (r0.sum + ·) h0).trans (add_zero _)
      | succ i' =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        have hne : a0 ≠ as0[i']'(by simp at hi; omega) := fun h =>
          hnd.1 (h ▸ List.getElem_mem (by simp at hi; omega))
        simp only [hne, ↓reduceIte, zero_add]
        exact ih rs0 hnd.2 hlen i' (by simp at hi; omega)

/-- Properties of `tableToCoarseCells` on any table `M ∈ histJoinTables p c`. -/
theorem tableToCoarseCells_props (p c : HistEntries)
    (hp : ValidHistEntries p) (hc : ValidHistEntries c)
    (M : List (List ℕ)) (hM : M ∈ histJoinTables p c) :
    let rowKeys := p.map Prod.fst
    let colKeys := c.map Prod.fst
    let cells := tableToCoarseCells rowKeys colKeys M
    let out := tableToEntries colKeys rowKeys M []
    (cells.map Prod.fst).Nodup ∧
    (∀ t ∈ cells, 0 < t.2) ∧
    (∀ t ∈ cells, t.1.1 ∈ rowKeys ∧ t.1.2 ∈ colKeys ∧ K_in_bool t.1.1 t.1.2 = true) ∧
    (∀ a ∈ rowKeys, coarseRowMass cells a = (denoteHist p).count a) ∧
    (∀ b ∈ colKeys, coarseColMass cells b = (denoteHist c).count b) ∧
    (∀ t : JointType,
      massOf (cells.map fun x => (g_in x.1.1 x.1.2, x.2)) t = (denoteHist out).count t) := by
  intro rowKeys colKeys cells out
  have hlen : (c.map Prod.snd).length = colKeys.length := by simp [colKeys]
  have hMspec := (mem_tableChoices_iff K_in_bool colKeys p (c.map Prod.snd) hlen M).mp hM
  have hlenM : M.length = rowKeys.length := by
    have := hMspec.1.length_eq
    simpa [rowKeys] using this
  have hlenRow : ∀ row ∈ M, row.length = colKeys.length := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    have hi' : i < p.length := by simp [rowKeys] at hlenM; omega
    exact (forall₂_getElem hMspec.1 i hi hi').1
  -- Auxiliary: express `massOf` of `tableToCoarseCells` for any `a ∈ rowKeys`, `b ∈ colKeys`.
  have hrowKeys_nodup : rowKeys.Nodup := hp.1
  have hcolKeys_nodup : colKeys.Nodup := hc.1
  -- Row-level helper for `filterMap` over `colKeys.zip row`.
  have hrowFilter_nodup : ∀ (a : JointType) (row : List ℕ),
      (((colKeys.zip row).filterMap fun bk => if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map Prod.fst).Nodup := by
    intro a row
    have hsub : (((colKeys.zip row).filterMap fun bk => if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map Prod.fst).Sublist
        (colKeys.map (fun b => (a, b))) := by
      clear hM hMspec hlenM hlenRow hlen hp hc
      induction colKeys generalizing row with
      | nil => simp
      | cons b bs ih =>
        cases row with
        | nil => simp
        | cons k ks =>
          simp only [List.zip_cons_cons, List.filterMap_cons, List.map_cons]
          split_ifs
          · exact List.Sublist.cons _ (ih ks)
          · simp only [List.map_cons]
            exact List.Sublist.cons_cons _ (ih ks)
    exact List.Nodup.sublist hsub (hcolKeys_nodup.map fun _ _ h => congrArg Prod.snd h)
  have hcells_nodup : (cells.map Prod.fst).Nodup := by
    unfold cells tableToCoarseCells
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro x _
      exact hrowFilter_nodup x.1 x.2
    · have hzip_nodup : ((rowKeys.zip M).map Prod.fst).Nodup := by
        rw [List.map_fst_zip (by omega)]
        exact hrowKeys_nodup
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt ab h1 h2
      rcases List.mem_map.mp h1 with ⟨⟨ab1, k1⟩, hm1, rfl⟩
      rcases List.mem_filterMap.mp hm1 with ⟨⟨b1, n1⟩, _, h1eq⟩
      dsimp only at h1eq
      split_ifs at h1eq
      simp only [Option.some.injEq, Prod.mk.injEq] at h1eq
      rcases List.mem_map.mp h2 with ⟨⟨ab2, k2⟩, hm2, h2eq⟩
      rcases List.mem_filterMap.mp hm2 with ⟨⟨b2, n2⟩, _, h2eq'⟩
      dsimp only at h2eq'
      split_ifs at h2eq'
      simp only [Option.some.injEq, Prod.mk.injEq] at h2eq'
      have ha1 : ab1.1 = (rowKeys.zip M)[i].1 := by
        have := congrArg Prod.fst h1eq.1
        simpa using this.symm
      have ha2 : ab2.1 = (rowKeys.zip M)[j].1 := by
        have := congrArg Prod.fst h2eq'.1
        simpa using this.symm
      have haeq : (rowKeys.zip M)[i].1 = (rowKeys.zip M)[j].1 := by
        have h2' : ab2 = ab1 := h2eq
        rw [← ha1, ← ha2, h2']
      have hne := (List.pairwise_iff_getElem.mp hzip_nodup) i j (by simpa using hi) (by simpa using hj) hlt
      simp only [List.getElem_map] at hne
      exact hne haeq
  have hcells_pos : ∀ t ∈ cells, 0 < t.2 := by
    intro t ht
    unfold cells tableToCoarseCells at ht
    rcases List.mem_flatMap.mp ht with ⟨⟨a, row⟩, _, hrow⟩
    rcases List.mem_filterMap.mp hrow with ⟨⟨b, k⟩, _, hkeq⟩
    dsimp only at hkeq
    split_ifs at hkeq with hk
    simp only [Option.some.injEq] at hkeq
    subst hkeq
    exact Nat.pos_of_ne_zero hk
  have hcells_mem : ∀ t ∈ cells, t.1.1 ∈ rowKeys ∧ t.1.2 ∈ colKeys ∧ K_in_bool t.1.1 t.1.2 = true := by
    intro t ht
    unfold cells tableToCoarseCells at ht
    rcases List.mem_flatMap.mp ht with ⟨⟨a, row⟩, hzip, hrow⟩
    rcases List.mem_filterMap.mp hrow with ⟨⟨b, k⟩, hzip2, hkeq⟩
    dsimp only at hkeq
    split_ifs at hkeq with hk
    simp only [Option.some.injEq] at hkeq
    subst hkeq
    obtain ⟨i, hi, hiEq⟩ := List.getElem_of_mem hzip
    have hi_r : i < rowKeys.length := by
      rw [List.length_zip] at hi; omega
    have hi_M : i < M.length := by
      rw [List.length_zip] at hi; omega
    have hi_p : i < p.length := by simpa [rowKeys] using hi_r
    have ha_eq : a = rowKeys[i] := by
      have := congrArg Prod.fst hiEq
      simpa [List.getElem_zip] using this.symm
    have hrow_eq : row = M[i] := by
      have := congrArg Prod.snd hiEq
      simpa [List.getElem_zip] using this.symm
    obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hzip2
    have hj_c : j < colKeys.length := by
      rw [List.length_zip] at hj; omega
    have hj_row : j < row.length := by
      rw [List.length_zip] at hj; omega
    have hb_eq : b = colKeys[j] := by
      have := congrArg Prod.fst hjEq
      simpa [List.getElem_zip] using this.symm
    have hk_eq : k = row[j] := by
      have := congrArg Prod.snd hjEq
      simpa [List.getElem_zip] using this.symm
    refine ⟨ha_eq ▸ List.getElem_mem hi_r, hb_eq ▸ List.getElem_mem hj_c, ?_⟩
    have hspec_i := forall₂_getElem hMspec.1 i hi_M hi_p
    by_contra hKfalse
    have hKf : K_in_bool (p)[i].1 colKeys[j] = false := by
      have hp_eq : (p)[i].1 = a := by
        rw [ha_eq]; exact (List.getElem_map Prod.fst (i := i) (h := hi_r)).symm
      rw [hp_eq, ← hb_eq]
      exact Bool.eq_false_iff.mpr hKfalse
    have h0 := hspec_i.2.2 j hj_c hKf
    rw [← hrow_eq, List.getD_eq_getElem _ _ hj_row, ← hk_eq] at h0
    exact hk h0
  -- Row mass helper: for a single row `(a, row)` of length `bs.length`, its `massSum` is `row.sum`.
  have hrowMass_single : ∀ (a : JointType) (bs : List JointType) (row : List ℕ),
      row.length = bs.length →
      massSum ((bs.zip row).filterMap fun bk => if bk.2 = 0 then none else some ((a, bk.1), bk.2)) =
        row.sum := by
    intro a bs
    induction bs with
    | nil =>
      intro row hrl
      have : row = [] := List.eq_nil_of_length_eq_zero hrl
      subst this; rfl
    | cons b bs' ih =>
      intro row hrl
      cases row with
      | nil => simp at hrl
      | cons k ks =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hrl
        simp only [List.zip_cons_cons, List.filterMap_cons, List.sum_cons]
        by_cases hk : k = 0
        · subst hk; simp [ih ks hrl]
        · rw [if_neg hk]; simp [massSum_cons, ih ks hrl]
  -- Row mass of `cells` at `a ∈ rowKeys` equals `(denoteHist p).count a`.
  have hrowMass : ∀ a ∈ rowKeys, coarseRowMass cells a = (denoteHist p).count a := by
    intro a ha
    obtain ⟨i, hi_r, rfl⟩ := List.getElem_of_mem ha
    have hi_p : i < p.length := by simpa [rowKeys] using hi_r
    have hi_M : i < M.length := hlenM ▸ hi_r
    have hspec_i := forall₂_getElem hMspec.1 i hi_M hi_p
    have hcnt : (denoteHist p).count rowKeys[i] = (p)[i].2 := by
      have hp_eq : rowKeys[i] = (p)[i].1 := List.getElem_map Prod.fst (i := i) (h := hi_r)
      rw [hp_eq]
      exact denoteHist_count_of_mem p hp.1 (p)[i] (List.getElem_mem hi_p)
    rw [hcnt, ← hspec_i.2.1]
    unfold coarseRowMass cells tableToCoarseCells
    -- Express `massOf (flatMap ...)` as sum over `rowKeys.zip M`.
    have hflat : ∀ (l : List (JointType × List ℕ)),
        (∀ x ∈ l, x.2.length = colKeys.length) →
        massOf ((l.flatMap fun x => (colKeys.zip x.2).filterMap
            fun bk => if bk.2 = 0 then none else some ((x.1, bk.1), bk.2)).map
            fun t => (t.1.1, t.2)) rowKeys[i] =
          (l.map fun x => if x.1 = rowKeys[i] then x.2.sum else 0).sum := by
      intro l hl
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨a0, row0⟩
        simp only [List.flatMap_cons, List.map_append, massOf_append, List.map_cons, List.sum_cons]
        rw [ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
        congr 1
        have hconst : ∀ (xs : List ((JointType × JointType) × ℕ)),
            (∀ t ∈ xs, t.1.1 = a0) →
            massOf (xs.map fun t => (t.1.1, t.2)) rowKeys[i] =
              if a0 = rowKeys[i] then massSum xs else 0 := by
          intro xs hxs
          induction xs with
          | nil => simp
          | cons t ts iht =>
            have ht0 := hxs t (List.mem_cons_self ..)
            have hts := iht (fun z hz => hxs z (List.mem_cons_of_mem t hz))
            simp only [List.map_cons, massOf_cons, ht0, hts]
            by_cases heq : a0 = rowKeys[i]
            · subst heq; simp; rfl
            · simp [heq]
        rw [hconst _ (fun t ht => by
          rcases List.mem_filterMap.mp ht with ⟨bk, _, hbk⟩
          split_ifs at hbk
          simp only [Option.some.injEq] at hbk
          rw [← hbk])]
        rw [hrowMass_single a0 colKeys row0 (hl (a0, row0) (List.mem_cons_self ..))]
    rw [hflat (rowKeys.zip M) (fun x hx => hlenRow x.2 (List.of_mem_zip hx).2)]
    exact sum_map_zip_ite rowKeys M hrowKeys_nodup hlenM i hi_r
  -- Column mass of `cells` at `b ∈ colKeys` equals `(denoteHist c).count b`.
  have hcolMass : ∀ b ∈ colKeys, coarseColMass cells b = (denoteHist c).count b := by
    intro b hb
    obtain ⟨j, hj_c, rfl⟩ := List.getElem_of_mem hb
    have hj_len : j < c.length := by simpa [colKeys] using hj_c
    have hcolEq := hMspec.2 j hj_c
    have hcnt : (denoteHist c).count colKeys[j] = (c.map Prod.snd).getD j 0 := by
      have hc_eq : colKeys[j] = (c)[j].1 := List.getElem_map Prod.fst (i := j) (h := hj_c)
      rw [hc_eq, denoteHist_count_of_mem c hc.1 (c)[j] (List.getElem_mem hj_len)]
      rw [List.getD_eq_getElem _ _ (by simpa using hj_len)]
      simp
    rw [hcnt, ← hcolEq]
    unfold coarseColMass cells tableToCoarseCells colSum
    -- Single row contribution to column `colKeys[j]` is `row.getD j 0`.
    have hrow_col : ∀ (a : JointType) (row : List ℕ), row.length = colKeys.length →
        massOf (((colKeys.zip row).filterMap fun bk => if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map
            fun t => (t.1.2, t.2)) colKeys[j] = row.getD j 0 := by
      intro a row hrl
      have hsub_ind : ∀ (bs : List JointType) (r : List ℕ) (k : ℕ),
          bs.Nodup → r.length = bs.length → (hk' : k < bs.length) →
          massOf (((bs.zip r).filterMap fun bk => if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map
              fun t => (t.1.2, t.2)) bs[k] = r.getD k 0 := by
        intro bs r k hnd hrl' hk'
        induction bs generalizing r k with
        | nil => simp at hk'
        | cons b0 bs0 ih =>
          cases r with
          | nil => simp at hrl'
          | cons n0 ns0 =>
            rw [List.nodup_cons] at hnd
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hrl'
            cases k with
            | zero =>
              simp only [List.zip_cons_cons, List.filterMap_cons, List.getElem_cons_zero,
                List.getD_cons_zero]
              have hzero : massOf (((bs0.zip ns0).filterMap fun bk =>
                  if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map fun t => (t.1.2, t.2)) b0 = 0 := by
                apply massOf_eq_zero_of_not_mem_fst
                intro hm
                rcases List.mem_map.mp hm with ⟨t, ht, hteq⟩
                rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
                rcases List.mem_filterMap.mp hu with ⟨bk, hbk, hbkeq⟩
                split_ifs at hbkeq
                simp only [Option.some.injEq] at hbkeq
                rw [← hbkeq] at hteq
                exact hnd.1 (hteq ▸ (List.of_mem_zip hbk).1)
              split_ifs with hn0
              · subst hn0; exact hzero
              · simp [massOf_cons, hzero]
            | succ k' =>
              simp only [List.zip_cons_cons, List.filterMap_cons, List.getElem_cons_succ,
                List.getD_cons_succ]
              have hne : b0 ≠ bs0[k']'(by simp at hk'; omega) := fun h =>
                hnd.1 (h ▸ List.getElem_mem (by simp at hk'; omega))
              split_ifs with hn0
              · exact ih ns0 k' hnd.2 hrl' (by simp at hk'; omega)
              · simp only [List.map_cons, massOf_cons, hne, ↓reduceIte, zero_add]
                exact ih ns0 k' hnd.2 hrl' (by simp at hk'; omega)
      exact hsub_ind colKeys row j hcolKeys_nodup hrl hj_c
    have hflat_col : ∀ (as : List JointType) (ms : List (List ℕ)),
        ms.length = as.length → (∀ r ∈ ms, r.length = colKeys.length) →
        massOf (((as.zip ms).flatMap fun x => (colKeys.zip x.2).filterMap
            fun bk => if bk.2 = 0 then none else some ((x.1, bk.1), bk.2)).map
            fun t => (t.1.2, t.2)) colKeys[j] = (ms.map fun row => row.getD j 0).sum := by
      intro as ms hlm hlr
      induction as generalizing ms with
      | nil =>
        have : ms = [] := List.eq_nil_of_length_eq_zero hlm
        subst this; rfl
      | cons a0 as0 ih =>
        cases ms with
        | nil => simp at hlm
        | cons r0 rs0 =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlm
          simp only [List.zip_cons_cons, List.flatMap_cons, List.map_append, massOf_append,
            List.map_cons, List.sum_cons]
          rw [hrow_col a0 r0 (hlr r0 (List.mem_cons_self ..)),
            ih rs0 hlm (fun r hr => hlr r (List.mem_cons_of_mem _ hr))]
    exact hflat_col rowKeys M hlenM hlenRow
  -- Output histogram pushforward matches `denoteHist out`.
  have hpush : ∀ t : JointType,
      massOf (cells.map fun x => (g_in x.1.1 x.1.2, x.2)) t = (denoteHist out).count t := by
    intro t
    have hrowPush : ∀ (a : JointType) (bs : List JointType) (row : List ℕ) (acc : HistEntries),
        (denoteHist (addRowEntries a bs row acc)).count t =
          massOf (((bs.zip row).filterMap fun bk =>
            if bk.2 = 0 then none else some ((a, bk.1), bk.2)).map fun x => (g_in x.1.1 x.1.2, x.2)) t +
            (denoteHist acc).count t := by
      intro a bs row acc
      induction bs generalizing row acc with
      | nil => simp [addRowEntries]
      | cons b bs ih =>
        cases row with
        | nil => simp [addRowEntries]
        | cons k ks =>
          simp only [addRowEntries, List.zip_cons_cons, List.filterMap_cons]
          split_ifs with hk
          · exact ih ks acc
          · rw [ih ks (addEntry (g_in a b) k acc), denoteHist_addEntry, Multiset.count_add,
              Multiset.count_replicate]
            simp only [List.map_cons, massOf_cons]
            by_cases hgt : g_in a b = t
            · subst hgt; simp; omega
            · simp [hgt]
    have htabPush : ∀ (as : List JointType) (ms : List (List ℕ)) (acc : HistEntries),
        (denoteHist (tableToEntries colKeys as ms acc)).count t =
          massOf (((as.zip ms).flatMap fun x => (colKeys.zip x.2).filterMap fun bk =>
            if bk.2 = 0 then none else some ((x.1, bk.1), bk.2)).map fun x => (g_in x.1.1 x.1.2, x.2)) t +
            (denoteHist acc).count t := by
      intro as ms acc
      induction as generalizing ms acc with
      | nil => simp [tableToEntries]
      | cons a as ih =>
        cases ms with
        | nil => simp [tableToEntries]
        | cons r rs =>
          simp only [tableToEntries, List.zip_cons_cons, List.flatMap_cons, List.map_append,
            massOf_append]
          rw [ih rs (addRowEntries a colKeys r acc), hrowPush]
          omega
    have h0 := htabPush rowKeys M []
    simp only [denoteHist_nil, Multiset.count_zero, add_zero] at h0
    exact h0.symm
  exact ⟨hcells_nodup, hcells_pos, hcells_mem, hrowMass, hcolMass, hpush⟩

theorem mem_denoteDist_of_mem {dist : TopDist} {jk : ℕ × ℕ} (hjk : jk ∈ dist) (hpos : 0 < jk.2) :
    jk.1 ∈ denoteDist dist := by
  induction dist with
  | nil => cases hjk
  | cons hd tl ih =>
    rcases hd with ⟨j0, k0⟩
    rcases List.mem_cons.mp hjk with rfl | htl
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨Nat.ne_of_gt hpos, rfl⟩))
    · exact Multiset.mem_add.mpr (Or.inr (ih htl))

theorem replaySource_seed_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (dist : TopDist)
    (hdist : dist ∈ directTopDists m (H v) (decide (R.parent v = R.root))) :
    ∃ q, replaySource R s (.seed v dist) = some q ∧
      ValidPatternQueue R H s m v ∅ q (distToHistEntries (linearWeight R s v) dist) := by
  let raw : PatternQueue N := dist.map fun jk => (fun x => if x = v then jk.1 else 0, jk.2)
  let q := mergePatterns raw
  refine ⟨q, rfl, ?_⟩
  obtain ⟨hnodup, hpos⟩ := nodup_and_pos_mergePatterns raw
  obtain ⟨hcard, hsum, hle⟩ :=
    (exists_mem_directTopDists_iff m (H v) (decide (R.parent v = R.root)) (denoteDist dist)).mp
      ⟨dist, hdist, rfl⟩
  have hmem_raw : ∀ pk ∈ q, ∃ jk ∈ dist, pk.1 = (fun x => if x = v then jk.1 else 0) := by
    intro pk hpk
    have h1 := mem_fst_mergePatterns raw pk.1 (List.mem_map.mpr ⟨pk, hpk, rfl⟩)
    rcases List.mem_map.mp h1 with ⟨⟨p, k⟩, hraw, heq⟩
    rcases List.mem_map.mp hraw with ⟨jk, hjk, hrEq⟩
    exact ⟨jk, hjk, by rw [← heq, ← hrEq]⟩
  have hdist_pos : ∀ jk ∈ dist, 0 < jk.2 := pos_of_mem_directTopDists hdist
  have hdenDist_card : (denoteDist dist).card = massSum dist := by
    clear hcard hsum hle hdist hdist_pos hmem_raw hnodup hpos
    induction dist with
    | nil => rfl
    | cons jk tl ih =>
      rcases jk with ⟨j, k⟩
      simp [denoteDist_cons, massSum_cons, ih]
  have hdenDist_sum : (denoteDist dist).sum = (dist.map fun jk => jk.2 * jk.1).sum := by
    clear hcard hsum hle hdist hdist_pos hmem_raw hnodup hpos hdenDist_card
    induction dist with
    | nil => rfl
    | cons jk tl ih =>
      rcases jk with ⟨j, k⟩
      simp [denoteDist_cons, ih, smul_eq_mul]
  refine ⟨hpos, hnodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- outside
    intro pk hpk x hx
    obtain ⟨jk, _, hpeq⟩ := hmem_raw pk hpk
    have hne : x ≠ v := fun h => hx (Or.inl h)
    simp [hpeq, hne]
  · -- colSum
    intro x hx
    rcases hx with rfl | ⟨u, hu, _⟩
    · rw [patternColSum_mergePatterns]
      unfold patternColSum raw
      simp only [List.map_map, Function.comp_def, ↓reduceIte]
      rw [← hdenDist_sum, hsum]
    · simp at hu
  · -- anc
    intro pk _ x hx hne _
    rcases hx with rfl | ⟨u, hu, _⟩
    · exact (hne rfl).elim
    · simp at hu
  · -- cap
    intro hr pk hpk
    obtain ⟨jk, hjk, hpeq⟩ := hmem_raw pk hpk
    rw [hpeq]; simp only [↓reduceIte]
    have hjk_in : jk.1 ∈ denoteDist dist := mem_denoteDist_of_mem hjk (hdist_pos jk hjk)
    simpa [hr] using hle jk.1 hjk_in
  · -- histMatch
    intro t
    rw [massOf_proj_mergePatterns]
    unfold raw
    rw [List.map_map]
    have hproj_eq :
        (dist.map ((fun pk => (patternJointType R s v pk.1, pk.2)) ∘
          fun jk => (fun x => if x = v then jk.1 else 0, jk.2))) =
        dist.map fun jk => ((decide (0 < jk.1), linearWeight R s v * (jk.1 : ℚ)), jk.2) := by
      apply List.map_congr_left
      intro jk _
      simp [patternJointType, patternLinearCost_single R s hv]
    rw [hproj_eq, denoteHist_distToHistEntries]
    clear hcard hsum hle hdist hdist_pos hmem_raw hnodup hpos hdenDist_card hdenDist_sum hproj_eq
    induction dist with
    | nil => simp
    | cons jk tl ih =>
      rcases jk with ⟨j, k⟩
      simp only [List.map_cons, massOf_cons, denoteDist_cons, Multiset.map_add,
        Multiset.map_replicate, Multiset.count_add, Multiset.count_replicate, ih]
  · -- totalMass
    rw [massSum_mergePatterns]
    have hms : massSum raw = massSum dist := by
      simp [raw, massSum, List.map_map, Function.comp_def]
    rw [hms, ← hdenDist_card, hcard]

theorem replaySource_join_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v u : Fin N) (_hv : v ≠ R.root)
    (S : Finset (Fin N)) (hS : S ⊆ R.children v) (hu : u ∈ R.children v) (hfresh : u ∉ S)
    (p c : SourcedHist N) (hpV : ValidHistEntries p.hist) (hcV : ValidHistEntries c.hist)
    (hpl : p.source.rootVertex = v) (hcr : c.source.rootVertex = u)
    (lQ rQ : PatternQueue N)
    (hlRep : replaySource R s p.source = some lQ)
    (hrRep : replaySource R s c.source = some rQ)
    (hlVal : ValidPatternQueue R H s m v S lQ p.hist)
    (hrVal : ValidPatternQueue R H s m u (R.children u) rQ c.hist)
    (M : List (List ℕ)) (hM : M ∈ histJoinTables p.hist c.hist) :
    let rowKeys := p.hist.map Prod.fst
    let colKeys := c.hist.map Prod.fst
    let cells := tableToCoarseCells rowKeys colKeys M
    let outHist := tableToEntries colKeys rowKeys M []
    ∃ outQ, replaySource R s (.join p.source c.source rowKeys colKeys cells) = some outQ ∧
      ValidPatternQueue R H s m v (insert u S) outQ outHist := by
  intro rowKeys colKeys cells outHist
  obtain ⟨hcellsNodup, hcellsPos, hcellsMem, hrowMass, hcolMass, hpush⟩ :=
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
  obtain ⟨W, hW, hWpos, hWsupp, hWleft, hWright, hWcoarse⟩ :=
    refineTransport_spec (patternJointType R s v) (patternJointType R s u)
      rowKeys colKeys cells lQ rQ hpV.1 hcV.1 hcellsNodup hcellsPos
      (fun t ht => (hcellsMem t ht).1)
      (fun t ht => (hcellsMem t ht).2.1)
      hlVal.pos hrVal.pos hleftKeys hrightKeys
      (fun a ha => (hlVal.histMatch a).trans (hrowMass a ha).symm)
      (fun b hb => (hrVal.histMatch b).trans (hcolMass b hb).symm)
  let raw : PatternQueue N := W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2)
  let outQ := mergePatterns raw
  refine ⟨outQ, ?_, ?_⟩
  · unfold replaySource
    simp only [Option.bind_eq_bind, hpl, hcr]
    rw [hlRep]; dsimp only [Option.bind]
    rw [hrRep]; dsimp only [Option.bind]
    rw [hW]; rfl
  · obtain ⟨hnodup, hpos⟩ := nodup_and_pos_mergePatterns raw
    have hmem_W : ∀ pk ∈ outQ, ∃ t ∈ W, pk.1 = (fun x => t.1.1 x + t.1.2 x) := by
      intro pk hpk
      have h1 := mem_fst_mergePatterns raw pk.1 (List.mem_map.mpr ⟨pk, hpk, rfl⟩)
      rcases List.mem_map.mp h1 with ⟨⟨q, k⟩, hraw, heq⟩
      rcases List.mem_map.mp hraw with ⟨t, ht, htEq⟩
      exact ⟨t, ht, by rw [← heq, ← htEq]⟩
    have hleft_out : ∀ p ∈ lQ.map Prod.fst, ∀ x, ¬ InPrefix R v S x → p x = 0 := by
      intro p hp x hx
      rcases List.mem_map.mp hp with ⟨pk, hpk, rfl⟩
      exact hlVal.outside pk hpk x hx
    have hright_out : ∀ r ∈ rQ.map Prod.fst, ∀ x, ¬ InSubtree R u x → r x = 0 := by
      intro r hr x hx
      rcases List.mem_map.mp hr with ⟨pk, hpk, rfl⟩
      exact hrVal.outside pk hpk x (mt (inPrefix_full_iff R u x).mp hx)
    refine ⟨hpos, hnodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- outside
      intro pk hpk x hx
      obtain ⟨t, ht, hpeq⟩ := hmem_W pk hpk
      have hsup := hWsupp t ht
      have hx1 : ¬ InPrefix R v S x := fun h => hx ((inPrefix_insert_iff R v u S x).mpr (Or.inl h))
      have hx2 : ¬ InSubtree R u x := fun h => hx ((inPrefix_insert_iff R v u S x).mpr (Or.inr h))
      rw [hpeq]
      dsimp only
      rw [hleft_out t.1.1 hsup.1 x hx1, hright_out t.1.2 hsup.2.1 x hx2]
    · -- colSum
      intro x hx
      rw [patternColSum_mergePatterns]
      rcases (inPrefix_insert_iff R v u S x).mp hx with hxL | hxR
      · have hxnotR : ¬ InSubtree R u x := fun h => inPrefix_disjoint_child R hS hu hfresh x ⟨hxL, h⟩
        have hrew : (raw.map fun pk => pk.2 * pk.1 x) =
            ((W.map fun t => (t.1.1, t.2)).map fun pk => pk.2 * pk.1 x) := by
          unfold raw
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro t ht
          have hr0 := hright_out t.1.2 (hWsupp t ht).2.1 x hxnotR
          simp [hr0]
        unfold patternColSum
        rw [hrew, weighted_sum_eq_of_massOf_eq (fun p => p x) _ lQ hWleft]
        exact hlVal.colSum x hxL
      · have hxnotL : ¬ InPrefix R v S x := fun h => inPrefix_disjoint_child R hS hu hfresh x ⟨h, hxR⟩
        have hrew : (raw.map fun pk => pk.2 * pk.1 x) =
            ((W.map fun t => (t.1.2, t.2)).map fun pk => pk.2 * pk.1 x) := by
          unfold raw
          rw [List.map_map, List.map_map]
          apply List.map_congr_left
          intro t ht
          have hl0 := hleft_out t.1.1 (hWsupp t ht).1 x hxnotL
          simp [hl0]
        unfold patternColSum
        rw [hrew, weighted_sum_eq_of_massOf_eq (fun r => r x) _ rQ hWright]
        exact hrVal.colSum x ((inPrefix_full_iff R u x).mpr hxR)
    · -- anc
      intro pk hpk x hx hne hposX
      obtain ⟨t, ht, hpeq⟩ := hmem_W pk hpk
      have hsup := hWsupp t ht
      rw [hpeq] at hposX ⊢
      dsimp only at hposX ⊢
      rcases (inPrefix_insert_iff R v u S x).mp hx with hxL | hxR
      · have hxnotR : ¬ InSubtree R u x := fun h => inPrefix_disjoint_child R hS hu hfresh x ⟨hxL, h⟩
        have hr0 := hright_out t.1.2 hsup.2.1 x hxnotR
        rw [hr0, add_zero] at hposX
        rcases List.mem_map.mp hsup.1 with ⟨lp, hlp, hlpeq⟩
        have hpa := hlVal.anc lp hlp x hxL hne (hlpeq ▸ hposX)
        rw [← hlpeq]; omega
      · have hxnotL : ¬ InPrefix R v S x := fun h => inPrefix_disjoint_child R hS hu hfresh x ⟨h, hxR⟩
        have hl0 := hleft_out t.1.1 hsup.1 x hxnotL
        rw [hl0, zero_add] at hposX
        by_cases hxu : x = u
        · subst hxu
          have hpar : R.parent x = v := ((R.mem_children v x).mp hu).2
          rw [hpar]
          rcases List.mem_map.mp hsup.2.2 with ⟨cell, hcell, hceq⟩
          have hK := (hcellsMem cell hcell).2.2
          rw [hceq] at hK
          have hactR : (patternJointType R s x t.1.2).1 = true := by
            simp [patternJointType, hposX]
          have hactL : (patternJointType R s v t.1.1).1 = true := by
            unfold K_in_bool at hK
            rw [hactR] at hK
            simpa using hK
          have hposL : 0 < t.1.1 v := by
            simpa [patternJointType] using hactL
          omega
        · rcases List.mem_map.mp hsup.2.1 with ⟨rp, hrp, hrpeq⟩
          have hpa := hrVal.anc rp hrp x ((inPrefix_full_iff R u x).mpr hxR) hxu (hrpeq ▸ hposX)
          rw [← hrpeq]; omega
    · -- cap
      intro hr pk hpk
      obtain ⟨t, ht, hpeq⟩ := hmem_W pk hpk
      have hsup := hWsupp t ht
      have hvnotR : ¬ InSubtree R u v := fun h => inPrefix_disjoint_child R hS hu hfresh v ⟨Or.inl rfl, h⟩
      have hr0 := hright_out t.1.2 hsup.2.1 v hvnotR
      rcases List.mem_map.mp hsup.1 with ⟨lp, hlp, hlpeq⟩
      rw [hpeq]
      dsimp only
      rw [hr0, add_zero, ← hlpeq]
      exact hlVal.cap hr lp hlp
    · -- histMatch
      intro qtype
      rw [massOf_proj_mergePatterns, ← hpush qtype]
      unfold raw
      rw [List.map_map]
      have hproj_g : ∀ t ∈ W,
          patternJointType R s v (fun x => t.1.1 x + t.1.2 x) =
            g_in (patternJointType R s v t.1.1) (patternJointType R s u t.1.2) := by
        intro t ht
        have hsup := hWsupp t ht
        have hvnotR : ¬ InSubtree R u v := fun h => inPrefix_disjoint_child R hS hu hfresh v ⟨Or.inl rfl, h⟩
        have hr0 := hright_out t.1.2 hsup.2.1 v hvnotR
        unfold patternJointType g_in
        ext
        · simp [hr0]
        · exact patternLinearCost_add R s t.1.1 t.1.2
      have hrew1 :
          (W.map ((fun pk => (patternJointType R s v pk.1, pk.2)) ∘
            fun t => (fun x => t.1.1 x + t.1.2 x, t.2))) =
          W.map fun t => (g_in (patternJointType R s v t.1.1) (patternJointType R s u t.1.2), t.2) := by
        apply List.map_congr_left
        intro t ht
        simp [hproj_g t ht]
      rw [hrew1]
      -- Express both sides as weighted sum of indicator `fun ab => if g_in ab.1 ab.2 = qtype then 1 else 0`.
      have hind : ∀ (l : List ((JointType × JointType) × ℕ)),
          massOf (l.map fun x => (g_in x.1.1 x.1.2, x.2)) qtype =
            (l.map fun x => x.2 * if g_in x.1.1 x.1.2 = qtype then 1 else 0).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons hd tl ih =>
          simp only [List.map_cons, massOf_cons, List.sum_cons, ih]
          by_cases h : g_in hd.1.1 hd.1.2 = qtype <;> simp [h]
      have hrew2 :
          (W.map fun t => (g_in (patternJointType R s v t.1.1) (patternJointType R s u t.1.2), t.2)) =
          ((W.map fun t => ((patternJointType R s v t.1.1, patternJointType R s u t.1.2), t.2)).map
            fun x => (g_in x.1.1 x.1.2, x.2)) := by
        simp [List.map_map, Function.comp_def]
      rw [hrew2, hind, hind]
      exact weighted_sum_eq_of_massOf_eq (fun ab => if g_in ab.1 ab.2 = qtype then 1 else 0) _ cells hWcoarse
    · -- totalMass
      rw [massSum_mergePatterns]
      have hms1 : massSum raw = massSum (W.map fun t => (t.1.1, t.2)) := by
        simp [raw, massSum, List.map_map, Function.comp_def]
      rw [hms1]
      have hms2 : massSum (W.map fun t => (t.1.1, t.2)) = massSum lQ := by
        have h1 : ∀ (xs : List ((Fin N → ℕ) × ℕ)), massSum xs = (xs.map fun pk => pk.2 * 1).sum := by
          intro xs; simp [massSum]
        rw [h1, h1]
        exact weighted_sum_eq_of_massOf_eq (fun _ => 1) _ lQ hWleft
      rw [hms2, hlVal.totalMass]

/-- Whole-tree invariant: every entry in `orbitTableSourced R H s m v` (`v ≠ R.root`) replays
deterministically to a valid compressed `PatternQueue N` matching its histogram. -/
theorem replaySource_orbitTableSourced_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) (hv : v ≠ R.root) :
    ∀ sh ∈ orbitTableSourced R H s m v,
      sh.source.rootVertex = v ∧
      ∃ q, replaySource R s sh.source = some q ∧
        ValidPatternQueue R H s m v (R.children v) q sh.hist := by
  -- Helper induction over child list prefix `us`.
  have hfold :
      ∀ (us : List (Fin N)) (S : Finset (Fin N)) (init : List (SourcedHist N)),
        us.Nodup →
        (∀ u ∈ us, u ∈ R.children v) →
        (∀ u ∈ us, u ∉ S) →
        S ⊆ R.children v →
        (∀ sh ∈ init, ValidHistEntries sh.hist ∧ sh.source.rootVertex = v ∧
          ∃ q, replaySource R s sh.source = some q ∧
            ValidPatternQueue R H s m v S q sh.hist) →
        (∀ u ∈ us, ∀ sh ∈ orbitTableSourced R H s m u,
          ValidHistEntries sh.hist ∧ sh.source.rootVertex = u ∧
          ∃ q, replaySource R s sh.source = some q ∧
            ValidPatternQueue R H s m u (R.children u) q sh.hist) →
        ∀ sh ∈ (us.map (orbitTableSourced R H s m)).foldl advanceSourced init,
          ValidHistEntries sh.hist ∧ sh.source.rootVertex = v ∧
          ∃ q, replaySource R s sh.source = some q ∧
            ValidPatternQueue R H s m v (S ∪ us.toFinset) q sh.hist := by
    intro us
    induction us with
    | nil =>
      intro S init _ _ _ _ hinit _ sh hsh
      simpa using hinit sh hsh
    | cons u rest ih =>
      intro S init hnd hch hfresh hS hinit hchild sh hsh
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.foldl_cons] at hsh
      have hu_ch : u ∈ R.children v := hch u (List.mem_cons_self ..)
      have hu_fr : u ∉ S := hfresh u (List.mem_cons_self ..)
      have hS' : insert u S ⊆ R.children v := Finset.insert_subset hu_ch hS
      have hnext : ∀ sh' ∈ advanceSourced init (orbitTableSourced R H s m u),
          ValidHistEntries sh'.hist ∧ sh'.source.rootVertex = v ∧
          ∃ q, replaySource R s sh'.source = some q ∧
            ValidPatternQueue R H s m v (insert u S) q sh'.hist := by
        intro sh' hsh'
        have hm1 := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hsh'
        rcases List.mem_flatMap.mp hm1 with ⟨p, hp, hp1⟩
        rcases List.mem_flatMap.mp hp1 with ⟨c, hc, hc1⟩
        have hm2 := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hc1
        rcases List.mem_map.mp hm2 with ⟨M, hM, rfl⟩
        obtain ⟨hpV, hpl, lQ, hlRep, hlVal⟩ := hinit p hp
        obtain ⟨hcV, hcr, rQ, hrRep, hrVal⟩ := hchild u (List.mem_cons_self ..) c hc
        have houtV : ValidHistEntries (tableToEntries (c.hist.map Prod.fst) (p.hist.map Prod.fst) M []) :=
          validHistEntries_tableToEntries _ _ M [] ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
        obtain ⟨outQ, houtRep, houtVal⟩ :=
          replaySource_join_valid R H s m v u hv S hS hu_ch hu_fr p c hpV hcV hpl hcr
            lQ rQ hlRep hrRep hlVal hrVal M hM
        exact ⟨houtV, hpl, outQ, houtRep, houtVal⟩
      have hres := ih (insert u S) (advanceSourced init (orbitTableSourced R H s m u))
        hnd.2
        (fun w hw => hch w (List.mem_cons_of_mem u hw))
        (fun w hw => by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun heq => hnd.1 (heq ▸ hw), hfresh w (List.mem_cons_of_mem u hw)⟩)
        hS' hnext
        (fun w hw => hchild w (List.mem_cons_of_mem u hw))
        sh hsh
      have hunion : insert u S ∪ rest.toFinset = S ∪ (u :: rest).toFinset := by
        ext x; simp
      rw [hunion] at hres
      exact hres
  intro sh hsh
  rw [orbitTableSourced] at hsh
  unfold nodeExecListSourced at hsh
  simp only [List.attach_map_val] at hsh
  have hseeds_ok : ∀ sh0 ∈ dedupByKey (fun (x : SourcedHist N) => canon x.hist)
      ((directTopDists m (H v) (decide (R.parent v = R.root))).map fun dist =>
        SourcedHist.mk (distToHistEntries (linearWeight R s v) dist) (HistSource.seed v dist)),
      ValidHistEntries sh0.hist ∧ sh0.source.rootVertex = v ∧
      ∃ q, replaySource R s sh0.source = some q ∧
        ValidPatternQueue R H s m v ∅ q sh0.hist := by
    intro sh0 hsh0
    have hm := mem_of_mem_dedupByKey (fun (x : SourcedHist N) => canon x.hist) _ hsh0
    rcases List.mem_map.mp hm with ⟨dist, hdist, rfl⟩
    obtain ⟨q, hqRep, hqVal⟩ := replaySource_seed_valid R H s m v hv dist hdist
    exact ⟨validHistEntries_distToHistEntries _ dist, rfl, q, hqRep, hqVal⟩
  have hres := hfold (childrenList R v) ∅ _
    (childrenList_nodup R v)
    (fun u hu => (mem_childrenList R v u).mp hu)
    (fun _ _ => Finset.notMem_empty _)
    (Finset.empty_subset _)
    hseeds_ok
    (fun u hu sh' hsh' => by
      have hch : u ∈ R.children v := (mem_childrenList R v u).mp hu
      have hune : u ≠ R.root := ((R.mem_children v u).mp hch).1
      have ihu := replaySource_orbitTableSourced_valid R H s m u hune sh' hsh'
      exact ⟨orbitTableSourced_valid R H s m u sh' hsh', ihu.1, ihu.2⟩)
    sh hsh
  rw [Finset.empty_union, childrenList_toFinset_eq R v] at hres
  exact ⟨hres.2.1, hres.2.2⟩
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u).mp hu)

end CompressedReplay

section RootCertAssembly

/-- Whole-tree compressed certificate solver backed by deduplicated direct-seed orbit DP
and multiplicity-preserving `refineTransport` replay. Never expands the `m × N` matrix. -/
def solveOrbitCert {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) : Option (Certificate (Fin N)) :=
  let us := childrenList R R.root
  if (us.map H).sum = m then
    match optFlatMap (fun u => do
      let sh ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
      let q ← replaySource R s sh.source
      return q.filter fun pk => decide (0 < pk.1 u)) us with
    | none => none
    | some allActive =>
      let finalQ := mergePatterns allActive
      some ⟨finalQ.length, fun i => (finalQ.get i).1, fun i => (finalQ.get i).2⟩
  else none

/-- Optimal-budget compressed certificate entry: computes the exact three-state `BudgetRegion`
and, when feasible (`.lower q` or `.allQ`), returns a compressed certificate valid at the
optimal threshold (or for all budgets when `.allQ`). -/
def solveOrbitOptCert {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) : BudgetRegion × Option (Certificate (Fin N)) :=
  let reg := orbitRegion R H s m
  match reg with
  | .emptyQ => (.emptyQ, none)
  | .allQ => (.allQ, solveOrbitCert R H s m 0)
  | .lower q => (.lower q, solveOrbitCert R H s m q)

theorem zero_of_top_zero_pattern {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (u : Fin N) (q : PatternQueue N) (e : HistEntries)
    (hq : ValidPatternQueue R H s m u (R.children u) q e)
    (pk : (Fin N → ℕ) × ℕ) (hpk : pk ∈ q) (htop : pk.1 u = 0)
    (x : Fin N) (hx : InSubtree R u x) : pk.1 x = 0 := by
  induction hx with
  | self => exact htop
  | @step y hne hp ih =>
    by_contra hpos
    have hy_pos : 0 < pk.1 y := Nat.pos_of_ne_zero hpos
    have hynot : y ≠ u := by
      intro heq; subst heq; omega
    have hpar_pos := hq.anc pk hpk y ((inPrefix_full_iff R u y).mpr (.step hne hp)) hynot hy_pos
    omega

theorem rootCount_eq_one_of_rootChild_active {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (u : Fin N) (hu : u ∈ R.children R.root)
    (q : PatternQueue N) (e : HistEntries)
    (hq : ValidPatternQueue R H s m u (R.children u) q e)
    (pk : (Fin N → ℕ) × ℕ) (hpk : pk ∈ q) (hact : 0 < pk.1 u) :
    rootCount R pk.1 = 1 := by
  have hpar : R.parent u = R.root := ((R.mem_children R.root u).mp hu).2
  have hle1 : pk.1 u ≤ 1 := hq.cap hpar pk hpk
  have heq1 : pk.1 u = 1 := by omega
  unfold rootCount
  rw [Finset.sum_eq_single u]
  · exact heq1
  · intro w hw hne
    have hnot : ¬ InSubtree R u w := by
      intro hin
      have := inSubtree_children_eq R hu hw hin .self
      exact hne this.symm
    exact hq.outside pk hpk w (mt (inPrefix_full_iff R u w).mp hnot)
  · intro h; exact (h hu).elim

theorem ancestorClosed_of_rootChild_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (u : Fin N) (hu : u ∈ R.children R.root)
    (q : PatternQueue N) (e : HistEntries)
    (hq : ValidPatternQueue R H s m u (R.children u) q e)
    (pk : (Fin N → ℕ) × ℕ) (hpk : pk ∈ q) :
    AncestorClosed R pk.1 := by
  intro x hx hpos hpar_ne
  by_cases hsub : InSubtree R u x
  · have hxu : x ≠ u := by
      intro heq; subst heq
      exact hpar_ne ((R.mem_children R.root x).mp hu).2
    exact hq.anc pk hpk x ((inPrefix_full_iff R u x).mpr hsub) hxu hpos
  · have h0 := hq.outside pk hpk x (mt (inPrefix_full_iff R u x).mp hsub)
    omega

theorem massSum_filter_active_eq_colSum {N : ℕ} (u : Fin N) (q : PatternQueue N)
    (hcap1 : ∀ pk ∈ q, pk.1 u ≤ 1) :
    massSum (q.filter fun (pk : (Fin N → ℕ) × ℕ) => decide (0 < pk.1 u)) = patternColSum q u := by
  induction q with
  | nil => rfl
  | cons pk tl ih =>
    simp only [List.filter_cons, patternColSum, List.map_cons, List.sum_cons]
    have hle1 : pk.1 u ≤ 1 := hcap1 pk (List.mem_cons_self ..)
    have ih' := ih (fun z hz => hcap1 z (List.mem_cons_of_mem pk hz))
    by_cases hp : 0 < pk.1 u
    · have heq1 : pk.1 u = 1 := by omega
      rw [if_pos (decide_eq_true hp), massSum_cons, heq1, Nat.mul_one]
      exact congrArg (pk.2 + ·) ih'
    · have heq0 : pk.1 u = 0 := by omega
      rw [if_neg (by simp [hp]), heq0, Nat.mul_zero, zero_add]
      exact ih'

theorem patternColSum_filter_active_eq {N : ℕ} (u v : Fin N) (q : PatternQueue N)
    (hzero : ∀ pk ∈ q, ¬ 0 < pk.1 u → pk.1 v = 0) :
    patternColSum (q.filter fun (pk : (Fin N → ℕ) × ℕ) => decide (0 < pk.1 u)) v = patternColSum q v := by
  induction q with
  | nil => rfl
  | cons pk tl ih =>
    simp only [List.filter_cons, patternColSum, List.map_cons, List.sum_cons]
    have ih' := ih (fun z hz => hzero z (List.mem_cons_of_mem pk hz))
    by_cases hp : 0 < pk.1 u
    · rw [if_pos (decide_eq_true hp)]
      simp only [List.map_cons, List.sum_cons]
      exact congrArg (pk.2 * pk.1 v + ·) ih'
    · have hv0 := hzero pk (List.mem_cons_self ..) hp
      rw [if_neg (by simp [hp]), hv0, Nat.mul_zero, zero_add]
      exact ih'

/-- Soundness of `solveOrbitCert`: every returned certificate passes `checkCertificate`,
has strictly positive multiplicities, and has distinct full pattern rows. -/
theorem solveOrbitCert_sound {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (C : Certificate (Fin N))
    (hC : solveOrbitCert R H s m T = some C) :
    checkCertificate R H m s T C = true ∧
      (∀ i, 0 < C.count i) ∧ Function.Injective C.row := by
  unfold solveOrbitCert at hC
  dsimp only at hC
  split_ifs at hC with hsum
  · cases hopt : optFlatMap (fun u => do
        let sh ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
        let q ← replaySource R s sh.source
        return q.filter fun pk => decide (0 < pk.1 u)) (childrenList R R.root) with
    | none => rw [hopt] at hC; cases hC
    | some allActive =>
      rw [hopt] at hC
      simp only [Option.some.injEq] at hC
      subst hC
      set finalQ := mergePatterns allActive
      obtain ⟨hFnodup, hFpos⟩ := nodup_and_pos_mergePatterns allActive
      have hpos_i : ∀ i : Fin finalQ.length, 0 < (finalQ.get i).2 := fun i =>
        hFpos (finalQ.get i) (List.get_mem finalQ i)
      have hinj : Function.Injective (fun i : Fin finalQ.length => (finalQ.get i).1) := by
        intro i j hij
        have hnd := List.nodup_iff_injective_getElem.mp hFnodup
        have h1 : (finalQ.map Prod.fst)[i.val]'(by simp) = (finalQ.map Prod.fst)[j.val]'(by simp) := by
          simpa using hij
        have heq := hnd (a₁ := ⟨i.val, by simp [finalQ]⟩)
          (a₂ := ⟨j.val, by simp [finalQ]⟩) h1
        exact Fin.ext (Fin.mk.inj heq)
      -- Every `(u, q_u)` in `optFlatMap` comes from a valid budget-ok sourced entry.
      have hbranch : ∀ u ∈ childrenList R R.root,
          ∃ sh ∈ orbitTableSourced R H s m u, histActiveBudgetOk T sh.hist = true ∧
            ∃ q, replaySource R s sh.source = some q ∧
              ValidPatternQueue R H s m u (R.children u) q sh.hist ∧
              (do
                let sh' ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
                let q' ← replaySource R s sh'.source
                return q'.filter fun pk => decide (0 < pk.1 u)) =
              some (q.filter fun pk => decide (0 < pk.1 u)) := by
        intro u hu
        obtain ⟨ys, hys⟩ := (optFlatMap_eq_some_iff _ _).mp ⟨allActive, hopt⟩ u hu
        cases hfind : (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist) with
        | none => simp [hfind] at hys
        | some sh =>
          have hsh_mem : sh ∈ orbitTableSourced R H s m u := List.mem_of_find?_eq_some hfind
          have hsh_ok : histActiveBudgetOk T sh.hist = true := by
            simpa using List.find?_some hfind
          have huch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp hu
          have hune : u ≠ R.root := ((R.mem_children R.root u).mp huch).1
          obtain ⟨_, q, hqRep, hqVal⟩ := replaySource_orbitTableSourced_valid R H s m u hune sh hsh_mem
          refine ⟨sh, hsh_mem, hsh_ok, q, hqRep, hqVal, ?_⟩
          simp [hqRep]
      -- Total mass of `finalQ` equals `m`.
      have hmass_total : (∑ i : Fin finalQ.length, (finalQ.get i).2) = m := by
        have h1 : (∑ i : Fin finalQ.length, (finalQ.get i).2) = massSum finalQ := by
          unfold massSum
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          simp
        rw [h1, massSum_mergePatterns]
        have h2 : ∀ (us : List (Fin N)) (out : PatternQueue N),
            optFlatMap (fun u => do
              let sh ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
              let q ← replaySource R s sh.source
              return q.filter fun pk => decide (0 < pk.1 u)) us = some out →
            (∀ u ∈ us, u ∈ childrenList R R.root) →
            massSum out = (us.map H).sum := by
          intro us
          induction us with
          | nil => intro out ho _; simp [optFlatMap] at ho; subst ho; rfl
          | cons u rest ih =>
            intro out ho hus
            rcases (optFlatMap_cons_eq_some _ u rest out).mp ho with ⟨hx, ht, hfx, hft, rfl⟩
            rw [massSum_append, List.map_cons, List.sum_cons,
              ih ht hft (fun w hw => hus w (List.mem_cons_of_mem u hw))]
            congr 1
            obtain ⟨sh, _, _, q, _, hqVal, hfeq⟩ := hbranch u (hus u (List.mem_cons_self ..))
            rw [hfeq, Option.some.injEq] at hfx
            subst hfx
            have huch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp (hus u (List.mem_cons_self ..))
            have hpar : R.parent u = R.root := ((R.mem_children R.root u).mp huch).2
            have hcol_u : patternColSum q u = H u := hqVal.colSum u (Or.inl rfl)
            rw [← hcol_u]
            exact massSum_filter_active_eq_colSum u q (hqVal.cap hpar)
        rw [h2 (childrenList R R.root) allActive hopt (fun _ h => h), hsum]
      -- Column sums of `finalQ` match `H v` for all `v ≠ R.root`.
      have hcol_total : ∀ v : Fin N, v ≠ R.root →
          (∑ i : Fin finalQ.length, (finalQ.get i).2 * (finalQ.get i).1 v) = H v := by
        intro v hv
        have h1 : (∑ i : Fin finalQ.length, (finalQ.get i).2 * (finalQ.get i).1 v) =
            patternColSum finalQ v := by
          unfold patternColSum
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          simp
        rw [h1, patternColSum_mergePatterns]
        obtain ⟨u0, hu0, hu0v⟩ := inSubtree_root_child_exists R v hv
        have hcol_list : ∀ (us : List (Fin N)) (out : PatternQueue N),
            us.Nodup →
            optFlatMap (fun u => do
              let sh ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
              let q ← replaySource R s sh.source
              return q.filter fun pk => decide (0 < pk.1 u)) us = some out →
            (∀ u ∈ us, u ∈ childrenList R R.root) →
            patternColSum out v = if u0 ∈ us then H v else 0 := by
          intro us
          induction us with
          | nil => intro out _ ho _; simp [optFlatMap] at ho; subst ho; rfl
          | cons u rest ih =>
            intro out hnd ho hus
            rw [List.nodup_cons] at hnd
            rcases (optFlatMap_cons_eq_some _ u rest out).mp ho with ⟨hx, ht, hfx, hft, rfl⟩
            rw [patternColSum_append,
              ih ht hnd.2 hft (fun w hw => hus w (List.mem_cons_of_mem u hw))]
            obtain ⟨sh, _, _, q, _, hqVal, hfeq⟩ := hbranch u (hus u (List.mem_cons_self ..))
            rw [hfeq, Option.some.injEq] at hfx
            subst hfx
            have huch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp (hus u (List.mem_cons_self ..))
            by_cases heq : u0 = u
            · subst heq
              have hnot_rest : u0 ∉ rest := hnd.1
              simp only [List.mem_cons, true_or, ↓reduceIte, hnot_rest, add_zero]
              have hcol_v : patternColSum q v = H v :=
                hqVal.colSum v ((inPrefix_full_iff R u0 v).mpr hu0v)
              rw [← hcol_v]
              have hzero_inact : ∀ pk ∈ q, ¬ 0 < pk.1 u0 → pk.1 v = 0 := fun pk hpk hn =>
                zero_of_top_zero_pattern R H s m u0 q sh.hist hqVal pk hpk (by omega) v hu0v
              exact patternColSum_filter_active_eq u0 v q hzero_inact
            · have hnot_sub : ¬ InSubtree R u v := by
                intro hsub
                exact heq (inSubtree_children_eq R hu0 huch hu0v hsub)
              have hcol0 : patternColSum (q.filter fun pk => decide (0 < pk.1 u)) v = 0 := by
                unfold patternColSum
                rw [List.sum_eq_zero_iff]
                intro n hn
                rcases List.mem_map.mp hn with ⟨pk, hpk, rfl⟩
                have hpk_q := (List.mem_filter.mp hpk).1
                have hv0 := hqVal.outside pk hpk_q v (mt (inPrefix_full_iff R u v).mp hnot_sub)
                simp [hv0]
              rw [hcol0, zero_add]
              have hiff : (u0 ∈ u :: rest) ↔ (u0 ∈ rest) := by simp [heq]
              simp [hiff]
        rw [hcol_list (childrenList R R.root) allActive (childrenList_nodup R R.root) hopt (fun _ h => h)]
        rw [if_pos ((mem_childrenList R R.root u0).mpr hu0)]
      -- Every row in `finalQ` satisfies `RowValid R H s T`.
      have hrow_valid : ∀ i : Fin finalQ.length, RowValid R H s T (finalQ.get i).1 := by
        intro i
        have hmem_fst : (finalQ.get i).1 ∈ allActive.map Prod.fst :=
          mem_fst_mergePatterns allActive _ (List.mem_map.mpr ⟨finalQ.get i, List.get_mem finalQ i, rfl⟩)
        rcases List.mem_map.mp hmem_fst with ⟨pk, hpk_all, hpk_eq⟩
        obtain ⟨u, hu, ys, hfu, hpk_ys⟩ := mem_of_optFlatMap hopt hpk_all
        obtain ⟨sh, hsh_mem, hsh_ok, q, _, hqVal, hfeq⟩ := hbranch u hu
        rw [hfeq, Option.some.injEq] at hfu
        subst hfu
        have hfilt := List.mem_filter.mp hpk_ys
        have hpk_q : pk ∈ q := hfilt.1
        have hact : 0 < pk.1 u := of_decide_eq_true hfilt.2
        have huch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp hu
        have hune : u ≠ R.root := ((R.mem_children R.root u).mp huch).1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · -- p R.root = 0
          rw [← hpk_eq]
          exact hqVal.outside pk hpk_q R.root (mt (inPrefix_full_iff R u R.root).mp (root_not_inSubtree R hune))
        · -- ∀ v ≠ R.root, p v ≤ H v
          intro v hv
          have htot := hcol_total v hv
          have hle_sum : (finalQ.get i).2 * (finalQ.get i).1 v ≤
              ∑ j : Fin finalQ.length, (finalQ.get j).2 * (finalQ.get j).1 v :=
            Finset.single_le_sum (f := fun j : Fin finalQ.length => (finalQ.get j).2 * (finalQ.get j).1 v)
              (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
          have hpos_cnt : 0 < (finalQ.get i).2 := hpos_i i
          have hmul_le : (finalQ.get i).1 v ≤ (finalQ.get i).2 * (finalQ.get i).1 v :=
            Nat.le_mul_of_pos_left _ hpos_cnt
          omega
        · -- rootCount R p = 1
          rw [← hpk_eq]
          exact rootCount_eq_one_of_rootChild_active R H s m u huch q sh.hist hqVal pk hpk_q hact
        · -- AncestorClosed R p
          rw [← hpk_eq]
          exact ancestorClosed_of_rootChild_valid R H s m u huch q sh.hist hqVal pk hpk_q
        · -- cost R p s ≤ T
          rw [← hpk_eq, ← patternLinearCost_eq_cost]
          have hvalid_sh : ValidHistEntries sh.hist := orbitTableSourced_valid R H s m u sh hsh_mem
          have hbud := (histActiveBudgetOk_eq_true_iff T sh.hist hvalid_sh).mp hsh_ok
          have hjt_mem : (true, patternLinearCost R s pk.1) ∈ denoteHist sh.hist := by
            have hjt_eq : patternJointType R s u pk.1 = (true, patternLinearCost R s pk.1) := by
              simp [patternJointType, hact]
            have hmass_pos := massOf_proj_pos_of_mem (patternJointType R s u) q pk hpk_q (hqVal.pos pk hpk_q)
            rw [hjt_eq, hqVal.histMatch] at hmass_pos
            exact Multiset.count_pos.mp hmass_pos
          exact hbud (patternLinearCost R s pk.1) hjt_mem
      refine ⟨(checkCertificate_eq_true_iff R H m s T _).mpr ⟨hrow_valid, hmass_total, hcol_total⟩,
        hpos_i, hinj⟩

/-- Completeness of `solveOrbitCert`: whenever `MatrixFeasible R H m s T` holds,
`solveOrbitCert` returns `some C`. -/
theorem solveOrbitCert_complete {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (hfeas : TreeBudgetMatrix.MatrixFeasible R H m s T) :
    (solveOrbitCert R H s m T).isSome = true := by
  have hchk := (checkOrbitDirect_eq_true_iff R H s m T).mpr hfeas
  unfold checkOrbitDirect at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hchk
  rcases hchk with ⟨hsum, hbranches⟩
  unfold solveOrbitCert
  dsimp only
  rw [if_pos hsum]
  have hopt : ∃ allActive, optFlatMap (fun u => do
      let sh ← (orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)
      let q ← replaySource R s sh.source
      return q.filter fun pk => decide (0 < pk.1 u)) (childrenList R R.root) = some allActive := by
    rw [optFlatMap_eq_some_iff]
    intro u hu
    obtain ⟨e, he, hok⟩ := hbranches u hu
    rw [← orbitTableSourced_map_hist R H s m u, List.mem_map] at he
    rcases he with ⟨sh0, hsh0, rfl⟩
    have hfind_isSome :
        ((orbitTableSourced R H s m u).find? (fun sh => histActiveBudgetOk T sh.hist)).isSome = true :=
      List.find?_isSome.mpr ⟨sh0, hsh0, hok⟩
    obtain ⟨sh, hfind⟩ := Option.isSome_iff_exists.mp hfind_isSome
    have hsh_mem : sh ∈ orbitTableSourced R H s m u := List.mem_of_find?_eq_some hfind
    have huch : u ∈ R.children R.root := (mem_childrenList R R.root u).mp hu
    have hune : u ≠ R.root := ((R.mem_children R.root u).mp huch).1
    obtain ⟨_, q, hqRep, _⟩ := replaySource_orbitTableSourced_valid R H s m u hune sh hsh_mem
    exact ⟨q.filter fun pk => decide (0 < pk.1 u), by simp [hfind, hqRep]⟩
  obtain ⟨allActive, hall⟩ := hopt
  rw [hall]
  rfl

/-- Main Integration Theorem 1: `(solveOrbitCert R H s m T).isSome = true ↔ MatrixFeasible`. -/
theorem solveOrbitCert_isSome_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    (solveOrbitCert R H s m T).isSome = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  constructor
  · intro hsome
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hchk, _, _⟩ := solveOrbitCert_sound R H s m T C hC
    exact valid_implies_matrix R H m s T C ((checkCertificate_eq_true_iff ..).mp hchk)
  · exact solveOrbitCert_complete R H s m T

/-- Main Integration Theorem 2: failure characterizes infeasibility. -/
theorem solveOrbitCert_eq_none_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    solveOrbitCert R H s m T = none ↔ ¬ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  rw [← solveOrbitCert_isSome_iff]
  cases solveOrbitCert R H s m T <;> simp

/-- Main Integration Theorem 3: every returned certificate passes `checkCertificate`. -/
theorem solveOrbitCert_checkCertificate {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (C : Certificate (Fin N))
    (hC : solveOrbitCert R H s m T = some C) :
    checkCertificate R H m s T C = true :=
  (solveOrbitCert_sound R H s m T C hC).1

/-- Main Integration Theorem 4: every returned certificate has positive counts and distinct rows. -/
theorem solveOrbitCert_pos_and_nodup {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) (C : Certificate (Fin N))
    (hC : solveOrbitCert R H s m T = some C) :
    (∀ i, 0 < C.count i) ∧ Function.Injective C.row :=
  (solveOrbitCert_sound R H s m T C hC).2

/-- If `orbitRegion R H s m = .allQ`, then the fleet size must be zero (`m = 0`). -/
theorem orbitRegion_eq_allQ_imp_m_zero {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (hall : orbitRegion R H s m = .allQ) : m = 0 := by
  by_contra hm
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have hfeas0 : TreeBudgetMatrix.MatrixFeasible R H m s 0 :=
    orbitRegion_eq_allQ_spec R H s m hall 0
  obtain ⟨hsum, _⟩ := (matrixFeasible_iff_root_split R H m s 0).mp hfeas0
  -- Find a root child `u` with `H u > 0`.
  have hex : ∃ u ∈ R.children R.root, 0 < H u := by
    by_contra hno
    push Not at hno
    have h0 : ∀ u ∈ R.children R.root, H u = 0 := fun u hu => Nat.eq_zero_of_le_zero (hno u hu)
    rw [Finset.sum_eq_zero h0] at hsum
    omega
  rcases hex with ⟨u, hu, huPos⟩
  -- For any `T`, `MatrixFeasible` gives a candidate `e ∈ orbitTableDirect R H s m u`
  -- with active cost `≤ T`. Since `orbitTableDirect` is finite, there is a uniform lower
  -- bound on active costs across all entries of `orbitTableDirect R H s m u`!
  -- Simpler: pick `T` strictly less than the minimum cost of every active type appearing
  -- anywhere in `orbitTableDirect R H s m u`!
  let allCosts : List ℚ :=
    (orbitTableDirect R H s m u).flatMap fun e =>
      e.filterMap fun kv => if kv.1.1 then some kv.1.2 else none
  let minCost : ℚ := allCosts.foldl min 0
  let T : ℚ := minCost - 1
  have hT_lt : ∀ c ∈ allCosts, T < c := by
    have hle : ∀ (l : List ℚ) (init : ℚ), ∀ c ∈ l, l.foldl min init ≤ c := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro init c hc
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hc with rfl | htl
        · have hle_init : ∀ (xs : List ℚ) (acc : ℚ), xs.foldl min acc ≤ acc := by
            intro xs
            induction xs with
            | nil => intro acc; exact le_refl acc
            | cons x xs ihx =>
              intro acc
              simp only [List.foldl_cons]
              exact (ihx (min acc x)).trans (min_le_left acc x)
          exact (hle_init tl (min init c)).trans (min_le_right init c)
        · exact ih (min init hd) c htl
    intro c hc
    have := hle allCosts 0 c hc
    dsimp only [T, minCost]
    linarith
  have hfeasT : TreeBudgetMatrix.MatrixFeasible R H m s T :=
    orbitRegion_eq_allQ_spec R H s m hall T
  have hchkT := (checkOrbitDirect_eq_true_iff R H s m T).mp (by
    rw [checkOrbitDirect_eq_true_iff]; exact hfeasT)
  -- Actually directly from `checkOrbitDirect_eq_true_iff`:
  have hchkT' : checkOrbitDirect R H s m T = true :=
    (checkOrbitDirect_eq_true_iff R H s m T).mpr hfeasT
  unfold checkOrbitDirect at hchkT'
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hchkT'
  obtain ⟨e, he, hok⟩ := hchkT'.2 u ((mem_childrenList R R.root u).mpr hu)
  have heV : ValidHistEntries e := orbitTableDirect_valid R H s m u e he
  have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
  have hchild : ChildHist R H m s u (denoteHist e) :=
    (orbitTableDirect_spec R H s m u hne (denoteHist e)).mp ⟨e, he, rfl⟩
  rcases hchild with ⟨z, hz, hjeq⟩
  have hcard : z.active.card = H u := compactRep_rootChild_active_card R H s u hu z hz
  have hne_act : z.active.Nonempty := Finset.card_pos.mp (hcard.symm ▸ huPos)
  rcases hne_act with ⟨i, hi⟩
  have hmem_h : (true, z.cost i) ∈ denoteHist e := by
    rw [← hjeq]
    simp only [jointHist, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
    exact ⟨i, by simp [jointType, hi]⟩
  have hleT : z.cost i ≤ T :=
    (histActiveBudgetOk_eq_true_iff T e heV).mp hok (z.cost i) hmem_h
  have hmem_e : (true, z.cost i) ∈ e.map Prod.fst := by
    have h1 : (true, z.cost i) ∈ (denoteHist e).toFinset := Multiset.mem_toFinset.mpr hmem_h
    rw [denoteHist_toFinset e heV, List.mem_toFinset] at h1
    exact h1
  rcases List.mem_map.mp hmem_e with ⟨kv, hkv, hkveq⟩
  have hmem_all : z.cost i ∈ allCosts := by
    refine List.mem_flatMap.mpr ⟨e, he, List.mem_filterMap.mpr ⟨kv, hkv, ?_⟩⟩
    rw [hkveq]; rfl
  have hlt := hT_lt (z.cost i) hmem_all
  linarith

/-- Any zero-size certificate passing `checkCertificate` at budget `0` passes at every budget `T : ℚ`. -/
theorem checkCertificate_of_size_zero {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (m : ℕ) (s : Fin N → ℚ) (C : Certificate (Fin N)) (hsz : C.size = 0)
    (h0 : checkCertificate R H m s 0 C = true) (T : ℚ) :
    checkCertificate R H m s T C = true := by
  rw [checkCertificate_eq_true_iff] at h0 ⊢
  refine ⟨fun i => (Nat.not_lt_zero i.val (hsz ▸ i.isLt)).elim, h0.2.1, h0.2.2⟩

/-- Main Integration Theorem 5: `solveOrbitOptCert` returns the exact three-state `BudgetRegion`
together with an optimal compressed certificate whenever feasible.
In the `.allQ` case, the same empty certificate (`C.size = 0`) passes `checkCertificate`
at every rational budget `T : ℚ`. -/
theorem solveOrbitOptCert_spec {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) :
    (solveOrbitOptCert R H s m).1 = orbitRegion R H s m ∧
    (∀ q : ℚ, orbitRegion R H s m = .lower q →
      ∃ C, (solveOrbitOptCert R H s m).2 = some C ∧
        checkCertificate R H m s q C = true ∧
        (∀ T : ℚ, TreeBudgetMatrix.MatrixFeasible R H m s T ↔ q ≤ T)) ∧
    (orbitRegion R H s m = .allQ →
      ∃ C, (solveOrbitOptCert R H s m).2 = some C ∧
        C.size = 0 ∧
        (∀ T : ℚ, checkCertificate R H m s T C = true) ∧
        (∀ T : ℚ, TreeBudgetMatrix.MatrixFeasible R H m s T)) ∧
    (orbitRegion R H s m = .emptyQ →
      (solveOrbitOptCert R H s m).2 = none ∧
        (∀ T : ℚ, ¬ TreeBudgetMatrix.MatrixFeasible R H m s T)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold solveOrbitOptCert; dsimp only; cases orbitRegion R H s m <;> rfl
  · intro q hq
    have hfeas : TreeBudgetMatrix.MatrixFeasible R H m s q :=
      (orbitRegion_eq_lower_spec R H s m hq).1
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (solveOrbitCert_complete R H s m q hfeas)
    refine ⟨C, ?_, solveOrbitCert_checkCertificate R H s m q C hC, ?_⟩
    · unfold solveOrbitOptCert; simp [hq, hC]
    · intro T
      rw [← holds_orbitRegion_iff_matrixFeasible, hq]
      rfl
  · intro hall
    have hm0 : m = 0 := orbitRegion_eq_allQ_imp_m_zero R H s m hall
    have hfeas : TreeBudgetMatrix.MatrixFeasible R H m s 0 :=
      orbitRegion_eq_allQ_spec R H s m hall 0
    obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp (solveOrbitCert_complete R H s m 0 hfeas)
    have hchk0 := solveOrbitCert_checkCertificate R H s m 0 C hC
    have hpos := (solveOrbitCert_pos_and_nodup R H s m 0 C hC).1
    have hsum0 : (∑ i : Fin C.size, C.count i) = 0 := by
      rw [← hm0]
      exact ((checkCertificate_eq_true_iff ..).mp hchk0).2.1
    have hsz : C.size = 0 := by
      by_contra hne
      have h0lt : 0 < C.size := Nat.pos_of_ne_zero hne
      have hpos0 : 0 < C.count ⟨0, h0lt⟩ := hpos ⟨0, h0lt⟩
      have hle : C.count ⟨0, h0lt⟩ ≤ ∑ i : Fin C.size, C.count i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    refine ⟨C, ?_, hsz, fun T => checkCertificate_of_size_zero R H m s C hsz hchk0 T,
      orbitRegion_eq_allQ_spec R H s m hall⟩
    unfold solveOrbitOptCert; simp [hall, hC]
  · intro hempty
    refine ⟨by unfold solveOrbitOptCert; simp [hempty],
      orbitRegion_eq_emptyQ_spec R H s m hempty⟩

/-- Assemble a compressed `Certificate` from already-built root-child sourced tables
without rebuilding any orbit tables. -/
def assembleCertFromTables {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (branchTables : List (Fin N × List (SourcedHist N))) : Option (Certificate (Fin N)) :=
  match optFlatMap (fun ut => do
    let sh ← ut.2.find? (fun sh => histActiveBudgetOk T sh.hist)
    let q ← replaySource R s sh.source
    return q.filter fun pk => decide (0 < pk.1 ut.1)) branchTables with
  | none => none
  | some allActive =>
    let finalQ := mergePatterns allActive
    some ⟨finalQ.length, fun i => (finalQ.get i).1, fun i => (finalQ.get i).2⟩

/-- Single-pass optimal-budget certificate solver: builds each root child's `orbitTableSourced`
at most once, computes the exact three-state `BudgetRegion` from those tables, and reuses the
exact same tables to replay the optimal certificate. -/
def solveOrbitOptCertSinglePass {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) : BudgetRegion × Option (Certificate (Fin N)) :=
  let us := childrenList R R.root
  if (us.map H).sum = m then
    let branchTables := us.map fun u => (u, orbitTableSourced R H s m u)
    let reg := branchTables.foldl
      (fun z ut => interRegion z (branchRegion (ut.2.map SourcedHist.hist))) .allQ
    match reg with
    | .emptyQ => (.emptyQ, none)
    | .allQ => (.allQ, assembleCertFromTables R s 0 branchTables)
    | .lower q => (.lower q, assembleCertFromTables R s q branchTables)
  else (.emptyQ, none)

theorem optFlatMap_map_arg {α β γ : Type*} (g : α → β) (f : β → Option (List γ)) (xs : List α) :
    optFlatMap f (xs.map g) = optFlatMap (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, optFlatMap, ih]

/-- Exact equivalence of the single-pass optimal solver with `solveOrbitOptCert`:
both the three-state `BudgetRegion` and the returned `Option (Certificate (Fin N))` are
identically equal. -/
theorem solveOrbitOptCertSinglePass_eq_solveOrbitOptCert {N : ℕ}
    (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) :
    solveOrbitOptCertSinglePass R H s m = solveOrbitOptCert R H s m := by
  unfold solveOrbitOptCertSinglePass solveOrbitOptCert orbitRegion
  dsimp only
  by_cases hsum : ((childrenList R R.root).map H).sum = m
  · rw [if_pos hsum, if_pos hsum]
    have hreg :
        ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)).foldl
          (fun z ut => interRegion z (branchRegion (ut.2.map SourcedHist.hist))) .allQ =
        (childrenList R R.root).foldl
          (fun z u => interRegion z (branchRegion (orbitTableDirect R H s m u))) .allQ := by
      simp only [List.foldl_map, orbitTableSourced_map_hist]
    have hasm : ∀ T : ℚ,
        assembleCertFromTables R s T
          ((childrenList R R.root).map fun u => (u, orbitTableSourced R H s m u)) =
        solveOrbitCert R H s m T := by
      intro T
      unfold assembleCertFromTables solveOrbitCert
      dsimp only
      rw [if_pos hsum, optFlatMap_map_arg]
    rw [hreg]
    cases (childrenList R R.root).foldl
        (fun z u => interRegion z (branchRegion (orbitTableDirect R H s m u))) .allQ with
    | emptyQ => rfl
    | allQ => simp only [hasm 0]
    | lower q => simp only [hasm q]
  · simp [hsum]

end RootCertAssembly

#print axioms orbitTableSourced_map_hist
#print axioms replaySource_orbitTableSourced_valid
#print axioms solveOrbitCert_isSome_iff
#print axioms solveOrbitCert_eq_none_iff
#print axioms solveOrbitCert_checkCertificate
#print axioms solveOrbitCert_pos_and_nodup
#print axioms orbitRegion_eq_allQ_imp_m_zero
#print axioms solveOrbitOptCert_spec
#print axioms solveOrbitOptCertSinglePass_eq_solveOrbitOptCert

end UAVProof.TreeBudgetOrbitPrototype

