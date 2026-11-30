import TreeBudgetC4ReplayForest

/-!
# Package C (Issue #26) — Round 23 Core: Counted Replay Filter Visits & Pattern Probes

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetC4ReplayForest`.

- Stage A: Counts every `List.filter` predicate evaluation (`replayFilterVisits`) inside
  `refineTransport`, preserving exact output (`Option α`) and accumulating
  partial-prefix visits on failure (`none`).
- Stage B: Counts every full-pattern equality test `p = p'` (`replayPatternProbes`) inside
  `addPattern` / `mergePatterns`, preserving exact `foldr` order and proving the
  `≤ Nat.choose qs.length 2` upper bound.
- Stage C: Wires Stages A & B into `replaySourceMeasured`, `replayBranchEntryMeasured`
  (including the root-branch active-row filter), and `assembleCertFromTablesMeasured`
  (including the final `mergePatterns`), preserving exact erasure to
  `assembleCertFromTablesCounted` and `assembleCertFromTables`.
-/

namespace UAVProof.TreeBudgetOrbitPrototype
namespace Round23

/-- Single-pass `List.filter` returning `(filtered, predicateVisits)`. -/
def filterCounted {α : Type*} (p : α → Bool) : List α → List α × ℕ
  | [] => ([], 0)
  | x :: xs =>
    let r := filterCounted p xs
    (if p x then x :: r.1 else r.1, r.2 + 1)

theorem filterCounted_fst {α : Type*} (p : α → Bool) (xs : List α) :
    (filterCounted p xs).1 = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterCounted, List.filter_cons, ih]

theorem filterCounted_snd {α : Type*} (p : α → Bool) (xs : List α) :
    (filterCounted p xs).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterCounted, List.length_cons, ih]

/-- Single-pass counted `optFlatMap` that accumulates visits across all entered
elements, including the failing element when `none` occurs. -/
def optFlatMapCounted {α β : Type*} (f : α → Option (List β) × ℕ) :
    List α → Option (List β) × ℕ
  | [] => (some [], 0)
  | x :: xs =>
    match f x with
    | (none, c1) => (none, c1)
    | (some h, c1) =>
      match optFlatMapCounted f xs with
      | (none, c2) => (none, c1 + c2)
      | (some t, c2) => (some (h ++ t), c1 + c2)

theorem optFlatMapCounted_fst {α β : Type*}
    (f : α → Option (List β) × ℕ) (g : α → Option (List β))
    (hfg : ∀ x, (f x).1 = g x) (xs : List α) :
    (optFlatMapCounted f xs).1 = optFlatMap g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold optFlatMapCounted optFlatMap
    have hx := hfg x
    cases hfx : f x with
    | mk ox c1 =>
      rw [hfx] at hx
      dsimp only at hx
      rw [← hx]
      cases ox with
      | none => rfl
      | some h =>
        dsimp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        cases hrest : optFlatMapCounted f xs with
        | mk ot c2 =>
          rw [hrest] at ih
          dsimp only at ih
          rw [← ih]
          cases ot <;> rfl

theorem optFlatMapCounted_snd_some {α β : Type*}
    (f : α → Option (List β) × ℕ) (xs : List α) (out : List β)
    (hsome : (optFlatMapCounted f xs).1 = some out) :
    (optFlatMapCounted f xs).2 = (xs.map fun x => (f x).2).sum := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    unfold optFlatMapCounted at hsome ⊢
    cases hfx : f x with
    | mk ox c1 =>
      rw [hfx] at hsome
      cases ox with
      | none => simp at hsome
      | some h =>
        cases hrest : optFlatMapCounted f xs with
        | mk ot c2 =>
          rw [hrest] at hsome
          cases ot with
          | none => simp at hsome
          | some t =>
            have hih := ih t (by rw [hrest])
            rw [hrest] at hih
            dsimp only at hih
            simp only [List.map_cons, List.sum_cons, hfx, hih]

theorem optFlatMapCounted_snd_some_const {α β : Type*}
    (f : α → Option (List β) × ℕ) (xs : List α) (out : List β) (k : ℕ)
    (hsome : (optFlatMapCounted f xs).1 = some out)
    (hconst : ∀ x ∈ xs, (f x).2 = k) :
    (optFlatMapCounted f xs).2 = xs.length * k := by
  rw [optFlatMapCounted_snd_some f xs out hsome]
  clear hsome out
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      hconst x (List.mem_cons_self ..),
      ih (fun y hy => hconst y (List.mem_cons_of_mem x hy)),
      Nat.add_mul, Nat.one_mul]
    omega

/-- When `optFlatMapCounted` fails, its visit count equals the sum over the
succeeded prefix plus the failing element's visits. -/
theorem optFlatMapCounted_snd_none {α β : Type*}
    (f : α → Option (List β) × ℕ) (xs : List α)
    (hnone : (optFlatMapCounted f xs).1 = none) :
    ∃ pre x suf,
      xs = pre ++ x :: suf ∧
      (∀ y ∈ pre, ((f y).1).isSome = true) ∧
      (f x).1 = none ∧
      (optFlatMapCounted f xs).2 = (pre.map fun y => (f y).2).sum + (f x).2 := by
  induction xs with
  | nil => simp [optFlatMapCounted] at hnone
  | cons x xs ih =>
    unfold optFlatMapCounted at hnone ⊢
    cases hfx : f x with
    | mk ox c1 =>
      rw [hfx] at hnone
      cases ox with
      | none =>
        refine ⟨[], x, xs, rfl, ?_, ?_, ?_⟩
        · intro y hy; cases hy
        · simp [hfx]
        · simp [hfx]
      | some h =>
        cases hrest : optFlatMapCounted f xs with
        | mk ot c2 =>
          rw [hrest] at hnone
          cases ot with
          | some t => simp at hnone
          | none =>
            obtain ⟨pre, x', suf, hxs, hpre, hfx', hsum⟩ := ih (by rw [hrest])
            rw [hrest] at hsum
            dsimp only at hsum
            refine ⟨x :: pre, x', suf, by simp [hxs], ?_, hfx', ?_⟩
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · simp [hfx]
              · exact hpre y hy'
            · simp only [List.map_cons, List.sum_cons, hfx, hsum]
              omega

/-- Counted `splitLeftForRow`: returns `(result, L + z)`. -/
def splitLeftForRowCounted {α : Type*} (projL : α → JointType) (leftQ : List (α × ℕ))
    (cells : CoarseCells) (a : JointType) : Option (List ((α × JointType) × ℕ)) × ℕ :=
  let (lA, v1) := filterCounted (fun p => decide (projL p.1 = a)) leftQ
  let (cAFilt, v2) := filterCounted (fun t => decide (t.1.1 = a)) cells
  let cA := cAFilt.map fun t => (t.1.2, t.2)
  (zipMass lA cA, v1 + v2)

theorem splitLeftForRowCounted_fst {α : Type*} (projL : α → JointType) (leftQ : List (α × ℕ))
    (cells : CoarseCells) (a : JointType) :
    (splitLeftForRowCounted projL leftQ cells a).1 = splitLeftForRow projL leftQ cells a := by
  unfold splitLeftForRowCounted splitLeftForRow
  simp only [filterCounted_fst]

theorem splitLeftForRowCounted_snd {α : Type*} (projL : α → JointType) (leftQ : List (α × ℕ))
    (cells : CoarseCells) (a : JointType) :
    (splitLeftForRowCounted projL leftQ cells a).2 = leftQ.length + cells.length := by
  unfold splitLeftForRowCounted
  simp only [filterCounted_snd]

/-- Counted `splitRightForCol`: returns `(result, z + R)`. -/
def splitRightForColCounted {β : Type*} (projR : β → JointType) (rightQ : List (β × ℕ))
    (cells : CoarseCells) (b : JointType) : Option (List ((JointType × β) × ℕ)) × ℕ :=
  let (cBFilt, v1) := filterCounted (fun t => decide (t.1.2 = b)) cells
  let cB := cBFilt.map fun t => (t.1.1, t.2)
  let (rB, v2) := filterCounted (fun q => decide (projR q.1 = b)) rightQ
  (zipMass cB rB, v1 + v2)

theorem splitRightForColCounted_fst {β : Type*} (projR : β → JointType) (rightQ : List (β × ℕ))
    (cells : CoarseCells) (b : JointType) :
    (splitRightForColCounted projR rightQ cells b).1 = splitRightForCol projR rightQ cells b := by
  unfold splitRightForColCounted splitRightForCol
  simp only [filterCounted_fst]

theorem splitRightForColCounted_snd {β : Type*} (projR : β → JointType) (rightQ : List (β × ℕ))
    (cells : CoarseCells) (b : JointType) :
    (splitRightForColCounted projR rightQ cells b).2 = rightQ.length + cells.length := by
  unfold splitRightForColCounted
  simp only [filterCounted_snd]
  omega

/-- Counted `refineTransport`: returns `(result, replayFilterVisits)`, preserving
failure-prefix visits whenever any row, column, or cell split returns `none`. -/
def refineTransportCounted {α β : Type} (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ)) :
    Option (List ((α × β) × ℕ)) × ℕ :=
  let rowStep := optFlatMapCounted (fun a =>
    let r := splitLeftForRowCounted projL leftQ cells a
    (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2)) rowKeys
  match rowStep with
  | (none, vL) => (none, vL)
  | (some leftSlices, vL) =>
    let colStep := optFlatMapCounted (fun b =>
      let r := splitRightForColCounted projR rightQ cells b
      (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2)) colKeys
    match colStep with
    | (none, vR) => (none, vL + vR)
    | (some rightSlices, vR) =>
      let cellStep := optFlatMapCounted (fun c =>
        let (lABFilt, v1) := filterCounted (fun s => decide (s.1 = c.1)) leftSlices
        let (rABFilt, v2) := filterCounted (fun s => decide (s.1 = c.1)) rightSlices
        (zipMass (lABFilt.map Prod.snd) (rABFilt.map Prod.snd), v1 + v2)) cells
      (cellStep.1, vL + vR + cellStep.2)

/-- Erasure theorem: `refineTransportCounted` produces the exact same `Option`
result as `refineTransport`. -/
theorem refineTransportCounted_fst {α β : Type} (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ)) :
    (refineTransportCounted projL projR rowKeys colKeys cells leftQ rightQ).1 =
      refineTransport projL projR rowKeys colKeys cells leftQ rightQ := by
  unfold refineTransportCounted refineTransport
  have hrow :
      (optFlatMapCounted (fun a =>
        let r := splitLeftForRowCounted projL leftQ cells a
        (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2)) rowKeys).1 =
      optFlatMap (fun a => do
        let sA ← splitLeftForRow projL leftQ cells a
        return sA.map fun x => ((a, x.1.2), (x.1.1, x.2))) rowKeys := by
    apply optFlatMapCounted_fst
    intro a
    dsimp only
    rw [splitLeftForRowCounted_fst]
    cases splitLeftForRow projL leftQ cells a <;> rfl
  cases hr : optFlatMapCounted (fun a =>
      let r := splitLeftForRowCounted projL leftQ cells a
      (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2)) rowKeys with
  | mk oL vL =>
    rw [hr] at hrow
    dsimp only at hrow
    rw [← hrow]
    cases oL with
    | none => rfl
    | some leftSlices =>
      dsimp only [Option.bind_eq_bind, Option.bind_some]
      have hcol :
          (optFlatMapCounted (fun b =>
            let r := splitRightForColCounted projR rightQ cells b
            (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2)) colKeys).1 =
          optFlatMap (fun b =>
            (splitRightForCol projR rightQ cells b).bind fun sB =>
              pure (sB.map fun x => ((x.1.1, b), (x.1.2, x.2)))) colKeys := by
        apply optFlatMapCounted_fst
        intro b
        dsimp only
        rw [splitRightForColCounted_fst]
        cases splitRightForCol projR rightQ cells b <;> rfl
      cases hc : optFlatMapCounted (fun b =>
          let r := splitRightForColCounted projR rightQ cells b
          (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2)) colKeys with
      | mk oR vR =>
        rw [hc] at hcol
        dsimp only at hcol
        rw [← hcol]
        cases oR with
        | none => rfl
        | some rightSlices =>
          dsimp only [Option.bind_eq_bind, Option.bind_some]
          apply optFlatMapCounted_fst
          intro c
          simp only [filterCounted_fst]

/-- Exact filter-visit formula on successful refinement:
`F_filter = a * (L + z) + b * (R + z) + z * (U + V)`. -/
theorem refineTransportCounted_snd_some {α β : Type}
    (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ))
    (W : List ((α × β) × ℕ))
    (hsome : (refineTransportCounted projL projR rowKeys colKeys cells leftQ rightQ).1 = some W) :
    ∃ leftSlices rightSlices,
      optFlatMap (fun a => (splitLeftForRow projL leftQ cells a).map
        (List.map fun x => ((a, x.1.2), (x.1.1, x.2)))) rowKeys = some leftSlices ∧
      optFlatMap (fun b => (splitRightForCol projR rightQ cells b).map
        (List.map fun x => ((x.1.1, b), (x.1.2, x.2)))) colKeys = some rightSlices ∧
      (refineTransportCounted projL projR rowKeys colKeys cells leftQ rightQ).2 =
        rowKeys.length * (leftQ.length + cells.length) +
        colKeys.length * (rightQ.length + cells.length) +
        cells.length * (leftSlices.length + rightSlices.length) := by
  unfold refineTransportCounted at hsome ⊢
  cases hr : optFlatMapCounted (fun a =>
      let r := splitLeftForRowCounted projL leftQ cells a
      (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2)) rowKeys with
  | mk oL vL =>
    rw [hr] at hsome
    cases oL with
    | none => simp at hsome
    | some leftSlices =>
      have hvL : vL = rowKeys.length * (leftQ.length + cells.length) := by
        have h := optFlatMapCounted_snd_some_const
          (fun a =>
            let r := splitLeftForRowCounted projL leftQ cells a
            (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2))
          rowKeys leftSlices (leftQ.length + cells.length)
          (by rw [hr])
          (fun a _ => splitLeftForRowCounted_snd projL leftQ cells a)
        simpa [hr] using h
      have hL_opt :
          optFlatMap (fun a => (splitLeftForRow projL leftQ cells a).map
            (List.map fun x => ((a, x.1.2), (x.1.1, x.2)))) rowKeys = some leftSlices := by
        have h := optFlatMapCounted_fst
          (fun a =>
            let r := splitLeftForRowCounted projL leftQ cells a
            (r.1.map (List.map fun x => ((a, x.1.2), (x.1.1, x.2))), r.2))
          (fun a => (splitLeftForRow projL leftQ cells a).map
            (List.map fun x => ((a, x.1.2), (x.1.1, x.2))))
          (fun a => by dsimp only; rw [splitLeftForRowCounted_fst])
          rowKeys
        simpa [hr] using h.symm
      cases hc : optFlatMapCounted (fun b =>
          let r := splitRightForColCounted projR rightQ cells b
          (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2)) colKeys with
      | mk oR vR =>
        rw [hc] at hsome
        cases oR with
        | none => simp at hsome
        | some rightSlices =>
          have hvR : vR = colKeys.length * (rightQ.length + cells.length) := by
            have h := optFlatMapCounted_snd_some_const
              (fun b =>
                let r := splitRightForColCounted projR rightQ cells b
                (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2))
              colKeys rightSlices (rightQ.length + cells.length)
              (by rw [hc])
              (fun b _ => splitRightForColCounted_snd projR rightQ cells b)
            simpa [hc] using h
          have hR_opt :
              optFlatMap (fun b => (splitRightForCol projR rightQ cells b).map
                (List.map fun x => ((x.1.1, b), (x.1.2, x.2)))) colKeys = some rightSlices := by
            have h := optFlatMapCounted_fst
              (fun b =>
                let r := splitRightForColCounted projR rightQ cells b
                (r.1.map (List.map fun x => ((x.1.1, b), (x.1.2, x.2))), r.2))
              (fun b => (splitRightForCol projR rightQ cells b).map
                (List.map fun x => ((x.1.1, b), (x.1.2, x.2))))
              (fun b => by dsimp only; rw [splitRightForColCounted_fst])
              colKeys
            simpa [hc] using h.symm
          have hvC :
              (optFlatMapCounted (fun c =>
                let (lABFilt, v1) := filterCounted (fun s => decide (s.1 = c.1)) leftSlices
                let (rABFilt, v2) := filterCounted (fun s => decide (s.1 = c.1)) rightSlices
                (zipMass (lABFilt.map Prod.snd) (rABFilt.map Prod.snd), v1 + v2)) cells).2 =
              cells.length * (leftSlices.length + rightSlices.length) := by
            apply optFlatMapCounted_snd_some_const _ cells W (leftSlices.length + rightSlices.length) hsome
            intro c _
            simp only [filterCounted_snd]
          exact ⟨leftSlices, rightSlices, hL_opt, hR_opt, by simp only [hvL, hvR, hvC]⟩

section StageARegressions

/-- Stage A Regression 1: single row key, single col key, single cell, mass `2^80` -> `6` visits. -/
theorem reg_refine_pow_2_80 :
    let t0 : JointType := (true, 0)
    let cells : CoarseCells := [((t0, t0), 2 ^ 80)]
    let leftQ : List ((ℕ × JointType) × ℕ) := [((0, t0), 2 ^ 80)]
    let rightQ : List ((ℕ × JointType) × ℕ) := [((1, t0), 2 ^ 80)]
    refineTransportCounted Prod.snd Prod.snd [t0] [t0] cells leftQ rightQ =
      (some [(((0, t0), (1, t0)), 2 ^ 80)], 6) := by
  rfl

/-- Stage A Regression 2: `exRefineTransport_all_ones_2x2` (`a=b=2, z=4, L=R=3, U=V=4`) -> `60` visits. -/
theorem reg_refine_all_ones_2x2 :
    let t0 : JointType := (true, 0)
    let t1 : JointType := (true, 1)
    let cells : CoarseCells := [((t0, t0), 1), ((t0, t1), 1), ((t1, t0), 1), ((t1, t1), 1)]
    let leftQ : List ((ℕ × JointType) × ℕ) := [((10, t0), 2), ((20, t1), 1), ((21, t1), 1)]
    let rightQ : List ((ℕ × JointType) × ℕ) := [((30, t0), 1), ((31, t0), 1), ((40, t1), 2)]
    let r := refineTransportCounted Prod.snd Prod.snd [t0, t1] [t0, t1] cells leftQ rightQ
    r.1.isSome = true ∧ r.2 = 60 := by
  decide

/-- Stage A Regression 3: first row split fails (left mass 2 vs cell mass 1) -> `(none, 2)`. -/
theorem reg_refine_row_fail_prefix :
    let t0 : JointType := (true, 0)
    let cells : CoarseCells := [((t0, t0), 1)]
    let leftQ : List ((ℕ × JointType) × ℕ) := [((0, t0), 2)]
    let rightQ : List ((ℕ × JointType) × ℕ) := [((1, t0), 1)]
    refineTransportCounted Prod.snd Prod.snd [t0] [t0] cells leftQ rightQ = (none, 2) := by
  rfl

end StageARegressions

#print axioms filterCounted_fst
#print axioms filterCounted_snd
#print axioms optFlatMapCounted_fst
#print axioms optFlatMapCounted_snd_some
#print axioms optFlatMapCounted_snd_some_const
#print axioms optFlatMapCounted_snd_none
#print axioms splitLeftForRowCounted_fst
#print axioms splitLeftForRowCounted_snd
#print axioms splitRightForColCounted_fst
#print axioms splitRightForColCounted_snd
#print axioms refineTransportCounted_fst
#print axioms refineTransportCounted_snd_some
#print axioms reg_refine_pow_2_80
#print axioms reg_refine_all_ones_2x2
#print axioms reg_refine_row_fail_prefix

section StageBMergePatterns

/-- Counted `addPattern`: returns `(updatedQueue, patternProbes)` where each
visited existing pattern `p'` contributes `1` to `patternProbes` (for testing `p = p'`).
Preserves exact behavior on `k = 0` (scans existing queue before dropping on `[]`). -/
def addPatternCounted {N : ℕ} (p : Fin N → ℕ) (k : ℕ) : PatternQueue N → PatternQueue N × ℕ
  | [] => (if k = 0 then [] else [(p, k)], 0)
  | (p', m) :: rest =>
    if p = p' then ((p', m + k) :: rest, 1)
    else
      let r := addPatternCounted p k rest
      ((p', m) :: r.1, r.2 + 1)

/-- Counted `mergePatterns` in the exact `foldr` order of `mergePatterns`. -/
def mergePatternsCounted {N : ℕ} : PatternQueue N → PatternQueue N × ℕ
  | [] => ([], 0)
  | pk :: rest =>
    let r := mergePatternsCounted rest
    let a := addPatternCounted pk.1 pk.2 r.1
    (a.1, r.2 + a.2)

theorem addPatternCounted_fst {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) :
    (addPatternCounted p k acc).1 = addPattern p k acc := by
  induction acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPatternCounted addPattern
    split_ifs <;> simp [ih]

theorem addPatternCounted_snd_le {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) :
    (addPatternCounted p k acc).2 ≤ acc.length := by
  induction acc with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPatternCounted
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega

theorem addPatternCounted_length_le {N : ℕ} (p : Fin N → ℕ) (k : ℕ) (acc : PatternQueue N) :
    (addPatternCounted p k acc).1.length ≤ acc.length + 1 := by
  induction acc with
  | nil =>
    unfold addPatternCounted
    split_ifs <;> simp
  | cons hd tl ih =>
    rcases hd with ⟨p', m⟩
    unfold addPatternCounted
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega

/-- Exact ordered erasure of `mergePatternsCounted` to `mergePatterns`. -/
theorem mergePatternsCounted_fst {N : ℕ} (qs : PatternQueue N) :
    (mergePatternsCounted qs).1 = mergePatterns qs := by
  induction qs with
  | nil => rfl
  | cons pk rest ih =>
    simp only [mergePatternsCounted, mergePatterns, List.foldr_cons]
    rw [addPatternCounted_fst, ih]
    rfl

theorem mergePatternsCounted_length_le {N : ℕ} (qs : PatternQueue N) :
    (mergePatternsCounted qs).1.length ≤ qs.length := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons pk rest ih =>
    simp only [mergePatternsCounted, List.length_cons]
    have h1 := addPatternCounted_length_le pk.1 pk.2 (mergePatternsCounted rest).1
    omega

/-- Quadratic triangular upper bound: `P_merge ≤ Nat.choose qs.length 2`. -/
theorem mergePatternsCounted_snd_le_choose {N : ℕ} (qs : PatternQueue N) :
    (mergePatternsCounted qs).2 ≤ Nat.choose qs.length 2 := by
  induction qs with
  | nil => exact Nat.le_refl 0
  | cons pk rest ih =>
    simp only [mergePatternsCounted, List.length_cons]
    have h1 := addPatternCounted_snd_le pk.1 pk.2 (mergePatternsCounted rest).1
    have h2 := mergePatternsCounted_length_le rest
    have hch : Nat.choose (rest.length + 1) 2 = Nat.choose rest.length 2 + rest.length := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    omega

end StageBMergePatterns

section StageBRegressions

private def patConst (c : ℕ) : Fin 2 → ℕ := fun _ => c

/-- Stage B Regression 1: empty input -> `0` probes. -/
theorem reg_merge_empty :
    (mergePatternsCounted ([] : PatternQueue 2)).2 = 0 := rfl

/-- Stage B Regression 2: 4 distinct positive-multiplicity patterns -> `6` probes (`C(4,2)`). -/
theorem reg_merge_four_distinct :
    let qs : PatternQueue 2 :=
      [(patConst 1, 1), (patConst 2, 1), (patConst 3, 1), (patConst 4, 1)]
    (mergePatternsCounted qs).2 = 6 := by
  decide

/-- Stage B Regression 3: 4 identical positive-multiplicity patterns -> `3` probes. -/
theorem reg_merge_four_same :
    let qs : PatternQueue 2 :=
      [(patConst 1, 1), (patConst 1, 2), (patConst 1, 3), (patConst 1, 4)]
    (mergePatternsCounted qs).2 = 3 := by
  decide

/-- Stage B Regression 4: zero-multiplicity miss scans the entire existing queue before dropping. -/
theorem reg_merge_zero_miss :
    let acc : PatternQueue 2 := [(patConst 1, 1), (patConst 2, 1)]
    (addPatternCounted (patConst 0) 0 acc).2 = 2 ∧
      (addPatternCounted (patConst 0) 0 acc).1.length = 2 ∧
      (mergePatternsCounted ((patConst 0, 0) :: acc)).2 = 3 := by
  decide

end StageBRegressions

#print axioms addPatternCounted_fst
#print axioms addPatternCounted_snd_le
#print axioms addPatternCounted_length_le
#print axioms mergePatternsCounted_fst
#print axioms mergePatternsCounted_length_le
#print axioms mergePatternsCounted_snd_le_choose
#print axioms reg_merge_empty
#print axioms reg_merge_four_distinct
#print axioms reg_merge_four_same
#print axioms reg_merge_zero_miss

section StageCWholeTreeReplay

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetCertificate

/-- Replay filter-visit and pattern-probe counters accumulated outside `Option`. -/
structure ReplayStats where
  filterVisits : ℕ := 0
  patternProbes : ℕ := 0
  deriving Repr, DecidableEq

instance : Zero ReplayStats := ⟨{}⟩
instance : Add ReplayStats := ⟨fun a b => {
  filterVisits := a.filterVisits + b.filterVisits
  patternProbes := a.patternProbes + b.patternProbes }⟩

/-- Single-pass `optMap` carrying `ReplayStats` outside `Option`, preserving
partial-prefix work on failure (`none`). -/
def optMapMeasured {α β : Type*} (f : α → Option β × ReplayStats) :
    List α → Option (List β) × ReplayStats
  | [] => (some [], 0)
  | x :: xs =>
    match f x with
    | (none, st1) => (none, st1)
    | (some y, st1) =>
      match optMapMeasured f xs with
      | (none, st2) => (none, st1 + st2)
      | (some ys, st2) => (some (y :: ys), st1 + st2)

theorem optMapMeasured_fst {α β : Type*} (f : α → Option β × ReplayStats)
    (g : α → Option β) (hfg : ∀ x, (f x).1 = g x) (xs : List α) :
    (optMapMeasured f xs).1 = optMap g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold optMapMeasured optMap
    have hx := hfg x
    cases hfx : f x with
    | mk oy st1 =>
      rw [hfx] at hx
      dsimp only at hx
      rw [← hx]
      cases oy with
      | none => rfl
      | some y =>
        dsimp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        cases hrest : optMapMeasured f xs with
        | mk oys st2 =>
          rw [hrest] at ih
          dsimp only at ih
          rw [← ih]
          cases oys <;> rfl

/-- Single-pass measured replay of a `HistSource`, returning both the original
`Option (PatternQueue N × ℕ)` payload and `ReplayStats` (preserved even on `none`). -/
def replaySourceMeasured {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) :
    HistSource N → Option (PatternQueue N × ℕ) × ReplayStats
  | .seed v dist =>
    let merged := mergePatternsCounted (dist.map fun jk => (fun x => if x = v then jk.1 else 0, jk.2))
    (some (merged.1, 0), { patternProbes := merged.2 })
  | .join left right rowKeys colKeys cells =>
    match replaySourceMeasured R s left with
    | (none, stL) => (none, stL)
    | (some (lQ, rawSegsL), stL) =>
      match replaySourceMeasured R s right with
      | (none, stR) => (none, stL + stR)
      | (some (rQ, rawSegsR), stR) =>
        match refineTransportCounted
            (patternJointType R s left.rootVertex)
            (patternJointType R s right.rootVertex)
            rowKeys colKeys cells lQ rQ with
        | (none, vW) => (none, stL + stR + { filterVisits := vW })
        | (some W, vW) =>
          let merged := mergePatternsCounted (W.map fun t => (fun x => t.1.1 x + t.1.2 x, t.2))
          (some (merged.1, W.length + rawSegsL + rawSegsR),
            stL + stR + { filterVisits := vW, patternProbes := merged.2 })

/-- Exact erasure of `replaySourceMeasured` to `replaySourceCounted`. -/
theorem replaySourceMeasured_fst {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ)
    (src : HistSource N) :
    (replaySourceMeasured R s src).1 = replaySourceCounted R s src := by
  induction src with
  | seed v dist =>
    simp only [replaySourceMeasured, replaySourceCounted, mergePatternsCounted_fst]
  | join left right rowKeys colKeys cells ihl ihr =>
    unfold replaySourceMeasured replaySourceCounted
    rw [← ihl, ← ihr]
    cases replaySourceMeasured R s left with
    | mk oL stL =>
      cases oL with
      | none => rfl
      | some lRes =>
        dsimp only [Option.bind_eq_bind, Option.bind_some]
        cases replaySourceMeasured R s right with
        | mk oR stR =>
          cases oR with
          | none => rfl
          | some rRes =>
            dsimp only [Option.bind_eq_bind, Option.bind_some]
            have href := refineTransportCounted_fst
              (patternJointType R s left.rootVertex)
              (patternJointType R s right.rootVertex)
              rowKeys colKeys cells lRes.1 rRes.1
            cases hr : refineTransportCounted
                (patternJointType R s left.rootVertex)
                (patternJointType R s right.rootVertex)
                rowKeys colKeys cells lRes.1 rRes.1 with
            | mk oW vW =>
              rw [hr] at href
              dsimp only at href
              rw [← href]
              cases oW with
              | none => rfl
              | some W =>
                simp only [Option.bind_some, Option.pure_def, mergePatternsCounted_fst]

/-- Single-pass measured root-branch replay, explicitly counting the root-branch
active-row `List.filter` visits (`filterCounted`). -/
def replayBranchEntryMeasured {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (ut : Fin N × List (SourcedHist N)) :
    Option (PatternQueue N × HistSource N × ℕ) × ReplayStats :=
  match ut.2.find? (fun sh => histActiveBudgetOk T sh.hist) with
  | none => (none, 0)
  | some sh =>
    match replaySourceMeasured R s sh.source with
    | (none, stQ) => (none, stQ)
    | (some (q, rawSegs), stQ) =>
      let active := filterCounted (fun pk => decide (0 < pk.1 ut.1)) q
      (some (active.1, sh.source, rawSegs), stQ + { filterVisits := active.2 })

/-- Exact erasure of `replayBranchEntryMeasured` to `replayBranchEntryCounted`. -/
theorem replayBranchEntryMeasured_fst {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (ut : Fin N × List (SourcedHist N)) :
    (replayBranchEntryMeasured R s T ut).1 = replayBranchEntryCounted R s T ut := by
  unfold replayBranchEntryMeasured replayBranchEntryCounted
  cases ut.2.find? (fun sh => histActiveBudgetOk T sh.hist) with
  | none => rfl
  | some sh =>
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rw [← replaySourceMeasured_fst R s sh.source]
    cases replaySourceMeasured R s sh.source with
    | mk oQ stQ =>
      cases oQ with
      | none => rfl
      | some qr =>
        simp only [Option.bind_some, Option.pure_def, filterCounted_fst]

/-- Single-pass measured root certificate assembly, counting all branch replays,
root active-row filters, and the final `mergePatternsCounted allActive`. -/
def assembleCertFromTablesMeasured {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (branchTables : List (Fin N × List (SourcedHist N))) :
    Option (Certificate (Fin N) × List (HistSource N) × ℕ) × ReplayStats :=
  match optMapMeasured (replayBranchEntryMeasured R s T) branchTables with
  | (none, stB) => (none, stB)
  | (some branchRes, stB) =>
    let allActive := branchRes.flatMap Prod.fst
    let selectedSources := branchRes.map fun x => x.2.1
    let totalRawSegs := (branchRes.map fun x => x.2.2).sum
    let merged := mergePatternsCounted allActive
    let finalQ := merged.1
    (some (⟨finalQ.length, fun i => (finalQ.get i).1, fun i => (finalQ.get i).2⟩,
      selectedSources, totalRawSegs),
      stB + { patternProbes := merged.2 })

/-- Exact erasure of `assembleCertFromTablesMeasured` to `assembleCertFromTablesCounted`. -/
theorem assembleCertFromTablesMeasured_fst {N : ℕ} (R : RootedTree (Fin N)) (s : Fin N → ℚ) (T : ℚ)
    (branchTables : List (Fin N × List (SourcedHist N))) :
    (assembleCertFromTablesMeasured R s T branchTables).1 =
      assembleCertFromTablesCounted R s T branchTables := by
  unfold assembleCertFromTablesMeasured assembleCertFromTablesCounted
  have hmap := optMapMeasured_fst (replayBranchEntryMeasured R s T)
    (replayBranchEntryCounted R s T) (replayBranchEntryMeasured_fst R s T) branchTables
  cases hm : optMapMeasured (replayBranchEntryMeasured R s T) branchTables with
  | mk oB stB =>
    rw [hm] at hmap
    dsimp only at hmap
    rw [← hmap]
    cases oB with
    | none => rfl
    | some branchRes =>
      dsimp only
      have hq := mergePatternsCounted_fst (branchRes.flatMap Prod.fst)
      revert hq
      generalize (mergePatternsCounted (branchRes.flatMap Prod.fst)).1 = q
      rintro rfl
      rfl

end StageCWholeTreeReplay

#print axioms optMapMeasured_fst
#print axioms replaySourceMeasured_fst
#print axioms replayBranchEntryMeasured_fst
#print axioms assembleCertFromTablesMeasured_fst

end Round23
end UAVProof.TreeBudgetOrbitPrototype
