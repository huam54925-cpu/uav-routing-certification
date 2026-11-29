import TreeBudgetHistJoinExec

/-!
# Package C (Issue #26) — W1/W2 Multiplicity-Preserving `zipMass` & Coarse-to-Fine Transport Refinement

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetHistJoinExec`.

Contents:
1. `zipMassAux` / `zipMass`: synchronous multiplicity-preserving splitting of two positive-mass
   queues, with termination by fuel `xs.length + ys.length`.
2. Universal soundness, completeness, marginal preservation, positivity, support inclusion, and
   the multiplicity-independent `≤ xs.length + ys.length - 1` segment bound.
3. Coarse-to-fine transport table refinement `refineTransport`: lifts any coarse transport table
   `M` (encoded as positive cells `List ((JointType × JointType) × ℕ)`) to a fine pattern
   transport table `W : List ((α × β) × ℕ)` for *arbitrary* same-key pattern representatives
   `leftQ`, `rightQ`, preserving left/right pattern marginals and every coarse cell mass.
4. Regressions:
   - single cell with multiplicity `2^80` produces 1 segment of mass `2^80`;
   - `2 × 2` all-ones table splitting a single coarse type block across two positive cells.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

section ZipMassCore

/-- Total multiplicity mass of a weighted list. -/
def massSum {α : Type*} (xs : List (α × ℕ)) : ℕ :=
  (xs.map Prod.snd).sum

/-- Total multiplicity mass assigned to a specific element `a`. -/
def massOf {α : Type*} [DecidableEq α] (xs : List (α × ℕ)) (a : α) : ℕ :=
  ((xs.filter fun p => decide (p.1 = a)).map Prod.snd).sum

/-- Fuel-bounded synchronous mass-splitting kernel. -/
def zipMassAux {α β : Type*} :
    ℕ → List (α × ℕ) → List (β × ℕ) → Option (List ((α × β) × ℕ))
  | _, [], [] => some []
  | fuel + 1, (x, a) :: xs, (y, b) :: ys => do
    if a = 0 ∨ b = 0 then none else
      let k := min a b
      let left := if a = k then xs else (x, a - k) :: xs
      let right := if b = k then ys else (y, b - k) :: ys
      let tail ← zipMassAux fuel left right
      return ((x, y), k) :: tail
  | _, _, _ => none

/-- Synchronous mass-splitting of two positive-multiplicity queues. -/
def zipMass {α β : Type*} (xs : List (α × ℕ)) (ys : List (β × ℕ)) :
    Option (List ((α × β) × ℕ)) :=
  zipMassAux (xs.length + ys.length) xs ys

@[simp] theorem massSum_nil {α : Type*} : massSum ([] : List (α × ℕ)) = 0 := rfl

@[simp] theorem massSum_cons {α : Type*} (x : α) (a : ℕ) (xs : List (α × ℕ)) :
    massSum ((x, a) :: xs) = a + massSum xs := rfl

theorem massSum_append {α : Type*} (xs ys : List (α × ℕ)) :
    massSum (xs ++ ys) = massSum xs + massSum ys := by
  simp [massSum, List.map_append, List.sum_append]

@[simp] theorem massOf_nil {α : Type*} [DecidableEq α] (a : α) :
    massOf ([] : List (α × ℕ)) a = 0 := rfl

theorem massOf_cons {α : Type*} [DecidableEq α] (x : α) (k : ℕ) (xs : List (α × ℕ)) (a : α) :
    massOf ((x, k) :: xs) a = (if x = a then k else 0) + massOf xs a := by
  unfold massOf
  by_cases h : x = a
  · simp [h]
  · simp [h]

theorem massOf_append {α : Type*} [DecidableEq α] (xs ys : List (α × ℕ)) (a : α) :
    massOf (xs ++ ys) a = massOf xs a + massOf ys a := by
  simp [massOf, List.filter_append, List.map_append, List.sum_append]

theorem massSum_eq_zero_iff_nil {α : Type*} {xs : List (α × ℕ)}
    (hpos : ∀ p ∈ xs, 0 < p.2) : massSum xs = 0 ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons hd tl =>
    have hhd : 0 < hd.2 := hpos hd (List.mem_cons_self ..)
    simp only [massSum, List.map_cons, List.sum_cons, reduceCtorEq, iff_false]
    omega

/-- Completeness of `zipMassAux`: succeeds whenever fuel ≥ `xs.length + ys.length`,
all multiplicities are positive, and total masses match. -/
theorem zipMassAux_isSome {α β : Type*} :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)),
      xs.length + ys.length ≤ fuel →
      (∀ p ∈ xs, 0 < p.2) →
      (∀ q ∈ ys, 0 < q.2) →
      massSum xs = massSum ys →
      ∃ out, zipMassAux fuel xs ys = some out
  | fuel, [], [], _, _, _, _ => ⟨[], by cases fuel <;> rfl⟩
  | 0, _ :: _, _, hfuel, _, _, _ => by simp at hfuel
  | 0, [], _ :: _, hfuel, _, _, _ => by simp at hfuel
  | _ + 1, [], (y, b) :: ys, _, _, hposY, hsum => by
    have hb : 0 < b := hposY (y, b) (List.mem_cons_self ..)
    simp [massSum] at hsum
    omega
  | _ + 1, (x, a) :: xs, [], _, hposX, _, hsum => by
    have ha : 0 < a := hposX (x, a) (List.mem_cons_self ..)
    simp [massSum] at hsum
    omega
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, hfuel, hposX, hposY, hsum => by
    have ha : 0 < a := hposX (x, a) (List.mem_cons_self ..)
    have hb : 0 < b := hposY (y, b) (List.mem_cons_self ..)
    have hne : ¬ (a = 0 ∨ b = 0) := by omega
    let k := min a b
    let left := if a = k then xs else (x, a - k) :: xs
    let right := if b = k then ys else (y, b - k) :: ys
    have hlen : left.length + right.length ≤ fuel := by
      dsimp only [left, right, k]
      by_cases hab : a ≤ b
      · have hmin : min a b = a := min_eq_left hab
        simp only [hmin, ↓reduceIte]
        split_ifs <;> simp at hfuel ⊢ <;> omega
      · have hmin : min a b = b := min_eq_right (Nat.le_of_not_ge hab)
        simp only [hmin, ↓reduceIte]
        split_ifs <;> simp at hfuel ⊢ <;> omega
    have hposL : ∀ p ∈ left, 0 < p.2 := by
      dsimp only [left, k]
      split_ifs with h
      · intro p hp; exact hposX p (List.mem_cons_of_mem _ hp)
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only; omega
        · exact hposX p (List.mem_cons_of_mem _ hp')
    have hposR : ∀ q ∈ right, 0 < q.2 := by
      dsimp only [right, k]
      split_ifs with h
      · intro q hq; exact hposY q (List.mem_cons_of_mem _ hq)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · dsimp only; omega
        · exact hposY q (List.mem_cons_of_mem _ hq')
    have hsumLR : massSum left = massSum right := by
      dsimp only [left, right, k]
      simp only [massSum_cons] at hsum
      by_cases h1 : a = min a b
      · rw [if_pos h1]
        by_cases h2 : b = min a b
        · rw [if_pos h2]; omega
        · rw [if_neg h2, massSum_cons]; omega
      · rw [if_neg h1, massSum_cons]
        by_cases h2 : b = min a b
        · rw [if_pos h2]; omega
        · rw [if_neg h2, massSum_cons]; omega
    obtain ⟨tail, htail⟩ := zipMassAux_isSome fuel left right hlen hposL hposR hsumLR
    refine ⟨((x, y), k) :: tail, ?_⟩
    unfold zipMassAux
    simp only [hne, ↓reduceIte, Option.bind_eq_bind, Option.pure_def]
    change (zipMassAux fuel left right).bind (fun tail => some (((x, y), k) :: tail)) = _
    rw [htail]
    rfl

theorem zipMass_isSome {α β : Type*} (xs : List (α × ℕ)) (ys : List (β × ℕ))
    (hposX : ∀ p ∈ xs, 0 < p.2) (hposY : ∀ q ∈ ys, 0 < q.2)
    (hsum : massSum xs = massSum ys) :
    ∃ out, zipMass xs ys = some out :=
  zipMassAux_isSome (xs.length + ys.length) xs ys (le_refl _) hposX hposY hsum

/-- Every segment emitted by `zipMassAux` has strictly positive multiplicity. -/
theorem zipMassAux_pos {α β : Type*} :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out → ∀ t ∈ out, 0 < t.2
  | _, [], [], out, h => by
    simp [zipMassAux] at h
    subst h
    intro _ hm; cases hm
  | 0, _ :: _, _, _, h => by simp [zipMassAux] at h
  | 0, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · dsimp only; omega
      · exact zipMassAux_pos fuel _ _ tail htail t ht'

/-- Every pair `(x, y)` emitted by `zipMassAux` comes from `xs` and `ys`. -/
theorem zipMassAux_mem_support {α β : Type*} :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out →
      ∀ t ∈ out, t.1.1 ∈ xs.map Prod.fst ∧ t.1.2 ∈ ys.map Prod.fst
  | _, [], [], out, h => by
    simp [zipMassAux] at h; subst h; intro _ hm; cases hm
  | 0, _ :: _, _, _, h => by simp [zipMassAux] at h
  | 0, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
      · have ih := zipMassAux_mem_support fuel _ _ tail htail t ht'
        constructor
        · have h1 := ih.1
          split_ifs at h1
          · exact List.mem_cons_of_mem x h1
          · exact h1
        · have h2 := ih.2
          split_ifs at h2
          · exact List.mem_cons_of_mem y h2
          · exact h2

/-- Left marginal preservation of `zipMassAux`. -/
theorem zipMassAux_left_marginal {α β : Type*} [DecidableEq α] :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out →
      ∀ u : α, massOf (out.map fun t => (t.1.1, t.2)) u = massOf xs u
  | _, [], [], out, h, u => by
    simp [zipMassAux] at h; subst h; rfl
  | 0, _ :: _, _, _, h, _ => by simp [zipMassAux] at h
  | 0, [], _ :: _, _, h, _ => by simp [zipMassAux] at h
  | _ + 1, [], _ :: _, _, h, _ => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h, _ => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h, u => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      have ih := zipMassAux_left_marginal fuel _ _ tail htail u
      simp only [List.map_cons, massOf_cons]
      rw [ih]
      by_cases hmin : a = min a b
      · rw [if_pos hmin]
        by_cases hxu : x = u
        · simp [hxu]; omega
        · simp [hxu]
      · rw [if_neg hmin, massOf_cons]
        by_cases hxu : x = u
        · simp [hxu]; omega
        · simp [hxu]

/-- Right marginal preservation of `zipMassAux`. -/
theorem zipMassAux_right_marginal {α β : Type*} [DecidableEq β] :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out →
      ∀ v : β, massOf (out.map fun t => (t.1.2, t.2)) v = massOf ys v
  | _, [], [], out, h, v => by
    simp [zipMassAux] at h; subst h; rfl
  | 0, _ :: _, _, _, h, _ => by simp [zipMassAux] at h
  | 0, [], _ :: _, _, h, _ => by simp [zipMassAux] at h
  | _ + 1, [], _ :: _, _, h, _ => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h, _ => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h, v => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      have ih := zipMassAux_right_marginal fuel _ _ tail htail v
      simp only [List.map_cons, massOf_cons]
      rw [ih]
      by_cases hmin : b = min a b
      · rw [if_pos hmin]
        by_cases hyv : y = v
        · simp [hyv]; omega
        · simp [hyv]
      · rw [if_neg hmin, massOf_cons]
        by_cases hyv : y = v
        · simp [hyv]; omega
        · simp [hyv]

/-- Total mass preservation of `zipMassAux`. -/
theorem zipMassAux_massSum {α β : Type*} :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out →
      massSum out = massSum xs ∧ massSum out = massSum ys
  | _, [], [], out, h => by simp [zipMassAux] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, _ :: _, _, _, h => by simp [zipMassAux] at h
  | 0, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, [], _ :: _, _, h => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      obtain ⟨ih1, ih2⟩ := zipMassAux_massSum fuel _ _ tail htail
      simp only [massSum_cons] at ih1 ih2 ⊢
      by_cases h1 : a = min a b
      · rw [if_pos h1] at ih1
        by_cases h2 : b = min a b
        · rw [if_pos h2] at ih2; omega
        · rw [if_neg h2, massSum_cons] at ih2; omega
      · rw [if_neg h1, massSum_cons] at ih1
        by_cases h2 : b = min a b
        · rw [if_pos h2] at ih2; omega
        · rw [if_neg h2, massSum_cons] at ih2; omega

/-- Segment-count upper bound: for non-empty inputs, `zipMassAux` emits at most
`xs.length + ys.length - 1` segments, independent of multiplicity magnitude. -/
theorem zipMassAux_length_le {α β : Type*} :
    ∀ (fuel : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) (out : List ((α × β) × ℕ)),
      zipMassAux fuel xs ys = some out →
      xs ≠ [] →
      out.length ≤ xs.length + ys.length - 1
  | _, [], [], _, _, hne => (hne rfl).elim
  | 0, _ :: _, _, _, h, _ => by simp [zipMassAux] at h
  | _ + 1, _ :: _, [], _, h, _ => by simp [zipMassAux] at h
  | fuel + 1, (x, a) :: xs, (y, b) :: ys, out, h, _ => by
    unfold zipMassAux at h
    by_cases h0 : a = 0 ∨ b = 0
    · simp [h0] at h
    · simp only [h0, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      rcases h with ⟨tail, htail, rfl⟩
      let k := min a b
      let left := if a = k then xs else (x, a - k) :: xs
      let right := if b = k then ys else (y, b - k) :: ys
      have htail' : zipMassAux fuel left right = some tail := htail
      by_cases hL : left = []
      · have hR : right = [] := by
          cases hright : right with
          | nil => rfl
          | cons hd tl =>
            rw [hL, hright] at htail'
            cases fuel <;> simp [zipMassAux] at htail'
        rw [hL, hR] at htail'
        have htnil : tail = [] := by
          cases fuel <;> simp [zipMassAux] at htail' <;> exact htail'
        subst htnil
        simp; omega
      · have ih := zipMassAux_length_le fuel left right tail htail hL
        have hdrop : left.length + right.length ≤ xs.length + ys.length + 1 := by
          dsimp only [left, right, k]
          by_cases hab : a ≤ b
          · have hmin : min a b = a := min_eq_left hab
            rw [if_pos hmin.symm]
            by_cases hb : b = min a b
            · rw [if_pos hb]; omega
            · rw [if_neg hb]; simp; omega
          · have hmin : min a b = b := min_eq_right (Nat.le_of_not_ge hab)
            rw [if_pos hmin.symm]
            by_cases ha : a = min a b
            · rw [if_pos ha]; omega
            · rw [if_neg ha]; simp; omega
        simp only [List.length_cons] at ih ⊢
        omega

end ZipMassCore

section CoarseToFineRefinement

/-- Positive-cell representation of a coarse transport table: list of `((a, b), M_{ab})`. -/
abbrev CoarseCells := List ((JointType × JointType) × ℕ)

/-- Convert a raw `List (List ℕ)` transport matrix along explicit `(rowKeys, colKeys)` axes
into positive-multiplicity coarse cells `((a, b), m)` (skipping zero cells). -/
def tableToCoarseCells (rowKeys colKeys : List JointType) (M : List (List ℕ)) : CoarseCells :=
  (rowKeys.zip M).flatMap fun (a, row) =>
    (colKeys.zip row).filterMap fun (b, k) =>
      if k = 0 then none else some ((a, b), k)

/-- Total coarse mass in row `a`. -/
def coarseRowMass (cells : CoarseCells) (a : JointType) : ℕ :=
  massOf (cells.map fun t => (t.1.1, t.2)) a

/-- Total coarse mass in column `b`. -/
def coarseColMass (cells : CoarseCells) (b : JointType) : ℕ :=
  massOf (cells.map fun t => (t.1.2, t.2)) b

/-- For a fixed coarse key `a`, split left patterns with projection `a` across the positive
coarse cells in row `a`. -/
def splitLeftForRow {α : Type*} (projL : α → JointType) (leftQ : List (α × ℕ))
    (cells : CoarseCells) (a : JointType) : Option (List ((α × JointType) × ℕ)) :=
  let lA := leftQ.filter fun p => decide (projL p.1 = a)
  let cA := (cells.filter fun t => decide (t.1.1 = a)).map fun t => (t.1.2, t.2)
  zipMass lA cA

/-- For a fixed coarse key `b`, split right patterns with projection `b` across the positive
coarse cells in column `b`. -/
def splitRightForCol {β : Type*} (projR : β → JointType) (rightQ : List (β × ℕ))
    (cells : CoarseCells) (b : JointType) : Option (List ((JointType × β) × ℕ)) :=
  let cB := (cells.filter fun t => decide (t.1.2 = b)).map fun t => (t.1.1, t.2)
  let rB := rightQ.filter fun q => decide (projR q.1 = b)
  zipMass cB rB

/-- Monadic `flatMap` over `Option (List _)`. -/
def optFlatMap {α β : Type*} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let h ← f x
    let t ← optFlatMap f xs
    return h ++ t

/-- Coarse-to-fine transport refinement:
given arbitrary positive-multiplicity pattern queues `leftQ` (with projection `projL`) and
`rightQ` (with projection `projR`), and a positive-cell coarse transport table `cells` whose
row/column keys are `rowKeys`/`colKeys` (`Nodup`), construct a fine pattern transport table
`W : List ((α × β) × ℕ)` matching both pattern marginals and every coarse cell. -/
def refineTransport {α β : Type} (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ)) :
    Option (List ((α × β) × ℕ)) := do
  let leftSlices ← optFlatMap (fun a => do
    let sA ← splitLeftForRow projL leftQ cells a
    return sA.map fun x => ((a, x.1.2), (x.1.1, x.2))) rowKeys
  let rightSlices ← optFlatMap (fun b => do
    let sB ← splitRightForCol projR rightQ cells b
    return sB.map fun x => ((x.1.1, b), (x.1.2, x.2))) colKeys
  optFlatMap (fun c =>
    let lAB := (leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
    let rAB := (rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
    zipMass lAB rAB) cells

theorem optFlatMap_eq_some_iff {α β : Type*} (f : α → Option (List β)) (xs : List α) :
    (∃ out, optFlatMap f xs = some out) ↔ ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs with
  | nil => simp [optFlatMap]
  | cons x rest ih =>
    unfold optFlatMap
    constructor
    · rintro ⟨out, hout⟩ z hz
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hout
      rcases hout with ⟨hx, hfx, ht, hft, _⟩
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨hx, hfx⟩
      · exact (ih.mp ⟨ht, hft⟩) z hz'
    · intro hall
      obtain ⟨hx, hfx⟩ := hall x (List.mem_cons_self ..)
      obtain ⟨ht, hft⟩ := ih.mpr (fun z hz => hall z (List.mem_cons_of_mem x hz))
      exact ⟨hx ++ ht, by simp [hfx, hft]⟩

theorem mem_of_optFlatMap {α β : Type*} {f : α → Option (List β)} {xs : List α} {out : List β}
    (h : optFlatMap f xs = some out) {y : β} (hy : y ∈ out) :
    ∃ x ∈ xs, ∃ ys, f x = some ys ∧ y ∈ ys := by
  induction xs generalizing out with
  | nil => simp [optFlatMap] at h; subst h; cases hy
  | cons x rest ih =>
    unfold optFlatMap at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨hx, hfx, ht, hft, rfl⟩
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact ⟨x, List.mem_cons_self .., hx, hfx, hy1⟩
    · obtain ⟨z, hz, ys, hfz, hyz⟩ := ih hft hy2
      exact ⟨z, List.mem_cons_of_mem x hz, ys, hfz, hyz⟩

theorem massOf_optFlatMap {α β γ : Type*} [DecidableEq γ]
    (f : α → Option (List (β × ℕ))) (g : β → γ) :
    ∀ (xs : List α) (out : List (β × ℕ)),
      optFlatMap f xs = some out →
      ∀ c : γ, massOf (out.map fun t => (g t.1, t.2)) c =
        (xs.map fun x => (f x).elim 0 fun ys => massOf (ys.map fun t => (g t.1, t.2)) c).sum
  | [], out, h, c => by simp [optFlatMap] at h; subst h; rfl
  | x :: rest, out, h, c => by
    unfold optFlatMap at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨hx, hfx, ht, hft, rfl⟩
    rw [List.map_append, massOf_append, massOf_optFlatMap f g rest ht hft c]
    simp [hfx]

theorem massSum_filter_eq_massOf_map {α γ : Type*} [DecidableEq γ]
    (xs : List (α × ℕ)) (proj : α → γ) (c : γ) :
    massSum (xs.filter fun p => decide (proj p.1 = c)) =
      massOf (xs.map fun p => (proj p.1, p.2)) c := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, k⟩
    simp only [List.filter_cons, List.map_cons, massOf_cons]
    by_cases h : proj x = c
    · simp [h, ih]
    · simp [h, ih]

theorem massOf_filter_eq_if {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (xs : List (α × ℕ)) (proj : α → γ) (c : γ) (x : α) :
    massOf (xs.filter fun p => decide (proj p.1 = c)) x =
      if proj x = c then massOf xs x else 0 := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨y, k⟩
    simp only [List.filter_cons]
    by_cases hy : proj y = c
    · simp only [hy, decide_true, ↓reduceIte, massOf_cons, ih]
      by_cases hyx : y = x
      · subst hyx; simp [hy]
      · simp [hyx]
    · simp only [hy, decide_false, Bool.false_eq_true, ↓reduceIte, ih, massOf_cons]
      by_cases hyx : y = x
      · subst hyx; simp [hy]
      · simp [hyx]

theorem sum_map_ite_eq {γ : Type*} [DecidableEq γ] (ks : List γ) (hnodup : ks.Nodup)
    (c : γ) (hc : c ∈ ks) (v : ℕ) :
    (ks.map fun k => if c = k then v else 0).sum = v := by
  induction ks with
  | nil => cases hc
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hc with rfl | htl
    · have h0 : ∀ k ∈ tl, (if c = k then v else 0) = 0 := by
        intro k hk
        have hne : c ≠ k := fun h => hnodup.1 (h ▸ hk)
        simp [hne]
      have hsum0 : (tl.map fun k => if c = k then v else 0).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro n hn
        rcases List.mem_map.mp hn with ⟨k, hk, rfl⟩
        exact h0 k hk
      simp [hsum0]
    · have hne : c ≠ hd := fun h => hnodup.1 (h ▸ htl)
      simp [hne, ih hnodup.2 htl]

theorem sum_map_ite_eq_zero {γ : Type*} [DecidableEq γ] (ks : List γ)
    (c : γ) (hc : c ∉ ks) (v : ℕ) :
    (ks.map fun k => if c = k then v else 0).sum = 0 := by
  rw [List.sum_eq_zero_iff]
  intro n hn
  rcases List.mem_map.mp hn with ⟨k, hk, rfl⟩
  have hne : c ≠ k := fun h => hc (h ▸ hk)
  simp [hne]

theorem optFlatMap_map {α β γ : Type} (f : α → Option (List β)) (g : β → γ)
    (xs : List α) (out : List β) (h : optFlatMap f xs = some out) :
    optFlatMap (fun x => (f x).map (List.map g)) xs = some (out.map g) := by
  induction xs generalizing out with
  | nil => simp [optFlatMap] at h; subst h; rfl
  | cons x rest ih =>
    unfold optFlatMap at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h ⊢
    rcases h with ⟨hx, hfx, ht, hft, rfl⟩
    exact ⟨hx.map g, by rw [hfx]; rfl, ht.map g, ih ht hft, by rw [List.map_append]⟩

theorem massOf_map_pair_fst {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (l : List ((γ × β) × ℕ)) :
    massOf (l.map fun x => ((a, x.1.2), x.2)) (a, b) =
      massOf (l.map fun x => (x.1.2, x.2)) b := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, massOf_cons, Prod.mk.injEq, true_and, ih]

theorem massOf_map_pair_fst_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    {a a' : α} (hne : a' ≠ a) (b : β) (l : List ((γ × β) × ℕ)) :
    massOf (l.map fun x => ((a', x.1.2), x.2)) (a, b) = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [massOf_cons, hne, ih]

theorem massOf_filter_fst_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (cells : List ((α × β) × ℕ)) :
    massOf ((cells.filter fun t => decide (t.1.1 = a)).map fun t => (t.1.2, t.2)) b =
      massOf cells (a, b) := by
  induction cells with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, b0⟩, k0⟩
    simp only [List.filter_cons, massOf_cons, Prod.mk.injEq]
    by_cases ha0 : a0 = a
    · subst ha0
      simp only [decide_true, ↓reduceIte, List.map_cons, massOf_cons, true_and, ih]
    · simp only [ha0, decide_false, Bool.false_eq_true, ↓reduceIte, false_and, zero_add, ih]

theorem massOf_map_pair_snd {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (l : List ((α × γ) × ℕ)) :
    massOf (l.map fun x => ((x.1.1, b), x.2)) (a, b) =
      massOf (l.map fun x => (x.1.1, x.2)) a := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp only [List.map_cons, massOf_cons, Prod.mk.injEq, and_true, ih]

theorem massOf_map_pair_snd_ne {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) {b b' : β} (hne : b' ≠ b) (l : List ((α × γ) × ℕ)) :
    massOf (l.map fun x => ((x.1.1, b'), x.2)) (a, b) = 0 := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [massOf_cons, hne, ih]

theorem massOf_filter_snd_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) (cells : List ((α × β) × ℕ)) :
    massOf ((cells.filter fun t => decide (t.1.2 = b)).map fun t => (t.1.1, t.2)) a =
      massOf cells (a, b) := by
  induction cells with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨a0, b0⟩, k0⟩
    simp only [List.filter_cons, massOf_cons, Prod.mk.injEq]
    by_cases hb0 : b0 = b
    · subst hb0
      simp only [decide_true, ↓reduceIte, List.map_cons, massOf_cons, and_true, ih]
    · simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte, and_false, zero_add, ih]

theorem massOf_eq_zero_of_not_mem_fst {α : Type*} [DecidableEq α]
    (xs : List (α × ℕ)) (a : α) (h : a ∉ xs.map Prod.fst) : massOf xs a = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, k⟩
    have hne : x ≠ a := fun heq => h (heq ▸ List.mem_cons_self ..)
    simp only [massOf_cons, hne, ↓reduceIte, zero_add]
    exact ih (fun hm => h (List.mem_cons_of_mem x hm))

/-- Completeness and full marginal/cell preservation of `refineTransport` for arbitrary
same-key pattern representatives `leftQ` and `rightQ`. -/
theorem refineTransport_spec {α β : Type} [DecidableEq α] [DecidableEq β]
    (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ))
    (hrowNodup : rowKeys.Nodup) (hcolNodup : colKeys.Nodup)
    (hcellsNodup : (cells.map Prod.fst).Nodup)
    (hcellsPos : ∀ t ∈ cells, 0 < t.2)
    (hcellsRows : ∀ t ∈ cells, t.1.1 ∈ rowKeys)
    (hcellsCols : ∀ t ∈ cells, t.1.2 ∈ colKeys)
    (hleftPos : ∀ p ∈ leftQ, 0 < p.2)
    (hrightPos : ∀ q ∈ rightQ, 0 < q.2)
    (hleftKeys : ∀ p ∈ leftQ, projL p.1 ∈ rowKeys)
    (hrightKeys : ∀ q ∈ rightQ, projR q.1 ∈ colKeys)
    (hrowMatch : ∀ a ∈ rowKeys,
      massOf (leftQ.map fun p => (projL p.1, p.2)) a = coarseRowMass cells a)
    (hcolMatch : ∀ b ∈ colKeys,
      massOf (rightQ.map fun q => (projR q.1, q.2)) b = coarseColMass cells b) :
    ∃ W, refineTransport projL projR rowKeys colKeys cells leftQ rightQ = some W ∧
      (∀ t ∈ W, 0 < t.2) ∧
      (∀ t ∈ W, t.1.1 ∈ leftQ.map Prod.fst ∧ t.1.2 ∈ rightQ.map Prod.fst ∧
        (projL t.1.1, projR t.1.2) ∈ cells.map Prod.fst) ∧
      (∀ p : α, massOf (W.map fun t => (t.1.1, t.2)) p = massOf leftQ p) ∧
      (∀ r : β, massOf (W.map fun t => (t.1.2, t.2)) r = massOf rightQ r) ∧
      (∀ ab : JointType × JointType,
        massOf (W.map fun t => ((projL t.1.1, projR t.1.2), t.2)) ab = massOf cells ab) := by
  -- Step 1: Each row split succeeds.
  have hsplitL : ∀ a ∈ rowKeys, ∃ sA, splitLeftForRow projL leftQ cells a = some sA := by
    intro a ha
    unfold splitLeftForRow
    apply zipMass_isSome
    · intro p hp; exact hleftPos p (List.mem_filter.mp hp).1
    · intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      exact hcellsPos t (List.mem_filter.mp ht).1
    · rw [massSum_filter_eq_massOf_map, hrowMatch a ha]
      unfold coarseRowMass
      rw [← massSum_filter_eq_massOf_map cells Prod.fst a]
      simp [massSum, List.map_map, Function.comp_def]
  -- Step 2: Each column split succeeds.
  have hsplitR : ∀ b ∈ colKeys, ∃ sB, splitRightForCol projR rightQ cells b = some sB := by
    intro b hb
    unfold splitRightForCol
    apply zipMass_isSome
    · intro q hq
      rcases List.mem_map.mp hq with ⟨t, ht, rfl⟩
      exact hcellsPos t (List.mem_filter.mp ht).1
    · intro q hq; exact hrightPos q (List.mem_filter.mp hq).1
    · rw [massSum_filter_eq_massOf_map, hcolMatch b hb]
      unfold coarseColMass
      rw [← massSum_filter_eq_massOf_map cells Prod.snd b]
      simp [massSum, List.map_map, Function.comp_def]
  -- Combine into `leftSlices` and `rightSlices`.
  have hL_opt : ∃ leftSlices,
      optFlatMap (fun a => do
        let sA ← splitLeftForRow projL leftQ cells a
        return sA.map fun ((p, b), k) => ((a, b), (p, k))) rowKeys = some leftSlices := by
    rw [optFlatMap_eq_some_iff]
    intro a ha
    obtain ⟨sA, hsA⟩ := hsplitL a ha
    exact ⟨sA.map fun ((p, b), k) => ((a, b), (p, k)), by simp [hsA]⟩
  obtain ⟨leftSlices, hleftSlices⟩ := hL_opt
  have hR_opt : ∃ rightSlices,
      optFlatMap (fun b => do
        let sB ← splitRightForCol projR rightQ cells b
        return sB.map fun ((a, r), k) => ((a, b), (r, k))) colKeys = some rightSlices := by
    rw [optFlatMap_eq_some_iff]
    intro b hb
    obtain ⟨sB, hsB⟩ := hsplitR b hb
    exact ⟨sB.map fun ((a, r), k) => ((a, b), (r, k)), by simp [hsB]⟩
  obtain ⟨rightSlices, hrightSlices⟩ := hR_opt
  -- Properties of `leftSlices` and `rightSlices`.
  have hL_pos : ∀ s ∈ leftSlices, 0 < s.2.2 := by
    intro s hs
    obtain ⟨a, _, ys, hfa, hys⟩ := mem_of_optFlatMap hleftSlices hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hfa
    rcases hfa with ⟨sA, hsA, rfl⟩
    rcases List.mem_map.mp hys with ⟨⟨⟨p, b⟩, k⟩, hmem, rfl⟩
    exact zipMassAux_pos _ _ _ sA hsA _ hmem
  have hR_pos : ∀ s ∈ rightSlices, 0 < s.2.2 := by
    intro s hs
    obtain ⟨b, _, ys, hfb, hys⟩ := mem_of_optFlatMap hrightSlices hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hfb
    rcases hfb with ⟨sB, hsB, rfl⟩
    rcases List.mem_map.mp hys with ⟨⟨⟨a, r⟩, k⟩, hmem, rfl⟩
    exact zipMassAux_pos _ _ _ sB hsB _ hmem
  have hL_supp : ∀ s ∈ leftSlices, s.2.1 ∈ leftQ.map Prod.fst ∧ projL s.2.1 = s.1.1 := by
    intro s hs
    obtain ⟨a, _, ys, hfa, hys⟩ := mem_of_optFlatMap hleftSlices hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hfa
    rcases hfa with ⟨sA, hsA, rfl⟩
    rcases List.mem_map.mp hys with ⟨⟨⟨p, b⟩, k⟩, hmem, rfl⟩
    have hsup := (zipMassAux_mem_support _ _ _ sA hsA _ hmem).1
    rcases List.mem_map.mp hsup with ⟨⟨p', k'⟩, hp', heq⟩
    dsimp only at heq; subst heq
    have hfilt := List.mem_filter.mp hp'
    exact ⟨List.mem_map.mpr ⟨(p', k'), hfilt.1, rfl⟩, of_decide_eq_true hfilt.2⟩
  have hR_supp : ∀ s ∈ rightSlices, s.2.1 ∈ rightQ.map Prod.fst ∧ projR s.2.1 = s.1.2 := by
    intro s hs
    obtain ⟨b, _, ys, hfb, hys⟩ := mem_of_optFlatMap hrightSlices hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hfb
    rcases hfb with ⟨sB, hsB, rfl⟩
    rcases List.mem_map.mp hys with ⟨⟨⟨a, r⟩, k⟩, hmem, rfl⟩
    have hsup := (zipMassAux_mem_support _ _ _ sB hsB _ hmem).2
    rcases List.mem_map.mp hsup with ⟨⟨r', k'⟩, hr', heq⟩
    dsimp only at heq; subst heq
    have hfilt := List.mem_filter.mp hr'
    exact ⟨List.mem_map.mpr ⟨(r', k'), hfilt.1, rfl⟩, of_decide_eq_true hfilt.2⟩
  -- Mass of `leftSlices` at `(a, b)` equals `massOf cells (a, b)`.
  have hL_cellMass : ∀ a b,
      massSum ((leftSlices.filter fun s => decide (s.1 = (a, b))).map Prod.snd) =
        massOf cells (a, b) := by
    intro a b
    have hrew : massSum ((leftSlices.filter fun s => decide (s.1 = (a, b))).map Prod.snd) =
        massOf ((leftSlices.map fun s => (s.1, s.2.2))) (a, b) := by
      clear hleftSlices hL_pos hL_supp
      induction leftSlices with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k1, p1, m1⟩
        simp only [List.filter_cons, List.map_cons, massOf_cons]
        by_cases h : k1 = (a, b)
        · simp only [h, decide_true, ↓reduceIte, List.map_cons, massSum_cons, ih]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    rw [hrew]
    let fL : JointType → Option (List ((JointType × JointType) × (α × ℕ))) := fun a' => do
      let sA ← splitLeftForRow projL leftQ cells a'
      return sA.map fun ((p, b'), k) => ((a', b'), (p, k))
    have hmap := massOf_optFlatMap
      (fun a' => (fL a').map (List.map fun s => (s.1, s.2.2)))
      id rowKeys (leftSlices.map fun s => (s.1, s.2.2))
      (optFlatMap_map fL (fun s => (s.1, s.2.2)) rowKeys leftSlices hleftSlices)
      (a, b)
    simp only [id_eq, List.map_map, Function.comp_def, List.map_id'] at hmap
    rw [hmap]
    have heach : ∀ a' ∈ rowKeys,
        (((fL a').map (List.map fun s => (s.1, s.2.2))).elim 0 fun ys => massOf ys (a, b)) =
          if a = a' then massOf cells (a, b) else 0 := by
      intro a' ha'
      obtain ⟨sA, hsA⟩ := hsplitL a' ha'
      have hfL : fL a' = some (sA.map fun x => ((a', x.1.2), (x.1.1, x.2))) := by
        simp [fL, hsA]
      rw [hfL]
      simp only [Option.map_some, Option.elim_some, List.map_map, Function.comp_def]
      by_cases haa : a = a'
      · subst haa
        have hrm := zipMassAux_right_marginal _ _ _ sA hsA b
        rw [massOf_map_pair_fst, hrm, massOf_filter_fst_eq]
        simp
      · rw [massOf_map_pair_fst_ne (Ne.symm haa)]
        simp [haa]
    trans (rowKeys.map fun a' => if a = a' then massOf cells (a, b) else 0).sum
    · apply congrArg List.sum
      apply List.map_congr_left
      intro a' ha'
      exact heach a' ha'
    by_cases ha : a ∈ rowKeys
    · exact sum_map_ite_eq rowKeys hrowNodup a ha (massOf cells (a, b))
    · rw [sum_map_ite_eq_zero rowKeys a ha]
      symm
      apply massOf_eq_zero_of_not_mem_fst
      intro hmem
      rcases List.mem_map.mp hmem with ⟨t, ht, hteq⟩
      have ha_eq : t.1.1 = a := congrArg Prod.fst hteq
      exact ha (ha_eq ▸ hcellsRows t ht)
  -- Symmetrically, mass of `rightSlices` at `(a, b)` equals `massOf cells (a, b)`.
  have hR_cellMass : ∀ a b,
      massSum ((rightSlices.filter fun s => decide (s.1 = (a, b))).map Prod.snd) =
        massOf cells (a, b) := by
    intro a b
    have hrew : massSum ((rightSlices.filter fun s => decide (s.1 = (a, b))).map Prod.snd) =
        massOf ((rightSlices.map fun s => (s.1, s.2.2))) (a, b) := by
      clear hrightSlices hR_pos hR_supp
      induction rightSlices with
      | nil => rfl
      | cons hd tl ih =>
        rcases hd with ⟨k1, r1, m1⟩
        simp only [List.filter_cons, List.map_cons, massOf_cons]
        by_cases h : k1 = (a, b)
        · simp only [h, decide_true, ↓reduceIte, List.map_cons, massSum_cons, ih]
        · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, ih]
    rw [hrew]
    let fR : JointType → Option (List ((JointType × JointType) × (β × ℕ))) := fun b' => do
      let sB ← splitRightForCol projR rightQ cells b'
      return sB.map fun ((a', r), k) => ((a', b'), (r, k))
    have hmap := massOf_optFlatMap
      (fun b' => (fR b').map (List.map fun s => (s.1, s.2.2)))
      id colKeys (rightSlices.map fun s => (s.1, s.2.2))
      (optFlatMap_map fR (fun s => (s.1, s.2.2)) colKeys rightSlices hrightSlices)
      (a, b)
    simp only [id_eq, List.map_map, Function.comp_def, List.map_id'] at hmap
    rw [hmap]
    have heach : ∀ b' ∈ colKeys,
        (((fR b').map (List.map fun s => (s.1, s.2.2))).elim 0 fun ys => massOf ys (a, b)) =
          if b = b' then massOf cells (a, b) else 0 := by
      intro b' hb'
      obtain ⟨sB, hsB⟩ := hsplitR b' hb'
      have hfR : fR b' = some (sB.map fun x => ((x.1.1, b'), (x.1.2, x.2))) := by
        simp [fR, hsB]
      rw [hfR]
      simp only [Option.map_some, Option.elim_some, List.map_map, Function.comp_def]
      by_cases hbb : b = b'
      · subst hbb
        have hlm := zipMassAux_left_marginal _ _ _ sB hsB a
        rw [massOf_map_pair_snd, hlm, massOf_filter_snd_eq]
        simp
      · rw [massOf_map_pair_snd_ne a (Ne.symm hbb)]
        simp [hbb]
    trans (colKeys.map fun b' => if b = b' then massOf cells (a, b) else 0).sum
    · apply congrArg List.sum
      apply List.map_congr_left
      intro b' hb'
      exact heach b' hb'
    by_cases hb : b ∈ colKeys
    · exact sum_map_ite_eq colKeys hcolNodup b hb (massOf cells (a, b))
    · rw [sum_map_ite_eq_zero colKeys b hb]
      symm
      apply massOf_eq_zero_of_not_mem_fst
      intro hmem
      rcases List.mem_map.mp hmem with ⟨t, ht, hteq⟩
      have hb_eq : t.1.2 = b := congrArg Prod.snd hteq
      exact hb (hb_eq ▸ hcellsCols t ht)
  -- Step 3: Each cell `(a, b)` zip succeeds.
  let cellZip : ((JointType × JointType) × ℕ) → Option (List ((α × β) × ℕ)) := fun c =>
    let lAB := (leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
    let rAB := (rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
    zipMass lAB rAB
  have hW_opt : ∃ W, optFlatMap cellZip cells = some W := by
    rw [optFlatMap_eq_some_iff]
    intro ⟨⟨a, b⟩, k⟩ hcell
    apply zipMass_isSome
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, hs, rfl⟩
      exact hL_pos s (List.mem_filter.mp hs).1
    · intro q hq
      rcases List.mem_map.mp hq with ⟨s, hs, rfl⟩
      exact hR_pos s (List.mem_filter.mp hs).1
    · rw [hL_cellMass a b, hR_cellMass a b]
  obtain ⟨W, hW⟩ := hW_opt
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold refineTransport
    simp only [Option.bind_eq_bind]
    have hL' : optFlatMap (fun a => (splitLeftForRow projL leftQ cells a).bind fun sA =>
        pure (sA.map fun x => ((a, x.1.2), (x.1.1, x.2)))) rowKeys = some leftSlices := hleftSlices
    have hR' : optFlatMap (fun b => (splitRightForCol projR rightQ cells b).bind fun sB =>
        pure (sB.map fun x => ((x.1.1, b), (x.1.2, x.2)))) colKeys = some rightSlices := hrightSlices
    rw [hL']
    change (optFlatMap (fun b => (splitRightForCol projR rightQ cells b).bind fun sB =>
        pure (sB.map fun x => ((x.1.1, b), (x.1.2, x.2)))) colKeys).bind _ = some W
    rw [hR']
    exact hW
  · -- Positivity
    intro t ht
    obtain ⟨c, _, ys, hfc, hty⟩ := mem_of_optFlatMap hW ht
    exact zipMassAux_pos _ _ _ ys hfc t hty
  · -- Support inclusion
    intro t ht
    obtain ⟨⟨⟨a, b⟩, k⟩, hcell, ys, hfc, hty⟩ := mem_of_optFlatMap hW ht
    have hsup := zipMassAux_mem_support _ _ _ ys hfc t hty
    rcases List.mem_map.mp hsup.1 with ⟨⟨p', kp⟩, hp, hpeq⟩
    dsimp only at hpeq
    rcases List.mem_map.mp hp with ⟨sL, hsL, hsLeq⟩
    have hsLf := List.mem_filter.mp hsL
    have hsLsup := hL_supp sL hsLf.1
    have hp_eq : sL.2.1 = p' := congrArg Prod.fst hsLeq
    have hprojL : projL t.1.1 = a := by
      rw [← hpeq, ← hp_eq, hsLsup.2, of_decide_eq_true hsLf.2]
    rcases List.mem_map.mp hsup.2 with ⟨⟨r', kr⟩, hr, hreq⟩
    dsimp only at hreq
    rcases List.mem_map.mp hr with ⟨sR, hsR, hsReq⟩
    have hsRf := List.mem_filter.mp hsR
    have hsRsup := hR_supp sR hsRf.1
    have hr_eq : sR.2.1 = r' := congrArg Prod.fst hsReq
    have hprojR : projR t.1.2 = b := by
      rw [← hreq, ← hr_eq, hsRsup.2, of_decide_eq_true hsRf.2]
    exact ⟨hpeq ▸ hp_eq ▸ hsLsup.1, hreq ▸ hr_eq ▸ hsRsup.1,
      by rw [hprojL, hprojR]; exact List.mem_map.mpr ⟨((a, b), k), hcell, rfl⟩⟩
  · -- Left marginal
    intro p
    rw [massOf_optFlatMap cellZip Prod.fst cells W hW p]
    have hcell_sum : ∀ c ∈ cells,
        ((cellZip c).elim 0 fun ys => massOf (ys.map fun t => (t.1.1, t.2)) p) =
        massOf ((leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) p := by
      intro ⟨⟨a, b⟩, k⟩ hcell
      obtain ⟨ys, hys⟩ := (optFlatMap_eq_some_iff cellZip cells).mp ⟨W, hW⟩ ((a, b), k) hcell
      rw [hys, Option.elim_some]
      exact zipMassAux_left_marginal _ _ _ ys hys p
    trans (cells.map fun c =>
        massOf ((leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) p).sum
    · apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      exact hcell_sum c hc
    -- Sum over `c ∈ cells` of `massOf ((leftSlices.filter (s.1 = c.1)).map Prod.snd) p`
    -- equals `massOf (leftSlices.map Prod.snd) p` since every `s ∈ leftSlices` has `s.1 ∈ cells.map Prod.fst`
    have hL_keys_in_cells : ∀ s ∈ leftSlices, s.1 ∈ cells.map Prod.fst := by
      intro s hs
      obtain ⟨a, _, ys, hfa, hys⟩ := mem_of_optFlatMap hleftSlices hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfa
      rcases hfa with ⟨sA, hsA, rfl⟩
      rcases List.mem_map.mp hys with ⟨⟨⟨p', b⟩, k⟩, hmem, rfl⟩
      have hsup := (zipMassAux_mem_support _ _ _ sA hsA _ hmem).2
      rcases List.mem_map.mp hsup with ⟨⟨b', k'⟩, hb', hbeq⟩
      dsimp only at hbeq; subst hbeq
      rcases List.mem_map.mp hb' with ⟨t, ht, hteq⟩
      have htf := List.mem_filter.mp ht
      have ha_eq : t.1.1 = a := of_decide_eq_true htf.2
      have hb_eq : t.1.2 = b' := congrArg Prod.fst hteq
      refine List.mem_map.mpr ⟨t, htf.1, ?_⟩
      ext <;> simp [ha_eq, hb_eq]
    have hsum_cells :
        (cells.map fun c => massOf ((leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) p).sum =
          massOf (leftSlices.map Prod.snd) p := by
      clear hW hcell_sum hleftSlices hrightSlices hL_pos hR_pos hL_supp hR_supp hL_cellMass hR_cellMass
      induction leftSlices with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨k1, p1, m1⟩
        have hhd_in : k1 ∈ cells.map Prod.fst := hL_keys_in_cells (k1, p1, m1) (List.mem_cons_self ..)
        have htl_in : ∀ s ∈ tl, s.1 ∈ cells.map Prod.fst := fun s hs =>
          hL_keys_in_cells s (List.mem_cons_of_mem (k1, p1, m1) hs)
        have hstep :
            (cells.map fun c =>
              massOf ((((k1, p1, m1) :: tl).filter fun s => decide (s.1 = c.1)).map Prod.snd) p).sum =
            (cells.map fun c =>
              (if k1 = c.1 then (if p1 = p then m1 else 0) else 0) +
              massOf ((tl.filter fun s => decide (s.1 = c.1)).map Prod.snd) p).sum := by
          congr 1
          apply List.map_congr_left
          intro c _
          simp only [List.filter_cons]
          by_cases heq : k1 = c.1
          · simp [heq, massOf_cons]
          · simp [heq]
        rw [hstep, List.sum_map_add, ih htl_in]
        simp only [List.map_cons, massOf_cons]
        congr 1
        have h1 : (cells.map fun c => if k1 = c.1 then (if p1 = p then m1 else 0) else 0) =
            ((cells.map Prod.fst).map fun k => if k1 = k then (if p1 = p then m1 else 0) else 0) := by
          simp [List.map_map, Function.comp_def]
        rw [h1]
        exact sum_map_ite_eq (cells.map Prod.fst) hcellsNodup k1 hhd_in _
    rw [hsum_cells]
    -- Now `massOf (leftSlices.map Prod.snd) p = massOf leftQ p`.
    let fL : JointType → Option (List ((JointType × JointType) × (α × ℕ))) := fun a' => do
      let sA ← splitLeftForRow projL leftQ cells a'
      return sA.map fun ((p', b'), k) => ((a', b'), (p', k))
    have hmap := massOf_optFlatMap
      (fun a' => (fL a').map (List.map Prod.snd)) id rowKeys (leftSlices.map Prod.snd)
      (optFlatMap_map fL Prod.snd rowKeys leftSlices hleftSlices)
      p
    simp only [id_eq, List.map_id'] at hmap
    rw [hmap]
    have heach : ∀ a' ∈ rowKeys,
        (((fL a').map (List.map Prod.snd)).elim 0 fun ys => massOf ys p) =
          if projL p = a' then massOf leftQ p else 0 := by
      intro a' ha'
      obtain ⟨sA, hsA⟩ := hsplitL a' ha'
      have hfL : fL a' = some (sA.map fun ((p', b'), k) => ((a', b'), (p', k))) := by
        simp [fL, hsA]
      rw [hfL]
      simp only [Option.map_some, Option.elim_some, List.map_map, Function.comp_def]
      have hlm := zipMassAux_left_marginal _ _ _ sA hsA p
      rw [hlm, massOf_filter_eq_if]
    rw [List.map_congr_left heach]
    by_cases hp : projL p ∈ rowKeys
    · exact sum_map_ite_eq rowKeys hrowNodup (projL p) hp (massOf leftQ p)
    · rw [sum_map_ite_eq_zero rowKeys (projL p) hp]
      symm
      exact massOf_eq_zero_of_not_mem_fst leftQ p (fun hm => by
        rcases List.mem_map.mp hm with ⟨hd, hhd, heq⟩
        exact hp (heq ▸ hleftKeys hd hhd))
  · -- Right marginal (symmetric)
    intro r
    rw [massOf_optFlatMap cellZip Prod.snd cells W hW r]
    have hcell_sum : ∀ c ∈ cells,
        ((cellZip c).elim 0 fun ys => massOf (ys.map fun t => (t.1.2, t.2)) r) =
        massOf ((rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) r := by
      intro ⟨⟨a, b⟩, k⟩ hcell
      obtain ⟨ys, hys⟩ := (optFlatMap_eq_some_iff cellZip cells).mp ⟨W, hW⟩ ((a, b), k) hcell
      rw [hys, Option.elim_some]
      exact zipMassAux_right_marginal _ _ _ ys hys r
    trans (cells.map fun c =>
        massOf ((rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) r).sum
    · apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      exact hcell_sum c hc
    have hR_keys_in_cells : ∀ s ∈ rightSlices, s.1 ∈ cells.map Prod.fst := by
      intro s hs
      obtain ⟨b, _, ys, hfb, hys⟩ := mem_of_optFlatMap hrightSlices hs
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfb
      rcases hfb with ⟨sB, hsB, rfl⟩
      rcases List.mem_map.mp hys with ⟨⟨⟨a, r'⟩, k⟩, hmem, rfl⟩
      have hsup := (zipMassAux_mem_support _ _ _ sB hsB _ hmem).1
      rcases List.mem_map.mp hsup with ⟨⟨a', k'⟩, ha', haeq⟩
      dsimp only at haeq; subst haeq
      rcases List.mem_map.mp ha' with ⟨t, ht, hteq⟩
      have htf := List.mem_filter.mp ht
      have hb_eq : t.1.2 = b := of_decide_eq_true htf.2
      have ha_eq : t.1.1 = a' := congrArg Prod.fst hteq
      refine List.mem_map.mpr ⟨t, htf.1, ?_⟩
      ext <;> simp [ha_eq, hb_eq]
    have hsum_cells :
        (cells.map fun c => massOf ((rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd) r).sum =
          massOf (rightSlices.map Prod.snd) r := by
      clear hW hcell_sum hleftSlices hrightSlices hL_pos hR_pos hL_supp hR_supp hL_cellMass hR_cellMass
      induction rightSlices with
      | nil => simp
      | cons hd tl ih =>
        rcases hd with ⟨k1, r1, m1⟩
        have hhd_in : k1 ∈ cells.map Prod.fst := hR_keys_in_cells (k1, r1, m1) (List.mem_cons_self ..)
        have htl_in : ∀ s ∈ tl, s.1 ∈ cells.map Prod.fst := fun s hs =>
          hR_keys_in_cells s (List.mem_cons_of_mem (k1, r1, m1) hs)
        have hstep :
            (cells.map fun c =>
              massOf ((((k1, r1, m1) :: tl).filter fun s => decide (s.1 = c.1)).map Prod.snd) r).sum =
            (cells.map fun c =>
              (if k1 = c.1 then (if r1 = r then m1 else 0) else 0) +
              massOf ((tl.filter fun s => decide (s.1 = c.1)).map Prod.snd) r).sum := by
          congr 1
          apply List.map_congr_left
          intro c _
          simp only [List.filter_cons]
          by_cases heq : k1 = c.1
          · simp [heq, massOf_cons]
          · simp [heq]
        rw [hstep, List.sum_map_add, ih htl_in]
        simp only [List.map_cons, massOf_cons]
        congr 1
        have h1 : (cells.map fun c => if k1 = c.1 then (if r1 = r then m1 else 0) else 0) =
            ((cells.map Prod.fst).map fun k => if k1 = k then (if r1 = r then m1 else 0) else 0) := by
          simp [List.map_map, Function.comp_def]
        rw [h1]
        exact sum_map_ite_eq (cells.map Prod.fst) hcellsNodup k1 hhd_in _
    rw [hsum_cells]
    let fR : JointType → Option (List ((JointType × JointType) × (β × ℕ))) := fun b' => do
      let sB ← splitRightForCol projR rightQ cells b'
      return sB.map fun ((a', r'), k) => ((a', b'), (r', k))
    have hmap := massOf_optFlatMap
      (fun b' => (fR b').map (List.map Prod.snd)) id colKeys (rightSlices.map Prod.snd)
      (optFlatMap_map fR Prod.snd colKeys rightSlices hrightSlices)
      r
    simp only [id_eq, List.map_id'] at hmap
    rw [hmap]
    have heach : ∀ b' ∈ colKeys,
        (((fR b').map (List.map Prod.snd)).elim 0 fun ys => massOf ys r) =
          if projR r = b' then massOf rightQ r else 0 := by
      intro b' hb'
      obtain ⟨sB, hsB⟩ := hsplitR b' hb'
      have hfR : fR b' = some (sB.map fun ((a', r'), k) => ((a', b'), (r', k))) := by
        simp [fR, hsB]
      rw [hfR]
      simp only [Option.map_some, Option.elim_some, List.map_map, Function.comp_def]
      have hrm := zipMassAux_right_marginal _ _ _ sB hsB r
      rw [hrm, massOf_filter_eq_if]
    rw [List.map_congr_left heach]
    by_cases hr : projR r ∈ colKeys
    · exact sum_map_ite_eq colKeys hcolNodup (projR r) hr (massOf rightQ r)
    · rw [sum_map_ite_eq_zero colKeys (projR r) hr]
      symm
      exact massOf_eq_zero_of_not_mem_fst rightQ r (fun hm => by
        rcases List.mem_map.mp hm with ⟨hd, hhd, heq⟩
        exact hr (heq ▸ hrightKeys hd hhd))
  · -- Coarse cell preservation
    intro ab
    rw [massOf_optFlatMap cellZip (fun pr => (projL pr.1, projR pr.2)) cells W hW ab]
    have heach : ∀ c ∈ cells,
        ((cellZip c).elim 0 fun ys => massOf (ys.map fun t => ((projL t.1.1, projR t.1.2), t.2)) ab) =
          if ab = c.1 then massOf cells ab else 0 := by
      intro ⟨⟨a, b⟩, k⟩ hcell
      obtain ⟨ys, hys⟩ := (optFlatMap_eq_some_iff cellZip cells).mp ⟨W, hW⟩ ((a, b), k) hcell
      rw [hys]
      have hall_ab : ∀ t ∈ ys, (projL t.1.1, projR t.1.2) = (a, b) := by
        intro t ht
        have hsup := zipMassAux_mem_support _ _ _ ys hys t ht
        rcases List.mem_map.mp hsup.1 with ⟨⟨p', kp⟩, hp, hpeq⟩
        dsimp only at hpeq
        rcases List.mem_map.mp hp with ⟨sL, hsL, hsLeq⟩
        have hsLf := List.mem_filter.mp hsL
        have hp_eq : sL.2.1 = p' := congrArg Prod.fst hsLeq
        have hprojL : projL t.1.1 = a := by
          rw [← hpeq, ← hp_eq, (hL_supp sL hsLf.1).2, of_decide_eq_true hsLf.2]
        rcases List.mem_map.mp hsup.2 with ⟨⟨r', kr⟩, hr, hreq⟩
        dsimp only at hreq
        rcases List.mem_map.mp hr with ⟨sR, hsR, hsReq⟩
        have hsRf := List.mem_filter.mp hsR
        have hr_eq : sR.2.1 = r' := congrArg Prod.fst hsReq
        have hprojR : projR t.1.2 = b := by
          rw [← hreq, ← hr_eq, (hR_supp sR hsRf.1).2, of_decide_eq_true hsRf.2]
        exact Prod.ext hprojL hprojR
      have hms := (zipMassAux_massSum _ _ _ ys hys).1
      rw [hL_cellMass a b] at hms
      have hconst : massOf (ys.map fun t => ((projL t.1.1, projR t.1.2), t.2)) ab =
          if ab = (a, b) then massSum ys else 0 := by
        clear hms hys
        induction ys with
        | nil => simp
        | cons hd tl ih =>
          have hhd := hall_ab hd (List.mem_cons_self ..)
          have htl : ∀ t ∈ tl, (projL t.1.1, projR t.1.2) = (a, b) := fun t ht =>
            hall_ab t (List.mem_cons_of_mem hd ht)
          simp only [List.map_cons, massOf_cons, hhd, ih htl]
          by_cases hab : ab = (a, b)
          · subst hab; simp; rfl
          · have hne : (a, b) ≠ ab := Ne.symm hab
            simp [hab, hne]
      simp only [Option.elim_some]
      rw [hconst, hms]
      by_cases hab : ab = (a, b)
      · subst hab; simp
      · simp [hab]
    trans (cells.map fun c => if ab = c.1 then massOf cells ab else 0).sum
    · apply congrArg List.sum
      apply List.map_congr_left
      intro c hc
      exact heach c hc
    have hrew : (cells.map fun c => if ab = c.1 then massOf cells ab else 0) =
        ((cells.map Prod.fst).map fun k => if ab = k then massOf cells ab else 0) := by
      simp [List.map_map, Function.comp_def]
    rw [hrew]
    by_cases hab : ab ∈ cells.map Prod.fst
    · exact sum_map_ite_eq (cells.map Prod.fst) hcellsNodup ab hab (massOf cells ab)
    · rw [sum_map_ite_eq_zero (cells.map Prod.fst) ab hab]
      symm
      exact massOf_eq_zero_of_not_mem_fst cells ab hab

end CoarseToFineRefinement

section Regressions

/-- Regression 1: Single cell with multiplicity `2^80` produces 1 segment of mass `2^80`. -/
theorem exZipMass_pow_2_80 :
    zipMass [(0, 2 ^ 80)] [(1, 2 ^ 80)] = some [((0, 1), 2 ^ 80)] := by
  decide

/-- Regression 2: Splitting a single coarse type block of mass 2 across a `2 × 2` all-ones table. -/
theorem exRefineTransport_all_ones_2x2 :
    let t0 : JointType := (true, 0)
    let t1 : JointType := (true, 1)
    let cells : CoarseCells := [((t0, t0), 1), ((t0, t1), 1), ((t1, t0), 1), ((t1, t1), 1)]
    let leftQ : List ((ℕ × JointType) × ℕ) := [((10, t0), 2), ((20, t1), 1), ((21, t1), 1)]
    let rightQ : List ((ℕ × JointType) × ℕ) := [((30, t0), 1), ((31, t0), 1), ((40, t1), 2)]
    (refineTransport Prod.snd Prod.snd [t0, t1] [t0, t1] cells leftQ rightQ).isSome = true := by
  intro t0 t1 cells leftQ rightQ
  have hne : t0 ≠ t1 := by simp [t0, t1]
  have hspec := refineTransport_spec Prod.snd Prod.snd [t0, t1] [t0, t1] cells leftQ rightQ
    (by simp [hne]) (by simp [hne])
    (by simp [cells, hne])
    (by intro t ht; simp [cells] at ht; rcases ht with rfl | rfl | rfl | rfl <;> decide)
    (by intro t ht; simp [cells] at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp)
    (by intro t ht; simp [cells] at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp)
    (by intro p hp; simp [leftQ] at hp; rcases hp with rfl | rfl | rfl <;> decide)
    (by intro q hq; simp [rightQ] at hq; rcases hq with rfl | rfl | rfl <;> decide)
    (by intro p hp; simp [leftQ] at hp; rcases hp with rfl | rfl | rfl <;> simp)
    (by intro q hq; simp [rightQ] at hq; rcases hq with rfl | rfl | rfl <;> simp)
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;>
        simp [leftQ, cells, coarseRowMass, massOf, hne, hne.symm])
    (by intro b hb; simp at hb; rcases hb with rfl | rfl <;>
        simp [rightQ, cells, coarseColMass, massOf, hne, hne.symm])
  rcases hspec with ⟨W, hW, _⟩
  simp [hW]

end Regressions

#print axioms zipMass_isSome
#print axioms zipMassAux_left_marginal
#print axioms zipMassAux_right_marginal
#print axioms zipMassAux_length_le
#print axioms refineTransport_spec
#print axioms exZipMass_pow_2_80

end UAVProof.TreeBudgetOrbitPrototype
