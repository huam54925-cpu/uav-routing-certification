import TreeBudgetOrbitReplay

/-!
# Package C (Issue #26) — C4 First Main Theorem: Total `refineTransport` Segment Bound

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitReplay`.

Contents:
1. Length accounting helpers for `optFlatMap` and `List.filter` partitions over `Nodup` keys.
2. Unified `zipMass` segment bound (`zipMass_length_bound`):
   - empty inputs yield `0` segments;
   - non-empty inputs satisfy `out.length + 1 ≤ xs.length + ys.length`.
3. **C4 Main Theorem (`refineTransport_length_bound`)**:
   For any valid inputs to `refineTransport` (allowing unused zero-marginal types in `rowKeys`
   and `colKeys`, and covering empty inputs), if `refineTransport ... = some W`, then
   `W.length + a + b ≤ leftQ.length + rightQ.length + cells.length`,
   where `a` and `b` count the positive-marginal rows and columns respectively.
4. Boundary regressions: empty inputs, unused zero-marginal axis keys, and the `2 × 2` all-ones
   table.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

section LengthAccountingHelpers

/-- Length of `optFlatMap f xs = some out` equals the sum of output lengths of `f x`. -/
theorem length_optFlatMap {α β : Type*} (f : α → Option (List β))
    (xs : List α) (out : List β) (h : optFlatMap f xs = some out) :
    out.length = (xs.map fun x => (f x).elim 0 List.length).sum := by
  induction xs generalizing out with
  | nil => simp [optFlatMap] at h; subst h; rfl
  | cons x rest ih =>
    unfold optFlatMap at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    rcases h with ⟨hx, hfx, ht, hft, rfl⟩
    simp only [List.length_append, List.map_cons, List.sum_cons, hfx, Option.elim_some]
    exact congrArg (hx.length + ·) (ih ht hft)

/-- Partition length identity: summing filtered sublist lengths over a `Nodup` key list `ks`
covering all keys in `xs` recovers `xs.length`. -/
theorem sum_filter_length_eq {α κ : Type*} [DecidableEq κ]
    (proj : α → κ) (ks : List κ) (hnd : ks.Nodup) (xs : List α)
    (hcov : ∀ x ∈ xs, proj x ∈ ks) :
    (ks.map fun k => (xs.filter fun x => decide (proj x = k)).length).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons hd tl ih =>
    have hhd : proj hd ∈ ks := hcov hd (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, proj x ∈ ks := fun x hx => hcov x (List.mem_cons_of_mem hd hx)
    have hstep :
        (ks.map fun k => (((hd :: tl).filter fun x => decide (proj x = k)).length)) =
        (ks.map fun k => (if proj hd = k then 1 else 0) +
          (tl.filter fun x => decide (proj x = k)).length) := by
      apply List.map_congr_left
      intro k _
      simp only [List.filter_cons]
      by_cases heq : proj hd = k
      · simp [heq]; omega
      · simp [heq]
    rw [hstep, List.sum_map_add, sum_map_ite_eq ks hnd (proj hd) hhd 1, ih htl, List.length_cons]
    omega

/-- Pointwise inequality on list maps transfers to their sums. -/
theorem sum_map_le_sum_map {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem hd hx)))

/-- Length of a `filter` equals the sum of its `{0, 1}` indicator over the list. -/
theorem filter_length_eq_sum_ite {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).length = (xs.map fun x => if p x then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases hp : p hd
    · simp [ih]
    · simp [ih]; omega

/-- Unified `zipMass` length bound:
- empty left queue yields `0` segments;
- non-empty left queue yields `out.length + 1 ≤ xs.length + ys.length`. -/
theorem zipMass_length_bound {α β : Type*} (xs : List (α × ℕ)) (ys : List (β × ℕ))
    (out : List ((α × β) × ℕ)) (h : zipMass xs ys = some out) :
    out.length + (if xs = [] then 0 else 1) ≤ xs.length + ys.length := by
  by_cases hnil : xs = []
  · subst hnil
    have hynil : ys = [] := by
      cases ys with
      | nil => rfl
      | cons hd tl =>
        unfold zipMass at h
        simp [zipMassAux] at h
    subst hynil
    unfold zipMass at h
    simp [zipMassAux] at h
    subst h
    simp
  · rw [if_neg hnil]
    have hle := zipMassAux_length_le (xs.length + ys.length) xs ys out h hnil
    have hpos : 1 ≤ xs.length + ys.length := by
      cases xs with
      | nil => exact (hnil rfl).elim
      | cons _ _ => simp; omega
    omega

theorem filter_nonempty_of_massSum_pos {α : Type*} (xs : List (α × ℕ))
    (hpos : 0 < massSum xs) : xs ≠ [] := by
  intro hnil
  subst hnil
  simp at hpos

theorem mem_optFlatMap_of_mem {α β : Type*} {f : α → Option (List β)} {xs : List α}
    {out : List β} (h : optFlatMap f xs = some out) {x : α} (hx : x ∈ xs)
    {ys : List β} (hfx : f x = some ys) {y : β} (hy : y ∈ ys) : y ∈ out := by
  induction xs generalizing out with
  | nil => cases hx
  | cons x0 rest ih =>
    unfold optFlatMap at h
    cases hfx0 : f x0 with
    | none => simp [hfx0] at h
    | some hx0 =>
      cases hft0 : optFlatMap f rest with
      | none => simp [hfx0, hft0] at h
      | some ht0 =>
        simp [hfx0, hft0] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hrest
        · rw [hfx0, Option.some.injEq] at hfx
          subst hfx
          exact List.mem_append.mpr (Or.inl hy)
        · exact List.mem_append.mpr (Or.inr (ih hft0 hrest))

theorem massOf_pos_of_mem {α : Type*} [DecidableEq α] {xs : List (α × ℕ)}
    {pk : α × ℕ} (hpk : pk ∈ xs) (hpos : 0 < pk.2) : 0 < massOf xs pk.1 := by
  induction xs with
  | nil => cases hpk
  | cons hd tl ih =>
    rcases hd with ⟨a0, k0⟩
    rcases List.mem_cons.mp hpk with rfl | htl
    · rw [massOf_cons, if_pos rfl]; omega
    · rw [massOf_cons]
      have := ih htl
      omega

end LengthAccountingHelpers

section C4MainTheorem

/-- **C4 First Main Theorem**:
For any valid coarse-to-fine transport refinement `refineTransport ... = some W`
(allowing unused zero-marginal types in `rowKeys` and `colKeys`, and covering empty inputs),
let `a` be the number of positive-marginal rows in `rowKeys` and `b` the number of
positive-marginal columns in `colKeys`. Then:
`W.length + a + b ≤ leftQ.length + rightQ.length + cells.length`,
completely independent of multiplicity magnitudes. -/
theorem refineTransport_length_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (projL : α → JointType) (projR : β → JointType)
    (rowKeys colKeys : List JointType) (cells : CoarseCells)
    (leftQ : List (α × ℕ)) (rightQ : List (β × ℕ)) (W : List ((α × β) × ℕ))
    (hrowNodup : rowKeys.Nodup) (hcolNodup : colKeys.Nodup)
    (hcellsNodup : (cells.map Prod.fst).Nodup)
    (hcellsPos : ∀ t ∈ cells, 0 < t.2)
    (hcellsRows : ∀ t ∈ cells, t.1.1 ∈ rowKeys)
    (hcellsCols : ∀ t ∈ cells, t.1.2 ∈ colKeys)
    (hleftKeys : ∀ p ∈ leftQ, projL p.1 ∈ rowKeys)
    (hrightKeys : ∀ q ∈ rightQ, projR q.1 ∈ colKeys)
    (hrowMatch : ∀ x ∈ rowKeys,
      massOf (leftQ.map fun p => (projL p.1, p.2)) x = coarseRowMass cells x)
    (hW : refineTransport projL projR rowKeys colKeys cells leftQ rightQ = some W) :
    let a := (rowKeys.filter fun x => decide (0 < coarseRowMass cells x)).length
    let b := (colKeys.filter fun y => decide (0 < coarseColMass cells y)).length
    W.length + a + b ≤ leftQ.length + rightQ.length + cells.length := by
  intro a b
  -- Unpack the three stages of `refineTransport`.
  unfold refineTransport at hW
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hW
  rcases hW with ⟨leftSlices, hleftSlices, rightSlices, hrightSlices, hWcells⟩
  -- Step 1: Left row-splitting bound `leftSlices.length + a ≤ leftQ.length + cells.length`.
  have hL_bound : leftSlices.length + a ≤ leftQ.length + cells.length := by
    let fL : JointType → Option (List ((JointType × JointType) × (α × ℕ))) := fun x => do
      let sA ← splitLeftForRow projL leftQ cells x
      return sA.map fun t => ((x, t.1.2), (t.1.1, t.2))
    have hlenL := length_optFlatMap fL rowKeys leftSlices hleftSlices
    rw [hlenL]
    have ha_eq : a = (rowKeys.map fun x => if decide (0 < coarseRowMass cells x) then 1 else 0).sum :=
      filter_length_eq_sum_ite _ rowKeys
    rw [ha_eq, ← List.sum_map_add]
    have hstep1 :
        (rowKeys.map fun x =>
          ((fL x).elim 0 List.length) + if decide (0 < coarseRowMass cells x) then 1 else 0).sum ≤
        (rowKeys.map fun x =>
          (leftQ.filter fun p => decide (projL p.1 = x)).length +
          (cells.filter fun t => decide (t.1.1 = x)).length).sum := by
      apply sum_map_le_sum_map
      intro x hx
      obtain ⟨ys, hfx⟩ := (optFlatMap_eq_some_iff fL rowKeys).mp ⟨leftSlices, hleftSlices⟩ x hx
      rw [hfx, Option.elim_some]
      simp only [fL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfx
      rcases hfx with ⟨sA, hsA, rfl⟩
      rw [List.length_map]
      have hz := zipMass_length_bound _ _ sA hsA
      rw [List.length_map] at hz
      by_cases hpos : 0 < coarseRowMass cells x
      · have hlA_ne : leftQ.filter (fun p => decide (projL p.1 = x)) ≠ [] := by
          apply filter_nonempty_of_massSum_pos
          rw [massSum_filter_eq_massOf_map, hrowMatch x hx]
          exact hpos
        rw [if_neg hlA_ne] at hz
        simpa [hpos] using hz
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
    have hsumP : (rowKeys.map fun x => (leftQ.filter fun p => decide (projL p.1 = x)).length).sum =
        leftQ.length :=
      sum_filter_length_eq (fun p => projL p.1) rowKeys hrowNodup leftQ hleftKeys
    have hsumZ : (rowKeys.map fun x => (cells.filter fun t => decide (t.1.1 = x)).length).sum =
        cells.length :=
      sum_filter_length_eq (fun t => t.1.1) rowKeys hrowNodup cells hcellsRows
    rw [List.sum_map_add, List.sum_map_add, hsumP, hsumZ] at hstep1
    rw [List.sum_map_add]
    exact hstep1
  -- Step 2: Right column-splitting bound `rightSlices.length + b ≤ rightQ.length + cells.length`.
  have hR_bound : rightSlices.length + b ≤ rightQ.length + cells.length := by
    let fR : JointType → Option (List ((JointType × JointType) × (β × ℕ))) := fun y => do
      let sB ← splitRightForCol projR rightQ cells y
      return sB.map fun t => ((t.1.1, y), (t.1.2, t.2))
    have hlenR := length_optFlatMap fR colKeys rightSlices hrightSlices
    rw [hlenR]
    have hb_eq : b = (colKeys.map fun y => if decide (0 < coarseColMass cells y) then 1 else 0).sum :=
      filter_length_eq_sum_ite _ colKeys
    rw [hb_eq, ← List.sum_map_add]
    have hstep2 :
        (colKeys.map fun y =>
          ((fR y).elim 0 List.length) + if decide (0 < coarseColMass cells y) then 1 else 0).sum ≤
        (colKeys.map fun y =>
          (cells.filter fun t => decide (t.1.2 = y)).length +
          (rightQ.filter fun q => decide (projR q.1 = y)).length).sum := by
      apply sum_map_le_sum_map
      intro y hy
      obtain ⟨ys, hfy⟩ := (optFlatMap_eq_some_iff fR colKeys).mp ⟨rightSlices, hrightSlices⟩ y hy
      rw [hfy, Option.elim_some]
      simp only [fR, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfy
      rcases hfy with ⟨sB, hsB, rfl⟩
      rw [List.length_map]
      have hz := zipMass_length_bound _ _ sB hsB
      rw [List.length_map] at hz
      by_cases hpos : 0 < coarseColMass cells y
      · have hcB_ne : ((cells.filter fun t => decide (t.1.2 = y)).map fun t => (t.1.1, t.2)) ≠ [] := by
          apply filter_nonempty_of_massSum_pos
          have hms : massSum ((cells.filter fun t => decide (t.1.2 = y)).map fun t => (t.1.1, t.2)) =
              coarseColMass cells y := by
            unfold coarseColMass
            rw [← massSum_filter_eq_massOf_map cells Prod.snd y]
            simp [massSum, List.map_map, Function.comp_def]
          rw [hms]
          exact hpos
        rw [if_neg hcB_ne] at hz
        simpa [hpos] using hz
      · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        omega
    have hsumZ : (colKeys.map fun y => (cells.filter fun t => decide (t.1.2 = y)).length).sum =
        cells.length :=
      sum_filter_length_eq (fun t => t.1.2) colKeys hcolNodup cells hcellsCols
    have hsumQ : (colKeys.map fun y => (rightQ.filter fun q => decide (projR q.1 = y)).length).sum =
        rightQ.length :=
      sum_filter_length_eq (fun q => projR q.1) colKeys hcolNodup rightQ hrightKeys
    rw [List.sum_map_add, List.sum_map_add, hsumZ, hsumQ] at hstep2
    rw [List.sum_map_add]
    omega
  -- Step 3: Per-cell pairing bound `W.length + cells.length ≤ leftSlices.length + rightSlices.length`.
  have hW_bound : W.length + cells.length ≤ leftSlices.length + rightSlices.length := by
    let cellZip : ((JointType × JointType) × ℕ) → Option (List ((α × β) × ℕ)) := fun c =>
      let lAB := (leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
      let rAB := (rightSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd
      zipMass lAB rAB
    have hlenW := length_optFlatMap cellZip cells W hWcells
    rw [hlenW]
    -- Every `s ∈ leftSlices` and `s ∈ rightSlices` has `s.1 ∈ cells.map Prod.fst`.
    have hL_in_cells : ∀ s ∈ leftSlices, s.1 ∈ cells.map Prod.fst := by
      intro s hs
      obtain ⟨x, _, ys, hfx, hys⟩ := mem_of_optFlatMap hleftSlices hs
      simp only [Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfx
      rcases hfx with ⟨sA, hsA, rfl⟩
      rcases List.mem_map.mp hys with ⟨t, ht, rfl⟩
      have hsup := (zipMassAux_mem_support _ _ _ sA hsA t ht).2
      rcases List.mem_map.mp hsup with ⟨⟨y', k'⟩, hy', hyeq⟩
      dsimp only at hyeq; subst hyeq
      rcases List.mem_map.mp hy' with ⟨c, hc, hceq⟩
      have hcf := List.mem_filter.mp hc
      refine List.mem_map.mpr ⟨c, hcf.1, ?_⟩
      exact Prod.ext (of_decide_eq_true hcf.2) (congrArg Prod.fst hceq)
    have hR_in_cells : ∀ s ∈ rightSlices, s.1 ∈ cells.map Prod.fst := by
      intro s hs
      obtain ⟨y, _, ys, hfy, hys⟩ := mem_of_optFlatMap hrightSlices hs
      simp only [Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfy
      rcases hfy with ⟨sB, hsB, rfl⟩
      rcases List.mem_map.mp hys with ⟨t, ht, rfl⟩
      have hsup := (zipMassAux_mem_support _ _ _ sB hsB t ht).1
      rcases List.mem_map.mp hsup with ⟨⟨x', k'⟩, hx', hxeq⟩
      dsimp only at hxeq; subst hxeq
      rcases List.mem_map.mp hx' with ⟨c, hc, hceq⟩
      have hcf := List.mem_filter.mp hc
      refine List.mem_map.mpr ⟨c, hcf.1, ?_⟩
      have h1 : c.1.1 = t.1.1 := congrArg Prod.fst hceq
      have h2 : c.1.2 = y := of_decide_eq_true hcf.2
      exact Prod.ext h1 h2
    -- Every cell `c ∈ cells` has positive mass, so its left slice `lAB` is non-empty!
    have hL_cell_nonempty : ∀ c ∈ cells,
        (leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd ≠ [] := by
      intro c hc hnil
      have ha_in : c.1.1 ∈ rowKeys := hcellsRows c hc
      let fL : JointType → Option (List ((JointType × JointType) × (α × ℕ))) := fun x => do
        let sA ← splitLeftForRow projL leftQ cells x
        return sA.map fun t => ((x, t.1.2), (t.1.1, t.2))
      obtain ⟨ys, hfx⟩ := (optFlatMap_eq_some_iff fL rowKeys).mp ⟨leftSlices, hleftSlices⟩ c.1.1 ha_in
      have hys_sub : ∀ s ∈ ys, s ∈ leftSlices := fun s hs =>
        mem_optFlatMap_of_mem hleftSlices ha_in hfx hs
      simp only [fL, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hfx
      rcases hfx with ⟨sA, hsA, rfl⟩
      have hrm := zipMassAux_right_marginal _ _ _ sA hsA c.1.2
      rw [massOf_filter_fst_eq] at hrm
      have hc_pos : 0 < massOf cells c.1 := massOf_pos_of_mem hc (hcellsPos c hc)
      rw [← hrm] at hc_pos
      -- Since `massOf (sA.map fun t => (t.1.2, t.2)) c.1.2 > 0`, some `t ∈ sA` has `t.1.2 = c.1.2`.
      have hex : ∃ t ∈ sA, t.1.2 = c.1.2 := by
        by_contra hno
        push Not at hno
        have h0 : massOf (sA.map fun t => (t.1.2, t.2)) c.1.2 = 0 := by
          apply massOf_eq_zero_of_not_mem_fst
          intro hm
          rcases List.mem_map.mp hm with ⟨t, ht, hteq⟩
          rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
          exact hno u hu hteq
        omega
      rcases hex with ⟨t, ht, hteq⟩
      have hs_in : ((c.1.1, t.1.2), (t.1.1, t.2)) ∈ leftSlices :=
        hys_sub _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
      have hs_filt : ((c.1.1, t.1.2), (t.1.1, t.2)) ∈ leftSlices.filter fun s => decide (s.1 = c.1) := by
        rw [List.mem_filter]
        refine ⟨hs_in, decide_eq_true (Prod.ext rfl hteq)⟩
      have hmem_map : (t.1.1, t.2) ∈ (leftSlices.filter fun s => decide (s.1 = c.1)).map Prod.snd :=
        List.mem_map.mpr ⟨_, hs_filt, rfl⟩
      rw [hnil] at hmem_map
      cases hmem_map
    have hcells_len : cells.length = (cells.map fun _ => (1 : ℕ)).sum := by
      simp
    rw [hcells_len, ← List.sum_map_add]
    have hstep3 :
        (cells.map fun c => ((cellZip c).elim 0 List.length) + 1).sum ≤
        (cells.map fun c =>
          (leftSlices.filter fun s => decide (s.1 = c.1)).length +
          (rightSlices.filter fun s => decide (s.1 = c.1)).length).sum := by
      apply sum_map_le_sum_map
      intro c hc
      obtain ⟨ys, hfc⟩ := (optFlatMap_eq_some_iff cellZip cells).mp ⟨W, hWcells⟩ c hc
      rw [hfc, Option.elim_some]
      have hz := zipMass_length_bound _ _ ys hfc
      rw [if_neg (hL_cell_nonempty c hc), List.length_map, List.length_map] at hz
      exact hz
    have hsumL : (cells.map fun c => (leftSlices.filter fun s => decide (s.1 = c.1)).length).sum =
        leftSlices.length := by
      have h1 : (cells.map fun c => (leftSlices.filter fun s => decide (s.1 = c.1)).length) =
          ((cells.map Prod.fst).map fun k => (leftSlices.filter fun s => decide (s.1 = k)).length) := by
        simp [List.map_map, Function.comp_def]
      rw [h1]
      exact sum_filter_length_eq Prod.fst (cells.map Prod.fst) hcellsNodup leftSlices hL_in_cells
    have hsumR : (cells.map fun c => (rightSlices.filter fun s => decide (s.1 = c.1)).length).sum =
        rightSlices.length := by
      have h1 : (cells.map fun c => (rightSlices.filter fun s => decide (s.1 = c.1)).length) =
          ((cells.map Prod.fst).map fun k => (rightSlices.filter fun s => decide (s.1 = k)).length) := by
        simp [List.map_map, Function.comp_def]
      rw [h1]
      exact sum_filter_length_eq Prod.fst (cells.map Prod.fst) hcellsNodup rightSlices hR_in_cells
    rw [List.sum_map_add, List.sum_map_add, hsumL, hsumR] at hstep3
    rw [List.sum_map_add]
    exact hstep3
  -- Combine all three inequalities: `W.length + a + b + cells.length ≤ P + Q + 2 * cells.length`.
  omega

end C4MainTheorem

section Regressions

/-- Empty input with unused zero-marginal axis keys: `|W| = 0, a = 0, b = 0, P = 0, Q = 0, z = 0`. -/
theorem exC4_empty_with_unused_keys :
    let t0 : JointType := (false, 0)
    refineTransport (α := ℕ × JointType) (β := ℕ × JointType) Prod.snd Prod.snd
      [t0] [t0] [] [] [] = some [] := by
  simp [refineTransport, optFlatMap, splitLeftForRow, splitRightForCol, zipMass, zipMassAux]

end Regressions

#print axioms zipMass_length_bound
#print axioms refineTransport_length_bound
#print axioms exC4_empty_with_unused_keys

end UAVProof.TreeBudgetOrbitPrototype
