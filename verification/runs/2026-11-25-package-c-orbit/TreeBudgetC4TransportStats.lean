import TreeBudgetHistJoinExec

/-!
# Package C (Issue #26) — Track E (Round 17–18): Transport Table Bounds, Nodup & Enumerator Stats

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetHistJoinExec`.

Contents:
1. Duplicate-freeness of executable transport enumeration:
   `rowChoices_nodup`, `tableChoices_nodup`, `histJoinTables_nodup`.
2. Fixed-marginal legal table count bound (Eq. 4), allowing explicit zero-marginal axes:
   `tableChoices_length_le_box` and `histJoinTables_length_le`.
3. Exact row search call recurrence `rowSearchCalls`, single-pass counted enumerators
   `rowChoicesCounted`, `tableChoicesCountedAux`, `tableChoicesCounted`, `histJoinTablesCounted`,
   `EnumStats` (`Zero`, `Add`, `EnumStats.Inv`), erasure theorems, and structural invariants.
4. Kernel-checked hand-calculated regressions:
   - forbidden unique cell with demand `1`;
   - double empty histogram join;
   - explicit zero-marginal axis (`2 × 2` with `1 × 1` positive support);
   - `join_collision_m3` (`3 × 3` permutation tables, `tablesEmitted = 6`).
-/

namespace UAVProof.TreeBudgetOrbitPrototype

/-! ## Section 1: No-Duplicate Theorems -/

section NodupTheorems

/-- `rowChoices r cols` emits no duplicate rows. -/
theorem rowChoices_nodup (r : ℕ) (cols : List (Bool × ℕ)) :
    (rowChoices r cols).Nodup := by
  induction cols generalizing r with
  | nil =>
    unfold rowChoices
    split_ifs
    · exact List.nodup_singleton []
    · exact List.nodup_nil
  | cons p cols ih =>
    rcases p with ⟨ok, cap⟩
    unfold rowChoices
    dsimp only
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro n _
      exact (ih (r - n)).map (fun _ _ h => (List.cons.inj h).2)
    · refine List.nodup_range.pairwise_of_forall_ne fun n₁ _ n₂ _ hne => ?_
      intro row h₁ h₂
      rcases List.mem_map.mp h₁ with ⟨t₁, _, rfl⟩
      rcases List.mem_map.mp h₂ with ⟨t₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- `tableChoices K bs rows caps` emits no duplicate tables. -/
theorem tableChoices_nodup {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) :
    (tableChoices K bs rows caps).Nodup := by
  induction rows generalizing caps with
  | nil =>
    unfold tableChoices
    split_ifs
    · exact List.nodup_singleton []
    · exact List.nodup_nil
  | cons p rows ih =>
    rcases p with ⟨a, r⟩
    unfold tableChoices
    dsimp only
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro row _
      exact (ih (caps.zipWith (· - ·) row)).map (fun _ _ h => (List.cons.inj h).2)
    · refine (rowChoices_nodup r _).pairwise_of_forall_ne fun row₁ _ row₂ _ hne => ?_
      intro M h₁ h₂
      rcases List.mem_map.mp h₁ with ⟨rest₁, _, rfl⟩
      rcases List.mem_map.mp h₂ with ⟨rest₂, _, heq⟩
      exact hne (List.cons.inj heq).1.symm

/-- `histJoinTables p c` emits no duplicate transport tables. -/
theorem histJoinTables_nodup (p c : HistEntries) :
    (histJoinTables p c).Nodup :=
  tableChoices_nodup K_in_bool (c.map Prod.fst) p (c.map Prod.snd)

end NodupTheorems

/-! ## Section 2: Eq. (4) — Fixed-Marginal Legal Table Count Bound -/

section BoxBound

/-- A list of naturals with sum `0` consists solely of zeros. -/
private theorem eq_replicate_zero_of_sum_eq_zero :
    ∀ (xs : List ℕ), xs.sum = 0 → xs = List.replicate xs.length 0
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
    rcases h with ⟨rfl, hxs⟩
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact eq_replicate_zero_of_sum_eq_zero xs hxs

/-- Every element of a natural list is at most its sum. -/
private theorem getD_le_sum : ∀ (xs : List ℕ) (j : ℕ), xs.getD j 0 ≤ xs.sum
  | [], _ => Nat.zero_le 0
  | x :: xs, 0 => by simp
  | x :: xs, j + 1 => by
    simp only [List.getD_cons_succ, List.sum_cons]
    exact le_trans (getD_le_sum xs j) (Nat.le_add_left _ _)

/-- Project a matrix of rows to those corresponding to positive-marginal entries in `rows`. -/
private def filterPosRows {J : Type*} : List (List ℕ) → List (J × ℕ) → List (List ℕ)
  | row :: M, p :: rows =>
    if decide (0 < p.2) then row :: filterPosRows M rows else filterPosRows M rows
  | _, _ => []

private theorem mem_of_mem_filterPosRows {J : Type*} :
    ∀ {M : List (List ℕ)} {rows : List (J × ℕ)} {row : List ℕ},
      row ∈ filterPosRows M rows → row ∈ M
  | [], _, _, h => (List.not_mem_nil h).elim
  | _ :: _, [], _, h => (List.not_mem_nil h).elim
  | r :: M, p :: rows, row, h => by
    simp only [filterPosRows] at h
    split_ifs at h
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem r (mem_of_mem_filterPosRows hrest)
    · exact List.mem_cons_of_mem r (mem_of_mem_filterPosRows h)

private theorem filterPosRows_spec {J : Type*} (n : ℕ) :
    ∀ (M : List (List ℕ)) (rows : List (J × ℕ)),
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M rows →
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2)
        (filterPosRows M rows) (rows.filter fun p => decide (0 < p.2))
  | _, [], List.Forall₂.nil => List.Forall₂.nil
  | row :: M, p :: rows, List.Forall₂.cons hp hrest => by
    simp only [filterPosRows, List.filter_cons]
    split_ifs
    · exact List.Forall₂.cons hp (filterPosRows_spec n M rows hrest)
    · exact filterPosRows_spec n M rows hrest

private theorem colSum_filterPosRows {J : Type*} (n j : ℕ) :
    ∀ (M : List (List ℕ)) (rows : List (J × ℕ)),
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M rows →
      colSum (filterPosRows M rows) j = colSum M j
  | _, [], List.Forall₂.nil => rfl
  | row :: M, p :: rows, List.Forall₂.cons hp hrest => by
    simp only [filterPosRows, colSum_cons]
    split_ifs with hpos
    · simp only [colSum_cons]
      exact congrArg (row.getD j 0 + ·) (colSum_filterPosRows n j M rows hrest)
    · have hp0 : p.2 = 0 := by simp at hpos; omega
      have hrow0 : row.getD j 0 = 0 := by
        have hle := getD_le_sum row j
        omega
      rw [hrow0, zero_add]
      exact colSum_filterPosRows n j M rows hrest

private theorem filterPosRows_inj {J : Type*} (n : ℕ) :
    ∀ (M₁ M₂ : List (List ℕ)) (rows : List (J × ℕ)),
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M₁ rows →
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M₂ rows →
      filterPosRows M₁ rows = filterPosRows M₂ rows →
      M₁ = M₂
  | _, _, [], List.Forall₂.nil, List.Forall₂.nil, _ => rfl
  | r₁ :: M₁, r₂ :: M₂, p :: rows,
    List.Forall₂.cons hp₁ hrest₁, List.Forall₂.cons hp₂ hrest₂, heq => by
    simp only [filterPosRows] at heq
    split_ifs at heq with hpos
    · rcases List.cons.inj heq with ⟨rfl, htail⟩
      exact congrArg (r₁ :: ·) (filterPosRows_inj n M₁ M₂ rows hrest₁ hrest₂ htail)
    · have hp0 : p.2 = 0 := by simp at hpos; omega
      have hr₁ : r₁ = List.replicate n 0 := by
        rw [← hp₁.1]
        exact eq_replicate_zero_of_sum_eq_zero r₁ (hp₁.2.trans hp0)
      have hr₂ : r₂ = List.replicate n 0 := by
        rw [← hp₂.1]
        exact eq_replicate_zero_of_sum_eq_zero r₂ (hp₂.2.trans hp0)
      rw [hr₁, hr₂]
      exact congrArg (List.replicate n 0 :: ·)
        (filterPosRows_inj n M₁ M₂ rows hrest₁ hrest₂ heq)

/-- Project a single row to positions where `caps` is positive. -/
private def filterPosColsRow : List ℕ → List ℕ → List ℕ
  | x :: xs, c :: cs =>
    if decide (0 < c) then x :: filterPosColsRow xs cs else filterPosColsRow xs cs
  | _, _ => []

/-- Project all rows of a matrix to columns with positive capacity in `caps`. -/
private def filterPosCols (M : List (List ℕ)) (caps : List ℕ) : List (List ℕ) :=
  M.map fun row => filterPosColsRow row caps

private theorem filterPosColsRow_sum_le :
    ∀ (row caps : List ℕ), (filterPosColsRow row caps).sum ≤ row.sum
  | [], _ => Nat.zero_le 0
  | row, [] => by cases row <;> simp [filterPosColsRow]
  | x :: xs, c :: cs => by
    simp only [filterPosColsRow, List.sum_cons]
    split_ifs
    · simp only [List.sum_cons]
      exact Nat.add_le_add_left (filterPosColsRow_sum_le xs cs) x
    · exact le_trans (filterPosColsRow_sum_le xs cs) (Nat.le_add_left _ _)

private theorem filterPosColsRow_length :
    ∀ (row caps : List ℕ), row.length = caps.length →
      (filterPosColsRow row caps).length = (caps.filter fun c => decide (0 < c)).length
  | [], [], _ => rfl
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, c :: cs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [filterPosColsRow, List.filter_cons]
    split_ifs
    · simp [filterPosColsRow_length xs cs h]
    · exact filterPosColsRow_length xs cs h

private theorem filterPosColsRow_sum :
    ∀ (row caps : List ℕ), row.length = caps.length →
      (∀ j, j < caps.length → caps.getD j 0 = 0 → row.getD j 0 = 0) →
      (filterPosColsRow row caps).sum = row.sum
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, c :: cs, hlen, hzero => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hzero' : ∀ j, j < cs.length → cs.getD j 0 = 0 → xs.getD j 0 = 0 := by
      intro j hj hc0
      simpa using hzero (j + 1) (Nat.succ_lt_succ hj) (by simpa using hc0)
    simp only [filterPosColsRow, List.sum_cons]
    split_ifs with hc
    · simp only [List.sum_cons]
      exact congrArg (x + ·) (filterPosColsRow_sum xs cs hlen hzero')
    · have hc0 : c = 0 := by simp at hc; omega
      have hx0 : x = 0 := by simpa using hzero 0 (Nat.zero_lt_succ _) (by simpa using hc0)
      rw [hx0, zero_add]
      exact filterPosColsRow_sum xs cs hlen hzero'

private theorem filterPosColsRow_inj :
    ∀ (r₁ r₂ caps : List ℕ),
      r₁.length = caps.length →
      r₂.length = caps.length →
      (∀ j, j < caps.length → caps.getD j 0 = 0 → r₁.getD j 0 = 0 ∧ r₂.getD j 0 = 0) →
      filterPosColsRow r₁ caps = filterPosColsRow r₂ caps →
      r₁ = r₂
  | [], [], [], _, _, _, _ => rfl
  | _ :: _, _, [], h₁, _, _, _ => by simp at h₁
  | [], _, _ :: _, h₁, _, _, _ => by simp at h₁
  | _, _ :: _, [], _, h₂, _, _ => by simp at h₂
  | _, [], _ :: _, _, h₂, _, _ => by simp at h₂
  | x₁ :: xs₁, x₂ :: xs₂, c :: cs, h₁, h₂, hzero, heq => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h₁ h₂
    have hzero' : ∀ j, j < cs.length → cs.getD j 0 = 0 → xs₁.getD j 0 = 0 ∧ xs₂.getD j 0 = 0 := by
      intro j hj hc0
      simpa using hzero (j + 1) (Nat.succ_lt_succ hj) (by simpa using hc0)
    simp only [filterPosColsRow] at heq
    split_ifs at heq with hc
    · rcases List.cons.inj heq with ⟨rfl, htail⟩
      exact congrArg (x₁ :: ·) (filterPosColsRow_inj xs₁ xs₂ cs h₁ h₂ hzero' htail)
    · have hc0 : c = 0 := by simp at hc; omega
      obtain ⟨hx₁, hx₂⟩ := hzero 0 (Nat.zero_lt_succ _) (by simpa using hc0)
      simp only [List.getD_cons_zero] at hx₁ hx₂
      rw [hx₁, hx₂]
      exact congrArg (0 :: ·) (filterPosColsRow_inj xs₁ xs₂ cs h₁ h₂ hzero' heq)

/-- Exact column-sum transport under `filterPosCols`: if every column sum of `M` equals `caps`,
then every column sum of `filterPosCols M caps` equals `caps.filter (0 < ·)`. -/
private theorem colSum_filterPosCols_eq :
    ∀ (caps : List ℕ) (M : List (List ℕ)),
      (∀ row ∈ M, row.length = caps.length) →
      (∀ j, j < caps.length → colSum M j = caps.getD j 0) →
      ∀ j, j < (caps.filter fun c => decide (0 < c)).length →
        colSum (filterPosCols M caps) j = (caps.filter fun c => decide (0 < c)).getD j 0
  | [], _, _, _, j, hj => (Nat.not_lt_zero j hj).elim
  | c :: cs, M, hlen, hcol, j, hj => by
    have htail_len : ∀ row ∈ M.map List.tail, row.length = cs.length := by
      intro t ht
      rcases List.mem_map.mp ht with ⟨row, hrow, rfl⟩
      have hr := hlen row hrow
      cases row with
      | nil => simp at hr
      | cons _ xs => simpa using hr
    have htail_col : ∀ k, k < cs.length → colSum (M.map List.tail) k = cs.getD k 0 := by
      intro k hk
      have hmap : (M.map List.tail).map (fun row => row.getD k 0) =
          M.map (fun row => row.getD (k + 1) 0) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro row hrow
        have hr := hlen row hrow
        cases row with
        | nil => simp at hr
        | cons _ xs => rfl
      unfold colSum
      rw [hmap]
      simpa [colSum] using hcol (k + 1) (Nat.succ_lt_succ hk)
    by_cases hc : 0 < c
    · simp only [List.filter_cons, decide_eq_true hc, ↓reduceIte] at hj ⊢
      cases j with
      | zero =>
        simp only [List.getD_cons_zero]
        have hhead : (filterPosCols M (c :: cs)).map (fun row => row.getD 0 0) =
            M.map (fun row => row.getD 0 0) := by
          unfold filterPosCols
          rw [List.map_map]
          apply List.map_congr_left
          intro row hrow
          have hr := hlen row hrow
          cases row with
          | nil => simp at hr
          | cons x xs => simp [filterPosColsRow, hc]
        unfold colSum
        rw [hhead]
        simpa [colSum] using hcol 0 (Nat.zero_lt_succ _)
      | succ j =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
        simp only [List.getD_cons_succ]
        have hsucc : (filterPosCols M (c :: cs)).map (fun row => row.getD (j + 1) 0) =
            (filterPosCols (M.map List.tail) cs).map (fun row => row.getD j 0) := by
          unfold filterPosCols
          rw [List.map_map, List.map_map, List.map_map]
          apply List.map_congr_left
          intro row hrow
          have hr := hlen row hrow
          cases row with
          | nil => simp at hr
          | cons x xs => simp [filterPosColsRow, hc]
        have heq : colSum (filterPosCols M (c :: cs)) (j + 1) =
            colSum (filterPosCols (M.map List.tail) cs) j := by
          unfold colSum
          rw [hsucc]
        rw [heq]
        exact colSum_filterPosCols_eq cs (M.map List.tail) htail_len htail_col j hj
    · simp only [List.filter_cons, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte] at hj ⊢
      have hdrop : filterPosCols M (c :: cs) = filterPosCols (M.map List.tail) cs := by
        unfold filterPosCols
        rw [List.map_map]
        apply List.map_congr_left
        intro row hrow
        have hr := hlen row hrow
        cases row with
        | nil => simp at hr
        | cons x xs => simp [filterPosColsRow, hc]
      rw [hdrop]
      exact colSum_filterPosCols_eq cs (M.map List.tail) htail_len htail_col j hj

private theorem row_zero_of_colSum_zero :
    ∀ (M : List (List ℕ)) (j : ℕ), colSum M j = 0 → ∀ row ∈ M, row.getD j 0 = 0
  | [], _, _, _, h => (List.not_mem_nil h).elim
  | row :: M, j, hsum, r, hr => by
    simp only [colSum_cons, Nat.add_eq_zero_iff] at hsum
    rcases List.mem_cons.mp hr with rfl | hrest
    · exact hsum.1
    · exact row_zero_of_colSum_zero M j hsum.2 r hrest

private theorem filterPosCols_inj (caps : List ℕ) :
    ∀ (M₁ M₂ : List (List ℕ)),
      M₁.length = M₂.length →
      (∀ row ∈ M₁, row.length = caps.length) →
      (∀ row ∈ M₂, row.length = caps.length) →
      (∀ j, j < caps.length → colSum M₁ j = caps.getD j 0) →
      (∀ j, j < caps.length → colSum M₂ j = caps.getD j 0) →
      filterPosCols M₁ caps = filterPosCols M₂ caps →
      M₁ = M₂ := by
  intro M₁ M₂ hMlen hlen₁ hlen₂ hcol₁ hcol₂ heq
  have hzero₁ : ∀ row ∈ M₁, ∀ j, j < caps.length → caps.getD j 0 = 0 → row.getD j 0 = 0 := by
    intro row hrow j hj hc0
    exact row_zero_of_colSum_zero M₁ j ((hcol₁ j hj).trans hc0) row hrow
  have hzero₂ : ∀ row ∈ M₂, ∀ j, j < caps.length → caps.getD j 0 = 0 → row.getD j 0 = 0 := by
    intro row hrow j hj hc0
    exact row_zero_of_colSum_zero M₂ j ((hcol₂ j hj).trans hc0) row hrow
  apply List.ext_getElem hMlen
  intro i hi₁ hi₂
  have hmap_i : (filterPosCols M₁ caps)[i]'(by simp [filterPosCols, hi₁]) =
      (filterPosCols M₂ caps)[i]'(by simp [filterPosCols, hi₂]) := by
    simp [heq]
  simp only [filterPosCols, List.getElem_map] at hmap_i
  exact filterPosColsRow_inj M₁[i] M₂[i] caps
    (hlen₁ M₁[i] (List.getElem_mem hi₁))
    (hlen₂ M₂[i] (List.getElem_mem hi₂))
    (fun j hj hc0 => ⟨hzero₁ M₁[i] (List.getElem_mem hi₁) j hj hc0,
                      hzero₂ M₂[i] (List.getElem_mem hi₂) j hj hc0⟩)
    hmap_i

/-- Two equal-length nonempty natural lists with the same sum that agree on the first `n - 1`
positions are equal everywhere. -/
private theorem list_eq_of_prefix_and_sum :
    ∀ (xs ys : List ℕ),
      xs.length = ys.length →
      1 ≤ xs.length →
      xs.sum = ys.sum →
      (∀ k, k < xs.length - 1 → xs.getD k 0 = ys.getD k 0) →
      xs = ys
  | [], _, _, hpos, _, _ => (Nat.not_lt_zero _ hpos).elim
  | _ :: _, [], hlen, _, _, _ => by simp at hlen
  | [x], [y], _, _, hsum, _ => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    subst hsum
    rfl
  | [_], _ :: _ :: _, hlen, _, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _, _ => by simp at hlen
  | x :: x₂ :: xs, y :: y₂ :: ys, hlen, _, hsum, hpref => by
    have h0 : x = y := by
      simpa using hpref 0 (by simp)
    subst h0
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.sum_cons] at hsum
    have hsum' : (x₂ :: xs).sum = (y₂ :: ys).sum := by
      simpa only [List.sum_cons] using (Nat.add_left_cancel hsum)
    have hpref' : ∀ k, k < (x₂ :: xs).length - 1 →
        (x₂ :: xs).getD k 0 = (y₂ :: ys).getD k 0 := by
      intro k hk
      have hk1 : k + 1 < (x :: x₂ :: xs).length - 1 := by
        simp only [List.length_cons] at hk ⊢
        omega
      simpa using hpref (k + 1) hk1
    exact congrArg (x :: ·)
      (list_eq_of_prefix_and_sum (x₂ :: xs) (y₂ :: ys)
        (by simp [hlen]) (by simp) hsum' hpref')

private def getEntry (M : List (List ℕ)) (i j : ℕ) : ℕ :=
  (M.getD i []).getD j 0

private theorem getEntry_eq_of_upper_left (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (M₁ M₂ : List (List ℕ))
    (hlen₁ : M₁.length = a) (hlen₂ : M₂.length = a)
    (hrowlen₁ : ∀ row ∈ M₁, row.length = b)
    (hrowlen₂ : ∀ row ∈ M₂, row.length = b)
    (hrowsum : ∀ i, i < a → (M₁.getD i []).sum = (M₂.getD i []).sum)
    (hcolsum : ∀ j, j < b → colSum M₁ j = colSum M₂ j)
    (hupper : ∀ i, i < a - 1 → ∀ j, j < b - 1 → getEntry M₁ i j = getEntry M₂ i j) :
    M₁ = M₂ := by
  have hrows_pref : ∀ i, i < a - 1 → M₁.getD i [] = M₂.getD i [] := by
    intro i hi
    have hia : i < a := by omega
    have hi₁ : i < M₁.length := hlen₁ ▸ hia
    have hi₂ : i < M₂.length := hlen₂ ▸ hia
    have hr₁_len : (M₁.getD i []).length = b := by
      rw [List.getD_eq_getElem _ _ hi₁]
      exact hrowlen₁ M₁[i] (List.getElem_mem hi₁)
    have hr₂_len : (M₂.getD i []).length = b := by
      rw [List.getD_eq_getElem _ _ hi₂]
      exact hrowlen₂ M₂[i] (List.getElem_mem hi₂)
    apply list_eq_of_prefix_and_sum (M₁.getD i []) (M₂.getD i [])
      (hr₁_len.trans hr₂_len.symm) (hr₁_len ▸ hb) (hrowsum i hia)
    intro j hj
    rw [hr₁_len] at hj
    exact hupper i hi j hj
  have hcols_all : ∀ j, j < b →
      M₁.map (fun row => row.getD j 0) = M₂.map (fun row => row.getD j 0) := by
    intro j hj
    apply list_eq_of_prefix_and_sum
      (M₁.map fun row => row.getD j 0)
      (M₂.map fun row => row.getD j 0)
      (by simp [hlen₁, hlen₂])
      (by simp [hlen₁, ha])
      (by simpa only [colSum] using hcolsum j hj)
    intro i hi
    simp only [List.length_map, hlen₁] at hi
    have hia : i < a := by omega
    have hi₁ : i < M₁.length := hlen₁ ▸ hia
    have hi₂ : i < M₂.length := hlen₂ ▸ hia
    have hg₁ : (M₁.map fun row => row.getD j 0).getD i 0 = (M₁.getD i []).getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hi₁]), List.getD_eq_getElem _ _ hi₁]
      simp
    have hg₂ : (M₂.map fun row => row.getD j 0).getD i 0 = (M₂.getD i []).getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simp [hi₂]), List.getD_eq_getElem _ _ hi₂]
      simp
    rw [hg₁, hg₂, hrows_pref i hi]
  apply List.ext_getElem (hlen₁.trans hlen₂.symm)
  intro i hi₁ hi₂
  have hr₁_len : M₁[i].length = b := hrowlen₁ M₁[i] (List.getElem_mem hi₁)
  have hr₂_len : M₂[i].length = b := hrowlen₂ M₂[i] (List.getElem_mem hi₂)
  apply List.ext_getElem (hr₁_len.trans hr₂_len.symm)
  intro j hj₁ hj₂
  have hjb : j < b := hr₁_len ▸ hj₁
  have hcol_i := congrArg (fun l => l[i]?) (hcols_all j hjb)
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
    Option.map_some, Option.some.injEq] at hcol_i
  rw [List.getD_eq_getElem _ _ hj₁, List.getD_eq_getElem _ _ hj₂] at hcol_i
  exact hcol_i

private theorem sum_forall₂_le {J : Type*} :
    ∀ (M : List (List ℕ)) (rows : List (J × ℕ)),
      List.Forall₂ (fun row p => row.sum = p.2) M rows →
      ∀ row ∈ M, row.sum ≤ (rows.map Prod.snd).sum
  | _, [], List.Forall₂.nil, _, h => (List.not_mem_nil h).elim
  | r :: M, p :: rows, List.Forall₂.cons hp hrest, row, hrow => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hrow with rfl | hmem
    · omega
    · exact le_trans (sum_forall₂_le M rows hrest row hmem) (Nat.le_add_left _ _)

private theorem forall₂_row_len {J : Type*} (n : ℕ) :
    ∀ {M : List (List ℕ)} {rows : List (J × ℕ)},
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M rows →
      ∀ row ∈ M, row.length = n
  | _, [], List.Forall₂.nil, _, h => (List.not_mem_nil h).elim
  | r :: M, _ :: _, List.Forall₂.cons hp hrest, row, hrow => by
    rcases List.mem_cons.mp hrow with rfl | hmem
    · exact hp.1
    · exact forall₂_row_len n hrest row hmem

private theorem forall₂_getD_sum_eq {J : Type*} (n : ℕ) :
    ∀ {M₁ M₂ : List (List ℕ)} {rows : List (J × ℕ)} (i : ℕ),
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M₁ rows →
      List.Forall₂ (fun row p => row.length = n ∧ row.sum = p.2) M₂ rows →
      i < rows.length →
      (M₁.getD i []).sum = (M₂.getD i []).sum
  | _, _, [], _, _, _, hi => (Nat.not_lt_zero _ hi).elim
  | _ :: _, _ :: _, _ :: _, 0, List.Forall₂.cons hp₁ _, List.Forall₂.cons hp₂ _, _ => by
    simp [hp₁.2, hp₂.2]
  | _ :: M₁, _ :: M₂, _ :: rows, i + 1,
    List.Forall₂.cons _ h₁, List.Forall₂.cons _ h₂, hi => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    simpa using forall₂_getD_sum_eq n i h₁ h₂ hi

/-- **Eq. (4) — Fixed-Marginal Legal Table Count Bound**:
Allowing explicit zero-marginal axes, if `rows` has `a ≥ 1` positive-marginal entries,
`caps` (`caps.length = bs.length`) has `b ≥ 1` positive-marginal entries, and total row mass
is at most `m`, then `tableChoices K bs rows caps` emits at most `(m + 1) ^ ((a - 1) * (b - 1))`
legal tables. -/
theorem tableChoices_length_le_box {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) (m : ℕ)
    (hlen : caps.length = bs.length)
    (hm : (rows.map Prod.snd).sum ≤ m)
    (ha : 1 ≤ (rows.filter fun p => decide (0 < p.2)).length)
    (hb : 1 ≤ (caps.filter fun c => decide (0 < c)).length) :
    (tableChoices K bs rows caps).length ≤
      (m + 1) ^ (((rows.filter fun p => decide (0 < p.2)).length - 1) *
        ((caps.filter fun c => decide (0 < c)).length - 1)) := by
  classical
  let a := (rows.filter fun p => decide (0 < p.2)).length
  let b := (caps.filter fun c => decide (0 < c)).length
  let L := tableChoices K bs rows caps
  let reduce : List (List ℕ) → List (List ℕ) :=
    fun M => filterPosCols (filterPosRows M rows) caps
  have hentry_lt : ∀ M ∈ L, ∀ i j, getEntry (reduce M) i j < m + 1 := by
    intro M hM i j
    obtain ⟨hfor, _⟩ := (mem_tableChoices_iff K bs rows caps hlen M).mp hM
    have hfor_sum : List.Forall₂ (fun row p => row.sum = p.2) M rows :=
      hfor.imp fun _ _ h => h.2.1
    by_cases hi : i < (reduce M).length
    · unfold getEntry
      rw [List.getD_eq_getElem _ _ hi]
      have hmem_red : (reduce M)[i] ∈ reduce M := List.getElem_mem hi
      rcases List.mem_map.mp hmem_red with ⟨row, hrow_pos, hrow_eq⟩
      have hrow_in_M : row ∈ M := mem_of_mem_filterPosRows hrow_pos
      have h1 : ((reduce M)[i]).getD j 0 ≤ ((reduce M)[i]).sum := getD_le_sum _ j
      have h2 : ((reduce M)[i]).sum ≤ row.sum := by
        rw [← hrow_eq]
        exact filterPosColsRow_sum_le row caps
      have h3 : row.sum ≤ (rows.map Prod.snd).sum := sum_forall₂_le M rows hfor_sum row hrow_in_M
      omega
    · unfold getEntry
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
      simp
  let upperBlock : Fin L.length → (Fin (a - 1) × Fin (b - 1) → Fin (m + 1)) :=
    fun idx p => ⟨getEntry (reduce L[idx.1]) p.1.1 p.2.1,
      hentry_lt L[idx.1] (List.getElem_mem idx.2) p.1.1 p.2.1⟩
  have hupper_inj : Function.Injective upperBlock := by
    intro idx₁ idx₂ hfeq
    have hM₁ : L[idx₁.1] ∈ L := List.getElem_mem idx₁.2
    have hM₂ : L[idx₂.1] ∈ L := List.getElem_mem idx₂.2
    obtain ⟨hfor₁, hcol₁⟩ := (mem_tableChoices_iff K bs rows caps hlen L[idx₁.1]).mp hM₁
    obtain ⟨hfor₂, hcol₂⟩ := (mem_tableChoices_iff K bs rows caps hlen L[idx₂.1]).mp hM₂
    have hfw₁ : List.Forall₂ (fun row p => row.length = caps.length ∧ row.sum = p.2)
        L[idx₁.1] rows := hfor₁.imp fun _ _ h => ⟨h.1.trans hlen.symm, h.2.1⟩
    have hfw₂ : List.Forall₂ (fun row p => row.length = caps.length ∧ row.sum = p.2)
        L[idx₂.1] rows := hfor₂.imp fun _ _ h => ⟨h.1.trans hlen.symm, h.2.1⟩
    let P₁ := filterPosRows L[idx₁.1] rows
    let P₂ := filterPosRows L[idx₂.1] rows
    have hP₁_spec := filterPosRows_spec caps.length L[idx₁.1] rows hfw₁
    have hP₂_spec := filterPosRows_spec caps.length L[idx₂.1] rows hfw₂
    have hP₁_len : P₁.length = a := hP₁_spec.length_eq
    have hP₂_len : P₂.length = a := hP₂_spec.length_eq
    have hP₁_rlen : ∀ row ∈ P₁, row.length = caps.length := forall₂_row_len caps.length hP₁_spec
    have hP₂_rlen : ∀ row ∈ P₂, row.length = caps.length := forall₂_row_len caps.length hP₂_spec
    have hP₁_col : ∀ j, j < caps.length → colSum P₁ j = caps.getD j 0 := by
      intro j hj
      rw [colSum_filterPosRows caps.length j L[idx₁.1] rows hfw₁, hcol₁ j (hlen ▸ hj)]
    have hP₂_col : ∀ j, j < caps.length → colSum P₂ j = caps.getD j 0 := by
      intro j hj
      rw [colSum_filterPosRows caps.length j L[idx₂.1] rows hfw₂, hcol₂ j (hlen ▸ hj)]
    have hR_eq : reduce L[idx₁.1] = reduce L[idx₂.1] := by
      apply getEntry_eq_of_upper_left a b ha hb (reduce L[idx₁.1]) (reduce L[idx₂.1])
      · simp [reduce, filterPosCols, P₁, hP₁_len]
      · simp [reduce, filterPosCols, P₂, hP₂_len]
      · intro row hrow
        rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
        exact filterPosColsRow_length r caps (hP₁_rlen r hr)
      · intro row hrow
        rcases List.mem_map.mp hrow with ⟨r, hr, rfl⟩
        exact filterPosColsRow_length r caps (hP₂_rlen r hr)
      · intro i hi
        have hi₁ : i < P₁.length := hP₁_len ▸ hi
        have hi₂ : i < P₂.length := hP₂_len ▸ hi
        have hg₁ : (reduce L[idx₁.1]).getD i [] = filterPosColsRow P₁[i] caps := by
          rw [List.getD_eq_getElem _ _ (by simp [reduce, filterPosCols, P₁, hi₁])]
          simp [reduce, filterPosCols, P₁]
        have hg₂ : (reduce L[idx₂.1]).getD i [] = filterPosColsRow P₂[i] caps := by
          rw [List.getD_eq_getElem _ _ (by simp [reduce, filterPosCols, P₂, hi₂])]
          simp [reduce, filterPosCols, P₂]
        rw [hg₁, hg₂]
        have hz₁ : ∀ j, j < caps.length → caps.getD j 0 = 0 → P₁[i].getD j 0 = 0 :=
          fun j hj hc0 => row_zero_of_colSum_zero P₁ j ((hP₁_col j hj).trans hc0) P₁[i]
            (List.getElem_mem hi₁)
        have hz₂ : ∀ j, j < caps.length → caps.getD j 0 = 0 → P₂[i].getD j 0 = 0 :=
          fun j hj hc0 => row_zero_of_colSum_zero P₂ j ((hP₂_col j hj).trans hc0) P₂[i]
            (List.getElem_mem hi₂)
        rw [filterPosColsRow_sum P₁[i] caps (hP₁_rlen P₁[i] (List.getElem_mem hi₁)) hz₁,
            filterPosColsRow_sum P₂[i] caps (hP₂_rlen P₂[i] (List.getElem_mem hi₂)) hz₂]
        have hd₁ : P₁[i] = P₁.getD i [] := (List.getD_eq_getElem P₁ [] hi₁).symm
        have hd₂ : P₂[i] = P₂.getD i [] := (List.getD_eq_getElem P₂ [] hi₂).symm
        rw [hd₁, hd₂]
        exact forall₂_getD_sum_eq caps.length i hP₁_spec hP₂_spec hi
      · intro j hj
        rw [colSum_filterPosCols_eq caps P₁ hP₁_rlen hP₁_col j hj,
            colSum_filterPosCols_eq caps P₂ hP₂_rlen hP₂_col j hj]
      · intro i hi j hj
        have hpt := congrFun hfeq (⟨i, hi⟩, ⟨j, hj⟩)
        exact congrArg Fin.val hpt
    have hP_eq : P₁ = P₂ :=
      filterPosCols_inj caps P₁ P₂ (hP₁_len.trans hP₂_len.symm) hP₁_rlen hP₂_rlen
        hP₁_col hP₂_col hR_eq
    have hL_eq : L[idx₁.1] = L[idx₂.1] :=
      filterPosRows_inj caps.length L[idx₁.1] L[idx₂.1] rows hfw₁ hfw₂ hP_eq
    have hnodup : L.Nodup := tableChoices_nodup K bs rows caps
    exact Fin.ext ((hnodup.getElem_inj_iff (hi := idx₁.2) (hj := idx₂.2)).mp hL_eq)
  have hcard := Fintype.card_le_of_injective upperBlock hupper_inj
  simpa [L, a, b, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin] using hcard

private theorem denoteHist_card : ∀ (e : HistEntries), (denoteHist e).card = (e.map Prod.snd).sum
  | [] => rfl
  | (t, k) :: rest => by
    simp [denoteHist, denoteHist_card rest]

/-- **Corollary (`histJoinTables_length_le`)**:
For valid histograms `p, c` with `(denoteHist p).card = m`, `1 ≤ p.length`, and `1 ≤ c.length`,
`(histJoinTables p c).length ≤ (m + 1) ^ ((p.length - 1) * (c.length - 1))`. -/
theorem histJoinTables_length_le (p c : HistEntries) (m : ℕ)
    (hp : ValidHistEntries p) (hc : ValidHistEntries c)
    (hm : (denoteHist p).card = m)
    (hp_len : 1 ≤ p.length) (hc_len : 1 ≤ c.length) :
    (histJoinTables p c).length ≤ (m + 1) ^ ((p.length - 1) * (c.length - 1)) := by
  unfold histJoinTables
  have hp_filt : (p.filter fun kv => decide (0 < kv.2)) = p :=
    List.filter_eq_self.mpr fun kv hkv => decide_eq_true (hp.2 kv hkv)
  have hc_filt : ((c.map Prod.snd).filter fun x => decide (0 < x)) = c.map Prod.snd := by
    apply List.filter_eq_self.mpr
    intro x hx
    rcases List.mem_map.mp hx with ⟨kv, hkv, rfl⟩
    exact decide_eq_true (hc.2 kv hkv)
  have hm_sum : (p.map Prod.snd).sum ≤ m := by
    rw [← denoteHist_card p, hm]
  have hbox := tableChoices_length_le_box K_in_bool (c.map Prod.fst) p (c.map Prod.snd) m
    (by simp) hm_sum
    (by rw [hp_filt]; exact hp_len)
    (by rw [hc_filt, List.length_map]; exact hc_len)
  simpa [hp_filt, hc_filt] using hbox

end BoxBound

/-! ## Section 3: Exact Recurrence `rowSearchCalls` & Single-Pass `EnumStats` -/

section EnumeratorStats

/-- Exact recursive call count specification of `rowChoices`. -/
def rowSearchCalls : Nat → List (Bool × Nat) → Nat
  | _, [] => 1
  | r, (ok, cap) :: cs =>
    let hi := if ok then min r cap else 0
    1 + ((List.range (hi + 1)).map (fun n => rowSearchCalls (r - n) cs)).sum

/-- Call, branch, and output statistics for transport-table enumeration. -/
structure EnumStats where
  pairCalls : ℕ := 0
  tableCalls : ℕ := 0
  tableBranches : ℕ := 0
  rowEnumStarts : ℕ := 0
  rowCalls : ℕ := 0
  rowBranches : ℕ := 0
  tablesEmitted : ℕ := 0
  deriving DecidableEq, Repr

/-- Zero statistics record. -/
def EnumStats.zero : EnumStats := {}

instance : Zero EnumStats := ⟨EnumStats.zero⟩

/-- Fieldwise addition of `EnumStats`. -/
def EnumStats.add (a b : EnumStats) : EnumStats :=
  { pairCalls := a.pairCalls + b.pairCalls
    tableCalls := a.tableCalls + b.tableCalls
    tableBranches := a.tableBranches + b.tableBranches
    rowEnumStarts := a.rowEnumStarts + b.rowEnumStarts
    rowCalls := a.rowCalls + b.rowCalls
    rowBranches := a.rowBranches + b.rowBranches
    tablesEmitted := a.tablesEmitted + b.tablesEmitted }

instance : Add EnumStats := ⟨EnumStats.add⟩

@[simp] theorem EnumStats.zero_pairCalls : (0 : EnumStats).pairCalls = 0 := rfl
@[simp] theorem EnumStats.zero_tableCalls : (0 : EnumStats).tableCalls = 0 := rfl
@[simp] theorem EnumStats.zero_tableBranches : (0 : EnumStats).tableBranches = 0 := rfl
@[simp] theorem EnumStats.zero_rowEnumStarts : (0 : EnumStats).rowEnumStarts = 0 := rfl
@[simp] theorem EnumStats.zero_rowCalls : (0 : EnumStats).rowCalls = 0 := rfl
@[simp] theorem EnumStats.zero_rowBranches : (0 : EnumStats).rowBranches = 0 := rfl
@[simp] theorem EnumStats.zero_tablesEmitted : (0 : EnumStats).tablesEmitted = 0 := rfl

@[simp] theorem EnumStats.add_pairCalls (a b : EnumStats) :
    (a + b).pairCalls = a.pairCalls + b.pairCalls := rfl
@[simp] theorem EnumStats.add_tableCalls (a b : EnumStats) :
    (a + b).tableCalls = a.tableCalls + b.tableCalls := rfl
@[simp] theorem EnumStats.add_tableBranches (a b : EnumStats) :
    (a + b).tableBranches = a.tableBranches + b.tableBranches := rfl
@[simp] theorem EnumStats.add_rowEnumStarts (a b : EnumStats) :
    (a + b).rowEnumStarts = a.rowEnumStarts + b.rowEnumStarts := rfl
@[simp] theorem EnumStats.add_rowCalls (a b : EnumStats) :
    (a + b).rowCalls = a.rowCalls + b.rowCalls := rfl
@[simp] theorem EnumStats.add_rowBranches (a b : EnumStats) :
    (a + b).rowBranches = a.rowBranches + b.rowBranches := rfl
@[simp] theorem EnumStats.add_tablesEmitted (a b : EnumStats) :
    (a + b).tablesEmitted = a.tablesEmitted + b.tablesEmitted := rfl

/-- Forest call-accounting invariant for `EnumStats`. -/
def EnumStats.Inv (st : EnumStats) : Prop :=
  st.tableCalls = st.pairCalls + st.tableBranches ∧
  st.rowCalls = st.rowEnumStarts + st.rowBranches

theorem EnumStats.inv_zero : EnumStats.Inv (0 : EnumStats) :=
  ⟨rfl, rfl⟩

theorem EnumStats.inv_add {a b : EnumStats}
    (ha : EnumStats.Inv a) (hb : EnumStats.Inv b) :
    EnumStats.Inv (a + b) := by
  rcases ha with ⟨hta, hra⟩
  rcases hb with ⟨htb, hrb⟩
  refine ⟨?_, ?_⟩ <;> simp only [add_tableCalls, add_pairCalls, add_tableBranches,
    add_rowCalls, add_rowEnumStarts, add_rowBranches] <;> omega

/-- Single-pass counted single-row enumerator returning `(rows, rowCalls, rowBranches)`
in one traversal without invoking `rowChoices` or `rowSearchCalls`. -/
def rowChoicesCounted : ℕ → List (Bool × ℕ) → List (List ℕ) × ℕ × ℕ
  | r, [] => (if r = 0 then [[]] else [], 1, 0)
  | r, (ok, cap) :: cs =>
    let hi := if ok then min r cap else 0
    let children := (List.range (hi + 1)).map fun n => (n, rowChoicesCounted (r - n) cs)
    (children.flatMap (fun p => p.2.1.map (List.cons p.1)),
     1 + (children.map (fun p => p.2.2.1)).sum,
     (hi + 1) + (children.map (fun p => p.2.2.2)).sum)

/-- Erasure theorem: `rowChoicesCounted` produces the exact ordered row list of `rowChoices`. -/
theorem rowChoicesCounted_fst (r : ℕ) (cs : List (Bool × ℕ)) :
    (rowChoicesCounted r cs).1 = rowChoices r cs := by
  induction cs generalizing r with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨ok, cap⟩
    simp only [rowChoicesCounted, rowChoices, List.flatMap_map]
    congr 1
    funext n
    rw [ih (r - n)]

/-- Call count of `rowChoicesCounted` matches `rowSearchCalls`. -/
theorem rowChoicesCounted_calls (r : ℕ) (cs : List (Bool × ℕ)) :
    (rowChoicesCounted r cs).2.1 = rowSearchCalls r cs := by
  induction cs generalizing r with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨ok, cap⟩
    simp only [rowChoicesCounted, rowSearchCalls, List.map_map]
    congr 2
    apply List.map_congr_left
    intro n _
    exact ih (r - n)

/-- Tree identity for single-row search: `rowCalls = 1 + rowBranches`. -/
theorem rowChoicesCounted_branches (r : ℕ) (cs : List (Bool × ℕ)) :
    (rowChoicesCounted r cs).2.1 = 1 + (rowChoicesCounted r cs).2.2 := by
  induction cs generalizing r with
  | nil => rfl
  | cons p cs ih =>
    rcases p with ⟨ok, cap⟩
    simp only [rowChoicesCounted, List.map_map]
    let hi := if ok then min r cap else 0
    have hsum :
        ((List.range (hi + 1)).map (fun n => (rowChoicesCounted (r - n) cs).2.1)).sum =
        (hi + 1) + ((List.range (hi + 1)).map (fun n => (rowChoicesCounted (r - n) cs).2.2)).sum := by
      have hcongr :
          (List.range (hi + 1)).map (fun n => (rowChoicesCounted (r - n) cs).2.1) =
          (List.range (hi + 1)).map (fun n => 1 + (rowChoicesCounted (r - n) cs).2.2) := by
        apply List.map_congr_left
        intro n _
        exact ih (r - n)
      rw [hcongr, List.sum_map_add]
      simp
    change 1 + ((List.range (hi + 1)).map (fun n => (rowChoicesCounted (r - n) cs).2.1)).sum =
      1 + ((hi + 1) + ((List.range (hi + 1)).map (fun n => (rowChoicesCounted (r - n) cs).2.2)).sum)
    rw [hsum]

/-- Recursive body of single-pass counted `tableChoices` (`pairCalls := 0` internally). -/
def tableChoicesCountedAux {J : Type*} (K : J → J → Bool) (bs : List J) :
    List (J × ℕ) → List ℕ → List (List (List ℕ)) × EnumStats
  | [], caps =>
    if caps.all (· == 0) then
      ([[]], { pairCalls := 0, tableCalls := 1, tableBranches := 0,
               rowEnumStarts := 0, rowCalls := 0, rowBranches := 0, tablesEmitted := 1 })
    else
      ([], { pairCalls := 0, tableCalls := 1, tableBranches := 0,
             rowEnumStarts := 0, rowCalls := 0, rowBranches := 0, tablesEmitted := 0 })
  | (a, r) :: rows, caps =>
    let rowSpec := bs.zipWith (fun b c => (K a b, c)) caps
    let (rowsOut, rc, rb) := rowChoicesCounted r rowSpec
    let children := rowsOut.map fun row =>
      (row, tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row))
    (children.flatMap (fun p => p.2.1.map (List.cons p.1)),
     { pairCalls := 0
       tableCalls := 1 + (children.map (fun p => p.2.2.tableCalls)).sum
       tableBranches := rowsOut.length + (children.map (fun p => p.2.2.tableBranches)).sum
       rowEnumStarts := 1 + (children.map (fun p => p.2.2.rowEnumStarts)).sum
       rowCalls := rc + (children.map (fun p => p.2.2.rowCalls)).sum
       rowBranches := rb + (children.map (fun p => p.2.2.rowBranches)).sum
       tablesEmitted := (children.map (fun p => p.2.2.tablesEmitted)).sum })

/-- Top-level single-pass counted `tableChoices` (`pairCalls := 1`). -/
def tableChoicesCounted {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) : List (List (List ℕ)) × EnumStats :=
  let res := tableChoicesCountedAux K bs rows caps
  (res.1, { res.2 with pairCalls := 1 })

/-- Top-level single-pass counted `histJoinTables`. -/
def histJoinTablesCounted (p c : HistEntries) : List (List (List ℕ)) × EnumStats :=
  tableChoicesCounted K_in_bool (c.map Prod.fst) p (c.map Prod.snd)

private theorem tableChoicesCountedAux_props {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) :
    let res := tableChoicesCountedAux K bs rows caps
    res.1 = tableChoices K bs rows caps ∧
    res.2.pairCalls = 0 ∧
    res.2.tablesEmitted = (tableChoices K bs rows caps).length ∧
    res.2.tableCalls = 1 + res.2.tableBranches ∧
    res.2.rowCalls = res.2.rowEnumStarts + res.2.rowBranches := by
  induction rows generalizing caps with
  | nil =>
    dsimp only
    unfold tableChoicesCountedAux tableChoices
    split_ifs <;> simp
  | cons p rows ih =>
    rcases p with ⟨a, r⟩
    dsimp only [tableChoicesCountedAux, tableChoices]
    let rowSpec := bs.zipWith (fun b c => (K a b, c)) caps
    have hrow_fst := rowChoicesCounted_fst r rowSpec
    have hrow_br := rowChoicesCounted_branches r rowSpec
    let rc_res := rowChoicesCounted r rowSpec
    have hf :
        (rc_res.1.map fun row =>
          (row, tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row))).flatMap
          (fun q => q.2.1.map (List.cons q.1)) =
        (rowChoices r rowSpec).flatMap fun row =>
          (tableChoices K bs rows (caps.zipWith (· - ·) row)).map (List.cons row) := by
      rw [List.flatMap_map, ← hrow_fst]
      congr 1
      funext row
      rw [(ih (caps.zipWith (· - ·) row)).1]
    refine ⟨hf, rfl, ?_, ?_, ?_⟩
    · -- `tablesEmitted = (tableChoices ...).length`
      rw [← hf, List.length_flatMap]
      simp only [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro row _
      have hsub := ih (caps.zipWith (· - ·) row)
      simp [hsub.1, hsub.2.2.1]
    · -- `tableCalls = 1 + tableBranches`
      simp only [List.map_map]
      have htc :
          (rc_res.1.map fun row =>
            (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableCalls) =
          (rc_res.1.map fun row =>
            1 + (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableBranches) := by
        apply List.map_congr_left
        intro row _
        exact (ih (caps.zipWith (· - ·) row)).2.2.2.1
      change 1 + (rc_res.1.map fun row =>
          (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableCalls).sum =
        1 + (rc_res.1.length + (rc_res.1.map fun row =>
          (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.tableBranches).sum)
      rw [htc, List.sum_map_add]
      simp
    · -- `rowCalls = rowEnumStarts + rowBranches`
      simp only [List.map_map]
      have hrc :
          (rc_res.1.map fun row =>
            (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowCalls) =
          (rc_res.1.map fun row =>
            (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowEnumStarts +
            (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowBranches) := by
        apply List.map_congr_left
        intro row _
        exact (ih (caps.zipWith (· - ·) row)).2.2.2.2
      change rc_res.2.1 + (rc_res.1.map fun row =>
          (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowCalls).sum =
        (1 + (rc_res.1.map fun row =>
          (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowEnumStarts).sum) +
        (rc_res.2.2 + (rc_res.1.map fun row =>
          (tableChoicesCountedAux K bs rows (caps.zipWith (· - ·) row)).2.rowBranches).sum)
      rw [hrc, List.sum_map_add, hrow_br]
      dsimp only [rc_res]
      omega

/-- Erasure theorem for `tableChoicesCounted`: first projection equals `tableChoices` in order. -/
theorem tableChoicesCounted_fst {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) :
    (tableChoicesCounted K bs rows caps).1 = tableChoices K bs rows caps :=
  (tableChoicesCountedAux_props K bs rows caps).1

/-- Erasure theorem for `histJoinTablesCounted`: first projection equals `histJoinTables` in order. -/
theorem histJoinTablesCounted_fst (p c : HistEntries) :
    (histJoinTablesCounted p c).1 = histJoinTables p c :=
  tableChoicesCounted_fst K_in_bool (c.map Prod.fst) p (c.map Prod.snd)

/-- Structural invariants of `tableChoicesCounted`. -/
theorem tableChoicesCounted_invariants {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) :
    let st := (tableChoicesCounted K bs rows caps).2
    st.pairCalls = 1 ∧
    st.tablesEmitted = (tableChoices K bs rows caps).length ∧
    st.tableCalls = st.pairCalls + st.tableBranches ∧
    st.rowCalls = st.rowEnumStarts + st.rowBranches := by
  obtain ⟨_, _, hem, htc, hrc⟩ := tableChoicesCountedAux_props K bs rows caps
  exact ⟨rfl, hem, htc, hrc⟩

theorem tableChoicesCounted_inv {J : Type*} (K : J → J → Bool) (bs : List J)
    (rows : List (J × ℕ)) (caps : List ℕ) :
    EnumStats.Inv (tableChoicesCounted K bs rows caps).2 := by
  obtain ⟨_, _, htc, hrc⟩ := tableChoicesCounted_invariants K bs rows caps
  exact ⟨htc, hrc⟩

theorem histJoinTablesCounted_inv (p c : HistEntries) :
    EnumStats.Inv (histJoinTablesCounted p c).2 :=
  tableChoicesCounted_inv K_in_bool (c.map Prod.fst) p (c.map Prod.snd)

end EnumeratorStats

/-! ## Section 4: Kernel-Checked Hand-Calculated Regressions -/

section Regressions

/-- Regression 1 (Negative Control): Forbidden unique cell with demand `1`. -/
theorem reg_forbidden_unique_cell :
    tableChoicesCounted (fun _ _ => false) [()] [((), 1)] [1] =
      ([], { pairCalls := 1
             tableCalls := 1
             tableBranches := 0
             rowEnumStarts := 1
             rowCalls := 2
             rowBranches := 1
             tablesEmitted := 0 }) := by
  decide

/-- Regression 2: Double empty histogram join emits a single empty table `[[]]`
with zero row-enumerator calls. -/
theorem reg_double_empty :
    histJoinTablesCounted [] [] =
      ([[]], { pairCalls := 1
               tableCalls := 1
               tableBranches := 0
               rowEnumStarts := 0
               rowCalls := 0
               rowBranches := 0
               tablesEmitted := 1 }) := by
  decide

/-- Regression 3: Explicit zero-marginal axis (`rows = [(false, 1), (true, 0)]`, `caps = [1, 0]`)
has positive support `1 × 1`, box bound `(1 + 1)^((1 - 1) * (1 - 1)) = 1`, and `tablesEmitted = 1`. -/
theorem reg_zero_marginal_axis :
    let rows : List (Bool × ℕ) := [(false, 1), (true, 0)]
    let caps : List ℕ := [1, 0]
    (tableChoices (fun _ _ => true) [false, true] rows caps).length ≤
      (1 + 1) ^ (((rows.filter fun p => decide (0 < p.2)).length - 1) *
        ((caps.filter fun c => decide (0 < c)).length - 1)) ∧
    (1 + 1) ^ (((rows.filter fun p => decide (0 < p.2)).length - 1) *
      ((caps.filter fun c => decide (0 < c)).length - 1)) = 1 ∧
    (tableChoicesCounted (fun _ _ => true) [false, true] rows caps).2.tablesEmitted = 1 := by
  refine ⟨?_, by decide, by decide⟩
  exact tableChoices_length_le_box (fun _ _ => true) [false, true]
    [(false, 1), (true, 0)] [1, 0] 1 (by decide) (by decide) (by decide) (by decide)

/-- `join_collision_m3` left histogram: `[(true, 0):1, (true, 1):1, (true, 2):1]`. -/
def joinCollisionM3_p : HistEntries :=
  [((true, (0 : ℚ)), 1), ((true, (1 : ℚ)), 1), ((true, (2 : ℚ)), 1)]

/-- `join_collision_m3` right histogram: `[(false, 0):1, (true, 1):1, (true, 2):1]`. -/
def joinCollisionM3_c : HistEntries :=
  [((false, (0 : ℚ)), 1), ((true, (1 : ℚ)), 1), ((true, (2 : ℚ)), 1)]

/-- Regression 4: `join_collision_m3` emits all `3! = 6` permutation transport tables. -/
theorem reg_join_collision_m3_tablesEmitted :
    (histJoinTablesCounted joinCollisionM3_p joinCollisionM3_c).2.tablesEmitted = 6 := by
  decide

end Regressions

end UAVProof.TreeBudgetOrbitPrototype

#print axioms UAVProof.TreeBudgetOrbitPrototype.rowChoices_nodup
#print axioms UAVProof.TreeBudgetOrbitPrototype.tableChoices_nodup
#print axioms UAVProof.TreeBudgetOrbitPrototype.histJoinTables_nodup
#print axioms UAVProof.TreeBudgetOrbitPrototype.tableChoices_length_le_box
#print axioms UAVProof.TreeBudgetOrbitPrototype.histJoinTables_length_le
#print axioms UAVProof.TreeBudgetOrbitPrototype.EnumStats.inv_zero
#print axioms UAVProof.TreeBudgetOrbitPrototype.EnumStats.inv_add
#print axioms UAVProof.TreeBudgetOrbitPrototype.rowChoicesCounted_fst
#print axioms UAVProof.TreeBudgetOrbitPrototype.rowChoicesCounted_calls
#print axioms UAVProof.TreeBudgetOrbitPrototype.rowChoicesCounted_branches
#print axioms UAVProof.TreeBudgetOrbitPrototype.tableChoicesCounted_fst
#print axioms UAVProof.TreeBudgetOrbitPrototype.histJoinTablesCounted_fst
#print axioms UAVProof.TreeBudgetOrbitPrototype.tableChoicesCounted_invariants
#print axioms UAVProof.TreeBudgetOrbitPrototype.tableChoicesCounted_inv
#print axioms UAVProof.TreeBudgetOrbitPrototype.histJoinTablesCounted_inv
#print axioms UAVProof.TreeBudgetOrbitPrototype.reg_forbidden_unique_cell
#print axioms UAVProof.TreeBudgetOrbitPrototype.reg_double_empty
#print axioms UAVProof.TreeBudgetOrbitPrototype.reg_zero_marginal_axis
#print axioms UAVProof.TreeBudgetOrbitPrototype.reg_join_collision_m3_tablesEmitted
