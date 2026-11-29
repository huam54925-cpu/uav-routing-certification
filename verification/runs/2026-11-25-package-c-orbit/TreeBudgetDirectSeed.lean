import TreeBudgetOrbitCanon

/-!
# Package C (Issue #26) — K3 Direct Top-Edge Multiplicity Distribution Seed

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitCanon`.

Contents:
1. Positive-multiplicity count distributions `TopDist := List (ℕ × ℕ)` and direct enumerator
   `directTopDists m d isRootChild` (O(1) single distribution for root children, descending
   partition recursion for deeper nodes).
2. Exactness theorem `exists_mem_directTopDists_iff`: `directTopDists` denotes exactly the
   multisets `M : Multiset ℕ` with `M.card = m`, `M.sum = d`, and support bounded by `1`
   (root child) or `d` (deeper node).
3. Direct-seed deduplicated orbit DP (`nodeExecListDirect`, `orbitTableDirect`, `checkOrbitDirect`)
   with `orbitTableDirect_valid`, `orbitTableDirect_nodup_canon`, `orbitTableDirect_spec`, and
   `checkOrbitDirect_eq_checkOrbit`.
4. Regressions:
   - root child `m = 12, d = 6` yields 1 distribution `[[(1, 6), (0, 6)]]` (vs 924 labeled vectors);
   - deeper node `w = 0, m = 2, d = 4` enumerates both `[(3, 1), (1, 1)]` and `[(2, 2)]`, which
     collide to the same canonical key `[((true, 0), 2)]`.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable

section DirectTopDistDefinitions

/-- Positive-multiplicity top-edge count distribution: pairs `(count_val, multiplicity)`. -/
abbrev TopDist := List (ℕ × ℕ)

/-- Prepend `(j, k)` only when `k > 0`. -/
def addDist (j k : ℕ) (rest : TopDist) : TopDist :=
  if k = 0 then rest else (j, k) :: rest

/-- Enumerate all positive-multiplicity count distributions over values `0..j`
with total multiplicity `r` and weighted sum `b`. -/
def enumTopDistsAux : ℕ → ℕ → ℕ → List TopDist
  | 0, r, b => if b = 0 then [addDist 0 r []] else []
  | j + 1, r, b =>
    let hi := min r (b / (j + 1))
    (List.range (hi + 1)).flatMap fun k =>
      (enumTopDistsAux j (r - k) (b - (j + 1) * k)).map fun rest =>
        addDist (j + 1) k rest

/-- Direct top-edge count distribution enumerator:
- for direct children of the root (`isRootChild = true`), emits at most 1 distribution directly;
- for deeper vertices, runs `enumTopDistsAux d m d`. -/
def directTopDists (m d : ℕ) (isRootChild : Bool) : List TopDist :=
  if isRootChild then
    if d ≤ m then [addDist 1 d (addDist 0 (m - d) [])] else []
  else
    enumTopDistsAux d m d

/-- Multiset of top-edge counts denoted by a `TopDist`. -/
def denoteDist : TopDist → Multiset ℕ
  | [] => 0
  | (j, k) :: rest => Multiset.replicate k j + denoteDist rest

/-- Convert a top-edge count distribution directly to `HistEntries` by multiplicity. -/
def distToHistEntries (w : ℚ) (dist : TopDist) : HistEntries :=
  dist.foldr (fun (jk : ℕ × ℕ) acc =>
    addEntry (decide (0 < jk.1), w * (jk.1 : ℚ)) jk.2 acc) []

end DirectTopDistDefinitions

section DirectTopDistProperties

@[simp] theorem denoteDist_nil : denoteDist [] = 0 := rfl

@[simp] theorem denoteDist_cons (j k : ℕ) (rest : TopDist) :
    denoteDist ((j, k) :: rest) = Multiset.replicate k j + denoteDist rest := rfl

theorem denoteDist_addDist (j k : ℕ) (rest : TopDist) :
    denoteDist (addDist j k rest) = Multiset.replicate k j + denoteDist rest := by
  unfold addDist
  split_ifs with hk
  · subst hk; simp
  · rfl

theorem pos_of_mem_addDist {j k : ℕ} {rest : TopDist}
    (hrest : ∀ p ∈ rest, 0 < p.2) : ∀ p ∈ addDist j k rest, 0 < p.2 := by
  unfold addDist
  split_ifs with hk
  · exact hrest
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.pos_of_ne_zero hk
    · exact hrest p hmem

theorem pos_of_mem_enumTopDistsAux {j r b : ℕ} {dist : TopDist}
    (hdist : dist ∈ enumTopDistsAux j r b) : ∀ p ∈ dist, 0 < p.2 := by
  induction j generalizing r b dist with
  | zero =>
    unfold enumTopDistsAux at hdist
    split_ifs at hdist with hb
    · simp only [List.mem_singleton] at hdist
      subst hdist
      exact pos_of_mem_addDist (fun _ h => (List.not_mem_nil h).elim)
    · simp at hdist
  | succ j ih =>
    unfold enumTopDistsAux at hdist
    rcases List.mem_flatMap.mp hdist with ⟨k, _, hk⟩
    rcases List.mem_map.mp hk with ⟨rest, hrest, rfl⟩
    exact pos_of_mem_addDist (ih hrest)

theorem pos_of_mem_directTopDists {m d : ℕ} {isRootChild : Bool} {dist : TopDist}
    (hdist : dist ∈ directTopDists m d isRootChild) : ∀ p ∈ dist, 0 < p.2 := by
  unfold directTopDists at hdist
  split_ifs at hdist with hrc hle
  · simp only [List.mem_singleton] at hdist
    subst hdist
    exact pos_of_mem_addDist (pos_of_mem_addDist (fun _ h => (List.not_mem_nil h).elim))
  · simp at hdist
  · exact pos_of_mem_enumTopDistsAux hdist

theorem multiset_eq_replicate_zero_of_le_zero {M : Multiset ℕ} (h0 : ∀ x ∈ M, x ≤ 0) :
    M = Multiset.replicate M.card 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero (h0 a (Multiset.mem_cons_self a s))
    have hs : ∀ x ∈ s, x ≤ 0 := fun x hx => h0 x (Multiset.mem_cons_of_mem hx)
    subst ha
    rw [Multiset.card_cons, Multiset.replicate_succ, ← ih hs]

theorem multiset_sum_eq_zero_of_le_zero {M : Multiset ℕ} (h0 : ∀ x ∈ M, x ≤ 0) :
    M.sum = 0 := by
  rw [multiset_eq_replicate_zero_of_le_zero h0]
  simp

theorem exists_mem_enumTopDistsAux_iff (j r b : ℕ) (M : Multiset ℕ) :
    (∃ dist ∈ enumTopDistsAux j r b, denoteDist dist = M) ↔
      M.card = r ∧ M.sum = b ∧ ∀ x ∈ M, x ≤ j := by
  induction j generalizing r b M with
  | zero =>
    unfold enumTopDistsAux
    constructor
    · rintro ⟨dist, hdist, rfl⟩
      split_ifs at hdist with hb
      · simp only [List.mem_singleton] at hdist
        subst hdist
        rw [denoteDist_addDist, denoteDist_nil, add_zero]
        refine ⟨by simp, by simp [hb], ?_⟩
        intro x hx
        rw [Multiset.mem_replicate] at hx
        omega
      · simp at hdist
    · rintro ⟨hcard, hsum, hle⟩
      have hb0 : b = 0 := hsum.symm.trans (multiset_sum_eq_zero_of_le_zero hle)
      rw [if_pos hb0]
      refine ⟨addDist 0 r [], List.mem_singleton_self _, ?_⟩
      rw [denoteDist_addDist, denoteDist_nil, add_zero, ← hcard]
      exact (multiset_eq_replicate_zero_of_le_zero hle).symm
  | succ j ih =>
    unfold enumTopDistsAux
    constructor
    · rintro ⟨dist, hdist, rfl⟩
      rcases List.mem_flatMap.mp hdist with ⟨k, hkRange, hmap⟩
      rcases List.mem_map.mp hmap with ⟨rest, hrest, rfl⟩
      rw [List.mem_range] at hkRange
      have hkr : k ≤ r := by omega
      have hkb : (j + 1) * k ≤ b := by
        have hkdiv : k ≤ b / (j + 1) := by omega
        calc (j + 1) * k ≤ (j + 1) * (b / (j + 1)) := Nat.mul_le_mul_left (j + 1) hkdiv
          _ ≤ b := Nat.mul_div_le b (j + 1)
      obtain ⟨hrcard, hrsum, hrle⟩ := (ih (r - k) (b - (j + 1) * k) (denoteDist rest)).mp
        ⟨rest, hrest, rfl⟩
      rw [denoteDist_addDist]
      refine ⟨?_, ?_, ?_⟩
      · rw [Multiset.card_add, Multiset.card_replicate, hrcard]; omega
      · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hrsum]
        have hmul : k * (j + 1) = (j + 1) * k := Nat.mul_comm k (j + 1)
        omega
      · intro x hx
        rcases Multiset.mem_add.mp hx with hx1 | hx2
        · rw [(Multiset.mem_replicate.mp hx1).2]
        · exact Nat.le_succ_of_le (hrle x hx2)
    · rintro ⟨hcard, hsum, hle⟩
      let k := M.count (j + 1)
      let M' := M.filter (· ≠ j + 1)
      have hM_split : Multiset.replicate k (j + 1) + M' = M := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hx : j + 1 = x
        · subst hx; simp [k]
        · have hne : x ≠ j + 1 := Ne.symm hx
          simp [hx, hne]
      have hM'_card : M'.card + k = r := by
        have hc := congrArg Multiset.card hM_split
        rw [Multiset.card_add, Multiset.card_replicate, hcard] at hc
        omega
      have hM'_sum : M'.sum + (j + 1) * k = b := by
        have hs := congrArg Multiset.sum hM_split
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hsum] at hs
        have hmul : k * (j + 1) = (j + 1) * k := Nat.mul_comm k (j + 1)
        omega
      have hkr : k ≤ r := by omega
      have hkb : k ≤ b / (j + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos j), Nat.succ_eq_add_one]
        have hmul : k * (j + 1) = (j + 1) * k := Nat.mul_comm k (j + 1)
        omega
      have hM'_le : ∀ x ∈ M', x ≤ j := by
        intro x hx
        rw [Multiset.mem_filter] at hx
        have h1 := hle x hx.1
        have h2 := hx.2
        omega
      obtain ⟨rest, hrest, hden⟩ := (ih (r - k) (b - (j + 1) * k) M').mpr
        ⟨by omega, by omega, hM'_le⟩
      refine ⟨addDist (j + 1) k rest, ?_, ?_⟩
      · refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
        exact List.mem_map.mpr ⟨rest, hrest, rfl⟩
      · rw [denoteDist_addDist, hden, hM_split]

theorem exists_mem_directTopDists_iff (m d : ℕ) (isRootChild : Bool) (M : Multiset ℕ) :
    (∃ dist ∈ directTopDists m d isRootChild, denoteDist dist = M) ↔
      M.card = m ∧ M.sum = d ∧ ∀ x ∈ M, x ≤ (if isRootChild then 1 else d) := by
  unfold directTopDists
  cases isRootChild
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact exists_mem_enumTopDistsAux_iff d m d M
  · simp only [↓reduceIte]
    constructor
    · rintro ⟨dist, hdist, rfl⟩
      split_ifs at hdist with hle
      · simp only [List.mem_singleton] at hdist
        subst hdist
        rw [denoteDist_addDist, denoteDist_addDist, denoteDist_nil, add_zero]
        refine ⟨?_, ?_, ?_⟩
        · rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega
        · rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
            smul_eq_mul, smul_eq_mul]; omega
        · intro x hx
          rcases Multiset.mem_add.mp hx with hx1 | hx2
          · rw [(Multiset.mem_replicate.mp hx1).2]
          · rw [(Multiset.mem_replicate.mp hx2).2]; omega
      · simp at hdist
    · rintro ⟨hcard, hsum, hle⟩
      let k := M.count 1
      let M0 := M.filter (· ≠ 1)
      have hM_split : Multiset.replicate k 1 + M0 = M := by
        ext x
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_filter]
        by_cases hx : 1 = x
        · subst hx; simp [k]
        · have hne : x ≠ 1 := Ne.symm hx
          simp [hx, hne]
      have hM0_le : ∀ x ∈ M0, x ≤ 0 := by
        intro x hx
        rw [Multiset.mem_filter] at hx
        have h1 := hle x hx.1
        have h2 := hx.2
        omega
      have hM0_sum : M0.sum = 0 := multiset_sum_eq_zero_of_le_zero hM0_le
      have hk_eq_d : k = d := by
        have hs := congrArg Multiset.sum hM_split
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hM0_sum, hsum] at hs
        omega
      have hM0_card : M0.card = m - d := by
        have hc := congrArg Multiset.card hM_split
        rw [Multiset.card_add, Multiset.card_replicate, hk_eq_d, hcard] at hc
        omega
      have hdm : d ≤ m := by
        have hc := congrArg Multiset.card hM_split
        rw [Multiset.card_add, Multiset.card_replicate, hk_eq_d, hcard] at hc
        omega
      rw [if_pos hdm]
      refine ⟨addDist 1 d (addDist 0 (m - d) []), List.mem_singleton_self _, ?_⟩
      rw [denoteDist_addDist, denoteDist_addDist, denoteDist_nil, add_zero, ← hM0_card, ← hk_eq_d,
        ← multiset_eq_replicate_zero_of_le_zero hM0_le, hM_split]

theorem validHistEntries_distToHistEntries (w : ℚ) (dist : TopDist) :
    ValidHistEntries (distToHistEntries w dist) := by
  induction dist with
  | nil => exact ⟨List.nodup_nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons jk rest ih =>
    simpa only [distToHistEntries, List.foldr_cons] using
      validHistEntries_addEntry (decide (0 < jk.1), w * (jk.1 : ℚ)) jk.2 _ ih

theorem denoteHist_distToHistEntries (w : ℚ) (dist : TopDist) :
    denoteHist (distToHistEntries w dist) =
      (denoteDist dist).map (fun (n : ℕ) => (decide (0 < n), w * (n : ℚ))) := by
  induction dist with
  | nil => rfl
  | cons jk rest ih =>
    rcases jk with ⟨j, k⟩
    simp only [distToHistEntries, List.foldr_cons, denoteHist_addEntry, denoteDist_cons,
      Multiset.map_add, Multiset.map_replicate]
    exact congrArg (Multiset.replicate k (decide (0 < j), w * ↑j) + ·) ih

end DirectTopDistProperties

section DirectSeedDP

/-- Complete non-root node generator using direct top-edge multiplicity distributions
and per-layer canonical-key deduplication. -/
def nodeExecListDirect (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) : List HistEntries :=
  let seeds := dedupByKey canon ((directTopDists m d isRootChild).map (distToHistEntries w))
  childTables.foldl advanceExecDedup seeds

/-- Whole-tree orbit table generator backed by direct top-edge distributions and per-layer dedup. -/
def orbitTableDirect {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) : List HistEntries :=
  let childTables := (childrenList R v).attach.map fun u => orbitTableDirect R H s m u.val
  nodeExecListDirect m (H v) (decide (R.parent v = R.root)) (linearWeight R s v) childTables
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

/-- Whole-tree decision procedure backed by `orbitTableDirect`. -/
def checkOrbitDirect {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) : Bool :=
  let rootChildren := childrenList R R.root
  decide ((rootChildren.map H).sum = m) &&
    rootChildren.all fun u => (orbitTableDirect R H s m u).any (histActiveBudgetOk T)

theorem validHistEntries_of_mem_nodeExecListDirect (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) (out : HistEntries)
    (hout : out ∈ nodeExecListDirect m d isRootChild w childTables) :
    ValidHistEntries out := by
  unfold nodeExecListDirect at hout
  apply validHistEntries_of_mem_foldl_advanceExecDedup childTables _ _ out hout
  intro e he
  have hmem := mem_of_mem_dedupByKey canon _ he
  rcases List.mem_map.mp hmem with ⟨dist, _, rfl⟩
  exact validHistEntries_distToHistEntries w dist

theorem nodup_canon_nodeExecListDirect (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) :
    ((nodeExecListDirect m d isRootChild w childTables).map canon).Nodup := by
  unfold nodeExecListDirect
  exact nodup_canon_foldl_advanceExecDedup childTables _ (nodup_map_key_dedupByKey canon _)

theorem orbitTableDirect_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (out : HistEntries) (hout : out ∈ orbitTableDirect R H s m v) :
    ValidHistEntries out := by
  rw [orbitTableDirect] at hout
  exact validHistEntries_of_mem_nodeExecListDirect _ _ _ _ _ out hout

theorem orbitTableDirect_nodup_canon {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) :
    ((orbitTableDirect R H s m v).map canon).Nodup := by
  rw [orbitTableDirect]
  exact nodup_canon_nodeExecListDirect _ _ _ _ _

theorem orbitTableDirect_eq {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) :
    orbitTableDirect R H s m v =
      nodeExecListDirect m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
        ((childrenList R v).map (orbitTableDirect R H s m)) := by
  rw [orbitTableDirect]
  simp only [List.attach_map_val]

theorem prefixSeed_eq_map_ofFn {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTree V) (s : V → ℚ) {m : ℕ} (v : V) (q : Fin m → ℕ) :
    prefixSeed R s v q =
      (↑(List.ofFn q) : Multiset ℕ).map (fun (n : ℕ) => (decide (0 < n), linearWeight R s v * (n : ℚ))) := by
  rw [← denoteHist_seedEntries R s v q, seedEntries, denoteHist_foldr_addEntry, Multiset.map_coe]

theorem orbitTableDirect_spec {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (h : OrbitHist) :
    (∃ out ∈ orbitTableDirect R H s m v, denoteHist out = h) ↔ ChildHist R H m s v h := by
  rw [orbitTableDirect_eq]
  unfold nodeExecListDirect
  set rawSeeds : List HistEntries :=
    (directTopDists m (H v) (decide (R.parent v = R.root))).map
      (distToHistEntries (linearWeight R s v))
  set seeds : List HistEntries := dedupByKey canon rawSeeds
  have hrawV : ∀ e ∈ rawSeeds, ValidHistEntries e := by
    intro e he
    rcases List.mem_map.mp he with ⟨dist, _, rfl⟩
    exact validHistEntries_distToHistEntries _ _
  have hseedsV : ∀ e ∈ seeds, ValidHistEntries e := fun e he =>
    hrawV e (mem_of_mem_dedupByKey canon rawSeeds he)
  let seedPred : OrbitHist → Prop := fun h0 =>
    ∃ q : Fin m → ℕ, ((∑ i : Fin m, q i) = H v ∧ RootChildCap R v q) ∧
      h0 = prefixSeed R s v q
  have hseedsSpec : ∀ h0, (∃ e ∈ seeds, denoteHist e = h0) ↔ seedPred h0 := by
    intro h0
    constructor
    · rintro ⟨e, he, rfl⟩
      have hmem := mem_of_mem_dedupByKey canon rawSeeds he
      rcases List.mem_map.mp hmem with ⟨dist, hdist, rfl⟩
      obtain ⟨hcard, hsum, hle⟩ :=
        (exists_mem_directTopDists_iff m (H v) (decide (R.parent v = R.root)) (denoteDist dist)).mp
          ⟨dist, hdist, rfl⟩
      obtain ⟨l, hl⟩ := Quotient.exists_rep (denoteDist dist)
      have hlen : l.length = m := by
        simpa [← hl] using hcard
      let q : Fin m → ℕ := fun i => l.getD i.val 0
      have hofFn : List.ofFn q = l := ofFn_getD_eq_self l hlen
      have hqsum : (∑ i : Fin m, q i) = H v := by
        rw [← sum_ofFn_eq_fin_sum, hofFn]
        simpa [← hl] using hsum
      have hqcap : RootChildCap R v q := by
        intro hr i
        have hmem_l : q i ∈ l := by
          rw [← hofFn]
          exact List.mem_ofFn.mpr ⟨i, rfl⟩
        have hmem_M : q i ∈ denoteDist dist := by
          rw [← hl]
          exact Multiset.mem_coe.mpr hmem_l
        simpa [hr] using hle (q i) hmem_M
      refine ⟨q, ⟨hqsum, hqcap⟩, ?_⟩
      rw [denoteHist_distToHistEntries, prefixSeed_eq_map_ofFn, hofFn]
      exact congrArg (Multiset.map _) hl.symm
    · rintro ⟨q, ⟨hqsum, hqcap⟩, rfl⟩
      let M : Multiset ℕ := ↑(List.ofFn q)
      have hcard : M.card = m := by simp [M]
      have hsum : M.sum = H v := by
        simp only [M, Multiset.sum_coe, sum_ofFn_eq_fin_sum, hqsum]
      have hle : ∀ x ∈ M, x ≤ (if decide (R.parent v = R.root) then 1 else H v) := by
        intro x hx
        rw [Multiset.mem_coe, List.mem_ofFn] at hx
        rcases hx with ⟨i, rfl⟩
        by_cases hr : R.parent v = R.root
        · simpa [hr] using hqcap hr i
        · simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
          rw [← hqsum]
          exact Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
      obtain ⟨dist, hdist, hdenDist⟩ :=
        (exists_mem_directTopDists_iff m (H v) (decide (R.parent v = R.root)) M).mpr
          ⟨hcard, hsum, hle⟩
      have hraw_mem : distToHistEntries (linearWeight R s v) dist ∈ rawSeeds :=
        List.mem_map.mpr ⟨dist, hdist, rfl⟩
      have hdv : ValidHistEntries (distToHistEntries (linearWeight R s v) dist) :=
        validHistEntries_distToHistEntries _ _
      obtain ⟨y, hy, hky⟩ := (exists_mem_dedupByKey_iff canon rawSeeds
        (canon (distToHistEntries (linearWeight R s v) dist))).mpr ⟨_, hraw_mem, rfl⟩
      have hyv : ValidHistEntries y := hseedsV y hy
      refine ⟨y, hy, ?_⟩
      rw [(canon_eq_iff_denoteHist_eq hyv hdv).mp hky, denoteHist_distToHistEntries, hdenDist,
        prefixSeed_eq_map_ofFn]
  rw [exists_mem_foldl_advanceExecDedup_iff R H s (orbitTableDirect R H s m) (childrenList R v)
    seeds seedPred hseedsV hseedsSpec]
  · rw [childHist_iff_fullPrefixReach R H s v hv (childrenList R v)
      (childrenList_nodup R v) (childrenList_toFinset_eq R v) h]
    let P : { q : Fin m → ℕ // (∑ i : Fin m, q i) = H v ∧ RootChildCap R v q } →
        OrbitHist → Prop := fun q h0 => prefixSeed R s v q.1 = h0
    have hsp : seedPred = fun h0 => ∃ q, P q h0 := by
      funext h0
      apply propext
      constructor
      · rintro ⟨q, hq, heq⟩; exact ⟨⟨q, hq⟩, heq.symm⟩
      · rintro ⟨⟨q, hq⟩, heq⟩; exact ⟨q, hq, heq.symm⟩
    rw [hsp, histFold_exists_iff]
    constructor
    · rintro ⟨⟨q, hsum, hcap⟩, hfold⟩
      exact ⟨q, hsum, hcap, hfold⟩
    · rintro ⟨q, hsum, hcap, hfold⟩
      exact ⟨⟨q, hsum, hcap⟩, hfold⟩
  · intro u _ c hc
    exact orbitTableDirect_valid R H s m u c hc
  · intro u hu t
    have hch : u ∈ R.children v := (mem_childrenList R v u).mp hu
    exact orbitTableDirect_spec R H s m u ((R.mem_children v u).mp hch).1 t
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u).mp hu)

theorem checkOrbitDirect_eq_true_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbitDirect R H s m T = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  rw [matrixFeasible_iff_root_split]
  unfold checkOrbitDirect
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    sum_map_childrenList]
  constructor
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u hu
    obtain ⟨out, hout, hok⟩ := hbranches u ((mem_childrenList R R.root u).mpr hu)
    have hvalid : ValidHistEntries out := orbitTableDirect_valid R H s m u out hout
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    refine ⟨denoteHist out, (orbitTableDirect_spec R H s m u hne (denoteHist out)).mp ⟨out, hout, rfl⟩,
      (histActiveBudgetOk_eq_true_iff T out hvalid).mp hok⟩
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u huList
    have hu : u ∈ R.children R.root := (mem_childrenList R R.root u).mp huList
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    obtain ⟨h, hchild, hbud⟩ := hbranches u hu
    obtain ⟨out, hout, rfl⟩ := (orbitTableDirect_spec R H s m u hne h).mpr hchild
    have hvalid : ValidHistEntries out := orbitTableDirect_valid R H s m u out hout
    exact ⟨out, hout, (histActiveBudgetOk_eq_true_iff T out hvalid).mpr hbud⟩

theorem checkOrbitDirect_eq_checkOrbit {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbitDirect R H s m T = checkOrbit R H s m T := by
  cases hb : checkOrbitDirect R H s m T
  · symm
    rw [checkOrbit_eq_false_iff, ← checkOrbitDirect_eq_true_iff]
    simp [hb]
  · symm
    rw [checkOrbit_eq_true_iff, ← checkOrbitDirect_eq_true_iff]
    exact hb

end DirectSeedDP

section Regressions

/-- Root child `m = 12, d = 6` yields a single direct distribution (vs 924 labeled vectors). -/
theorem exDirectTopDists_rootChild_12_6 :
    directTopDists 12 6 true = [[(1, 6), (0, 6)]] := by
  decide

/-- Deeper node `m = 2, d = 4, w = 0`: both `(1, 3)` and `(2, 2)` are enumerated as distinct
distributions, yet map to the identical canonical histogram key `[((true, 0), 2)]`. -/
theorem exDirectTopDists_zero_weight_collision :
    [(3, 1), (1, 1)] ∈ directTopDists 2 4 false ∧
    [(2, 2)] ∈ directTopDists 2 4 false ∧
    canon (distToHistEntries (0 : ℚ) [(3, 1), (1, 1)]) = [((true, (0 : ℚ)), 2)] ∧
    canon (distToHistEntries (0 : ℚ) [(2, 2)]) = [((true, (0 : ℚ)), 2)] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · simp [distToHistEntries, addEntry, canon, insertEntry]
  · simp [distToHistEntries, addEntry, canon, insertEntry]

end Regressions

#print axioms exists_mem_directTopDists_iff
#print axioms orbitTableDirect_nodup_canon
#print axioms orbitTableDirect_spec
#print axioms checkOrbitDirect_eq_checkOrbit
#print axioms checkOrbitDirect_eq_true_iff

end UAVProof.TreeBudgetOrbitPrototype
