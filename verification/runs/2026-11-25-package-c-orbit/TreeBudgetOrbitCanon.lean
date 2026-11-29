import TreeBudgetOrbitDecision

/-!
# Package C (Issue #26) — K1/K2 Canonical Key & Per-Layer Deduplicated Orbit DP

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitDecision`.

Contents:
1. Total order `jointTypeLt` / `jointTypeLe` on `JointType := Bool × ℚ` and canonical sorting
   `canon : HistEntries → HistEntries`.
2. Main canonical-key theorem:
   `canon_eq_iff_denoteHist_eq : ValidHistEntries e → ValidHistEntries f → (canon e = canon f ↔ denoteHist e = denoteHist f)`.
3. Generic stable first-witness deduplication `dedupByKey` preserving arbitrary payload invariants
   and key-set membership, with `Nodup` on projected keys.
4. Per-layer deduplicated orbit DP (`histJoinExecDedup`, `advanceExecDedup`, `nodeExecListDedup`,
   `orbitTableDedup`, `checkOrbitDedup`) with validity, `Nodup` canonical keys, `orbitTableDedup_spec`,
   and `checkOrbitDedup_eq_checkOrbit`.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable

section CanonicalKey

/-- Strict total order on `JointType := Bool × ℚ`: `false < true`, and rational order within
the same activity flag. -/
def jointTypeLt (a b : JointType) : Bool :=
  (!a.1 && b.1) || (a.1 == b.1 && decide (a.2 < b.2))

/-- Non-strict total order on `JointType := Bool × ℚ`. -/
def jointTypeLe (a b : JointType) : Bool :=
  decide (a = b) || jointTypeLt a b

theorem jointTypeLt_irrefl (a : JointType) : jointTypeLt a a = false := by
  rcases a with ⟨b, q⟩
  cases b <;> simp [jointTypeLt]

theorem jointTypeLt_asymm {a b : JointType} (h : jointTypeLt a b = true) :
    jointTypeLt b a = false := by
  rcases a with ⟨ba, qa⟩
  rcases b with ⟨bb, qb⟩
  cases ba <;> cases bb <;> simp [jointTypeLt] at h ⊢
  · linarith
  · linarith

theorem jointTypeLt_trans {a b c : JointType}
    (hab : jointTypeLt a b = true) (hbc : jointTypeLt b c = true) :
    jointTypeLt a c = true := by
  rcases a with ⟨ba, qa⟩
  rcases b with ⟨bb, qb⟩
  rcases c with ⟨bc, qc⟩
  cases ba <;> cases bb <;> cases bc <;> simp [jointTypeLt] at hab hbc ⊢
  · exact lt_trans hab hbc
  · exact lt_trans hab hbc

theorem jointTypeLt_trichotomy (a b : JointType) :
    a = b ∨ jointTypeLt a b = true ∨ jointTypeLt b a = true := by
  rcases a with ⟨ba, qa⟩
  rcases b with ⟨bb, qb⟩
  cases ba <;> cases bb
  · rcases lt_trichotomy qa qb with hlt | rfl | hgt
    · exact Or.inr (Or.inl (by simp [jointTypeLt, hlt]))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by simp [jointTypeLt, hgt]))
  · exact Or.inr (Or.inl (by simp [jointTypeLt]))
  · exact Or.inr (Or.inr (by simp [jointTypeLt]))
  · rcases lt_trichotomy qa qb with hlt | rfl | hgt
    · exact Or.inr (Or.inl (by simp [jointTypeLt, hlt]))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by simp [jointTypeLt, hgt]))

theorem jointTypeLe_total (a b : JointType) :
    jointTypeLe a b = true ∨ jointTypeLe b a = true := by
  rcases jointTypeLt_trichotomy a b with rfl | hab | hba
  · exact Or.inl (by simp [jointTypeLe])
  · exact Or.inl (by simp [jointTypeLe, hab])
  · exact Or.inr (by simp [jointTypeLe, hba])

theorem jointTypeLe_trans {a b c : JointType}
    (hab : jointTypeLe a b = true) (hbc : jointTypeLe b c = true) :
    jointTypeLe a c = true := by
  simp only [jointTypeLe, Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (jointTypeLt_trans hab hbc)

theorem jointTypeLe_of_eq {a b : JointType} (h : a = b) : jointTypeLe a b = true := by
  simp [jointTypeLe, h]

theorem jointTypeLt_of_le_ne {a b : JointType}
    (hle : jointTypeLe a b = true) (hne : a ≠ b) : jointTypeLt a b = true := by
  simp only [jointTypeLe, Bool.or_eq_true, decide_eq_true_eq] at hle
  rcases hle with rfl | hlt
  · exact (hne rfl).elim
  · exact hlt

/-- Insert an entry into a sorted `HistEntries` list by `jointTypeLe`. -/
def insertEntry (kv : JointType × ℕ) : HistEntries → HistEntries
  | [] => [kv]
  | hd :: tl =>
    if jointTypeLe kv.1 hd.1 then kv :: hd :: tl
    else hd :: insertEntry kv tl

/-- Canonical sorted form of a `HistEntries` list. -/
def canon : HistEntries → HistEntries
  | [] => []
  | kv :: rest => insertEntry kv (canon rest)

theorem insertEntry_perm (kv : JointType × ℕ) (l : HistEntries) :
    List.Perm (insertEntry kv l) (kv :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons hd tl ih =>
    unfold insertEntry
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons hd ih).trans (List.Perm.swap kv hd tl)

theorem canon_perm (e : HistEntries) : List.Perm (canon e) e := by
  induction e with
  | nil => exact List.Perm.refl _
  | cons kv rest ih =>
    exact (insertEntry_perm kv (canon rest)).trans (List.Perm.cons kv ih)

theorem denoteHist_perm {e f : HistEntries} (h : List.Perm e f) :
    denoteHist e = denoteHist f := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rcases x with ⟨t, k⟩
    simp only [denoteHist_cons, ih]
  | swap x y l =>
    rcases x with ⟨tx, kx⟩
    rcases y with ⟨ty, ky⟩
    simp only [denoteHist_cons]
    ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem denoteHist_canon (e : HistEntries) : denoteHist (canon e) = denoteHist e :=
  denoteHist_perm (canon_perm e)

theorem validHistEntries_of_perm {e f : HistEntries} (h : List.Perm e f)
    (hf : ValidHistEntries f) : ValidHistEntries e := by
  refine ⟨(List.Perm.nodup_iff (h.map Prod.fst)).mpr hf.1, ?_⟩
  intro kv hkv
  exact hf.2 kv (h.subset hkv)

theorem validHistEntries_canon {e : HistEntries} (he : ValidHistEntries e) :
    ValidHistEntries (canon e) :=
  validHistEntries_of_perm (canon_perm e) he

theorem insertEntry_pairwise (kv : JointType × ℕ) {l : HistEntries}
    (hl : l.Pairwise (fun a b => jointTypeLe a.1 b.1 = true)) :
    (insertEntry kv l).Pairwise (fun a b => jointTypeLe a.1 b.1 = true) := by
  induction l with
  | nil => simp [insertEntry]
  | cons hd tl ih =>
    unfold insertEntry
    split_ifs with hle
    · rw [List.pairwise_cons] at hl ⊢
      refine ⟨?_, List.pairwise_cons.mpr hl⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact hle
      · exact jointTypeLe_trans hle (hl.1 x hxtl)
    · have hhd_kv : jointTypeLe hd.1 kv.1 = true := by
        rcases jointTypeLe_total kv.1 hd.1 with h1 | h2
        · exact (hle h1).elim
        · exact h2
      rw [List.pairwise_cons] at hl ⊢
      refine ⟨?_, ih hl.2⟩
      intro x hx
      have hmem : x ∈ kv :: tl := (insertEntry_perm kv tl).subset hx
      rcases List.mem_cons.mp hmem with rfl | hxtl
      · exact hhd_kv
      · exact hl.1 x hxtl

theorem canon_pairwise (e : HistEntries) :
    (canon e).Pairwise (fun a b => jointTypeLe a.1 b.1 = true) := by
  induction e with
  | nil => simp [canon]
  | cons kv rest ih => exact insertEntry_pairwise kv ih

theorem pairwise_lt_of_pairwise_le_nodup {l : HistEntries}
    (hle : l.Pairwise (fun a b => jointTypeLe a.1 b.1 = true))
    (hnodup : (l.map Prod.fst).Nodup) :
    l.Pairwise (fun a b => jointTypeLt a.1 b.1 = true) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.pairwise_cons] at hle ⊢
    simp only [List.map_cons, List.nodup_cons] at hnodup
    refine ⟨?_, ih hle.2 hnodup.2⟩
    intro x hx
    have hne : hd.1 ≠ x.1 := by
      intro heq
      exact hnodup.1 (heq ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
    exact jointTypeLt_of_le_ne (hle.1 x hx) hne

theorem canon_pairwise_lt {e : HistEntries} (he : ValidHistEntries e) :
    (canon e).Pairwise (fun a b => jointTypeLt a.1 b.1 = true) :=
  pairwise_lt_of_pairwise_le_nodup (canon_pairwise e) (validHistEntries_canon he).1

theorem eq_of_perm_pairwise_lt {l₁ l₂ : HistEntries}
    (hperm : List.Perm l₁ l₂)
    (h1 : l₁.Pairwise (fun a b => jointTypeLt a.1 b.1 = true))
    (h2 : l₂.Pairwise (fun a b => jointTypeLt a.1 b.1 = true)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact (List.perm_nil.mp hperm.symm).symm
  | cons a t1 ih =>
    cases l₂ with
    | nil => exact (List.not_mem_nil (hperm.subset (List.mem_cons_self ..))).elim
    | cons b t2 =>
      rw [List.pairwise_cons] at h1 h2
      have ha_eq_b : a = b := by
        have ha_in : a ∈ b :: t2 := hperm.subset (List.mem_cons_self ..)
        have hb_in : b ∈ a :: t1 := hperm.symm.subset (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha_in with rfl | hat2
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hbt1
          · rfl
          · have hlt1 : jointTypeLt b.1 a.1 = true := h2.1 a hat2
            have hlt2 : jointTypeLt a.1 b.1 = true := h1.1 b hbt1
            have hfalse := jointTypeLt_asymm hlt1
            rw [hlt2] at hfalse
            cases hfalse
      subst ha_eq_b
      congr 1
      exact ih (hperm.cons_inv) h1.2 h2.2

theorem perm_of_denoteHist_eq {e f : HistEntries}
    (he : ValidHistEntries e) (hf : ValidHistEntries f)
    (h : denoteHist e = denoteHist f) : List.Perm e f := by
  have hnodup_e : e.Nodup := List.Nodup.of_map Prod.fst he.1
  have hnodup_f : f.Nodup := List.Nodup.of_map Prod.fst hf.1
  rw [List.perm_ext_iff_of_nodup hnodup_e hnodup_f]
  intro kv
  rcases kv with ⟨t, k⟩
  constructor
  · intro hmem
    have hk_pos : 0 < k := he.2 (t, k) hmem
    have hcnt_e : (denoteHist e).count t = k := denoteHist_count_of_mem e he.1 (t, k) hmem
    have hcnt_f : (denoteHist f).count t = k := h ▸ hcnt_e
    have ht_in : t ∈ (denoteHist f).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hcnt_f.symm ▸ hk_pos))
    rw [denoteHist_toFinset f hf, List.mem_toFinset, List.mem_map] at ht_in
    rcases ht_in with ⟨⟨t', k'⟩, hkv', hfst⟩
    dsimp only at hfst
    subst hfst
    have hcnt_f' : (denoteHist f).count t' = k' := denoteHist_count_of_mem f hf.1 (t', k') hkv'
    have hk_eq : k = k' := hcnt_f.symm.trans hcnt_f'
    subst hk_eq
    exact hkv'
  · intro hmem
    have hk_pos : 0 < k := hf.2 (t, k) hmem
    have hcnt_f : (denoteHist f).count t = k := denoteHist_count_of_mem f hf.1 (t, k) hmem
    have hcnt_e : (denoteHist e).count t = k := h.symm ▸ hcnt_f
    have ht_in : t ∈ (denoteHist e).toFinset :=
      Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hcnt_e.symm ▸ hk_pos))
    rw [denoteHist_toFinset e he, List.mem_toFinset, List.mem_map] at ht_in
    rcases ht_in with ⟨⟨t', k'⟩, hkv', hfst⟩
    dsimp only at hfst
    subst hfst
    have hcnt_e' : (denoteHist e).count t' = k' := denoteHist_count_of_mem e he.1 (t', k') hkv'
    have hk_eq : k = k' := hcnt_e.symm.trans hcnt_e'
    subst hk_eq
    exact hkv'

/-- Main K1 Theorem: on valid `HistEntries`, canonical keys coincide if and only if they denote
the exact same `OrbitHist`. -/
theorem canon_eq_iff_denoteHist_eq {e f : HistEntries}
    (he : ValidHistEntries e) (hf : ValidHistEntries f) :
    canon e = canon f ↔ denoteHist e = denoteHist f := by
  constructor
  · intro hcanon
    rw [← denoteHist_canon e, ← denoteHist_canon f, hcanon]
  · intro hden
    have hperm : List.Perm (canon e) (canon f) :=
      (canon_perm e).trans ((perm_of_denoteHist_eq he hf hden).trans (canon_perm f).symm)
    exact eq_of_perm_pairwise_lt hperm (canon_pairwise_lt he) (canon_pairwise_lt hf)

theorem canon_idem {e : HistEntries} (he : ValidHistEntries e) :
    canon (canon e) = canon e :=
  (canon_eq_iff_denoteHist_eq (validHistEntries_canon he) he).mpr (denoteHist_canon e)

end CanonicalKey

section GenericDedup

/-- Stable first-witness deduplication helper tracking already-seen keys. -/
def dedupByKeyAux {α κ : Type*} [DecidableEq κ] (key : α → κ) :
    List κ → List α → List α
  | _, [] => []
  | seen, x :: xs =>
    if key x ∈ seen then dedupByKeyAux key seen xs
    else x :: dedupByKeyAux key (key x :: seen) xs

/-- Stable first-witness deduplication by key, preserving the first element for each key. -/
def dedupByKey {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) : List α :=
  dedupByKeyAux key [] xs

theorem mem_of_mem_dedupByKeyAux {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) {x : α} (hx : x ∈ dedupByKeyAux key seen xs) :
    x ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [dedupByKeyAux] at hx
  | cons hd tl ih =>
    unfold dedupByKeyAux at hx
    split_ifs at hx with hseen
    · exact List.mem_cons_of_mem hd (ih seen hx)
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem hd (ih (key hd :: seen) htl)

theorem mem_of_mem_dedupByKey {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (xs : List α) {x : α} (hx : x ∈ dedupByKey key xs) : x ∈ xs :=
  mem_of_mem_dedupByKeyAux key [] xs hx

theorem not_mem_seen_of_mem_dedupByKeyAux {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) {x : α} (hx : x ∈ dedupByKeyAux key seen xs) :
    key x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupByKeyAux] at hx
  | cons hd tl ih =>
    unfold dedupByKeyAux at hx
    split_ifs at hx with hseen
    · exact ih seen hx
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact hseen
      · intro hin
        exact ih (key hd :: seen) htl (List.mem_cons_of_mem (key hd) hin)

theorem nodup_map_key_dedupByKeyAux {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) :
    ((dedupByKeyAux key seen xs).map key).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupByKeyAux]
  | cons hd tl ih =>
    unfold dedupByKeyAux
    split_ifs with hseen
    · exact ih seen
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (key hd :: seen)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, hky⟩
      have hnot := not_mem_seen_of_mem_dedupByKeyAux key (key hd :: seen) tl hy
      exact hnot (hky ▸ List.mem_cons_self ..)

theorem nodup_map_key_dedupByKey {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (xs : List α) : ((dedupByKey key xs).map key).Nodup :=
  nodup_map_key_dedupByKeyAux key [] xs

theorem exists_mem_dedupByKeyAux_of_mem {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) {x : α} (hx : x ∈ xs) (hnot : key x ∉ seen) :
    ∃ y ∈ dedupByKeyAux key seen xs, key y = key x := by
  induction xs generalizing seen with
  | nil => cases hx
  | cons hd tl ih =>
    unfold dedupByKeyAux
    split_ifs with hseen
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact (hnot hseen).elim
      · exact ih seen htl hnot
    · rcases List.mem_cons.mp hx with rfl | htl
      · exact ⟨x, List.mem_cons_self .., rfl⟩
      · by_cases heq : key x = key hd
        · exact ⟨hd, List.mem_cons_self .., heq.symm⟩
        · have hnot' : key x ∉ key hd :: seen := by
            simp [heq, hnot]
          obtain ⟨y, hy, hky⟩ := ih (key hd :: seen) htl hnot'
          exact ⟨y, List.mem_cons_of_mem hd hy, hky⟩

theorem exists_mem_dedupByKey_iff {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (xs : List α) (k : κ) :
    (∃ y ∈ dedupByKey key xs, key y = k) ↔ (∃ x ∈ xs, key x = k) := by
  constructor
  · rintro ⟨y, hy, hky⟩
    exact ⟨y, mem_of_mem_dedupByKey key xs hy, hky⟩
  · rintro ⟨x, hx, rfl⟩
    exact exists_mem_dedupByKeyAux_of_mem key [] xs hx (by simp)

end GenericDedup

section PerLayerDedupDP

/-- Deduplicated single-pair histogram join. -/
def histJoinExecDedup (p c : HistEntries) : List HistEntries :=
  dedupByKey canon (histJoinExec p c)

/-- Deduplicated prefix-advance step across all current candidates and child candidates. -/
def advanceExecDedup (prev child : List HistEntries) : List HistEntries :=
  dedupByKey canon (prev.flatMap fun p => child.flatMap fun c => histJoinExecDedup p c)

/-- Deduplicated complete non-root node generator: deduplicates seeds, after each child fold,
and at node exit (already deduplicated by the fold). -/
def nodeExecListDedup (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) : List HistEntries :=
  let seeds := dedupByKey canon ((topRows m d isRootChild).map fun row =>
    let q : Fin m → ℕ := fun i => row.getD i.val 0
    seedEntries w q)
  childTables.foldl advanceExecDedup seeds

/-- Whole-tree deduplicated orbit table generator. -/
def orbitTableDedup {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) : List HistEntries :=
  let childTables := (childrenList R v).attach.map fun u => orbitTableDedup R H s m u.val
  nodeExecListDedup m (H v) (decide (R.parent v = R.root)) (linearWeight R s v) childTables
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u.val).mp u.property)

/-- Whole-tree decision procedure backed by per-layer deduplicated `orbitTableDedup`. -/
def checkOrbitDedup {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) : Bool :=
  let rootChildren := childrenList R R.root
  decide ((rootChildren.map H).sum = m) &&
    rootChildren.all fun u => (orbitTableDedup R H s m u).any (histActiveBudgetOk T)

theorem validHistEntries_of_mem_histJoinExecDedup (p c out : HistEntries)
    (hout : out ∈ histJoinExecDedup p c) : ValidHistEntries out :=
  validHistEntries_of_mem_histJoinExec p c out (mem_of_mem_dedupByKey canon _ hout)

theorem validHistEntries_of_mem_advanceExecDedup (prev child : List HistEntries)
    (out : HistEntries) (hout : out ∈ advanceExecDedup prev child) : ValidHistEntries out := by
  have hmem := mem_of_mem_dedupByKey canon _ hout
  rcases List.mem_flatMap.mp hmem with ⟨p, _, hp⟩
  rcases List.mem_flatMap.mp hp with ⟨c, _, hc⟩
  exact validHistEntries_of_mem_histJoinExecDedup p c out hc

theorem exists_mem_histJoinExecDedup_iff_histJoin (p c : HistEntries)
    (hp : ValidHistEntries p) (hc : ValidHistEntries c) (h : OrbitHist) :
    (∃ out ∈ histJoinExecDedup p c, denoteHist out = h) ↔
      HistJoin (denoteHist p) (denoteHist c) h := by
  rw [← exists_mem_histJoinExec_iff_histJoin p c hp hc h]
  constructor
  · rintro ⟨out, hout, rfl⟩
    exact ⟨out, mem_of_mem_dedupByKey canon _ hout, rfl⟩
  · rintro ⟨out, hout, rfl⟩
    have hv : ValidHistEntries out := validHistEntries_of_mem_histJoinExec p c out hout
    obtain ⟨y, hy, hky⟩ := (exists_mem_dedupByKey_iff canon (histJoinExec p c) (canon out)).mpr
      ⟨out, hout, rfl⟩
    have hyv : ValidHistEntries y := validHistEntries_of_mem_histJoinExecDedup p c y hy
    exact ⟨y, hy, (canon_eq_iff_denoteHist_eq hyv hv).mp hky⟩

theorem exists_mem_advanceExecDedup_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTree V) (H : V → ℕ) {m : ℕ} (s : V → ℚ)
    (prev child : List HistEntries) (prevSpec : OrbitHist → Prop) (u : V)
    (hprevV : ∀ p ∈ prev, ValidHistEntries p)
    (hchildV : ∀ c ∈ child, ValidHistEntries c)
    (hprev : ∀ h, (∃ p ∈ prev, denoteHist p = h) ↔ prevSpec h)
    (hchild : ∀ h, (∃ c ∈ child, denoteHist c = h) ↔ ChildHist R H m s u h)
    (h : OrbitHist) :
    (∃ out ∈ advanceExecDedup prev child, denoteHist out = h) ↔
      histAdvance R H m s prevSpec u h := by
  constructor
  · rintro ⟨out, hout, rfl⟩
    have hmem := mem_of_mem_dedupByKey canon _ hout
    rcases List.mem_flatMap.mp hmem with ⟨p, hp, h1⟩
    rcases List.mem_flatMap.mp h1 with ⟨c, hc, h2⟩
    exact ⟨denoteHist p, denoteHist c,
      (hprev _).mp ⟨p, hp, rfl⟩,
      (hchild _).mp ⟨c, hc, rfl⟩,
      (exists_mem_histJoinExecDedup_iff_histJoin p c (hprevV p hp) (hchildV c hc) _).mp
        ⟨out, h2, rfl⟩⟩
  · rintro ⟨pH, cH, hpS, hcS, hjoin⟩
    obtain ⟨p, hp, rfl⟩ := (hprev pH).mpr hpS
    obtain ⟨c, hc, rfl⟩ := (hchild cH).mpr hcS
    obtain ⟨out, hout, hden⟩ :=
      (exists_mem_histJoinExecDedup_iff_histJoin p c (hprevV p hp) (hchildV c hc) h).mpr hjoin
    have hv : ValidHistEntries out := validHistEntries_of_mem_histJoinExecDedup p c out hout
    have hout_raw : out ∈ prev.flatMap fun p => child.flatMap fun c => histJoinExecDedup p c :=
      List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c, hc, hout⟩⟩
    obtain ⟨y, hy, hky⟩ := (exists_mem_dedupByKey_iff canon _ (canon out)).mpr
      ⟨out, hout_raw, rfl⟩
    have hyv : ValidHistEntries y := validHistEntries_of_mem_advanceExecDedup prev child y hy
    exact ⟨y, hy, ((canon_eq_iff_denoteHist_eq hyv hv).mp hky).trans hden⟩

theorem validHistEntries_of_mem_foldl_advanceExecDedup
    (tables : List (List HistEntries)) (init : List HistEntries)
    (hinit : ∀ e ∈ init, ValidHistEntries e)
    (out : HistEntries) (hout : out ∈ tables.foldl advanceExecDedup init) :
    ValidHistEntries out := by
  induction tables generalizing init with
  | nil => exact hinit out hout
  | cons child rest ih =>
    exact ih (advanceExecDedup init child)
      (fun e he => validHistEntries_of_mem_advanceExecDedup init child e he) hout

theorem nodup_canon_foldl_advanceExecDedup
    (tables : List (List HistEntries)) (init : List HistEntries)
    (hinit : (init.map canon).Nodup) :
    ((tables.foldl advanceExecDedup init).map canon).Nodup := by
  induction tables generalizing init with
  | nil => exact hinit
  | cons child rest ih =>
    exact ih (advanceExecDedup init child) (nodup_map_key_dedupByKey canon _)

theorem validHistEntries_of_mem_nodeExecListDedup (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) (out : HistEntries)
    (hout : out ∈ nodeExecListDedup m d isRootChild w childTables) :
    ValidHistEntries out := by
  unfold nodeExecListDedup at hout
  apply validHistEntries_of_mem_foldl_advanceExecDedup childTables _ _ out hout
  intro e he
  have hmem := mem_of_mem_dedupByKey canon _ he
  rcases List.mem_map.mp hmem with ⟨row, _, rfl⟩
  exact validHistEntries_seedEntries w _

theorem nodup_canon_nodeExecListDedup (m d : ℕ) (isRootChild : Bool) (w : ℚ)
    (childTables : List (List HistEntries)) :
    ((nodeExecListDedup m d isRootChild w childTables).map canon).Nodup := by
  unfold nodeExecListDedup
  exact nodup_canon_foldl_advanceExecDedup childTables _ (nodup_map_key_dedupByKey canon _)

theorem orbitTableDedup_valid {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (out : HistEntries) (hout : out ∈ orbitTableDedup R H s m v) :
    ValidHistEntries out := by
  rw [orbitTableDedup] at hout
  exact validHistEntries_of_mem_nodeExecListDedup _ _ _ _ _ out hout

theorem orbitTableDedup_nodup_canon {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (v : Fin N) :
    ((orbitTableDedup R H s m v).map canon).Nodup := by
  rw [orbitTableDedup]
  exact nodup_canon_nodeExecListDedup _ _ _ _ _

theorem exists_mem_foldl_advanceExecDedup_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTree V) (H : V → ℕ) {m : ℕ} (s : V → ℚ)
    (tables : V → List HistEntries) (us : List V)
    (init : List HistEntries) (initSpec : OrbitHist → Prop)
    (hinitV : ∀ e ∈ init, ValidHistEntries e)
    (hinit : ∀ h, (∃ e ∈ init, denoteHist e = h) ↔ initSpec h)
    (htablesV : ∀ u ∈ us, ∀ c ∈ tables u, ValidHistEntries c)
    (htables : ∀ u ∈ us, ∀ h, (∃ c ∈ tables u, denoteHist c = h) ↔ ChildHist R H m s u h)
    (h : OrbitHist) :
    (∃ out ∈ (us.map tables).foldl advanceExecDedup init, denoteHist out = h) ↔
      us.foldl (histAdvance R H m s) initSpec h := by
  induction us generalizing init initSpec with
  | nil =>
    simp only [List.map_nil, List.foldl_nil]
    exact hinit h
  | cons u rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih (advanceExecDedup init (tables u)) (histAdvance R H m s initSpec u)
    · intro e he
      exact validHistEntries_of_mem_advanceExecDedup init (tables u) e he
    · intro h'
      exact exists_mem_advanceExecDedup_iff R H s init (tables u) initSpec u
        hinitV (htablesV u (List.mem_cons_self ..)) hinit
        (htables u (List.mem_cons_self ..)) h'
    · intro u' hu' c hc
      exact htablesV u' (List.mem_cons_of_mem u hu') c hc
    · intro u' hu' h'
      exact htables u' (List.mem_cons_of_mem u hu') h'

/-- Distributivity of `us.foldl (histAdvance ...)` over an existential union of seed predicates. -/
theorem histFold_exists_iff {V : Type*} [Fintype V] [DecidableEq V]
    (R : RootedTree V) (H : V → ℕ) {m : ℕ} (s : V → ℚ)
    {ι : Type*} (P : ι → OrbitHist → Prop) (us : List V) (h : OrbitHist) :
    us.foldl (histAdvance R H m s) (fun h0 => ∃ i, P i h0) h ↔
      ∃ i, us.foldl (histAdvance R H m s) (P i) h := by
  induction us generalizing P with
  | nil => simp
  | cons u rest ih =>
    simp only [List.foldl_cons]
    have hstep : (fun h' => histAdvance R H m s (fun h0 => ∃ i, P i h0) u h') =
        (fun h' => ∃ i, histAdvance R H m s (P i) u h') := by
      funext h'
      apply propext
      unfold histAdvance
      constructor
      · rintro ⟨pH, cH, ⟨i, hi⟩, hc, hjoin⟩
        exact ⟨i, pH, cH, hi, hc, hjoin⟩
      · rintro ⟨i, pH, cH, hi, hc, hjoin⟩
        exact ⟨pH, cH, ⟨i, hi⟩, hc, hjoin⟩
    change rest.foldl (histAdvance R H m s) (fun h' => histAdvance R H m s (fun h0 => ∃ i, P i h0) u h') h ↔ _
    rw [hstep]
    exact ih (fun i => histAdvance R H m s (P i) u)

theorem orbitTableDedup_eq {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) :
    orbitTableDedup R H s m v =
      nodeExecListDedup m (H v) (decide (R.parent v = R.root)) (linearWeight R s v)
        ((childrenList R v).map (orbitTableDedup R H s m)) := by
  rw [orbitTableDedup]
  simp only [List.attach_map_val]

/-- Whole-tree specification of `orbitTableDedup`: exact coverage of `ChildHist` at every
non-root vertex. -/
theorem orbitTableDedup_spec {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ)
    (m : ℕ) (v : Fin N) (hv : v ≠ R.root) (h : OrbitHist) :
    (∃ out ∈ orbitTableDedup R H s m v, denoteHist out = h) ↔ ChildHist R H m s v h := by
  rw [orbitTableDedup_eq]
  unfold nodeExecListDedup
  set rawSeeds : List HistEntries := (topRows m (H v) (decide (R.parent v = R.root))).map fun row =>
    let q : Fin m → ℕ := fun i => row.getD i.val 0
    seedEntries (linearWeight R s v) q
  set seeds : List HistEntries := dedupByKey canon rawSeeds
  have hrawV : ∀ e ∈ rawSeeds, ValidHistEntries e := by
    intro e he
    rcases List.mem_map.mp he with ⟨row, _, rfl⟩
    exact validHistEntries_seedEntries _ _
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
      rcases List.mem_map.mp hmem with ⟨row, hrow, rfl⟩
      let q : Fin m → ℕ := fun i => row.getD i.val 0
      have hlen : row.length = m := mem_topRows_length hrow
      have hofFn : List.ofFn q = row := ofFn_getD_eq_self row hlen
      have hq : (∑ i : Fin m, q i) = H v ∧ RootChildCap R v q :=
        (ofFn_mem_topRows_iff R H v q).mp (hofFn.symm ▸ hrow)
      exact ⟨q, hq, denoteHist_seedEntries R s v q⟩
    · rintro ⟨q, hq, rfl⟩
      have hrow : List.ofFn q ∈ topRows m (H v) (decide (R.parent v = R.root)) :=
        (ofFn_mem_topRows_iff R H v q).mpr hq
      have hq_eq : (fun i : Fin m => (List.ofFn q).getD i.val 0) = q := by
        funext i
        simp
      have hseed_raw : seedEntries (linearWeight R s v) q ∈ rawSeeds := by
        refine List.mem_map.mpr ⟨List.ofFn q, hrow, ?_⟩
        simp only [hq_eq]
      have hsv : ValidHistEntries (seedEntries (linearWeight R s v) q) :=
        validHistEntries_seedEntries _ _
      obtain ⟨y, hy, hky⟩ := (exists_mem_dedupByKey_iff canon rawSeeds
        (canon (seedEntries (linearWeight R s v) q))).mpr ⟨_, hseed_raw, rfl⟩
      have hyv : ValidHistEntries y := hseedsV y hy
      exact ⟨y, hy, ((canon_eq_iff_denoteHist_eq hyv hsv).mp hky).trans
        (denoteHist_seedEntries R s v q)⟩
  rw [exists_mem_foldl_advanceExecDedup_iff R H s (orbitTableDedup R H s m) (childrenList R v)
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
    exact orbitTableDedup_valid R H s m u c hc
  · intro u hu t
    have hch : u ∈ R.children v := (mem_childrenList R v u).mp hu
    exact orbitTableDedup_spec R H s m u ((R.mem_children v u).mp hch).1 t
termination_by R.rank v
decreasing_by exact R.child_rank ((mem_childrenList R v u).mp hu)

theorem checkOrbitDedup_eq_true_iff {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbitDedup R H s m T = true ↔ TreeBudgetMatrix.MatrixFeasible R H m s T := by
  rw [matrixFeasible_iff_root_split]
  unfold checkOrbitDedup
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    sum_map_childrenList]
  constructor
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u hu
    obtain ⟨out, hout, hok⟩ := hbranches u ((mem_childrenList R R.root u).mpr hu)
    have hvalid : ValidHistEntries out := orbitTableDedup_valid R H s m u out hout
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    refine ⟨denoteHist out, (orbitTableDedup_spec R H s m u hne (denoteHist out)).mp ⟨out, hout, rfl⟩,
      (histActiveBudgetOk_eq_true_iff T out hvalid).mp hok⟩
  · rintro ⟨hsum, hbranches⟩
    refine ⟨hsum, ?_⟩
    intro u huList
    have hu : u ∈ R.children R.root := (mem_childrenList R R.root u).mp huList
    have hne : u ≠ R.root := ((R.mem_children R.root u).mp hu).1
    obtain ⟨h, hchild, hbud⟩ := hbranches u hu
    obtain ⟨out, hout, rfl⟩ := (orbitTableDedup_spec R H s m u hne h).mpr hchild
    have hvalid : ValidHistEntries out := orbitTableDedup_valid R H s m u out hout
    exact ⟨out, hout, (histActiveBudgetOk_eq_true_iff T out hvalid).mpr hbud⟩

theorem checkOrbitDedup_eq_checkOrbit {N : ℕ} (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (T : ℚ) :
    checkOrbitDedup R H s m T = checkOrbit R H s m T := by
  cases hb : checkOrbitDedup R H s m T
  · symm
    rw [checkOrbit_eq_false_iff, ← checkOrbitDedup_eq_true_iff]
    simp [hb]
  · symm
    rw [checkOrbit_eq_true_iff, ← checkOrbitDedup_eq_true_iff]
    exact hb

end PerLayerDedupDP

section Regressions

/-- Permuted `HistEntries` produce the identical canonical key. -/
theorem exCanon_perm_eq :
    canon [((true, (2 : ℚ)), 1), ((false, (0 : ℚ)), 3), ((true, (-1 : ℚ)), 2)] =
      canon [((true, (-1 : ℚ)), 2), ((true, (2 : ℚ)), 1), ((false, (0 : ℚ)), 3)] := by
  decide

/-- `dedupByKey` preserves the first payload on duplicate keys. -/
theorem exDedupByKey_first_payload :
    dedupByKey Prod.fst [(1, "first"), (2, "two"), (1, "second")] =
      [(1, "first"), (2, "two")] := by
  decide

/-- `checkOrbitDedup` matches baseline on negative-budget two-leaf regression. -/
theorem exCheckOrbitDedup_two_leaves_accept_neg1
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    checkOrbitDedup R H s 2 (-1) = true := by
  intro H s
  rw [checkOrbitDedup_eq_checkOrbit]
  exact exCheckOrbit_two_leaves_accept_neg1 R hroot hparent

end Regressions

#print axioms canon_eq_iff_denoteHist_eq
#print axioms dedupByKey
#print axioms orbitTableDedup_nodup_canon
#print axioms orbitTableDedup_spec
#print axioms checkOrbitDedup_eq_checkOrbit
#print axioms checkOrbitDedup_eq_true_iff

end UAVProof.TreeBudgetOrbitPrototype
