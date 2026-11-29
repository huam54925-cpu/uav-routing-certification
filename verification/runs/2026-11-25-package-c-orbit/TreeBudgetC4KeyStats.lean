import TreeBudgetOrbitCert
import Mathlib.Data.Sym.Card

/-!
# Package C (Issue #26) — Track K: Canonical-Key Probe Bounds, Collisions & Finite Alphabet Bound

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitCert` and `Mathlib.Data.Sym.Card`.

Contents:
1. `canon` comparison model (`insertEntryCounted`, `canonCounted`) with exact erasure
   `canonCounted_fst` and quadratic bound `canonCounted_comps_le : (canonCounted e).2 ≤ e.length.choose 2`.
2. Exact linear membership probe `seenProbe` and shared-key counted deduplication
   (`DedupStats`, `dedupByKeyAuxCounted`, `dedupByKeyCounted`, `dedupHistCounted`, `dedupSourcedCounted`)
   with exact erasure, metadata equalities, and whole-key probe bound `dedupByKeyCounted_probes_le`.
3. Two-layer prefix candidate & collision accounting (`PrefixJoinStats`, `advanceExecDedupStepStats`,
   `advanceSourcedStepStats`) establishing Eq. (5) and universal first-source retention
   (`dedupByKey_find?_eq`, `dedupByKey_keeps_first_source`).
4. Finite joint-type alphabet multichoose bound (`validHist_nodup_canon_length_le_multichoose`)
   and scaled integer fee interval alphabet (`prefixScaledAlphabet`,
   `patternJointType_mem_prefixScaledAlphabet`).
5. Kernel-checked regressions (`[A, B, A, B]` probes, `join_collision_m3` 6-tables-to-5-keys,
   and explicit `SourcedHist` first-source retention).
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState
open UAVProof.TreeBudgetSubtreeExecutable UAVProof.TreeBudgetPatterns UAVProof.TreeBudgetCertificate

deriving instance DecidableEq, Repr for HistSource
deriving instance DecidableEq, Repr for SourcedHist

/-! ## Section 1: `canon` Comparison Model -/

section CanonComparisonModel

/-- Insert an entry into a sorted `HistEntries` list while counting `jointTypeLe` calls. -/
def insertEntryCounted (kv : JointType × ℕ) : HistEntries → HistEntries × ℕ
  | [] => ([kv], 0)
  | hd :: tl =>
    if jointTypeLe kv.1 hd.1 then (kv :: hd :: tl, 1)
    else
      let res := insertEntryCounted kv tl
      (hd :: res.1, res.2 + 1)

/-- Single-pass canonical insertion sort counting `jointTypeLe` calls. -/
def canonCounted : HistEntries → HistEntries × ℕ
  | [] => ([], 0)
  | kv :: rest =>
    let cRest := canonCounted rest
    let ins := insertEntryCounted kv cRest.1
    (ins.1, cRest.2 + ins.2)

theorem insertEntryCounted_fst (kv : JointType × ℕ) (l : HistEntries) :
    (insertEntryCounted kv l).1 = insertEntry kv l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    unfold insertEntryCounted insertEntry
    split_ifs
    · rfl
    · simp [ih]

theorem insertEntryCounted_comps_le (kv : JointType × ℕ) (l : HistEntries) :
    (insertEntryCounted kv l).2 ≤ l.length := by
  induction l with
  | nil => simp [insertEntryCounted]
  | cons hd tl ih =>
    unfold insertEntryCounted
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega

theorem canon_length (e : HistEntries) : (canon e).length = e.length :=
  (canon_perm e).length_eq

/-- Exact erasure: `canonCounted` returns the exact canonical `HistEntries` list `canon e`. -/
theorem canonCounted_fst (e : HistEntries) : (canonCounted e).1 = canon e := by
  induction e with
  | nil => rfl
  | cons kv rest ih =>
    simp only [canonCounted, canon, insertEntryCounted_fst, ih]

/-- Insertion-sort comparison bound: `canonCounted e` performs at most `Nat.choose e.length 2`
calls to `jointTypeLe`. -/
theorem canonCounted_comps_le (e : HistEntries) :
    (canonCounted e).2 ≤ Nat.choose e.length 2 := by
  induction e with
  | nil => simp [canonCounted]
  | cons kv rest ih =>
    simp only [canonCounted, List.length_cons]
    have hins : (insertEntryCounted kv (canonCounted rest).1).2 ≤ rest.length := by
      calc (insertEntryCounted kv (canonCounted rest).1).2
          ≤ (canonCounted rest).1.length := insertEntryCounted_comps_le kv _
        _ = (canon rest).length := by rw [canonCounted_fst]
        _ = rest.length := canon_length rest
    have hchoose : Nat.choose (rest.length + 1) 2 = rest.length + Nat.choose rest.length 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ rest.length 1
    omega

end CanonComparisonModel

/-! ## Section 2: Exact `seenProbe` & Shared-Key `dedupByKeyCounted` -/

section SeenProbeAndDedupCounted

/-- Linear whole-key membership scan counting exact whole-key equality comparisons against `seen`. -/
def seenProbe {κ : Type*} [DecidableEq κ] (k : κ) : List κ → Bool × Nat
  | [] => (false, 0)
  | h :: t =>
    if k = h then (true, 1)
    else
      let ans := seenProbe k t
      (ans.1, ans.2 + 1)

theorem seenProbe_fst {κ : Type*} [DecidableEq κ] (k : κ) (seen : List κ) :
    (seenProbe k seen).1 = decide (k ∈ seen) := by
  induction seen with
  | nil => simp [seenProbe]
  | cons h t ih =>
    unfold seenProbe
    split_ifs with heq
    · simp [heq]
    · simp [heq, ih]

theorem seenProbe_snd_le {κ : Type*} [DecidableEq κ] (k : κ) (seen : List κ) :
    (seenProbe k seen).2 ≤ seen.length := by
  induction seen with
  | nil => simp [seenProbe]
  | cons h t ih =>
    unfold seenProbe
    split_ifs
    · simp
    · simp only [List.length_cons]
      omega

theorem seenProbe_snd_of_not_mem {κ : Type*} [DecidableEq κ] {k : κ} {seen : List κ}
    (h : k ∉ seen) : (seenProbe k seen).2 = seen.length := by
  induction seen with
  | nil => rfl
  | cons hd tl ih =>
    have hne : k ≠ hd := fun heq => h (heq ▸ List.mem_cons_self ..)
    have hnot : k ∉ tl := fun hmem => h (List.mem_cons_of_mem hd hmem)
    simp [seenProbe, hne, ih hnot]

/-- Deduplication telemetry for a single `dedupByKeyCounted` invocation. -/
structure DedupStats where
  inputLen : ℕ := 0
  uniqueLen : ℕ := 0
  keyEvals : ℕ := 0
  wholeKeyProbes : ℕ := 0
  deriving DecidableEq, Repr

instance : Zero DedupStats where
  zero := {}

instance : Add DedupStats where
  add a b := {
    inputLen := a.inputLen + b.inputLen
    uniqueLen := a.uniqueLen + b.uniqueLen
    keyEvals := a.keyEvals + b.keyEvals
    wholeKeyProbes := a.wholeKeyProbes + b.wholeKeyProbes
  }

@[simp] theorem DedupStats.zero_inputLen : (0 : DedupStats).inputLen = 0 := rfl
@[simp] theorem DedupStats.zero_uniqueLen : (0 : DedupStats).uniqueLen = 0 := rfl
@[simp] theorem DedupStats.zero_keyEvals : (0 : DedupStats).keyEvals = 0 := rfl
@[simp] theorem DedupStats.zero_wholeKeyProbes : (0 : DedupStats).wholeKeyProbes = 0 := rfl

@[simp] theorem DedupStats.add_inputLen (a b : DedupStats) :
    (a + b).inputLen = a.inputLen + b.inputLen := rfl
@[simp] theorem DedupStats.add_uniqueLen (a b : DedupStats) :
    (a + b).uniqueLen = a.uniqueLen + b.uniqueLen := rfl
@[simp] theorem DedupStats.add_keyEvals (a b : DedupStats) :
    (a + b).keyEvals = a.keyEvals + b.keyEvals := rfl
@[simp] theorem DedupStats.add_wholeKeyProbes (a b : DedupStats) :
    (a + b).wholeKeyProbes = a.wholeKeyProbes + b.wholeKeyProbes := rfl

/-- Shared-key counted deduplication helper: evaluates `let k := key x` once per element,
probes `seen` via `seenProbe k seen`, and prepends `k :: seen` on miss. -/
def dedupByKeyAuxCounted {α κ : Type*} [DecidableEq κ] (key : α → κ) :
    List κ → List α → List α × ℕ
  | _, [] => ([], 0)
  | seen, x :: xs =>
    let k := key x
    let pr := seenProbe k seen
    if pr.1 then
      let rest := dedupByKeyAuxCounted key seen xs
      (rest.1, pr.2 + rest.2)
    else
      let rest := dedupByKeyAuxCounted key (k :: seen) xs
      (x :: rest.1, pr.2 + rest.2)

/-- Shared-key counted deduplication returning the exact retained list and `DedupStats`. -/
def dedupByKeyCounted {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    List α × DedupStats :=
  let res := dedupByKeyAuxCounted key [] xs
  let n := xs.length
  let u := res.1.length
  (res.1, { inputLen := n, uniqueLen := u, keyEvals := n, wholeKeyProbes := res.2 })

theorem dedupByKeyAuxCounted_fst {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) :
    (dedupByKeyAuxCounted key seen xs).1 = dedupByKeyAux key seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x tl ih =>
    unfold dedupByKeyAuxCounted dedupByKeyAux
    dsimp only
    rw [seenProbe_fst]
    by_cases hmem : key x ∈ seen
    · simp [hmem, ih seen]
    · simp [hmem, ih (key x :: seen)]

/-- Exact erasure: `dedupByKeyCounted` returns the exact ordered first-witness list `dedupByKey`. -/
theorem dedupByKeyCounted_fst {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupByKeyCounted key xs).1 = dedupByKey key xs :=
  dedupByKeyAuxCounted_fst key [] xs

theorem dedupByKeyAux_length_le {α κ : Type*} [DecidableEq κ] (key : α → κ)
    (seen : List κ) (xs : List α) :
    (dedupByKeyAux key seen xs).length ≤ xs.length := by
  induction xs generalizing seen with
  | nil => simp [dedupByKeyAux]
  | cons x tl ih =>
    unfold dedupByKeyAux
    split_ifs
    · exact le_trans (ih seen) (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (key x :: seen))

theorem dedupByKey_length_le {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupByKey key xs).length ≤ xs.length :=
  dedupByKeyAux_length_le key [] xs

theorem dedupByKeyCounted_inputLen {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupByKeyCounted key xs).2.inputLen = xs.length := rfl

theorem dedupByKeyCounted_uniqueLen {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupByKeyCounted key xs).2.uniqueLen = (dedupByKey key xs).length := by
  simp [dedupByKeyCounted, dedupByKeyAuxCounted_fst, dedupByKey]

theorem dedupByKeyCounted_keyEvals {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    (dedupByKeyCounted key xs).2.keyEvals = xs.length := rfl

theorem dedupByKeyCounted_uniqueLen_le_inputLen {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (xs : List α) :
    (dedupByKeyCounted key xs).2.uniqueLen ≤ (dedupByKeyCounted key xs).2.inputLen := by
  rw [dedupByKeyCounted_uniqueLen, dedupByKeyCounted_inputLen]
  exact dedupByKey_length_le key xs

theorem dedupByKeyCounted_metadata {α κ : Type*} [DecidableEq κ] (key : α → κ) (xs : List α) :
    let st := (dedupByKeyCounted key xs).2
    st.inputLen = xs.length ∧
      st.uniqueLen = (dedupByKey key xs).length ∧
      st.keyEvals = xs.length ∧
      st.uniqueLen ≤ st.inputLen :=
  ⟨dedupByKeyCounted_inputLen key xs,
   dedupByKeyCounted_uniqueLen key xs,
   dedupByKeyCounted_keyEvals key xs,
   dedupByKeyCounted_uniqueLen_le_inputLen key xs⟩

/-- Generalized inductive bound for `dedupByKeyAuxCounted` starting with `seen` of length `s`:
if `u'` new keys are emitted from `xs`, total whole-key probes are at most
`s * u' + u'.choose 2 + (xs.length - u') * (s + u')`. -/
theorem dedupByKeyAuxCounted_probes_le {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (seen : List κ) (xs : List α) :
    let res := dedupByKeyAuxCounted key seen xs
    let s := seen.length
    let u' := res.1.length
    u' ≤ xs.length ∧
      res.2 ≤ s * u' + Nat.choose u' 2 + (xs.length - u') * (s + u') := by
  induction xs generalizing seen with
  | nil =>
    simp [dedupByKeyAuxCounted]
  | cons x tl ih =>
    dsimp only [dedupByKeyAuxCounted]
    by_cases hmem : key x ∈ seen
    · have hpr1 : (seenProbe (key x) seen).1 = true := by
        rw [seenProbe_fst]; exact decide_eq_true hmem
      rw [if_pos hpr1]
      dsimp only [List.length_cons]
      obtain ⟨hu_le, hrec⟩ := ih seen
      have hpr2 : (seenProbe (key x) seen).2 ≤ seen.length := seenProbe_snd_le (key x) seen
      set u' := (dedupByKeyAuxCounted key seen tl).1.length
      set s := seen.length
      refine ⟨by omega, ?_⟩
      have hsub : tl.length + 1 - u' = (tl.length - u') + 1 := by omega
      have hmul : (tl.length + 1 - u') * (s + u') = (tl.length - u') * (s + u') + (s + u') := by
        rw [hsub, Nat.add_mul, Nat.one_mul]
      omega
    · have hpr1 : (seenProbe (key x) seen).1 = false := by
        rw [seenProbe_fst]; exact decide_eq_false hmem
      simp only [hpr1, Bool.false_eq_true, ↓reduceIte]
      dsimp only [List.length_cons]
      obtain ⟨hu_le, hrec⟩ := ih (key x :: seen)
      simp only [List.length_cons] at hrec
      have hpr2 : (seenProbe (key x) seen).2 = seen.length := seenProbe_snd_of_not_mem hmem
      set u_tl := (dedupByKeyAuxCounted key (key x :: seen) tl).1.length
      set s := seen.length
      refine ⟨by omega, ?_⟩
      have hchoose : Nat.choose (u_tl + 1) 2 = u_tl + Nat.choose u_tl 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ u_tl 1
      have hlin : s + (s + 1) * u_tl = s * (u_tl + 1) + u_tl := by
        calc s + (s + 1) * u_tl
            = s + (s * u_tl + u_tl) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (s + s * u_tl) + u_tl := by omega
          _ = s * (u_tl + 1) + u_tl := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hsub : tl.length + 1 - (u_tl + 1) = tl.length - u_tl := Nat.succ_sub_succ_eq_sub _ _
      have hsum_s : s + 1 + u_tl = s + (u_tl + 1) := by omega
      rw [hsub]
      rw [hsum_s] at hrec
      omega

/-- **Whole-Key Probe Bound**: for `let (out, st) := dedupByKeyCounted key xs`,
`st.wholeKeyProbes ≤ st.uniqueLen.choose 2 + (st.inputLen - st.uniqueLen) * st.uniqueLen`. -/
theorem dedupByKeyCounted_probes_le {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (xs : List α) :
    let (_, st) := dedupByKeyCounted key xs
    st.wholeKeyProbes ≤
      Nat.choose st.uniqueLen 2 + (st.inputLen - st.uniqueLen) * st.uniqueLen := by
  have h := (dedupByKeyAuxCounted_probes_le key [] xs).2
  simpa [dedupByKeyCounted] using h

/-- Single-pass helper pairing shared-key deduplication with a counted key constructor `keyC`. -/
def dedupByCountedKeyAux {α κ : Type*} [DecidableEq κ] (keyC : α → κ × ℕ) :
    List κ → List α → List α × ℕ × ℕ
  | _, [] => ([], 0, 0)
  | seen, x :: xs =>
    let kc := keyC x
    let pr := seenProbe kc.1 seen
    if pr.1 then
      let rest := dedupByCountedKeyAux keyC seen xs
      (rest.1, pr.2 + rest.2.1, kc.2 + rest.2.2)
    else
      let rest := dedupByCountedKeyAux keyC (kc.1 :: seen) xs
      (x :: rest.1, pr.2 + rest.2.1, kc.2 + rest.2.2)

/-- Generic counted-key deduplication returning `(deduped, dedupStats, keyComps)`. -/
def dedupByCountedKey {α κ : Type*} [DecidableEq κ] (keyC : α → κ × ℕ) (xs : List α) :
    List α × DedupStats × ℕ :=
  let res := dedupByCountedKeyAux keyC [] xs
  let n := xs.length
  let u := res.1.length
  (res.1, { inputLen := n, uniqueLen := u, keyEvals := n, wholeKeyProbes := res.2.1 }, res.2.2)

theorem dedupByCountedKeyAux_spec {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (keyC : α → κ × ℕ) (hkey : ∀ x, (keyC x).1 = key x)
    (seen : List κ) (xs : List α) :
    (dedupByCountedKeyAux keyC seen xs).1 = (dedupByKeyAuxCounted key seen xs).1 ∧
      (dedupByCountedKeyAux keyC seen xs).2.1 = (dedupByKeyAuxCounted key seen xs).2 ∧
      (dedupByCountedKeyAux keyC seen xs).2.2 = (xs.map fun x => (keyC x).2).sum := by
  induction xs generalizing seen with
  | nil => simp [dedupByCountedKeyAux, dedupByKeyAuxCounted]
  | cons x tl ih =>
    unfold dedupByCountedKeyAux dedupByKeyAuxCounted
    dsimp only
    rw [hkey x]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := ih seen
      simp [h1, h2, h3]
    · obtain ⟨h1, h2, h3⟩ := ih (key x :: seen)
      simp [h1, h2, h3]

theorem dedupByCountedKey_spec {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (keyC : α → κ × ℕ) (hkey : ∀ x, (keyC x).1 = key x) (xs : List α) :
    (dedupByCountedKey keyC xs).1 = dedupByKey key xs ∧
      (dedupByCountedKey keyC xs).2.1 = (dedupByKeyCounted key xs).2 ∧
      (dedupByCountedKey keyC xs).2.2 = (xs.map fun x => (keyC x).2).sum := by
  obtain ⟨h1, h2, h3⟩ := dedupByCountedKeyAux_spec key keyC hkey [] xs
  refine ⟨?_, ?_, h3⟩
  · simpa [dedupByCountedKey] using h1.trans (dedupByKeyCounted_fst key xs)
  · simp [dedupByCountedKey, dedupByKeyCounted, h1, h2]

theorem dedupByCountedKeyAux_map {α β κ : Type*} [DecidableEq κ]
    (f : α → β) (keyC : β → κ × ℕ) (seen : List κ) (xs : List α) :
    ((dedupByCountedKeyAux (fun x => keyC (f x)) seen xs).1).map f =
      (dedupByCountedKeyAux keyC seen (xs.map f)).1 ∧
    (dedupByCountedKeyAux (fun x => keyC (f x)) seen xs).2 =
      (dedupByCountedKeyAux keyC seen (xs.map f)).2 := by
  induction xs generalizing seen with
  | nil => simp [dedupByCountedKeyAux]
  | cons x tl ih =>
    simp only [List.map_cons, dedupByCountedKeyAux]
    split_ifs
    · obtain ⟨h1, h2⟩ := ih seen
      exact ⟨h1, by simp only [h2]⟩
    · obtain ⟨h1, h2⟩ := ih ((keyC (f x)).1 :: seen)
      refine ⟨by simp [h1], ?_⟩
      rw [h2]

theorem dedupByCountedKey_map {α β κ : Type*} [DecidableEq κ]
    (f : α → β) (keyC : β → κ × ℕ) (xs : List α) :
    ((dedupByCountedKey (fun x => keyC (f x)) xs).1).map f =
      (dedupByCountedKey keyC (xs.map f)).1 ∧
    (dedupByCountedKey (fun x => keyC (f x)) xs).2 =
      (dedupByCountedKey keyC (xs.map f)).2 := by
  obtain ⟨h1, h2⟩ := dedupByCountedKeyAux_map f keyC [] xs
  refine ⟨h1, ?_⟩
  have hlen : ((dedupByCountedKeyAux (fun x => keyC (f x)) [] xs).1).length =
      ((dedupByCountedKeyAux keyC [] (xs.map f)).1).length := by
    rw [← h1, List.length_map]
  have h21 : (dedupByCountedKeyAux (fun x => keyC (f x)) [] xs).2.1 =
      (dedupByCountedKeyAux keyC [] (xs.map f)).2.1 := congrArg Prod.fst h2
  have h22 : (dedupByCountedKeyAux (fun x => keyC (f x)) [] xs).2.2 =
      (dedupByCountedKeyAux keyC [] (xs.map f)).2.2 := congrArg Prod.snd h2
  simp [dedupByCountedKey, hlen, h21, h22]

/-- Deduplicate `HistEntries` running `canonCounted` once per item, returning
`(deduped, dedupStats, canonComps)`. -/
def dedupHistCounted (xs : List HistEntries) : List HistEntries × DedupStats × ℕ :=
  dedupByCountedKey canonCounted xs

/-- Deduplicate `SourcedHist N` running `canonCounted` once per item, returning
`(deduped, dedupStats, canonComps)`. -/
def dedupSourcedCounted {N : ℕ} (xs : List (SourcedHist N)) :
    List (SourcedHist N) × DedupStats × ℕ :=
  dedupByCountedKey (fun sh => canonCounted sh.hist) xs

theorem dedupHistCounted_fst (xs : List HistEntries) :
    (dedupHistCounted xs).1 = dedupByKey canon xs :=
  (dedupByCountedKey_spec canon canonCounted canonCounted_fst xs).1

theorem dedupHistCounted_stats_eq (xs : List HistEntries) :
    (dedupHistCounted xs).2.1 = (dedupByKeyCounted canon xs).2 :=
  (dedupByCountedKey_spec canon canonCounted canonCounted_fst xs).2.1

theorem dedupHistCounted_canonComps_eq (xs : List HistEntries) :
    (dedupHistCounted xs).2.2 = (xs.map fun e => (canonCounted e).2).sum :=
  (dedupByCountedKey_spec canon canonCounted canonCounted_fst xs).2.2

theorem dedupSourcedCounted_fst {N : ℕ} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).1 = dedupByKey (fun sh => canon sh.hist) xs :=
  (dedupByCountedKey_spec (fun sh : SourcedHist N => canon sh.hist) (fun sh => canonCounted sh.hist)
    (fun sh => canonCounted_fst sh.hist) xs).1

theorem dedupSourcedCounted_stats_eq {N : ℕ} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).2.1 = (dedupByKeyCounted (fun sh => canon sh.hist) xs).2 :=
  (dedupByCountedKey_spec (fun sh : SourcedHist N => canon sh.hist) (fun sh => canonCounted sh.hist)
    (fun sh => canonCounted_fst sh.hist) xs).2.1

theorem dedupSourcedCounted_canonComps_eq {N : ℕ} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).2.2 = (xs.map fun sh => (canonCounted sh.hist).2).sum :=
  (dedupByCountedKey_spec (fun sh : SourcedHist N => canon sh.hist) (fun sh => canonCounted sh.hist)
    (fun sh => canonCounted_fst sh.hist) xs).2.2

theorem dedupSourcedCounted_snd_eq_hist {N : ℕ} (xs : List (SourcedHist N)) :
    (dedupSourcedCounted xs).2 = (dedupHistCounted (xs.map SourcedHist.hist)).2 :=
  (dedupByCountedKey_map SourcedHist.hist canonCounted xs).2

end SeenProbeAndDedupCounted

/-! ## Section 3: Eq. (5) — Two-Layer Prefix Candidate & Collision Accounting -/

section PrefixCollisionAccounting

/-- Two-layer prefix-join candidate, collision, probe, and comparison telemetry at one child fold. -/
structure PrefixJoinStats where
  pairs : ℕ := 0
  rawA : ℕ := 0
  pairUniqueB : ℕ := 0
  prefixUniqueD : ℕ := 0
  innerProbes : ℕ := 0
  outerProbes : ℕ := 0
  canonComps : ℕ := 0
  deriving DecidableEq, Repr

instance : Zero PrefixJoinStats where
  zero := {}

instance : Add PrefixJoinStats where
  add a b := {
    pairs := a.pairs + b.pairs
    rawA := a.rawA + b.rawA
    pairUniqueB := a.pairUniqueB + b.pairUniqueB
    prefixUniqueD := a.prefixUniqueD + b.prefixUniqueD
    innerProbes := a.innerProbes + b.innerProbes
    outerProbes := a.outerProbes + b.outerProbes
    canonComps := a.canonComps + b.canonComps
  }

/-- Collisions eliminated within the same `(p, c)` pair (`A_g - B_g`). -/
def PrefixJoinStats.intraCollisions (st : PrefixJoinStats) : ℕ :=
  st.rawA - st.pairUniqueB

/-- Collisions eliminated across distinct `(p, c)` pairs (`B_g - D_g`). -/
def PrefixJoinStats.interCollisions (st : PrefixJoinStats) : ℕ :=
  st.pairUniqueB - st.prefixUniqueD

@[simp] theorem PrefixJoinStats.zero_pairs : (0 : PrefixJoinStats).pairs = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_rawA : (0 : PrefixJoinStats).rawA = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_pairUniqueB : (0 : PrefixJoinStats).pairUniqueB = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_prefixUniqueD : (0 : PrefixJoinStats).prefixUniqueD = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_innerProbes : (0 : PrefixJoinStats).innerProbes = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_outerProbes : (0 : PrefixJoinStats).outerProbes = 0 := rfl
@[simp] theorem PrefixJoinStats.zero_canonComps : (0 : PrefixJoinStats).canonComps = 0 := rfl

/-- Counted single-pair deduplicated histogram join. -/
def histJoinExecDedupCounted (p c : HistEntries) : List HistEntries × DedupStats × ℕ :=
  dedupHistCounted (histJoinExec p c)

/-- Counted single-pair deduplicated sourced histogram join. -/
def histJoinSourcedCounted {N : ℕ} (p c : SourcedHist N) :
    List (SourcedHist N) × DedupStats × ℕ :=
  let rowKeys := p.hist.map Prod.fst
  let colKeys := c.hist.map Prod.fst
  dedupSourcedCounted <|
    (histJoinTables p.hist c.hist).map fun M =>
      let out := tableToEntries colKeys rowKeys M []
      let cells := tableToCoarseCells rowKeys colKeys M
      ⟨out, .join p.source c.source rowKeys colKeys cells⟩

theorem histJoinExecDedupCounted_fst (p c : HistEntries) :
    (histJoinExecDedupCounted p c).1 = histJoinExecDedup p c :=
  dedupHistCounted_fst (histJoinExec p c)

theorem histJoinSourcedCounted_fst {N : ℕ} (p c : SourcedHist N) :
    (histJoinSourcedCounted p c).1 = histJoinSourced p c :=
  dedupSourcedCounted_fst _

theorem histJoinSourcedCounted_snd_eq {N : ℕ} (p c : SourcedHist N) :
    (histJoinSourcedCounted p c).2 = (histJoinExecDedupCounted p.hist c.hist).2 := by
  unfold histJoinSourcedCounted histJoinExecDedupCounted histJoinExec
  rw [dedupSourcedCounted_snd_eq_hist, List.map_map]
  rfl

/-- Counted prefix-advance step on direct `HistEntries` tables. -/
def advanceExecDedupStepStats (prev child : List HistEntries) :
    List HistEntries × PrefixJoinStats :=
  let pairRuns := prev.flatMap fun p =>
    child.map fun c => histJoinExecDedupCounted p c
  let pairFlat := pairRuns.flatMap fun r => r.1
  let rawA := (pairRuns.map fun r => r.2.1.inputLen).sum
  let innerProbes := (pairRuns.map fun r => r.2.1.wholeKeyProbes).sum
  let innerCanon := (pairRuns.map fun r => r.2.2).sum
  let outer := dedupHistCounted pairFlat
  (outer.1, {
    pairs := prev.length * child.length
    rawA := rawA
    pairUniqueB := outer.2.1.inputLen
    prefixUniqueD := outer.2.1.uniqueLen
    innerProbes := innerProbes
    outerProbes := outer.2.1.wholeKeyProbes
    canonComps := innerCanon + outer.2.2
  })

/-- Counted prefix-advance step on provenance-carrying `SourcedHist` tables. -/
def advanceSourcedStepStats {N : ℕ} (prev child : List (SourcedHist N)) :
    List (SourcedHist N) × PrefixJoinStats :=
  let pairRuns := prev.flatMap fun p =>
    child.map fun c => histJoinSourcedCounted p c
  let pairFlat := pairRuns.flatMap fun r => r.1
  let rawA := (pairRuns.map fun r => r.2.1.inputLen).sum
  let innerProbes := (pairRuns.map fun r => r.2.1.wholeKeyProbes).sum
  let innerCanon := (pairRuns.map fun r => r.2.2).sum
  let outer := dedupSourcedCounted pairFlat
  (outer.1, {
    pairs := prev.length * child.length
    rawA := rawA
    pairUniqueB := outer.2.1.inputLen
    prefixUniqueD := outer.2.1.uniqueLen
    innerProbes := innerProbes
    outerProbes := outer.2.1.wholeKeyProbes
    canonComps := innerCanon + outer.2.2
  })

/-- Exact erasure for `advanceExecDedupStepStats`. -/
theorem advanceExecDedupStepStats_fst (prev child : List HistEntries) :
    (advanceExecDedupStepStats prev child).1 = advanceExecDedup prev child := by
  unfold advanceExecDedupStepStats advanceExecDedup
  dsimp only
  rw [dedupHistCounted_fst]
  congr 1
  simp only [List.flatMap_assoc, List.flatMap_map, histJoinExecDedupCounted_fst]

/-- Exact erasure for `advanceSourcedStepStats`. -/
theorem advanceSourcedStepStats_fst {N : ℕ} (prev child : List (SourcedHist N)) :
    (advanceSourcedStepStats prev child).1 = advanceSourced prev child := by
  unfold advanceSourcedStepStats advanceSourced
  dsimp only
  rw [dedupSourcedCounted_fst]
  congr 1
  simp only [List.flatMap_assoc, List.flatMap_map, histJoinSourcedCounted_fst]

/-- Provenance erasure preserves every field of `PrefixJoinStats` identically. -/
theorem advanceSourcedStepStats_snd_eq {N : ℕ} (prev child : List (SourcedHist N)) :
    (advanceSourcedStepStats prev child).2 =
      (advanceExecDedupStepStats (prev.map SourcedHist.hist) (child.map SourcedHist.hist)).2 := by
  unfold advanceSourcedStepStats advanceExecDedupStepStats
  dsimp only
  have hflat :
      ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).flatMap fun r => r.1).map
          SourcedHist.hist =
        ((prev.map SourcedHist.hist).flatMap fun p =>
          (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).flatMap fun r => r.1 := by
    simp only [List.map_flatMap, List.flatMap_assoc, List.flatMap_map,
      histJoinSourcedCounted_fst, histJoinExecDedupCounted_fst, histJoinSourced_map_hist]
  have houter := dedupSourcedCounted_snd_eq_hist
    ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).flatMap fun r => r.1)
  rw [hflat] at houter
  have hout1 :
      (dedupSourcedCounted
        ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).flatMap fun r => r.1)).2.1 =
      (dedupHistCounted
        (((prev.map SourcedHist.hist).flatMap fun p =>
          (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).flatMap fun r => r.1)).2.1 :=
    congrArg Prod.fst houter
  have hout2 :
      (dedupSourcedCounted
        ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).flatMap fun r => r.1)).2.2 =
      (dedupHistCounted
        (((prev.map SourcedHist.hist).flatMap fun p =>
          (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).flatMap fun r => r.1)).2.2 :=
    congrArg Prod.snd houter
  have hmap_snd :
      ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).map Prod.snd) =
        (((prev.map SourcedHist.hist).flatMap fun p =>
          (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).map Prod.snd) := by
    simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
      histJoinSourcedCounted_snd_eq]
  have hrawA :
      ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).map
        fun r => r.2.1.inputLen) =
      (((prev.map SourcedHist.hist).flatMap fun p =>
        (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).map
        fun r => r.2.1.inputLen) := by
    have := congrArg (List.map fun x : DedupStats × ℕ => x.1.inputLen) hmap_snd
    simpa [List.map_map, Function.comp_def] using this
  have hinnerP :
      ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).map
        fun r => r.2.1.wholeKeyProbes) =
      (((prev.map SourcedHist.hist).flatMap fun p =>
        (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).map
        fun r => r.2.1.wholeKeyProbes) := by
    have := congrArg (List.map fun x : DedupStats × ℕ => x.1.wholeKeyProbes) hmap_snd
    simpa [List.map_map, Function.comp_def] using this
  have hinnerC :
      ((prev.flatMap fun p => child.map fun c => histJoinSourcedCounted p c).map
        fun r => r.2.2) =
      (((prev.map SourcedHist.hist).flatMap fun p =>
        (child.map SourcedHist.hist).map fun c => histJoinExecDedupCounted p c).map
        fun r => r.2.2) := by
    have := congrArg (List.map fun x : DedupStats × ℕ => x.2) hmap_snd
    simpa [List.map_map, Function.comp_def] using this
  simp only [List.length_map, hrawA, hinnerP, hinnerC, hout1, hout2]

private theorem sum_map_le_of_forall_le {α : Type*} (xs : List α) (f g : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_refl 0
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h hd (List.mem_cons_self ..))
      (ih (fun x hx => h x (List.mem_cons_of_mem hd hx)))

/-- **Eq. (5) for `advanceExecDedupStepStats`**: exact candidate, raw table sum, per-pair unique sum,
monotonicity `D_g ≤ B_g ≤ A_g`, and two-layer collision decomposition. -/
theorem advanceExecDedupStepStats_eq5 (prev child : List HistEntries) :
    let (out, st) := advanceExecDedupStepStats prev child
    st.pairs = prev.length * child.length ∧
      st.prefixUniqueD = out.length ∧
      (st.prefixUniqueD ≤ st.pairUniqueB ∧ st.pairUniqueB ≤ st.rawA) ∧
      st.intraCollisions + st.interCollisions = st.rawA - st.prefixUniqueD ∧
      st.rawA = (prev.flatMap fun p => child.map fun c => (histJoinTables p c).length).sum ∧
      st.pairUniqueB = (prev.flatMap fun p => child.map fun c => (histJoinExecDedup p c).length).sum := by
  let pairRuns := prev.flatMap fun p => child.map fun c => histJoinExecDedupCounted p c
  let pairFlat := pairRuns.flatMap fun r => r.1
  have hout_fst : (dedupHistCounted pairFlat).1 = (advanceExecDedupStepStats prev child).1 := rfl
  have hout_st := dedupHistCounted_stats_eq pairFlat
  have hD : (advanceExecDedupStepStats prev child).2.prefixUniqueD =
      (advanceExecDedupStepStats prev child).1.length := by
    change (dedupHistCounted pairFlat).2.1.uniqueLen = (dedupHistCounted pairFlat).1.length
    rw [hout_st, dedupByKeyCounted_uniqueLen, dedupHistCounted_fst]
  have hB_eq_flat : (advanceExecDedupStepStats prev child).2.pairUniqueB = pairFlat.length := by
    change (dedupHistCounted pairFlat).2.1.inputLen = pairFlat.length
    rw [hout_st, dedupByKeyCounted_inputLen]
  have hflat_len : pairFlat.length = (pairRuns.map fun r => r.1.length).sum := by
    simp [pairFlat, List.length_flatMap]
  have hB_sum : (advanceExecDedupStepStats prev child).2.pairUniqueB =
      (prev.flatMap fun p => child.map fun c => (histJoinExecDedup p c).length).sum := by
    rw [hB_eq_flat, hflat_len]
    congr 1
    simp only [pairRuns, List.map_flatMap, List.map_map, Function.comp_def,
      histJoinExecDedupCounted_fst]
  have hA_sum : (advanceExecDedupStepStats prev child).2.rawA =
      (prev.flatMap fun p => child.map fun c => (histJoinTables p c).length).sum := by
    change (pairRuns.map fun r => r.2.1.inputLen).sum = _
    congr 1
    simp only [pairRuns, List.map_flatMap, List.map_map, Function.comp_def,
      histJoinExecDedupCounted, dedupHistCounted_stats_eq, dedupByKeyCounted_inputLen,
      histJoinExec, List.length_map]
  have hD_le_B : (advanceExecDedupStepStats prev child).2.prefixUniqueD ≤
      (advanceExecDedupStepStats prev child).2.pairUniqueB := by
    change (dedupHistCounted pairFlat).2.1.uniqueLen ≤ (dedupHistCounted pairFlat).2.1.inputLen
    rw [hout_st]
    exact dedupByKeyCounted_uniqueLen_le_inputLen canon pairFlat
  have hB_le_A : (advanceExecDedupStepStats prev child).2.pairUniqueB ≤
      (advanceExecDedupStepStats prev child).2.rawA := by
    rw [hB_eq_flat, hflat_len]
    change (pairRuns.map fun r => r.1.length).sum ≤ (pairRuns.map fun r => r.2.1.inputLen).sum
    apply sum_map_le_of_forall_le
    intro r hr
    simp only [pairRuns, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨p, _, c, _, rfl⟩
    rw [histJoinExecDedupCounted_fst]
    change (dedupByKey canon (histJoinExec p c)).length ≤
      (dedupHistCounted (histJoinExec p c)).2.1.inputLen
    rw [dedupHistCounted_stats_eq, dedupByKeyCounted_inputLen]
    exact dedupByKey_length_le canon (histJoinExec p c)
  have hcoll : (advanceExecDedupStepStats prev child).2.intraCollisions +
      (advanceExecDedupStepStats prev child).2.interCollisions =
      (advanceExecDedupStepStats prev child).2.rawA -
        (advanceExecDedupStepStats prev child).2.prefixUniqueD := by
    unfold PrefixJoinStats.intraCollisions PrefixJoinStats.interCollisions
    omega
  exact ⟨rfl, hD, ⟨hD_le_B, hB_le_A⟩, hcoll, hA_sum, hB_sum⟩

/-- **Eq. (5) for `advanceSourcedStepStats`**: exact candidate, raw table sum, per-pair unique sum,
monotonicity `D_g ≤ B_g ≤ A_g`, and two-layer collision decomposition on `SourcedHist`. -/
theorem advanceSourcedStepStats_eq5 {N : ℕ} (prev child : List (SourcedHist N)) :
    let (out, st) := advanceSourcedStepStats prev child
    st.pairs = prev.length * child.length ∧
      st.prefixUniqueD = out.length ∧
      (st.prefixUniqueD ≤ st.pairUniqueB ∧ st.pairUniqueB ≤ st.rawA) ∧
      st.intraCollisions + st.interCollisions = st.rawA - st.prefixUniqueD ∧
      st.rawA =
        (prev.flatMap fun p => child.map fun c => (histJoinTables p.hist c.hist).length).sum ∧
      st.pairUniqueB =
        (prev.flatMap fun p => child.map fun c => (histJoinSourced p c).length).sum := by
  have heq5 := advanceExecDedupStepStats_eq5 (prev.map SourcedHist.hist) (child.map SourcedHist.hist)
  dsimp only at heq5 ⊢
  rw [advanceSourcedStepStats_snd_eq]
  obtain ⟨hpairs, hD, hbounds, hcoll, hA, hB⟩ := heq5
  have hout_len :
      (advanceExecDedupStepStats (prev.map SourcedHist.hist) (child.map SourcedHist.hist)).1.length =
        (advanceSourcedStepStats prev child).1.length := by
    rw [advanceExecDedupStepStats_fst, advanceSourcedStepStats_fst, ← advanceSourced_map_hist,
      List.length_map]
  refine ⟨?_, ?_, hbounds, hcoll, ?_, ?_⟩
  · simpa [List.length_map] using hpairs
  · exact hD.trans hout_len
  · simpa [List.flatMap_map, List.map_map, Function.comp_def] using hA
  · rw [hB]
    congr 1
    simp only [List.flatMap_map, List.map_map, Function.comp_def]
    apply List.flatMap_congr
    intro p _
    apply List.map_congr_left
    intro c _
    rw [← histJoinSourced_map_hist, List.length_map]

end PrefixCollisionAccounting

/-! ## Section 3b: Universal First-Witness / First-Source Retention -/

section FirstSourceRetention

theorem dedupByKeyAux_find?_eq_of_not_mem {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (seen : List κ) (xs : List α) (k : κ) (hnot : k ∉ seen) :
    (dedupByKeyAux key seen xs).find? (fun x => decide (key x = k)) =
      xs.find? (fun x => decide (key x = k)) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons hd tl ih =>
    unfold dedupByKeyAux
    by_cases heq : key hd = k
    · have hhd_not : key hd ∉ seen := heq ▸ hnot
      rw [if_neg hhd_not]
      simp [List.find?, heq]
    · split_ifs with hseen
      · simp [List.find?, heq, ih seen hnot]
      · have hnot' : k ∉ key hd :: seen := by
          simp [Ne.symm heq, hnot]
        simp [List.find?, heq, ih (key hd :: seen) hnot']

/-- **Universal First-Witness Characterization (`dedupByKey_find?_eq`)**:
for every key `k`, `find?` over `dedupByKey key xs` returns the exact same first witness `some x`
(or `none`) as `find?` over the raw input list `xs`. -/
theorem dedupByKey_find?_eq {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (xs : List α) (k : κ) :
    (dedupByKey key xs).find? (fun x => decide (key x = k)) =
      xs.find? (fun x => decide (key x = k)) :=
  dedupByKeyAux_find?_eq_of_not_mem key [] xs k (by simp)

private theorem eq_of_mem_of_nodup_map {α κ : Type*} (key : α → κ) {l : List α}
    (hnodup : (l.map key).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l)
    (hk : key x = key y) : x = y := by
  induction l with
  | nil => cases hx
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.mp hx with rfl | hxtl
    · rcases List.mem_cons.mp hy with rfl | hytl
      · rfl
      · exact (hnodup.1 (hk ▸ List.mem_map.mpr ⟨y, hytl, rfl⟩)).elim
    · rcases List.mem_cons.mp hy with rfl | hytl
      · exact (hnodup.1 (hk.symm ▸ List.mem_map.mpr ⟨x, hxtl, rfl⟩)).elim
      · exact ih hnodup.2 hxtl hytl

/-- Membership in `dedupByKey key xs` with key `k` holds if and only if `y` is the first element
of `xs` having key `k`. -/
theorem mem_dedupByKey_iff_find?_eq_some {α κ : Type*} [DecidableEq κ]
    (key : α → κ) (xs : List α) (y : α) (k : κ) :
    (y ∈ dedupByKey key xs ∧ key y = k) ↔
      xs.find? (fun x => decide (key x = k)) = some y := by
  rw [← dedupByKey_find?_eq]
  constructor
  · rintro ⟨hy, hky⟩
    have hnone : (dedupByKey key xs).find? (fun x => decide (key x = k)) ≠ none := by
      rw [ne_eq, List.find?_eq_none]
      intro hall
      exact hall y hy (decide_eq_true hky)
    cases hfind : (dedupByKey key xs).find? (fun x => decide (key x = k)) with
    | none => exact (hnone hfind).elim
    | some z =>
      have hz_mem : z ∈ dedupByKey key xs := List.mem_of_find?_eq_some hfind
      have hkz : key z = k := by simpa using List.find?_some hfind
      have hzy : z = y :=
        eq_of_mem_of_nodup_map key (nodup_map_key_dedupByKey key xs)
          hz_mem hy (hkz.trans hky.symm)
      exact congrArg some hzy
  · intro hfind
    exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩

/-- **First-Source Retention (`dedupByKey_keeps_first_source`)**:
if `xs = pre ++ sh₁ :: mid ++ sh₂ :: suf` where `sh₁` is the first item with canonical key
`canon sh₁.hist` and `canon sh₁.hist = canon sh₂.hist`, then `sh₁` is retained in
`dedupByKey (fun sh => canon sh.hist) xs`, is the unique retained entry for that canonical key,
and any colliding `sh₂` with `sh₁.source ≠ sh₂.source` is excluded. -/
theorem dedupByKey_keeps_first_source {N : ℕ}
    (pre mid suf : List (SourcedHist N)) (sh₁ sh₂ : SourcedHist N)
    (hkey : canon sh₁.hist = canon sh₂.hist)
    (hfirst : ∀ x ∈ pre, canon x.hist ≠ canon sh₁.hist) :
    let xs := pre ++ sh₁ :: mid ++ sh₂ :: suf
    sh₁ ∈ dedupByKey (fun sh => canon sh.hist) xs ∧
      (∀ y ∈ dedupByKey (fun sh => canon sh.hist) xs,
        canon y.hist = canon sh₁.hist → y = sh₁) ∧
      (sh₁.source ≠ sh₂.source → sh₂ ∉ dedupByKey (fun sh => canon sh.hist) xs) := by
  intro xs
  have hpre_none :
      pre.find? (fun x : SourcedHist N => decide (canon x.hist = canon sh₁.hist)) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp [hfirst x hx]
  have hfind_xs :
      xs.find? (fun x : SourcedHist N => decide (canon x.hist = canon sh₁.hist)) = some sh₁ := by
    have hassoc : xs = pre ++ (sh₁ :: (mid ++ sh₂ :: suf)) := by simp [xs]
    rw [hassoc, List.find?_append, hpre_none]
    simp [List.find?]
  have hsh1_mem : sh₁ ∈ dedupByKey (fun sh => canon sh.hist) xs :=
    ((mem_dedupByKey_iff_find?_eq_some (fun sh => canon sh.hist) xs sh₁ (canon sh₁.hist)).mpr
      hfind_xs).1
  have huniq :
      ∀ y ∈ dedupByKey (fun sh => canon sh.hist) xs,
        canon y.hist = canon sh₁.hist → y = sh₁ := by
    intro y hy hky
    have hfy :=
      (mem_dedupByKey_iff_find?_eq_some (fun sh => canon sh.hist) xs y (canon sh₁.hist)).mp
        ⟨hy, hky⟩
    exact Option.some.inj (hfy.symm.trans hfind_xs)
  refine ⟨hsh1_mem, huniq, ?_⟩
  intro hne hsh2_mem
  have heq : sh₂ = sh₁ := huniq sh₂ hsh2_mem hkey.symm
  exact hne (congrArg SourcedHist.source heq.symm)

end FirstSourceRetention

/-! ## Section 4: Finite Joint-Type Alphabet & Multichoose Histogram Bound -/

section FiniteAlphabetAndMultichoose

theorem mem_denoteHist_in_alphabet {Γ : Finset JointType} {e : HistEntries}
    (hsupp : ∀ kv ∈ e, kv.1 ∈ Γ) :
    ∀ t ∈ denoteHist e, t ∈ Γ := by
  induction e with
  | nil => simp
  | cons kv rest ih =>
    rcases kv with ⟨t0, k0⟩
    intro t ht
    rcases Multiset.mem_add.mp ht with hrep | hrest
    · rw [Multiset.mem_replicate] at hrep
      rcases hrep with ⟨_, rfl⟩
      exact hsupp (t, k0) (List.mem_cons_self ..)
    · exact ih (fun kv' hkv' => hsupp kv' (List.mem_cons_of_mem _ hkv')) t hrest

/-- **Finite Joint-Type Alphabet Multichoose Bound**:
any list `xs` of valid `HistEntries` of total multiplicity `m` supported on a finite joint-type
alphabet `Γ` with pairwise-distinct canonical keys satisfies
`xs.length ≤ Nat.multichoose Γ.card m`. -/
theorem validHist_nodup_canon_length_le_multichoose
    (Γ : Finset JointType) (m : ℕ) (xs : List HistEntries)
    (hvalid : ∀ e ∈ xs, ValidHistEntries e)
    (hcard : ∀ e ∈ xs, (denoteHist e).card = m)
    (hsupp : ∀ e ∈ xs, ∀ kv ∈ e, kv.1 ∈ Γ)
    (hnodup : (xs.map canon).Nodup) :
    xs.length ≤ Nat.multichoose Γ.card m := by
  let toSym : Fin xs.length → Sym ↥Γ m := fun i =>
    let e := xs[i.val]
    have he_mem : e ∈ xs := List.getElem_mem i.isLt
    ⟨Multiset.pmap Subtype.mk (denoteHist e)
      (fun t ht => mem_denoteHist_in_alphabet (hsupp e he_mem) t ht),
     (Multiset.card_pmap Subtype.mk (denoteHist e) _).trans (hcard e he_mem)⟩
  have hinj : Function.Injective toSym := by
    intro i j hij
    have hval : (toSym i).1 = (toSym j).1 := congrArg Subtype.val hij
    have hmap := congrArg (Multiset.map Subtype.val) hval
    have hpmap : ∀ (M : Multiset JointType) (h : ∀ t ∈ M, t ∈ Γ),
        (Multiset.pmap Subtype.mk M h).map Subtype.val = M := by
      intro M h
      rw [Multiset.map_pmap]
      simpa using Multiset.pmap_eq_map (fun a => a ∈ Γ) id M h
    dsimp only [toSym] at hmap
    rw [hpmap, hpmap] at hmap
    have hi_mem : xs[i.val] ∈ xs := List.getElem_mem i.isLt
    have hj_mem : xs[j.val] ∈ xs := List.getElem_mem j.isLt
    have hcanon_eq : canon xs[i.val] = canon xs[j.val] :=
      (canon_eq_iff_denoteHist_eq (hvalid _ hi_mem) (hvalid _ hj_mem)).mpr hmap
    have hget_map : (xs.map canon)[i.val]'(by simp [i.isLt]) =
        (xs.map canon)[j.val]'(by simp [j.isLt]) := by
      simpa using hcanon_eq
    have hidx : i.val = j.val :=
      (List.Nodup.getElem_inj_iff hnodup).mp hget_map
    exact Fin.ext hidx
  have hle := Fintype.card_le_of_injective toSym hinj
  rw [Fintype.card_fin, Sym.card_sym_eq_multichoose, Fintype.card_coe] at hle
  exact hle

/-- Stars-and-bars binomial form of `validHist_nodup_canon_length_le_multichoose`:
`xs.length ≤ Nat.choose (m + Γ.card - 1) m` (holding unconditionally, and in particular when
`1 ≤ Γ.card`). -/
theorem validHist_nodup_canon_length_le_choose
    (Γ : Finset JointType) (m : ℕ) (xs : List HistEntries)
    (hvalid : ∀ e ∈ xs, ValidHistEntries e)
    (hcard : ∀ e ∈ xs, (denoteHist e).card = m)
    (hsupp : ∀ e ∈ xs, ∀ kv ∈ e, kv.1 ∈ Γ)
    (hnodup : (xs.map canon).Nodup) :
    xs.length ≤ Nat.choose (m + Γ.card - 1) m := by
  have h := validHist_nodup_canon_length_le_multichoose Γ m xs hvalid hcard hsupp hnodup
  rw [Nat.multichoose_eq, Nat.add_comm Γ.card m] at h
  exact h

/-- Scaled integer lower fee bound `L_U = ∑_{x ∈ U} min(0, b_x) H(x)`. -/
def prefixScaledLower {N : ℕ} (U : Finset (Fin N)) (b : Fin N → ℤ) (H : Fin N → ℕ) : ℤ :=
  ∑ x ∈ U, min 0 (b x) * (H x : ℤ)

/-- Scaled integer upper fee bound `B_U = ∑_{x ∈ U} max(0, b_x) H(x)`. -/
def prefixScaledUpper {N : ℕ} (U : Finset (Fin N)) (b : Fin N → ℤ) (H : Fin N → ℕ) : ℤ :=
  ∑ x ∈ U, max 0 (b x) * (H x : ℤ)

/-- Signed-fee scaled integer interval joint-type alphabet for prefix vertex domain `U`. -/
noncomputable def prefixScaledAlphabet {N : ℕ} (D : ℕ) (U : Finset (Fin N)) (b : Fin N → ℤ)
    (H : Fin N → ℕ) : Finset JointType :=
  let L_U : ℤ := prefixScaledLower U b H
  let B_U : ℤ := prefixScaledUpper U b H
  ((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))) ∪ {(false, 0)}

theorem prefixScaledLower_nonpos {N : ℕ} (U : Finset (Fin N)) (b : Fin N → ℤ)
    (H : Fin N → ℕ) : prefixScaledLower U b H ≤ 0 := by
  unfold prefixScaledLower
  exact Finset.sum_nonpos fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (min_le_left 0 (b x)) (Nat.cast_nonneg (H x))

theorem prefixScaledUpper_nonneg {N : ℕ} (U : Finset (Fin N)) (b : Fin N → ℤ)
    (H : Fin N → ℕ) : 0 ≤ prefixScaledUpper U b H := by
  unfold prefixScaledUpper
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (le_max_left 0 (b x)) (Nat.cast_nonneg (H x))

/-- Alphabet cardinality bound: `L_U ≤ 0`, `0 ≤ B_U`, and
`(prefixScaledAlphabet D U b H).card ≤ (B_U - L_U).toNat + 2`. -/
theorem prefixScaledAlphabet_card_le {N : ℕ} (D : ℕ) (U : Finset (Fin N))
    (b : Fin N → ℤ) (H : Fin N → ℕ) :
    let L_U := prefixScaledLower U b H
    let B_U := prefixScaledUpper U b H
    L_U ≤ 0 ∧ 0 ≤ B_U ∧ (prefixScaledAlphabet D U b H).card ≤ (B_U - L_U).toNat + 2 := by
  have hL : prefixScaledLower U b H ≤ 0 := prefixScaledLower_nonpos U b H
  have hB : 0 ≤ prefixScaledUpper U b H := prefixScaledUpper_nonneg U b H
  refine ⟨hL, hB, ?_⟩
  unfold prefixScaledAlphabet
  dsimp only
  set L_U := prefixScaledLower U b H
  set B_U := prefixScaledUpper U b H
  have hunion :
      (((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))) ∪ {(false, 0)}).card ≤
        ((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))).card + 1 := by
    calc (((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))) ∪ {(false, 0)}).card
        ≤ ((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))).card +
            ({(false, 0)} : Finset JointType).card := Finset.card_union_le _ _
      _ = ((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))).card + 1 := by simp
  have himg :
      ((Finset.Icc L_U B_U).image fun z : ℤ => (true, (z : ℚ) / (D : ℚ))).card ≤
        (Finset.Icc L_U B_U).card := Finset.card_image_le
  have hicc : (Finset.Icc L_U B_U).card = (B_U + 1 - L_U).toNat := Int.card_Icc L_U B_U
  omega

/-- **Scaled Alphabet Coverage (`patternJointType_mem_prefixScaledAlphabet`)**:
every partial pattern `p` supported on `U` (`R.root ∉ U`), bounded by `H`, and obeying ancestor
inactivity (`p v = 0 → ∀ x ∈ U, p x = 0`) projects to a joint type in
`prefixScaledAlphabet D U b H` whenever `D > 0` scales `linearWeight R s x` into `b x ∈ ℤ`. -/
theorem patternJointType_mem_prefixScaledAlphabet {N : ℕ}
    (R : RootedTree (Fin N)) (s : Fin N → ℚ) (v : Fin N)
    (D : ℕ) (U : Finset (Fin N)) (b : Fin N → ℤ) (H : Fin N → ℕ) (p : Fin N → ℕ)
    (hD : 0 < D) (_hv : v ≠ R.root) (hroot : R.root ∉ U)
    (hscale : ∀ x ∈ U, (D : ℚ) * linearWeight R s x = (b x : ℚ))
    (hout : ∀ x ∉ U, p x = 0)
    (hcap : ∀ x ∈ U, p x ≤ H x)
    (hanc : p v = 0 → ∀ x ∈ U, p x = 0) :
    patternJointType R s v p ∈ prefixScaledAlphabet D U b H := by
  have hcost_U : patternLinearCost R s p = ∑ x ∈ U, linearWeight R s x * (p x : ℚ) := by
    unfold patternLinearCost
    rw [← Finset.sum_subset (Finset.subset_univ U)]
    · apply Finset.sum_congr rfl
      intro x hxU
      have hxne : x ≠ R.root := fun h => hroot (h ▸ hxU)
      simp [hxne]
    · intro x _ hxnotU
      simp [hout x hxnotU]
  unfold patternJointType prefixScaledAlphabet
  dsimp only
  by_cases hpv : p v = 0
  · have hzero : patternLinearCost R s p = 0 := by
      rw [hcost_U]
      apply Finset.sum_eq_zero
      intro x hxU
      simp [hanc hpv x hxU]
    simp [hpv, hzero]
  · have hpv_pos : 0 < p v := Nat.pos_of_ne_zero hpv
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    let z : ℤ := ∑ x ∈ U, b x * (p x : ℤ)
    refine ⟨z, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      constructor
      · unfold prefixScaledLower
        apply Finset.sum_le_sum
        intro x hxU
        have hp_le : (p x : ℤ) ≤ (H x : ℤ) := Int.ofNat_le.mpr (hcap x hxU)
        have hp_nonneg : (0 : ℤ) ≤ (p x : ℤ) := Nat.cast_nonneg (p x)
        rcases le_total 0 (b x) with hb_nonneg | hb_nonpos
        · rw [min_eq_left hb_nonneg, zero_mul]
          exact mul_nonneg hb_nonneg hp_nonneg
        · rw [min_eq_right hb_nonpos]
          exact mul_le_mul_of_nonpos_left hp_le hb_nonpos
      · unfold prefixScaledUpper
        apply Finset.sum_le_sum
        intro x hxU
        have hp_le : (p x : ℤ) ≤ (H x : ℤ) := Int.ofNat_le.mpr (hcap x hxU)
        have hp_nonneg : (0 : ℤ) ≤ (p x : ℤ) := Nat.cast_nonneg (p x)
        rcases le_total 0 (b x) with hb_nonneg | hb_nonpos
        · rw [max_eq_right hb_nonneg]
          exact mul_le_mul_of_nonneg_left hp_le hb_nonneg
        · rw [max_eq_left hb_nonpos, zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg hb_nonpos hp_nonneg
    · have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
      have hcost_eq : (z : ℚ) / (D : ℚ) = patternLinearCost R s p := by
        rw [div_eq_iff hD_ne, hcost_U, Finset.sum_mul]
        push_cast [z]
        apply Finset.sum_congr rfl
        intro x hxU
        calc (b x : ℚ) * (p x : ℚ)
            = ((D : ℚ) * linearWeight R s x) * (p x : ℚ) := by rw [← hscale x hxU]
          _ = linearWeight R s x * (p x : ℚ) * (D : ℚ) := by ring
      simp [hpv_pos, hcost_eq]

end FiniteAlphabetAndMultichoose

/-! ## Section 5: Kernel-Checked Regressions -/

section KernelRegressions

/-- Regression 1: `[A, B, A, B]` whole-key probe count is `0 + 1 + 2 + 1 = 4`. -/
theorem regression_dedup_abab_probes :
    (dedupByKeyCounted id [0, 1, 0, 1]).1 = [0, 1] ∧
      (dedupByKeyCounted id [0, 1, 0, 1]).2 =
        { inputLen := 4, uniqueLen := 2, keyEvals := 4, wholeKeyProbes := 4 } ∧
      (dedupByKeyCounted id [0, 1, 0, 1]).2.wholeKeyProbes = 4 := by
  decide +kernel

/-- Left histogram for `join_collision_m3`: three active unit-mass types with fees `0, 1, 2`. -/
def joinCollisionM3Left : HistEntries :=
  [((true, 0), 1), ((true, 1), 1), ((true, 2), 1)]

/-- Right histogram for `join_collision_m3`: inactive unit-mass fee `0` and active fees `1, 2`. -/
def joinCollisionM3Right : HistEntries :=
  [((false, 0), 1), ((true, 1), 1), ((true, 2), 1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- Regression 2: `join_collision_m3` single-pair join emits `6` raw transport tables (`rawA = 6`)
that collapse to `5` canonical keys (`pairUniqueB = 5`, `prefixUniqueD = 5`, `intraCollisions = 1`). -/
theorem regression_join_collision_m3 :
    let st := (advanceExecDedupStepStats [joinCollisionM3Left] [joinCollisionM3Right]).2
    st.pairs = 1 ∧
      st.rawA = 6 ∧
      st.pairUniqueB = 5 ∧
      st.prefixUniqueD = 5 ∧
      st.intraCollisions = 1 ∧
      st.interCollisions = 0 := by
  decide +kernel

/-- First `SourcedHist` sample for first-source retention regression. -/
def sampleSourcedFirst : SourcedHist 2 :=
  { hist := [((true, 1), 1), ((true, 2), 1)]
    source := .seed ⟨0, by decide⟩ [(1, 1), (2, 1)] }

/-- Second `SourcedHist` sample sharing the exact canonical key with a distinct `.seed` source. -/
def sampleSourcedSecond : SourcedHist 2 :=
  { hist := [((true, 2), 1), ((true, 1), 1)]
    source := .seed ⟨1, by decide⟩ [(2, 1), (1, 1)] }

/-- Regression 3: explicit first-source retention on two `SourcedHist` records with identical
canonical keys and distinct sources. -/
theorem regression_first_source_retention :
    canon sampleSourcedFirst.hist = canon sampleSourcedSecond.hist ∧
      sampleSourcedFirst.source ≠ sampleSourcedSecond.source ∧
      (dedupSourcedCounted [sampleSourcedFirst, sampleSourcedSecond]).1 = [sampleSourcedFirst] := by
  decide +kernel

/-- Repeated candidate pairs collide across pairs while retaining the first concrete source. -/
theorem regression_cross_pair_first_source :
    let child : SourcedHist 2 :=
      ⟨[((false, 0), 2)], .seed ⟨1, by decide⟩ [(0, 2)]⟩
    let run := advanceSourcedStepStats [sampleSourcedFirst, sampleSourcedSecond] [child]
    run.2.rawA = 2 ∧ run.2.pairUniqueB = 2 ∧ run.2.prefixUniqueD = 1 ∧
      run.2.interCollisions = 1 ∧
      run.1 = histJoinSourced sampleSourcedFirst child := by
  decide +kernel

/-- Binary multiplicities stay compressed: a `2^80`-mass coarse cell yields one segment. -/
theorem regression_refineTransport_large_mass :
    refineTransport (fun _ : Nat => (true, (0 : ℚ)))
      (fun _ : Nat => (true, (0 : ℚ))) [(true, 0)] [(true, 0)]
      [(((true, 0), (true, 0)), 2 ^ 80)] [(0, 2 ^ 80)] [(1, 2 ^ 80)] =
        some [((0, 1), 2 ^ 80)] := by
  decide +kernel

end KernelRegressions

/-! ## Axiom Audit -/

#print axioms canonCounted_fst
#print axioms canonCounted_comps_le
#print axioms seenProbe_fst
#print axioms seenProbe_snd_le
#print axioms seenProbe_snd_of_not_mem
#print axioms dedupByKeyCounted_fst
#print axioms dedupByKeyCounted_metadata
#print axioms dedupByKeyCounted_probes_le
#print axioms dedupHistCounted_fst
#print axioms dedupSourcedCounted_fst
#print axioms advanceExecDedupStepStats_fst
#print axioms advanceSourcedStepStats_fst
#print axioms advanceExecDedupStepStats_eq5
#print axioms advanceSourcedStepStats_eq5
#print axioms dedupByKey_find?_eq
#print axioms dedupByKey_keeps_first_source
#print axioms validHist_nodup_canon_length_le_multichoose
#print axioms validHist_nodup_canon_length_le_choose
#print axioms prefixScaledAlphabet_card_le
#print axioms patternJointType_mem_prefixScaledAlphabet
#print axioms regression_dedup_abab_probes
#print axioms regression_join_collision_m3
#print axioms regression_first_source_retention
#print axioms regression_cross_pair_first_source
#print axioms regression_refineTransport_large_mass

end UAVProof.TreeBudgetOrbitPrototype
