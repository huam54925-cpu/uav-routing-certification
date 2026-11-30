import TreeBudgetC4KeyStats

/-!
# Package C (#26) — Round 22 Core: Short-Circuit Canonical-Key Entry-Pair Comparisons

Baseline: `6c296ff346edcac06add97f0749836a09146ef39`.
Refines `seenProbe` and `dedupByCountedKeyAux` so that each whole-key equality test
counts the exact number of `(JointType × Nat)` header pairs inspected by short-circuit
list comparison (`keyEntryPairs`), including the first differing pair.

Contents:
1. Short-circuit `eqEntries`, longest common prefix `lcpLen`, boolean erasure `eqEntries_ok`,
   exact LCP formula `eqEntries_eq_lcp : (eqEntries xs ys).2 = lcpLen xs ys + if lcpLen xs ys < min xs.length ys.length then 1 else 0`,
   and single-comparison bound `eqEntries_bound : (eqEntries xs ys).2 ≤ min xs.length ys.length`.
2. `Scan`, `probe`, `probe_old`, `probe_bound`, `DedupRun`, `dedupAux`, `dedupAux_old`,
   `dedupAux_bound`, and `dedupAux_map` (direct/sourced projection equality).
3. Proof-only comparison-pair traces (`probePairs`, `dedupAuxPairs`) with zero runtime
   overhead: `probePairs_length`, `probePairs_entries`, `dedupAuxPairs_length`,
   `dedupAuxPairs_entries`, and general list-level bounds `sum_eqEntries_le_sum_min` and
   `sum_eqEntries_le_mul_length` (bounding only actually probed keys).
4. Directed regressions, including `[A₁, B₁, A₂, B₂]` with `A = [u, v]`, `B = [u, w]`,
   `v ≠ w` retaining `[A₁, B₁]` with `4` whole-key probes and `8` entry-pair comparisons.
-/
namespace UAVProof.TreeBudgetOrbitPrototype.Round22

/-- Short-circuit list equality counting inspected header pairs, including the first mismatch. -/
def eqEntries {α : Type*} [DecidableEq α] : List α → List α → Bool × Nat
  | [], [] => (true, 0)
  | [], _ :: _ => (false, 0)
  | _ :: _, [] => (false, 0)
  | a :: as, b :: bs =>
    if a = b then
      let rest := eqEntries as bs
      (rest.1, rest.2 + 1)
    else (false, 1)

/-- Longest common prefix length of two lists. -/
def lcpLen {α : Type*} [DecidableEq α] : List α → List α → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then lcpLen as bs + 1 else 0

theorem eqEntries_ok {α : Type*} [DecidableEq α] (xs ys : List α) :
    (eqEntries xs ys).1 = decide (xs = ys) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqEntries]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqEntries]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        simp [eqEntries, ih ys]
      · simp [eqEntries, h]

theorem lcpLen_le_min {α : Type*} [DecidableEq α] (xs ys : List α) :
    lcpLen xs ys ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [lcpLen]
  | cons x xs ih =>
    cases ys with
    | nil => simp [lcpLen]
    | cons y ys =>
      have ht := ih ys
      by_cases h : x = y <;> simp only [lcpLen, h, if_true, if_false, List.length_cons] <;> omega

/-- Exact LCP formula: `e(x, y) = lcpLen x y + (if lcpLen x y < min |x| |y| then 1 else 0)`. -/
theorem eqEntries_eq_lcp {α : Type*} [DecidableEq α] (xs ys : List α) :
    (eqEntries xs ys).2 =
      lcpLen xs ys + if lcpLen xs ys < min xs.length ys.length then 1 else 0 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqEntries, lcpLen]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqEntries, lcpLen]
    | cons y ys =>
      by_cases h : x = y
      · subst y
        have ht := ih ys
        simp only [eqEntries, lcpLen, if_true, List.length_cons, ht]
        have hlt : lcpLen xs ys + 1 < min (xs.length + 1) (ys.length + 1) ↔
            lcpLen xs ys < min xs.length ys.length := by omega
        by_cases hc : lcpLen xs ys < min xs.length ys.length
        · have hc' : lcpLen xs ys + 1 < min (xs.length + 1) (ys.length + 1) := hlt.mpr hc
          simp only [hc, hc', if_true]
        · have hc' : ¬ (lcpLen xs ys + 1 < min (xs.length + 1) (ys.length + 1)) := mt hlt.mp hc
          simp only [hc, hc', if_false]
      · simp only [eqEntries, lcpLen, h, if_false, List.length_cons]
        simp

theorem eqEntries_bound {α : Type*} [DecidableEq α] (xs ys : List α) :
    (eqEntries xs ys).2 ≤ min xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [eqEntries]
  | cons x xs ih =>
    cases ys with
    | nil => simp [eqEntries]
    | cons y ys =>
      have ht := ih ys
      by_cases h : x = y <;> simp only [eqEntries, h, if_true, if_false,
        List.length_cons] <;> omega

structure Scan where
  hit : Bool
  probes : Nat
  entries : Nat
  deriving Repr, DecidableEq

/-- Linear scan of `seen`, stopping at the first equal key and recording both whole-key
probes and short-circuit entry-pair comparisons. -/
def probe {α : Type*} [DecidableEq α] (key : List α) : List (List α) → Scan
  | [] => ⟨false, 0, 0⟩
  | first :: more =>
    let step := eqEntries key first
    if step.1 then ⟨true, 1, step.2⟩
    else
      let rest := probe key more
      ⟨rest.hit, rest.probes + 1, step.2 + rest.entries⟩

theorem probe_old {α : Type*} [DecidableEq α] (key : List α) (seen : List (List α)) :
    (probe key seen).hit = (seenProbe key seen).1 ∧
    (probe key seen).probes = (seenProbe key seen).2 := by
  induction seen with
  | nil => exact ⟨rfl, rfl⟩
  | cons first more ih =>
    by_cases h : key = first <;>
      simp [probe, seenProbe, eqEntries_ok, h, ih.1, ih.2]

theorem probe_bound {α : Type*} [DecidableEq α] (key : List α) (seen : List (List α)) :
    (probe key seen).entries ≤ key.length * (probe key seen).probes := by
  induction seen with
  | nil => simp [probe]
  | cons first more ih =>
    have hs := (eqEntries_bound key first).trans (Nat.min_le_left _ _)
    by_cases h : key = first
    · simpa [probe, eqEntries_ok, h] using hs
    · have hsum := Nat.add_le_add hs ih
      simp only [probe, eqEntries_ok, h, decide_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_add, Nat.mul_one]
      omega

/-- Proof-only sequence of `(queryKey, seenKey)` pairs actually compared during `probe`. -/
def probePairs {α : Type*} [DecidableEq α] (key : List α) : List (List α) → List (List α × List α)
  | [] => []
  | first :: more =>
    if key = first then [(key, first)]
    else (key, first) :: probePairs key more

theorem probePairs_length {α : Type*} [DecidableEq α] (key : List α) (seen : List (List α)) :
    (probePairs key seen).length = (probe key seen).probes := by
  induction seen with
  | nil => rfl
  | cons first more ih =>
    by_cases h : key = first <;> simp [probePairs, probe, eqEntries_ok, h, ih]

theorem probePairs_entries {α : Type*} [DecidableEq α] (key : List α) (seen : List (List α)) :
    ((probePairs key seen).map fun p => (eqEntries p.1 p.2).2).sum = (probe key seen).entries := by
  induction seen with
  | nil => rfl
  | cons first more ih =>
    by_cases h : key = first <;> simp [probePairs, probe, eqEntries_ok, h, ih]

structure DedupRun (α : Type*) where
  kept : List α
  probes : Nat
  canonComps : Nat
  entries : Nat
  deriving Repr, DecidableEq

/-- Shared key construction, prepend-on-miss, and first-source order from `dedupByCountedKeyAux`. -/
def dedupAux {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat) :
    List (List β) → List α → DedupRun α
  | _, [] => ⟨[], 0, 0, 0⟩
  | seen, x :: xs =>
    let k := keyC x
    let step := probe k.1 seen
    let rest := dedupAux keyC (if step.hit then seen else k.1 :: seen) xs
    ⟨if step.hit then rest.kept else x :: rest.kept,
     step.probes + rest.probes, k.2 + rest.canonComps, step.entries + rest.entries⟩

/-- Proof-only sequence of `(queryKey, seenKey)` pairs actually compared during `dedupAux`. -/
def dedupAuxPairs {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat) :
    List (List β) → List α → List (List β × List β)
  | _, [] => []
  | seen, x :: xs =>
    let k := keyC x
    let step := probe k.1 seen
    probePairs k.1 seen ++ dedupAuxPairs keyC (if step.hit then seen else k.1 :: seen) xs

theorem dedupAuxPairs_length {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat)
    (seen : List (List β)) (xs : List α) :
    (dedupAuxPairs keyC seen xs).length = (dedupAux keyC seen xs).probes := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupAuxPairs, dedupAux, List.length_append, probePairs_length, ih]

theorem dedupAuxPairs_entries {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat)
    (seen : List (List β)) (xs : List α) :
    ((dedupAuxPairs keyC seen xs).map fun p => (eqEntries p.1 p.2).2).sum =
      (dedupAux keyC seen xs).entries := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [dedupAuxPairs, dedupAux, List.map_append, List.sum_append, probePairs_entries, ih]

/-- General trace inequality: `∑ e(x_i, y_i) ≤ ∑ min(|x_i|, |y_i|)`. -/
theorem sum_eqEntries_le_sum_min {α : Type*} [DecidableEq α]
    (ps : List (List α × List α)) :
    (ps.map fun p => (eqEntries p.1 p.2).2).sum ≤
      (ps.map fun p => min p.1.length p.2.length).sum := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (eqEntries_bound p.1 p.2) ih

/-- General probed-key-only `S * P` bound: requires `min(|x_i|, |y_i|) ≤ S` ONLY on pairs
that were actually probed. -/
theorem sum_eqEntries_le_mul_length {α : Type*} [DecidableEq α]
    (ps : List (List α × List α)) (S : Nat)
    (h : ∀ p ∈ ps, min p.1.length p.2.length ≤ S) :
    (ps.map fun p => (eqEntries p.1 p.2).2).sum ≤ S * ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp : (eqEntries p.1 p.2).2 ≤ S :=
      (eqEntries_bound p.1 p.2).trans (h p (by simp))
    have hps := ih (fun q hq => h q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- Kept list, probes and canonicalization comparisons agree with `dedupByCountedKeyAux`
at arbitrary initial `seen`. -/
theorem dedupAux_old {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat)
    (seen : List (List β)) (xs : List α) :
    let r := dedupAux keyC seen xs
    (r.kept, r.probes, r.canonComps) = dedupByCountedKeyAux keyC seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have hp := probe_old (keyC x).1 seen
    by_cases h : (seenProbe (keyC x).1 seen).1 = true
    · simp [dedupAux, dedupByCountedKeyAux, hp.1, hp.2, h, ← ih seen]
    · simp [dedupAux, dedupByCountedKeyAux, hp.1, hp.2, h, ← ih ((keyC x).1 :: seen)]

/-- Mapping payload through `f` preserves kept-list projection and all counters identically. -/
theorem dedupAux_map {α γ β : Type*} [DecidableEq β] (f : α → γ)
    (keyC : γ → List β × Nat) (seen : List (List β)) (xs : List α) :
    let r1 := dedupAux (fun x => keyC (f x)) seen xs
    let r2 := dedupAux keyC seen (xs.map f)
    r1.kept.map f = r2.kept ∧
      r1.probes = r2.probes ∧
      r1.canonComps = r2.canonComps ∧
      r1.entries = r2.entries := by
  induction xs generalizing seen with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons x xs ih =>
    cases hhit : (probe (keyC (f x)).1 seen).hit
    · have hrest := ih ((keyC (f x)).1 :: seen)
      simp [List.map_cons, dedupAux, hhit, hrest]
    · have hrest := ih seen
      simp [List.map_cons, dedupAux, hhit, hrest]

theorem dedupAuxPairs_map {α γ β : Type*} [DecidableEq β] (f : α → γ)
    (keyC : γ → List β × Nat) (seen : List (List β)) (xs : List α) :
    dedupAuxPairs (fun x => keyC (f x)) seen xs = dedupAuxPairs keyC seen (xs.map f) := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, dedupAuxPairs, ih]

/-- A uniform bound on candidate query widths suffices; the initial `seen` list is arbitrary. -/
theorem dedupAux_bound {α β : Type*} [DecidableEq β] (keyC : α → List β × Nat)
    (S : Nat) (seen : List (List β)) (xs : List α)
    (width : ∀ x ∈ xs, (keyC x).1.length ≤ S) :
    (dedupAux keyC seen xs).entries ≤ S * (dedupAux keyC seen xs).probes := by
  induction xs generalizing seen with
  | nil => simp [dedupAux]
  | cons x xs ih =>
    let step := probe (keyC x).1 seen
    have first : step.entries ≤ S * step.probes :=
      (probe_bound _ _).trans (Nat.mul_le_mul_right _ (width x (by simp)))
    let next := if step.hit then seen else (keyC x).1 :: seen
    have tail := ih next (fun y hy => width y (List.mem_cons_of_mem _ hy))
    simpa [dedupAux, step, next, Nat.mul_add] using Nat.add_le_add first tail

/-- Round 22 single-scan deduplication on `HistEntries` using `canonCounted`. -/
def dedupHistEntries (xs : List HistEntries) : DedupRun HistEntries :=
  dedupAux canonCounted [] xs

/-- Round 22 single-scan deduplication on `SourcedHist N` using `canonCounted ∘ SourcedHist.hist`. -/
def dedupSourcedEntries {N : Nat} (xs : List (SourcedHist N)) : DedupRun (SourcedHist N) :=
  dedupAux (fun sh => canonCounted sh.hist) [] xs

theorem dedupHistEntries_old (xs : List HistEntries) :
    let r := dedupHistEntries xs
    r.kept = (dedupHistCounted xs).1 ∧
      r.probes = (dedupHistCounted xs).2.1.wholeKeyProbes ∧
      r.canonComps = (dedupHistCounted xs).2.2 := by
  have h := dedupAux_old canonCounted [] xs
  unfold dedupHistEntries dedupHistCounted dedupByCountedKey
  dsimp only at h ⊢
  rw [← h]
  exact ⟨rfl, rfl, rfl⟩

theorem dedupSourcedEntries_old {N : Nat} (xs : List (SourcedHist N)) :
    let r := dedupSourcedEntries xs
    r.kept = (dedupSourcedCounted xs).1 ∧
      r.probes = (dedupSourcedCounted xs).2.1.wholeKeyProbes ∧
      r.canonComps = (dedupSourcedCounted xs).2.2 := by
  have h := dedupAux_old (fun sh : SourcedHist N => canonCounted sh.hist) [] xs
  unfold dedupSourcedEntries dedupSourcedCounted dedupByCountedKey
  dsimp only at h ⊢
  rw [← h]
  exact ⟨rfl, rfl, rfl⟩

theorem dedupSourcedEntries_map_hist {N : Nat} (xs : List (SourcedHist N)) :
    let r1 := dedupSourcedEntries xs
    let r2 := dedupHistEntries (xs.map SourcedHist.hist)
    r1.kept.map SourcedHist.hist = r2.kept ∧
      r1.probes = r2.probes ∧
      r1.canonComps = r2.canonComps ∧
      r1.entries = r2.entries :=
  dedupAux_map SourcedHist.hist canonCounted [] xs

section Regressions

theorem reg_empty_and_prefix :
    eqEntries ([] : List Nat) [] = (true, 0) ∧
    eqEntries ([] : List Nat) [2] = (false, 0) ∧
    eqEntries ([2] : List Nat) [] = (false, 0) ∧
    eqEntries [1, 2] [3, 2] = (false, 1) ∧
    eqEntries [1, 2] [1, 3] = (false, 2) ∧
    eqEntries [1, 2] [1, 2, 3] = (false, 2) ∧
    eqEntries [1, 2, 3] [1, 2] = (false, 2) ∧
    eqEntries [1, 2] [1, 2] = (true, 2) := by
  decide

theorem reg_probe_short_circuit :
    probe [1, 2] [[1, 3], [1, 2], [1, 4]] = ⟨true, 2, 4⟩ := by
  decide

/-- Hand-checked regression: `A = [u, v]`, `B = [u, w]`, `v ≠ w`, input `[A₁, B₁, A₂, B₂]`
retains first sources `[A₁, B₁]` with `4` whole-key probes and `8` entry-pair comparisons. -/
theorem reg_ABAB_first_source_and_entries :
    let u : JointType := (true, 0)
    let v : JointType := (true, 1)
    let w : JointType := (true, 2)
    let hA : HistEntries := [(u, 1), (v, 1)]
    let hB : HistEntries := [(u, 1), (w, 1)]
    let A1 : SourcedHist 1 := ⟨hA, .seed 0 [(1, 1)]⟩
    let B1 : SourcedHist 1 := ⟨hB, .seed 0 [(2, 1)]⟩
    let A2 : SourcedHist 1 := ⟨hA, .seed 0 [(3, 1)]⟩
    let B2 : SourcedHist 1 := ⟨hB, .seed 0 [(4, 1)]⟩
    let r := dedupSourcedEntries [A1, B1, A2, B2]
    r.kept.map (fun sh => sh.source) = [A1.source, B1.source] ∧
      r.probes = 4 ∧ r.entries = 8 := by
  decide

end Regressions

#print axioms eqEntries_ok
#print axioms eqEntries_eq_lcp
#print axioms eqEntries_bound
#print axioms probe_old
#print axioms probe_bound
#print axioms probePairs_length
#print axioms probePairs_entries
#print axioms dedupAuxPairs_length
#print axioms dedupAuxPairs_entries
#print axioms sum_eqEntries_le_sum_min
#print axioms sum_eqEntries_le_mul_length
#print axioms dedupAux_old
#print axioms dedupAux_map
#print axioms dedupAux_bound
#print axioms dedupHistEntries_old
#print axioms dedupSourcedEntries_old
#print axioms dedupSourcedEntries_map_hist
#print axioms reg_empty_and_prefix
#print axioms reg_probe_short_circuit
#print axioms reg_ABAB_first_source_and_entries

end UAVProof.TreeBudgetOrbitPrototype.Round22
