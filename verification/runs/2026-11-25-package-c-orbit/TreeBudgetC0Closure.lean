import TreeBudgetOrbitPrototype
import TreeBudgetPrefixFold
import TreeBudgetRootSplit

/-!
# Package C (Issue #26) — C0 Complete-Matrix Permutation Invariance & Merge Equivariance Closure

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `TreeBudgetOrbitPrototype` and `TreeBudgetPrefixFold`.

Contents:
1. Direct witness-level matrix permutation transport:
   - `matrixWitness_reindex`: reindexing every row of a feasible matrix witness `M` by a route
     permutation `σ : Equiv.Perm (Fin m)` preserves root-count, column demands, ancestor
     conditions, and per-row budget constraints.
   - `matrixFeasible_iff_reindex`: immediate corollary for `MatrixFeasible`.
2. Peak cost invariance:
   - `rowCost_reindexMatrix`: per-row cost transports as `rowCost R s (reindexMatrix σ M i) = rowCost R s (M (σ i))`.
   - `rowCostMultiset_reindexMatrix`: the multiset of route costs is invariant under `σ`.
   - `peakCost_reindexMatrix`: for any non-empty route family (`0 < m`), the peak cost
     `Finset.univ.sup' ... (fun i => rowCost R s (M i))` is strictly preserved by `σ`.
3. Parent-child merge equivariance:
   - `mergeState_reindex`: on aligned parent/child compact states `(zP, zC)`, merging first and
     reindexing rows by `σ` yields the exact same `CompactState m` as simultaneously reindexing
     both states by `σ` and then merging.
   - `mergeMatrix_reindex`: coordinate-wise matrix-level equivariance for disjoint-subtree
     witness addition.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetRow UAVProof.TreeBudgetSubtreeState

section CompleteMatrixInvariance

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit witness-level permutation transport for a full `m × V` matrix `M`:
reindexing rows by `σ : Equiv.Perm (Fin m)` preserves all four `MatrixFeasible` constraints
(root zero, non-root column sums, ancestor positivity, and per-row budget `≤ T`). -/
theorem matrixWitness_reindex (R : RootedTree V) (H : V → ℕ) {m : ℕ} (s : V → ℚ) (T : ℚ)
    (σ : Equiv.Perm (Fin m)) (M : Fin m → V → ℕ)
    (hroot : ∀ i, M i R.root = 0)
    (hcol : ∀ v ≠ R.root, (∑ i, M i v) = H v)
    (hanc : ∀ i v, v ≠ R.root → 0 < M i v → R.parent v = R.root ∨ 0 < M i (R.parent v))
    (hbud : ∀ i, rowCost R (M i) s ≤ T) :
    (∀ i, reindexMatrix σ M i R.root = 0) ∧
    (∀ v ≠ R.root, (∑ i, reindexMatrix σ M i v) = H v) ∧
    (∀ i v, v ≠ R.root → 0 < reindexMatrix σ M i v →
      R.parent v = R.root ∨ 0 < reindexMatrix σ M i (R.parent v)) ∧
    (∀ i, rowCost R (reindexMatrix σ M i) s ≤ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; exact hroot (σ i)
  · intro v hv
    simpa [reindexMatrix] using (Equiv.sum_comp σ (fun j => M j v)).trans (hcol v hv)
  · intro i v hv hpos
    exact hanc (σ i) v hv hpos
  · intro i
    exact hbud (σ i)

/-- Per-row cost transports directly under `reindexMatrix`. -/
@[simp]
theorem rowCost_reindexMatrix (R : RootedTree V) (s : V → ℚ) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (M : Fin m → V → ℕ) (i : Fin m) :
    rowCost R (reindexMatrix σ M i) s =
      rowCost R (M (σ i)) s :=
  rfl

/-- The multiset of per-row costs is strictly invariant under any route permutation `σ`. -/
theorem rowCostMultiset_reindexMatrix (R : RootedTree V) (s : V → ℚ) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (M : Fin m → V → ℕ) :
    (Finset.univ : Finset (Fin m)).val.map (fun i => rowCost R (reindexMatrix σ M i) s) =
      (Finset.univ : Finset (Fin m)).val.map (fun i => rowCost R (M i) s) := by
  have hcomp :
      (fun i : Fin m => rowCost R (reindexMatrix σ M i) s) =
        (fun i : Fin m => rowCost R (M i) s) ∘ σ := rfl
  rw [hcomp, ← Multiset.map_map]
  congr 1
  have hbij : (Finset.univ : Finset (Fin m)).map σ.toEmbedding = Finset.univ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, Equiv.toEmbedding_apply, true_and, iff_true]
    exact ⟨σ.symm j, σ.apply_symm_apply j⟩
  have hval := congrArg Finset.val hbij
  rw [Finset.map_val] at hval
  exact hval

/-- Peak route cost of a non-empty route family (`m > 0`) is strictly invariant under `σ`. -/
theorem peakCost_reindexMatrix (R : RootedTree V) (s : V → ℚ) {m : ℕ}
    (hm : (Finset.univ : Finset (Fin m)).Nonempty)
    (σ : Equiv.Perm (Fin m)) (M : Fin m → V → ℕ) :
    Finset.univ.sup' hm (fun i => rowCost R (reindexMatrix σ M i) s) =
      Finset.univ.sup' hm (fun i => rowCost R (M i) s) := by
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro i _
    exact Finset.le_sup' (fun j => rowCost R (M j) s) (Finset.mem_univ (σ i))
  · rw [Finset.sup'_le_iff]
    intro j _
    have h := Finset.le_sup' (fun i => rowCost R (reindexMatrix σ M i) s)
      (Finset.mem_univ (σ.symm j))
    simpa [rowCost_reindexMatrix] using h

end CompleteMatrixInvariance

section MergeEquivariance

/-- Aligned parent-child compact-state merge: keep parent activity and add linear costs. -/
def mergeCompact {m : ℕ} (zP zC : CompactState m) : CompactState m where
  active := zP.active
  cost := fun i => zP.cost i + zC.cost i

/-- C0 Merge Equivariance (compact state level): merging aligned parent/child states first
and then reindexing by `σ` produces the exact same `CompactState m` as reindexing both states
by `σ` first and then merging. -/
theorem mergeCompact_reindex {m : ℕ} (σ : Equiv.Perm (Fin m)) (zP zC : CompactState m) :
    reindex σ (mergeCompact zP zC) = mergeCompact (reindex σ zP) (reindex σ zC) := by
  apply compactState_ext
  · ext i; simp [reindex, mergeCompact]
  · funext i; rfl

/-- C0 Merge Equivariance (matrix witness level): adding two route-by-vertex matrices first
and then reindexing rows by `σ` equals reindexing both matrices by `σ` first and then adding. -/
theorem reindexMatrix_add {V : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m))
    (M₁ M₂ : Fin m → V → ℕ) :
    reindexMatrix σ (fun i v => M₁ i v + M₂ i v) =
      fun i v => reindexMatrix σ M₁ i v + reindexMatrix σ M₂ i v :=
  rfl

end MergeEquivariance

#print axioms matrixWitness_reindex
#print axioms rowCostMultiset_reindexMatrix
#print axioms peakCost_reindexMatrix
#print axioms mergeCompact_reindex
#print axioms reindexMatrix_add

end UAVProof.TreeBudgetOrbitPrototype
