import LeanCompletion.UAV.TreeBudgetSubtreeBudgetProfile
import TreeBudgetOrbitRegion

/-!
# Package C (Issue #26) — Equivalence with Legacy `TreeBudgetSubtreeBudgetProfile.optimize`

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `LeanCompletion.UAV.TreeBudgetSubtreeBudgetProfile` and `TreeBudgetOrbitRegion`.

Contents:
1. Certificate-erasing projection `optimumToRegion : Optimum α → BudgetRegion`.
2. Main equivalence theorem:
   `orbitRegion_eq_optimumToRegion_optimize : orbitRegion R H s m = optimumToRegion (optimize R H s m)`.
3. Three-regime regressions covering negative optimum (`-2`), zero routes (`.allQ`), and
   infeasible deep positive demand (`.emptyQ`).
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetSubtreeBudgetProfile
open UAVProof.TreeBudgetSubtreeAutoScaleSeed UAVProof.TreeBudgetSubtreeIntegerWitnessSeed
open UAVProof.TreeBudgetCertificate

/-- Erase the certificate payload of `TreeBudgetSubtreeBudgetProfile.Optimum` to a three-state
`BudgetRegion`. -/
def optimumToRegion {α : Type} : Optimum α → BudgetRegion
  | .infeasible => .emptyQ
  | .allBudgets _ => .allQ
  | .least q _ => .lower q

/-- Main V Equivalence Theorem: the deduplicated direct-seed quotient DP `orbitRegion`
agrees with the legacy `TreeBudgetSubtreeBudgetProfile.optimize` on all instances and
all three regimes (`.emptyQ`, `.allQ`, `.lower q`). -/
theorem orbitRegion_eq_optimumToRegion_optimize {N : ℕ}
    (R : RootedTree (Fin N)) (H : Fin N → ℕ) (s : Fin N → ℚ) (m : ℕ) :
    orbitRegion R H s m = optimumToRegion (optimize R H s m) := by
  apply budgetRegion_ext
  intro T
  rw [holds_orbitRegion_iff_matrixFeasible]
  have hspec := optimize_spec R H s m
  cases hopt : optimize R H s m with
  | infeasible =>
    rw [hopt] at hspec
    simp only [optimumToRegion, BudgetRegion.holds, iff_false]
    exact hspec T
  | allBudgets c =>
    rw [hopt] at hspec
    simp only [optimumToRegion, BudgetRegion.holds, iff_true]
    have hchk := solveAuto_sound R H s m T c (hspec T)
    exact valid_implies_matrix R H m s T c ((checkCertificate_eq_true_iff ..).mp hchk)
  | least q c =>
    rw [hopt] at hspec
    simp only [optimumToRegion, BudgetRegion.holds]
    exact hspec.2 T

section Regressions

/-- Negative optimum regression: legacy `optimize` projects to `.lower (-2)`. -/
theorem exOptimizeBridge_two_leaves_neg2
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 0]) :
    let H : Fin 3 → ℕ := ![0, 1, 1]
    let s : Fin 3 → ℚ := ![0, -3, -2]
    optimumToRegion (optimize R H s 2) = .lower (-2) := by
  intro H s
  rw [← orbitRegion_eq_optimumToRegion_optimize]
  exact exOrbitRegion_two_leaves_neg2 R hroot hparent

/-- Zero-routes regression: root-only `m = 0` projects to `.allQ`. -/
theorem exOptimizeBridge_root_only_m0
    (R : RootedTree (Fin 1)) (H : Fin 1 → ℕ) (s : Fin 1 → ℚ) :
    optimumToRegion (optimize R H s 0) = .allQ := by
  rw [← orbitRegion_eq_optimumToRegion_optimize]
  exact (exOrbitRegion_root_only R H s).1

/-- Infeasible regression: zero-demand root child with deep positive demand projects to `.emptyQ`. -/
theorem exOptimizeBridge_infeasible
    (R : RootedTree (Fin 3)) (hroot : R.root = 0) (hparent : R.parent = ![0, 0, 1]) :
    let H : Fin 3 → ℕ := ![0, 0, 1]
    let s : Fin 3 → ℚ := ![0, 5, 7]
    optimumToRegion (optimize R H s 0) = .emptyQ := by
  intro H s
  rw [← orbitRegion_eq_optimumToRegion_optimize]
  exact exOrbitRegion_deep_pos_under_zero_root_child R hroot hparent

end Regressions

#print axioms orbitRegion_eq_optimumToRegion_optimize
#print axioms exOptimizeBridge_two_leaves_neg2
#print axioms exOptimizeBridge_root_only_m0
#print axioms exOptimizeBridge_infeasible

end UAVProof.TreeBudgetOrbitPrototype
