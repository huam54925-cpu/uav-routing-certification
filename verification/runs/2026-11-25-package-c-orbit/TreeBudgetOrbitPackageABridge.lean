import LeanCompletion.UAV.TreeBudgetSparseVerifier
import TreeBudgetOrbitCert

/-!
# Package C (Issue #26) — Package A Sparse Verifier Bridge (`verify_encoded_solveOrbitCert`)

Working directory: `verification/runs/2026-11-25-package-c-orbit`.
Imports `LeanCompletion.UAV.TreeBudgetSparseVerifier` (from Package A) and `TreeBudgetOrbitCert`.

Contents:
1. `verify_encoded_of_checked`: any `Certificate` passing `checkCertificate` on a parsed
   Package A instance `I` is accepted by `TreeBudgetSparseVerifier.verify x (encodeCert C) = true`.
2. `verify_encoded_solveOrbitCert`: any compressed certificate returned by `solveOrbitCert`
   on an aligned instance is accepted by Package A's bitstring verifier `verify x (encodeCert C)`.
-/

namespace UAVProof.TreeBudgetOrbitPrototype

open UAVProof.TreeBudgetCertificate UAVProof.TreeBudgetSparseCodec
open UAVProof.TreeBudgetBinaryCodec UAVProof.TreeBudgetSparseVerifier

/-- Any certificate passing `checkCertificate` on a parsed Package A instance `I`
passes Package A's sparse bitstring verifier `verify x (encodeCert C) = true`. -/
theorem verify_encoded_of_checked {x : Bits} {I : Instance}
    (hx : parseInstance x = some I) (C : Certificate (Fin I.data.n))
    (hC : checkCertificate (tree I) (UAVProof.TreeBudgetVector.decode I.data.H)
      I.routes (fees I) (budget I) C = true) :
    verify x (encodeCert C) = true := by
  rw [verify, hx]
  exact (checkWire_encode I C).2 hC

/-- Direct Package C → Package A bridge: every compressed certificate emitted by
`solveOrbitCert` on an instance aligned with `parseInstance x = some I` passes
Package A's bitstring verifier `verify x (encodeCert C) = true`. -/
theorem verify_encoded_solveOrbitCert {x : Bits} {I : Instance}
    (hx : parseInstance x = some I)
    (R : UAVProof.TreeFlowExistence.RootedTree (Fin I.data.n))
    (H : Fin I.data.n → ℕ) (m : ℕ) (s : Fin I.data.n → ℚ) (T : ℚ)
    (hR : R = tree I) (hH : H = UAVProof.TreeBudgetVector.decode I.data.H)
    (hm : m = I.routes) (hs : s = fees I) (hT : T = budget I)
    (C : Certificate (Fin I.data.n))
    (hC : solveOrbitCert R H s m T = some C) :
    verify x (encodeCert C) = true := by
  have hchk := solveOrbitCert_checkCertificate R H s m T C hC
  subst hR hH hm hs hT
  exact verify_encoded_of_checked hx C hchk

#print axioms verify_encoded_of_checked
#print axioms verify_encoded_solveOrbitCert

end UAVProof.TreeBudgetOrbitPrototype
