import LeanCompletion.UAV.TreeBudgetSparseVerifier

/- Text transport is ASCII '0' and '1', with no BOM, spaces or final newline.
   The application supplies the instance file, the untrusted producer supplies the witness.
   This invokes verify. It does not simulate the TM2 transition relation. -/
namespace ExternalWitness

open UAVProof.TreeBudgetBinaryCodec UAVProof.TreeBudgetSparseVerifier

def readBits (s : String) : Option Bits :=
  s.toList.mapM fun c =>
    match c with
    | '0' => some false
    | '1' => some true
    | _ => none

theorem accepted_feasible (x y : Bits) (h : verify x y = true) :
    ∃ I : Instance, parseInstance x = some I ∧
      UAVProof.TreeBudgetMatrix.MatrixFeasible (tree I) (UAVProof.TreeBudgetVector.decode I.data.H)
        I.routes (fees I) (budget I) := by
  obtain ⟨I, parsed, C, _, checked⟩ := (verify_refines x y).mp h
  exact ⟨I, parsed, UAVProof.TreeBudgetCertificate.valid_implies_matrix _ _ _ _ _ C
    ((UAVProof.TreeBudgetCertificate.checkCertificate_eq_true_iff ..).mp checked)⟩

#print axioms accepted_feasible

end ExternalWitness

def main (args : List String) : IO UInt32 := do
  let [xPath, yPath] := args | throw (IO.userError "expected INSTANCE.bits WITNESS.bits")
  let some x := ExternalWitness.readBits (← IO.FS.readFile xPath)
    | throw (IO.userError "invalid instance text transport")
  let some y := ExternalWitness.readBits (← IO.FS.readFile yPath)
    | throw (IO.userError "invalid witness text transport")
  if UAVProof.TreeBudgetSparseVerifier.verify x y then
    IO.println "ACCEPT"
    return 0
  IO.println "REJECT"
  return 1

