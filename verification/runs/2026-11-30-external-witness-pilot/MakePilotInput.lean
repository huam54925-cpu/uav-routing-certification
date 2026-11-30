import LeanCompletion.UAV.TreeBudgetSparseVerifier

/- Fixed input owned by the experiment driver. Node IDs are hub=0, root=1, leaf=2. -/
open UAVProof.TreeBudgetBinaryCodec UAVProof.TreeBudgetSparseVerifier

def pilotRaw (totalLeaf : Nat) (T : Int) : RawInput where
  n := 3
  root := 1
  parents := [1, 1, 0]
  multiplicities := [2, 0, totalLeaf]
  numerators := [2, 100, -3]
  denominators := [1, 1, 1]
  budgetNumerator := T
  budgetDenominator := 1

def main (args : List String) : IO UInt32 := do
  let [path, mode] := args | throw (IO.userError "expected FILE zero|minus-one")
  let t : Int ← match mode with
    | "zero" => pure 0
    | "minus-one" => pure (-1)
    | _ => throw (IO.userError "bad mode")
  let x := encodeSpecified 2 (pilotRaw 5 t)
  IO.FS.writeFile path (String.ofList (x.map fun b => if b then '1' else '0'))
  return 0

