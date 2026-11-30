import LeanCompletion.UAV.TreeBudgetSparseVerifier

/-! Additional fixed Package A raw-input fixtures for the Track B external-witness pilot:
1. `unreduced`: same 3-vertex tree with unreduced positive denominators (`4/2, 200/2, -6/2`, `T = 0/2`).
2. `zero-routes`: `m = 0`, `H = [0, 0, 0]`, `T = -5` (empty certificate accepted).
3. `multi-root`: 4-vertex tree (`root = 0`, `parents = [0, 0, 0, 1]`, `H = [0, 1, 1, 1]`, `m = 2`, `T = 10`)
   for testing a bad row that satisfies root-count and column sums while violating ancestor closure.
4. `high-mult`: 3-vertex path with `m = 2^60`, `H = [2^60, 0, 2^61]`, `T = 0` (single-column exact branch,
   never expanding `m` rows).
-/
open UAVProof.TreeBudgetBinaryCodec UAVProof.TreeBudgetSparseVerifier

def writeBits (path : String) (bits : Bits) : IO Unit :=
  IO.FS.writeFile path (String.ofList (bits.map fun b => if b then '1' else '0'))

def main (args : List String) : IO UInt32 := do
  let [path, mode] := args | throw (IO.userError "expected FILE unreduced|zero-routes|multi-root|high-mult")
  match mode with
  | "unreduced" =>
    let raw : RawInput := {
      n := 3, root := 1, parents := [1, 1, 0],
      multiplicities := [2, 0, 5],
      numerators := [4, 200, -6], denominators := [2, 2, 2],
      budgetNumerator := 0, budgetDenominator := 2
    }
    writeBits path (encodeSpecified 2 raw)
  | "zero-routes" =>
    let raw : RawInput := {
      n := 3, root := 1, parents := [1, 1, 0],
      multiplicities := [0, 0, 0],
      numerators := [2, 100, -3], denominators := [1, 1, 1],
      budgetNumerator := -5, budgetDenominator := 1
    }
    writeBits path (encodeSpecified 0 raw)
  | "multi-root" =>
    let raw : RawInput := {
      n := 4, root := 0, parents := [0, 0, 0, 1],
      multiplicities := [0, 1, 1, 1],
      numerators := [0, 1, 1, 1], denominators := [1, 1, 1, 1],
      budgetNumerator := 10, budgetDenominator := 1
    }
    writeBits path (encodeSpecified 2 raw)
  | "high-mult" =>
    let m : Nat := 2 ^ 60
    let raw : RawInput := {
      n := 3, root := 1, parents := [1, 1, 0],
      multiplicities := [m, 0, 2 * m],
      numerators := [2, 100, -3], denominators := [1, 1, 1],
      budgetNumerator := 0, budgetDenominator := 1
    }
    writeBits path (encodeSpecified m raw)
  | _ => throw (IO.userError s!"unknown mode: {mode}")
  return 0
