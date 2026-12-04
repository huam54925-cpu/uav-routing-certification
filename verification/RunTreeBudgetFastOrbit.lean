import TreeBudgetOrbitPackageABridge

/-! Fixed-budget Package C entry for the same binary inputs as the external solvers.
Use the already built Package C module directory in LEAN_PATH. -/
namespace FastOrbit

open UAVProof.TreeBudgetParentArray UAVProof.TreeFlowExistence
open UAVProof.TreeBudgetSparseVerifier UAVProof.TreeBudgetSparseCodec
open UAVProof.TreeBudgetOrbitPrototype

/-- Unused steps after reaching the depot give a computable decreasing rank. -/
def rankFuel {n : Nat} (P : ParentArray n) : Nat → Fin n → Nat
  | 0, _ => 0
  | k + 1, v => if v == P.root then k + 1 else rankFuel P k (parent P v)

def runCase (name xs : String) (wanted : Bool) : IO Unit := do
  unless xs.toList.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "invalid ASCII bit")
  let x := xs.toList.map (· == '1')
  let some I := parseInstance x | throw (IO.userError "Package A could not parse fixture")
  let P := I.data.parents
  let rank := rankFuel P I.data.n
  if hr : ∀ v, v ≠ P.root → rank v < rank (parent P v) then
    let R : RootedTree (Fin I.data.n) := {
      graph := graph P, isTree := graph_isTree P I.data.valid
      root := P.root, parent := parent P, parent_root := I.data.valid.1
      rank := rank, parent_rank := hr, adj_iff := graph_adj P I.data.valid }
    let start ← IO.monoNanosNow
    let cert := solveOrbitCert R (UAVProof.TreeBudgetVector.decode I.data.H) (fees I)
      I.routes (budget I)
    let stop ← IO.monoNanosNow
    unless cert.isSome == wanted do throw (IO.userError (name ++ ": decision mismatch"))
    if let some c := cert then
      unless verify x (encodeCert c) do throw (IO.userError (name ++ ": Package A rejected"))
    IO.println s!"{name}\t{cert.isSome}\t{stop-start}"
  else
    throw (IO.userError "invalid decreasing rank")

end FastOrbit

def main (args : List String) : IO Unit := do
  let [path, selected] := args | throw (IO.userError "expected instances.tsv and case name")
  let lines := ((← IO.FS.readFile path).replace "\r\n" "\n").splitOn "\n"
  for line in lines do
    if let [name, flag, x] := line.splitOn "\t" then
      if name == selected then
        unless flag == "1" || flag == "0" do throw (IO.userError "invalid flag")
        FastOrbit.runCase name x (flag == "1")
        return
  throw (IO.userError "unknown case")
