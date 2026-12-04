import TreeBudgetOrbitPackageABridge

/-! Run the original fixed-budget Package C solver. Worker mode consumes one
ASCII Package A instance per line and emits one status/path/certificate triple.
Expected answers are used only by the retained single-case regression CLI. -/
namespace FastOrbit

open UAVProof.TreeBudgetParentArray UAVProof.TreeFlowExistence
open UAVProof.TreeBudgetSparseVerifier UAVProof.TreeBudgetSparseCodec
open UAVProof.TreeBudgetOrbitPrototype

def rankFuel {n : Nat} (P : ParentArray n) : Nat → Fin n → Nat
  | 0, _ => 0
  | k + 1, v => if v == P.root then k + 1 else rankFuel P k (parent P v)

def instanceTree (I : Instance) : IO (RootedTree (Fin I.data.n)) := do
  let P := I.data.parents
  let rank := rankFuel P I.data.n
  if hr : ∀ v, v ≠ P.root → rank v < rank (parent P v) then
    return {
      graph := graph P, isTree := graph_isTree P I.data.valid
      root := P.root, parent := parent P, parent_root := I.data.valid.1
      rank := rank, parent_rank := hr, adj_iff := graph_adj P I.data.valid }
  throw (IO.userError "invalid decreasing rank")

def decode (xs : String) : IO (List Bool × Instance) := do
  unless xs.toList.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "invalid ASCII bit")
  let x := xs.toList.map (· == '1')
  let some I := parseInstance x | throw (IO.userError "Package A could not parse input")
  return (x, I)

def solve (I : Instance) (R : RootedTree (Fin I.data.n)) :=
  solveOrbitCert R (UAVProof.TreeBudgetVector.decode I.data.H) (fees I) I.routes (budget I)

def reply (xs : String) : IO String := do
  let (_, I) ← decode xs
  let R ← instanceTree I
  match solve I R with
  | none => return "infeasible_reference\torbit\t-"
  | some c =>
    let y := String.ofList ((encodeCert c).map fun b => if b then '1' else '0')
    return "feasible\torbit\t" ++ y

def worker : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then return
    let payload := (line.toList.reverse.dropWhile (fun c => c == '\r' || c == '\n')).reverse
    let result ← reply (String.ofList payload)
    out.putStrLn result
    out.flush

def runCase (name xs : String) (wanted : Bool) : IO Unit := do
  let (x, I) ← decode xs
  let R ← instanceTree I
  let start ← IO.monoNanosNow
  let cert ← IO.mkRef (solve I R)
  let stop ← IO.monoNanosNow
  let c ← cert.get
  unless c.isSome == wanted do throw (IO.userError (name ++ ": decision mismatch"))
  if let some witness := c then
    unless verify x (encodeCert witness) do throw (IO.userError (name ++ ": Package A rejected"))
  IO.println s!"{name}\t{c.isSome}\t{stop-start}"

end FastOrbit

def main (args : List String) : IO Unit := do
  if args == ["--worker"] then return ← FastOrbit.worker
  let [path, selected] := args | throw (IO.userError "expected --worker or instances.tsv and case name")
  let lines := ((← IO.FS.readFile path).replace "\r\n" "\n").splitOn "\n"
  for line in lines do
    if let [name, flag, x] := line.splitOn "\t" then
      if name == selected then
        unless flag == "1" || flag == "0" do throw (IO.userError "invalid flag")
        FastOrbit.runCase name x (flag == "1")
        return
  throw (IO.userError "unknown case")
