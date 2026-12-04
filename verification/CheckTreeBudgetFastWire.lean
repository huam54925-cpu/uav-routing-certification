import LeanCompletion.UAV.TreeBudgetSparseVerifier

/-! Replay exported ASCII bit strings with the proved Package A Boolean verifier. -/
namespace FastWire

def bits (s : String) : IO (List Bool) := do
  unless s.toList.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "invalid ASCII bit")
  pure (s.toList.map (· == '1'))

def check (line : String) : IO Unit := do
  let [wanted, x, y] := line.splitOn "\t" | throw (IO.userError "expected flag, x, y")
  unless wanted == "1" || wanted == "0" do throw (IO.userError "invalid flag")
  let result := UAVProof.TreeBudgetSparseVerifier.verify (← bits x) (← bits y)
  unless result == (wanted == "1") do throw (IO.userError "Package A result mismatch")

end FastWire

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected verify.tsv")
  let lines := ((← IO.FS.readFile path).replace "\r\n" "\n").splitOn "\n"
  let records := lines.filter (· != "")
  if records.isEmpty then throw (IO.userError "empty corpus")
  for line in records do FastWire.check line
  IO.println s!"Package A checked {records.length} wire pairs"
