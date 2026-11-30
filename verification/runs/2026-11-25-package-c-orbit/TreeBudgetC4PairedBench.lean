import TreeBudgetC4EntryStats
import LeanCompletion.UAV.TreeBudgetBranchExamples
import LeanCompletion.UAV.TreeBudgetSparseVerifier
import LeanCompletion.UAV.TreeBudgetParentArray

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetOrbitPrototype UAVProof.TreeBudgetCertificate
open UAVProof.TreeBudgetCheckerExamples UAVProof.TreeBudgetBranchExamples
open UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples
open UAVProof.TreeBudgetSubtreeExecutable

namespace C4Bench
open Lean

/-- Three rich leaf tables precede a zero-demand ancestor with positive demand below it. -/
def deepInfeasibleParents : UAVProof.TreeBudgetParentArray.ParentArray 7 :=
  ⟨0, Vector.ofFn ![0, 0, 1, 1, 1, 1, 5]⟩

theorem deepInfeasibleParents_valid :
    UAVProof.TreeBudgetParentArray.Valid deepInfeasibleParents :=
  (UAVProof.TreeBudgetParentArray.validateB_eq_true _).mp (by decide +kernel)

def deepInfeasibleHub : RootedTree (Fin 7) where
  graph := UAVProof.TreeBudgetParentArray.graph deepInfeasibleParents
  isTree := UAVProof.TreeBudgetParentArray.graph_isTree _ deepInfeasibleParents_valid
  root := 0
  parent := UAVProof.TreeBudgetParentArray.parent deepInfeasibleParents
  parent_root := rfl
  rank := ![3, 2, 0, 0, 0, 1, 0]
  parent_rank := by decide +kernel
  adj_iff := UAVProof.TreeBudgetParentArray.graph_adj _ deepInfeasibleParents_valid

def natField (key : String) (n : Nat) : String × Json := (key, toJson n)

def statsJson (st : EntryStats) : Json := Json.mkObj [
  natField "rootDirectCalls" st.rootDirectCalls, natField "rootSourcedCalls" st.rootSourcedCalls,
  natField "nodeDirectCalls" st.nodeDirectCalls, natField "nodeSourcedCalls" st.nodeSourcedCalls,
  natField "seedAuxCalls" st.seedAuxCalls,
  natField "seedsRaw" st.seedsRaw, natField "seedsUnique" st.seedsUnique,
  natField "pairCalls" st.enumeration.pairCalls, natField "tableCalls" st.enumeration.tableCalls,
  natField "tableBranches" st.enumeration.tableBranches,
  natField "rowEnumStarts" st.enumeration.rowEnumStarts, natField "rowCalls" st.enumeration.rowCalls,
  natField "rowBranches" st.enumeration.rowBranches, natField "tablesEmitted" st.enumeration.tablesEmitted,
  natField "rawA" st.rawA, natField "pairUniqueB" st.pairUniqueB,
  natField "prefixUniqueD" st.prefixUniqueD, natField "canonComps" st.canonComps,
  natField "dedupProbes" st.dedupProbes, natField "keyEntryPairs" st.keyEntryPairs,
  natField "sourcedNodesCreated" st.sourcedNodesCreated,
  natField "summedSourcedEntriesAtReturn" st.summedSourcedEntriesAtReturn,
  natField "summedUnfoldedSourceNodesAtReturn" st.summedUnfoldedSourceNodesAtReturn,
  natField "selectedSeedCount" st.selectedSeedCount,
  natField "selectedJoinCount" st.selectedJoinCount,
  natField "selectedSeedEntries" st.selectedSeedEntries,
  natField "selectedPosCells" st.selectedPosCells,
  natField "selectedPosAxes" st.selectedPosAxes,
  natField "selectedDepthSeedEntries" st.selectedDepthSeedEntries,
  natField "selectedDepthCells" st.selectedDepthCells,
  natField "selectedDepthAxes" st.selectedDepthAxes,
  natField "replayRawSegments" st.replayRawSegments,
  natField "replayFilterVisits" st.replayFilterVisits,
  natField "replayPatternProbes" st.replayPatternProbes,
  natField "certRows" st.certRows]

def regionJson : BudgetRegion → Json
  | .emptyQ => Json.mkObj [("kind", toJson "emptyQ")]
  | .allQ => Json.mkObj [("kind", toJson "allQ")]
  | .lower q => Json.mkObj [("kind", toJson "lower"), ("q", toJson (toString q))]

def certEntries {N : Nat} (c : Option (Certificate (Fin N))) : Option (List (List Nat × Nat)) :=
  c.map fun C => List.ofFn fun i : Fin C.size => (List.ofFn (C.row i), C.count i)

def resultJson {N : Nat} (r : BudgetRegion × Option (Certificate (Fin N))) : Json :=
  Json.mkObj [("region", regionJson r.1), ("certificate", toJson (certEntries r.2))]

def require (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

def checked {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat) (s : Fin N → ℚ)
    (m : Nat) (r : BudgetRegion × Option (Certificate (Fin N))) : Bool :=
  match r with
  | (.emptyQ, none) => true
  | (.allQ, some C) => checkCertificate R H m s 0 C
  | (.lower q, some C) => checkCertificate R H m s q C
  | _ => false

def binaryChecked {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) (r : BudgetRegion × Option (Certificate (Fin N))) : Bool :=
  match r.2 with
  | none => r.1 == .emptyQ
  | some C =>
    let T := match r.1 with | .lower q => q | _ => 0
    let raw : UAVProof.TreeBudgetBinaryCodec.RawInput := {
      n := N, root := R.root.val, parents := List.ofFn fun v => (R.parent v).val
      multiplicities := List.ofFn H, numerators := List.ofFn fun v => (s v).num
      denominators := List.ofFn fun v => (s v).den
      budgetNumerator := T.num, budgetDenominator := T.den }
    UAVProof.TreeBudgetSparseVerifier.verify
      (UAVProof.TreeBudgetSparseVerifier.encodeSpecified m raw)
      (UAVProof.TreeBudgetSparseCodec.encodeCert C)

def checkStats {N : Nat} (R : RootedTree (Fin N)) (H : Fin N → Nat) (m : Nat)
    (one : Bool) (reg : BudgetRegion) (st : EntryStats) : IO Unit := do
  require (st.enumeration.tableCalls == st.enumeration.pairCalls + st.enumeration.tableBranches)
    "table call forest identity"
  require (st.enumeration.rowCalls == st.enumeration.rowEnumStarts + st.enumeration.rowBranches)
    "row call forest identity"
  require (st.prefixUniqueD ≤ st.pairUniqueB && st.pairUniqueB ≤ st.rawA) "D <= B <= A"
  require (st.enumeration.tablesEmitted == st.rawA) "emitted tables = A"
  let compatible := ((childrenList R R.root).map H).sum == m
  let directPass := compatible && !one
  let sourcedPass := compatible && (one || reg != .emptyQ)
  let k := (childrenList R R.root).length
  require (st.rootDirectCalls == if directPass then k else 0) "root direct calls"
  require (st.rootSourcedCalls == if sourcedPass then k else 0) "root sourced calls"
  require (st.nodeDirectCalls == if directPass then N - 1 else 0) "node direct calls"
  require (st.nodeSourcedCalls == if sourcedPass then N - 1 else 0) "node sourced calls"
  if reg != .emptyQ then
    require (st.selectedSeedCount == N - 1) "selected forest seed count"
    require (st.selectedJoinCount == N - 1 - k) "selected forest join count"
    require (st.certRows + st.selectedPosAxes ≤ st.selectedSeedEntries + st.selectedPosCells)
      "selected forest certificate bound (Eq. 2)"
    require (st.certRows ≤ m) "certificate rows <= mass"
    require (st.replayRawSegments + st.selectedDepthAxes ≤
      st.selectedDepthSeedEntries + st.selectedDepthCells) "selected forest replay bound (Eq. 3)"
    require (st.replayRawSegments ≤ m * (N - 1 - k)) "selected forest coarse mass bound"

def runStats {N : Nat} (name : String) (R : RootedTree (Fin N)) (H : Fin N → Nat)
    (s : Fin N → ℚ) (m : Nat) : IO Unit := do
  let two := solveOrbitOptCertCounted R H s m
  let one := solveOrbitOptCertSinglePassCounted R H s m
  let rawTwo := solveOrbitOptCert R H s m
  let rawOne := solveOrbitOptCertSinglePass R H s m
  let wire := (resultJson two.1).compress
  require (wire == (resultJson one.1).compress && wire == (resultJson rawTwo).compress &&
    wire == (resultJson rawOne).compress) "ordered result erasure"
  require (checked R H s m two.1 && checked R H s m one.1) "checkCertificate"
  require (binaryChecked R H s m two.1 && binaryChecked R H s m one.1) "Package A verify"
  checkStats R H m false two.1.1 two.2
  checkStats R H m true one.1.1 one.2
  if name == "deep_infeasible_hub" then
    require (two.1.1 == .emptyQ && one.2.rawA > 0 &&
      one.2.sourcedNodesCreated > one.2.seedsRaw)
      "deep infeasibility must preserve successful prefix joins before rejection"
  let certificateBits := match two.1.2 with
    | none => 0
    | some C => (UAVProof.TreeBudgetSparseCodec.encodeCert C).length
  IO.println (Json.mkObj [("case", toJson name), ("result", resultJson two.1),
    ("two", statsJson two.2), ("one", statsJson one.2),
    natField "resultJsonBytes" wire.utf8ByteSize,
    natField "certificateWireBits" certificateBits,
    natField "certificateWireBytesCeil" ((certificateBits + 7) / 8),
    natField "wireBytes" ((certificateBits + 7) / 8),
    ("resultShapeChecked", toJson true),
    ("checkCertificate", toJson (two.1.2.map fun _ => checked R H s m two.1)),
    ("packageAVerify", toJson (two.1.2.map fun _ => binaryChecked R H s m two.1))]).compress

/-- Input is read from IO on every iteration, preventing loop-invariant solver evaluation. -/
@[noinline] def timedIteration {N : Nat} (one : Bool) (R : RootedTree (Fin N))
    (input : IO.Ref ((Fin N → Nat) × (Fin N → ℚ) × Nat)) : IO (Nat × Nat × Nat) := do
  let (H, s, m) ← input.get
  let ref ← IO.mkRef (BudgetRegion.emptyQ, (none : Option (Certificate (Fin N))))
  let t0 ← IO.monoNanosNow
  ref.set (if one then solveOrbitOptCertSinglePass R H s m else solveOrbitOptCert R H s m)
  let t1 ← IO.monoNanosNow
  let r ← ref.get
  let bytes := (resultJson r).compress.utf8ByteSize
  let sink ← IO.mkRef bytes
  let forced ← sink.get
  let t2 ← IO.monoNanosNow
  pure (t1 - t0, t2 - t0, forced)

def runTimed {N : Nat} (name : String) (one : Bool) (reps : Nat)
    (R : RootedTree (Fin N)) (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) : IO Unit := do
  let input ← IO.mkRef (H, s, m)
  let mut solve := 0
  let mut total := 0
  let mut checksum := 0
  for _ in [:reps] do
    let (a, b, c) ← timedIteration one R input
    solve := solve + a
    total := total + b
    checksum := checksum + c
  IO.println (Json.mkObj [("case", toJson name), ("mode", toJson (if one then "one-opt" else "two-opt")),
    natField "reps" reps, natField "solveNs" solve,
    natField "solvePlusMaterializeCertNs" total, natField "checksum" checksum]).compress

def runCase {N : Nat} (mode name : String) (reps : Nat) (R : RootedTree (Fin N))
    (H : Fin N → Nat) (s : Fin N → ℚ) (m : Nat) : IO Unit :=
  if mode == "stats" then runStats name R H s m
  else runTimed name (mode == "one-opt") reps R H s m

def dispatch (mode name : String) (reps : Nat) : IO Unit := do
  match name with
  | "depot_only_m0" => runCase mode name reps depotOnly ![0] ![0] 0
  | "two_leaves_neg_m2" => runCase mode name reps centerThree ![1,0,1] ![-3,0,-2] 2
  | "root_mismatch" => runCase mode name reps centerThree ![1,0,1] ![-3,0,-2] 3
  | "hub_order_10_3_m2" => runCase mode name reps hubTree ![0,2,1,1,0] ![0,0,10,3,0] 2
  | "hub_order_3_10_m2" => runCase mode name reps hubTree ![0,2,1,1,0] ![0,0,3,10,0] 2
  | "dup_rich_uniform_m4" => runCase mode name reps hubTree ![0,4,2,2,2] ![0,0,5,5,5] 4
  | "distinct_prime_m4" => runCase mode name reps hubTree ![0,4,2,2,2] ![0,1,7,11,13] 4
  | "signed_path_m2" => runCase mode name reps pathFour ![0,2,2,1] ![0,0,6,-8] 2
  | "deep_infeasible_hub" => runCase mode name reps deepInfeasibleHub ![0,4,2,2,2,0,1] ![0,0,5,5,5,0,7] 4
  | "join_collision_m3" => runCase mode name reps hubTree ![0,3,3,3,0] ![0,0,1,1,0] 3
  | _ => throw (IO.userError s!"unknown case {name}")
end C4Bench

#print axioms C4Bench.deepInfeasibleParents_valid
#print axioms C4Bench.deepInfeasibleHub

def main (args : List String) : IO Unit := do
  match args with
  | ["noop"] => IO.println "{\"mode\":\"noop\"}"
  | ["stats", name] => C4Bench.dispatch "stats" name 1
  | [mode, name, reps] =>
    C4Bench.require (mode == "one-opt" || mode == "two-opt") "unknown mode"
    match reps.toNat? with
    | some n => C4Bench.require (n > 0) "reps must be positive"; C4Bench.dispatch mode name n
    | none => throw (IO.userError "invalid repetitions")
  | _ => throw (IO.userError "usage: noop | stats CASE | (one-opt|two-opt) CASE REPS")
