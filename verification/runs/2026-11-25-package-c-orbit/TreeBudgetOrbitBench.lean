import TreeBudgetOrbitCert
import LeanCompletion.UAV.TreeBudgetBranchExamples

/-!
# Package C (Issue #26) — Real Lean Executable Benchmark (`TreeBudgetOrbitBench.lean`)

Runs the actual compiled Lean 4 entry points (`checkOrbitDirect`, `orbitRegion`,
`solveOrbitOptCertSinglePass`, and `TreeBudgetCertificate.checkCertificate`)
and reports elapsed milliseconds for decision, region and optimal solve, plus the returned
certificate size and the result of a separate, untimed certificate check. Cases include
1. Two leaves with negative costs (`centerThree`, fees `-3, -2`, `m = 2`)
2. Hub with two distinct-fee leaves (`hubTree`, `10, 3` vs `3, 10`, `m = 2`)
3. High-duplicate-type instance (`hubTree`, uniform leaf fees `5, 5, 5`, `H = [0,4,2,2,2]`, `m = 4`)
4. Nearly all-distinct-type instance (`hubTree`, distinct fees `7, 11, 13`, `H = [0,4,2,2,2]`, `m = 4`)
5. Signed non-monotone path (`pathFour`, fees `0, 6, -8`, `H = [0,2,2,1]`, `m = 2`)
6. Zero-route `.allQ` instance (`depotOnly`, `m = 0`)
-/

open UAVProof.TreeFlowExistence UAVProof.TreeBudgetOrbitPrototype UAVProof.TreeBudgetCertificate
open UAVProof.TreeBudgetCheckerExamples UAVProof.TreeBudgetBranchExamples UAVProof.TreeBudgetExamples UAVProof.TreeFlowExamples

namespace Bench

def fmtReg : BudgetRegion → String
  | .emptyQ => "emptyQ"
  | .allQ => "allQ"
  | .lower q => s!"lower({q})"

def runCase {N : ℕ} (name : String) (R : RootedTree (Fin N)) (H : Fin N → ℕ)
    (s : Fin N → ℚ) (m : ℕ) (testBudget : ℚ) : IO Unit := do
  -- 1. Decision (`checkOrbitDirect`) (timed via IO.Ref)
  let decRef ← IO.mkRef false
  let t0 ← IO.monoNanosNow
  let dec := checkOrbitDirect R H s m testBudget
  decRef.set dec
  let t1 ← IO.monoNanosNow
  let dec ← decRef.get
  -- 2. Exact minimum budget (`orbitRegion`) (timed via IO.Ref)
  let regRef ← IO.mkRef BudgetRegion.emptyQ
  let t2 ← IO.monoNanosNow
  let reg := orbitRegion R H s m
  regRef.set reg
  let t3 ← IO.monoNanosNow
  let reg ← regRef.get
  -- 3. Single-pass optimal certificate (`solveOrbitOptCertSinglePass`)
  let spRef ← IO.mkRef (BudgetRegion.emptyQ, (none : Option (Certificate (Fin N))))
  let t4 ← IO.monoNanosNow
  let sp := solveOrbitOptCertSinglePass R H s m
  spRef.set sp
  let t5 ← IO.monoNanosNow
  let (regSP, certOpt) ← spRef.get
  -- 4. Independent `checkCertificate` on the returned certificate
  let (certRows, chkOk) := match regSP, certOpt with
    | .lower q, some C => (C.size, checkCertificate R H m s q C)
    | .allQ, some C => (C.size, checkCertificate R H m s 0 C)
    | _, _ => (0, false)
  let msDec := (t1 - t0).toFloat / 1e6
  let msReg := (t3 - t2).toFloat / 1e6
  let msSP := (t5 - t4).toFloat / 1e6
  IO.println s!"{name} | dec({testBudget})={dec} ({msDec}ms) | reg={fmtReg reg} ({msReg}ms) | optSP: reg={fmtReg regSP}, rows={certRows}, solveMs={msSP}, checkCert={chkOk}"

def main : IO Unit := do
  IO.println "=== Lean 4 Real Executable Benchmark (checkOrbitDirect / orbitRegion / solveOrbitOptCertSinglePass) ==="
  -- 1. Two leaves (-3, -2), m = 2 (centerThree has root=1, leaves 0 and 2)
  runCase "two_leaves_neg_m2" centerThree ![1, 0, 1] ![-3, 0, -2] 2 (-2)

  -- 2. Hub with two distinct-fee leaves (10, 3) vs swapped (3, 10), m = 2
  runCase "hub_order_10_3_m2" hubTree ![0, 2, 1, 1, 0] ![0, 0, 10, 3, 0] 2 10
  runCase "hub_order_3_10_m2" hubTree ![0, 2, 1, 1, 0] ![0, 0, 3, 10, 0] 2 10

  -- 3. High-duplicate-type instance: hub v (H=4, s=0) with 3 uniform leaves (H=2, s=5 each), m=4
  runCase "dup_rich_uniform_m4" hubTree ![0, 4, 2, 2, 2] ![0, 0, 5, 5, 5] 4 10

  -- 4. Nearly all-distinct-type instance: same tree, distinct prime-like fees (7, 11, 13), m=4
  runCase "distinct_prime_m4" hubTree ![0, 4, 2, 2, 2] ![0, 1, 7, 11, 13] 4 25

  -- 5. Signed non-monotone path: pathFour (0->1->2->3), H=[0,2,2,1], s=[0,0,6,-8], m=2
  runCase "signed_path_m2" pathFour ![0, 2, 2, 1] ![0, 0, 6, -8] 2 4

  -- 6. Zero-route allQ instance: depotOnly, m=0
  runCase "depot_only_m0" depotOnly ![0] ![0] 0 (-99)

end Bench

def main : IO Unit := Bench.main
