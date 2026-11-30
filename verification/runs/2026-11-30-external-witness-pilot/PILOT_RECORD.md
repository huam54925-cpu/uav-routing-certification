# External MILP Candidate → Package A Independent Verifier Pilot (2026-11-30)

Baseline: `6c296ff346edcac06add97f0749836a09146ef39` (`uav-routing-certification`).
All files reside under `verification/runs/2026-11-30-external-witness-pilot/`:
- `ExternalCheck.lean` (Package A standalone CLI verifier & `ExternalWitness.accepted_feasible` theorem)
- `MakePilotInput.lean` (generates `T0.bits` and `Tminus1.bits` for the 3-vertex pilot instance)
- `MakeExtraPilotInputs.lean` (generates `multi_root.bits`, `unreduced.bits`, `m0.bits`, `high_mult_2_60.bits`)
- `pool_master.py` (untrusted finite-column-pool MILP candidate generator via `scipy.optimize.milp` + exact `Fraction` checks + Package A wire-format encoder)
- `pilot.json` (hand-checkable 3-vertex instance: `o → h → x`, vertex order `(h, o, x)`, `H = (2, 0, 5)`, `m = 2`, `s = (2, 100, -3)`, `T = 0`)
- `run_pilot_verification.py` (automated 12-check end-to-end verification harness)

## 1. Lean Compilation & Axiom Audit

Executed in native Windows PowerShell with pinned `leanprover/lean4:v4.30.0-rc2` (`3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`) against compiled Package A (`LeanCompletion.UAV.TreeBudgetSparseVerifier`):

```powershell
Set-Location -LiteralPath 'G:/lean666/jsp_001022_extension'
$env:LEAN_PATH = 'G:/lean666/jsp_001022_extension/verification/runs/2026-11-30-external-witness-pilot;C:/Users/pinkl/.gemini/antigravity/brain/b99e5d40-8113-49df-98f3-1913259abb90/scratch/lean_merged'
& C:/Users/pinkl/.elan/bin/lake.exe env lean -o '.../ExternalCheck.olean' '.../ExternalCheck.lean'
```

- **Build result**: `EXT_CHECK_EXIT=0`, **zero compiler/linter warnings**, no `sorry` or `admit`.
- **Axiom audit**:
  `'ExternalWitness.accepted_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]`
- **Boundary guarantee**: `pool_master.py` is completely untrusted; it emits only `CANDIDATE` (exit `0`) or `UNKNOWN` (exit `3`) and never claims `INFEASIBLE` or `OPTIMAL`. Soundness rests exclusively on Package A's `TreeBudgetSparseVerifier.verify` and `ExternalWitness.accepted_feasible`.

## 2. End-to-End Pilot Verification Results (12/12 PASS)

Executed with Python 3.13.4, `numpy 2.2.6`, `scipy 1.16.3` (`PILOT_EXIT=0`):

| # | Test Case | Solver Status / Reason | `x` bits (SHA-256 prefix) | `y` bits (SHA-256 prefix) | Verifier Exit | Verdict |
|---:|---|---|---|---:|---:|---|
| 1 | `pilot_T0_MILP` | `CANDIDATE` / `milp_incumbent_status_0` (`support=2`) | 95 (`8bfcbf07ce4e…`) | 39 (`9aa1be75b5ab…`) | 0 | **ACCEPT** |
| 2 | `pilot_Tminus1_same_y` (same `y_T0.bits` on `T=-1`) | — (reused `y_T0.bits`) | 97 (`aaa1c81f9f40…`) | 39 (`9aa1be75b5ab…`) | 1 | **REJECT** |
| 3 | `missing_p2_pool` (drop `p_2` on `T=0`) | `UNKNOWN` / `no_incumbent_status_2` (exit `3`) | — | — | — | **UNKNOWN** |
| 4 | `tamper_count` (`c_0` mutated `1→2`) | — | 95 (`8bfcbf07ce4e…`) | 41 (`db13097faf33…`) | 1 | **REJECT** |
| 5 | `truncate_last_bit` | — | 95 (`8bfcbf07ce4e…`) | 38 (`2c7e24d6151b…`) | 1 | **REJECT** |
| 6 | `append_trailing_0` | — | 95 (`8bfcbf07ce4e…`) | 40 (`63dfcf483135…`) | 1 | **REJECT** |
| 7 | `append_trailing_1` | — | 95 (`8bfcbf07ce4e…`) | 40 (`112536e90c75…`) | 1 | **REJECT** |
| 8 | `zero_count_bad_closure_row` (extra `count=0` row violating closure) | — | 95 (`8bfcbf07ce4e…`) | 50 (`978546b11ffe…`) | 1 | **REJECT** |
| 9 | `multi_root_bad_closure` (`o → h1 → x1`, `o → h2 → x2`) | — | 96 (`b0d7ed3d76f2…`) | 39 (`9d6d50e99505…`) | 1 | **REJECT** |
| 10 | `unreduced_denominators` (`s = (4/2, 200/2, -6/2)`, `T = 0/6`) | `CANDIDATE` / `milp_incumbent_status_0` (`support=2`) | 109 (`f195394284e6…`) | 39 (`9aa1be75b5ab…`) | 0 | **ACCEPT** |
| 11 | `zero_routes_m0` (`m=0, H=(0,0,0)`) | `CANDIDATE` / `zero_routes` (`support=0`) | — (`8cf6ac1a225f…`) | 1 (`5feceb66ffc8…`) | 0 | **ACCEPT** |
| 12 | `high_mult_2_60_single_column_exact` (`m=2^60, H_h=m, H_x=2m`) | `CANDIDATE` / `single_column_exact` (`support=1`) | 449 (`685a9a0022b8…`) | 140 (`9ddba0980a0c…`) | 0 | **ACCEPT** |

Full SHA-256 digests of the primary pilot bitstreams:
- `T0.bits` (95 logical bits): `8bfcbf07ce4e690a8f8b63a6dc5d5619a4576f4f0ec75ba4ddd61ed818b2b20d`
- `Tminus1.bits` (97 logical bits): `aaa1c81f9f40cd7dd075e7a75d94ceb2b52899d1929f0f561926b9d1b23681fe`
- `y_T0.bits` (39 logical bits): `9aa1be75b5ab0c9e26867e23b84a1fe3080693c80ab1802db5ace065356fdfb8`

## 3. Scope & Non-Claims

- This pilot demonstrates the end-to-end "untrusted external MILP candidate generator → Package A independent Lean verifier" architecture on fixed small/high-multiplicity instances, including `m = 2^60` via the exact single-column integer branch (avoiding IEEE-754 `float64` rounding beyond $2^{53}$).
- It does **not** claim general column generation, dual-certificate infeasibility, or optimality proofs from the external solver.
