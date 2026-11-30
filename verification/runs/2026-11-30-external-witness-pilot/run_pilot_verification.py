#!/usr/bin/env python3
"""End-to-end verification driver for the Track B External MILP -> Package A Pilot."""
import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pool_master


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_cmd(cmd, cwd, env=None):
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    return res.returncode, res.stdout.strip(), res.stderr.strip()


def run_external_check(lake_exe: str, project: Path, lean_path: str, ext_lean: Path,
                       x_bits: Path, y_bits: Path):
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    code, out, err = run_cmd([lake_exe, "env", "lean", "--run", str(ext_lean), str(x_bits), str(y_bits)],
                             cwd=project, env=env)
    verdict = out.splitlines()[-1].strip() if out.strip() else ""
    return code, verdict, err


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, required=True)
    parser.add_argument("--lean-merged", type=Path, required=True)
    parser.add_argument("--out-dir", type=Path, required=True)
    parser.add_argument("--lake", type=str, default="C:/Users/pinkl/.elan/bin/lake.exe")
    args = parser.parse_args()

    pilot_dir = Path(__file__).resolve().parent
    out_dir = args.out_dir
    out_dir.mkdir(parents=True, exist_ok=True)

    make_pilot = pilot_dir / "MakePilotInput.lean"
    make_extra = pilot_dir / "MakeExtraPilotInputs.lean"
    ext_check = pilot_dir / "ExternalCheck.lean"
    pool_py = pilot_dir / "pool_master.py"
    pilot_json = pilot_dir / "pilot.json"

    lean_path = f"{pilot_dir};{args.lean_merged}"
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path

    def make_input(script: Path, target: Path, mode: str):
        code, out, err = run_cmd([args.lake, "env", "lean", "--run", str(script), str(target), mode],
                                 cwd=args.project, env=env)
        if code != 0:
            raise RuntimeError(f"fixture {mode} failed (exit {code}): {err or out}")

    records = []

    # 1. Generate fixed T=0 and T=-1 raw inputs
    x_t0 = out_dir / "T0.bits"
    x_tm1 = out_dir / "Tminus1.bits"
    make_input(make_pilot, x_t0, "zero")
    make_input(make_pilot, x_tm1, "minus-one")

    # 2. Solve T=0 via pool_master.py (MILP incumbent path)
    y_t0 = out_dir / "y_T0.bits"
    if y_t0.exists():
        y_t0.unlink()
    code, out, err = run_cmd([sys.executable, str(pool_py), str(pilot_json), str(y_t0)], cwd=pilot_dir)
    if code != 0:
        raise RuntimeError(f"pool_master failed on pilot.json: exit={code}, out={out}, err={err}")
    meta_t0 = json.loads(out)
    assert meta_t0["status"] == "CANDIDATE", meta_t0
    assert meta_t0["reason"].startswith("milp_incumbent_status_"), meta_t0
    assert meta_t0["support"] == 2 and meta_t0["wire_bits"] == 39, meta_t0

    # 3. Verify (T0.bits, y_T0.bits) -> ACCEPT (exit 0)
    c_acc, o_acc, e_acc = run_external_check(args.lake, args.project, lean_path, ext_check, x_t0, y_t0)
    assert c_acc == 0 and o_acc == "ACCEPT", (c_acc, o_acc, e_acc)
    records.append({
        "test": "pilot_T0_MILP",
        "solver": meta_t0,
        "x_sha256": sha256_file(x_t0), "y_sha256": sha256_file(y_t0),
        "x_bits": len(x_t0.read_text("ascii")), "y_bits": len(y_t0.read_text("ascii")),
        "verify_exit": c_acc, "verdict": o_acc,
    })

    # 4. Verify (Tminus1.bits, same y_T0.bits) -> REJECT (exit 1)
    c_rej, o_rej, e_rej = run_external_check(args.lake, args.project, lean_path, ext_check, x_tm1, y_t0)
    assert c_rej == 1 and o_rej == "REJECT", (c_rej, o_rej, e_rej)
    records.append({
        "test": "pilot_Tminus1_same_y",
        "x_sha256": sha256_file(x_tm1), "y_sha256": sha256_file(y_t0),
        "verify_exit": c_rej, "verdict": o_rej,
    })

    # 5. Missing-column pool (drop p_2 = [1, 0, 2]) -> UNKNOWN (exit 3)
    pool_missing = json.loads(pilot_json.read_text("utf-8"))
    pool_missing["columns"] = [[1, 0, 3]]
    pool_missing_path = out_dir / "pilot_missing_p2.json"
    pool_missing_path.write_text(json.dumps(pool_missing, indent=2), encoding="utf-8")
    y_missing = out_dir / "y_missing.bits"
    if y_missing.exists():
        y_missing.unlink()
    c_unk, o_unk, e_unk = run_cmd([sys.executable, str(pool_py), str(pool_missing_path), str(y_missing)], cwd=pilot_dir)
    meta_unk = json.loads(o_unk)
    assert c_unk == 3 and meta_unk["status"] == "UNKNOWN" and not y_missing.exists(), (c_unk, o_unk, e_unk)
    records.append({"test": "missing_p2_pool", "solver_exit": c_unk, "solver": meta_unk})

    # 6. Tampering negative controls on T0.bits -> all REJECT (exit 1, stdout REJECT)
    orig_bits = y_t0.read_text("ascii")
    tamper_cases = [
        ("tamper_count", pool_master.encode_candidate([(2, (1, 0, 2)), (1, (1, 0, 3))])),
        ("truncate_last_bit", orig_bits[:-1]),
        ("append_trailing_0", orig_bits + "0"),
        ("append_trailing_1", orig_bits + "1"),
        ("zero_count_bad_closure_row",
         pool_master.encode_candidate([(1, (1, 0, 2)), (1, (1, 0, 3)), (0, (0, 0, 1))])),
    ]
    for name, bad_bits in tamper_cases:
        y_bad = out_dir / f"{name}.bits"
        y_bad.write_text(bad_bits, encoding="ascii")
        c_b, o_b, e_b = run_external_check(args.lake, args.project, lean_path, ext_check, x_t0, y_bad)
        assert c_b == 1 and o_b == "REJECT", (name, c_b, o_b, e_b)
        records.append({
            "test": name, "y_bits": len(bad_bits), "y_sha256": sha256_file(y_bad),
            "verify_exit": c_b, "verdict": o_b,
        })

    # 7. Multi-root-child ancestor-closure violation (rootCount & column sums ok, closure violated) -> REJECT
    x_multi = out_dir / "multi_root.bits"
    make_input(make_extra, x_multi, "multi-root")
    y_multi_bad = out_dir / "y_multi_bad_closure.bits"
    y_multi_bad.write_text(
        pool_master.encode_candidate([(1, (0, 1, 0, 0)), (1, (0, 0, 1, 1))]), encoding="ascii"
    )
    c_mb, o_mb, e_mb = run_external_check(args.lake, args.project, lean_path, ext_check, x_multi, y_multi_bad)
    assert c_mb == 1 and o_mb == "REJECT", (c_mb, o_mb, e_mb)
    records.append({
        "test": "multi_root_bad_closure",
        "x_sha256": sha256_file(x_multi), "y_sha256": sha256_file(y_multi_bad),
        "verify_exit": c_mb, "verdict": o_mb,
    })

    # 8. Unreduced positive denominators (4/2, 200/2, -6/2, T=0/2) -> ACCEPT
    x_unred = out_dir / "unreduced.bits"
    make_input(make_extra, x_unred, "unreduced")
    pool_unred = {
        "root": 1, "parents": [1, 1, 0], "H": [2, 0, 5], "routes": 2,
        "fees": [[4, 2], [200, 2], [-6, 2]], "T": [0, 2],
        "columns": [[1, 0, 2], [1, 0, 3]],
    }
    pool_unred_path = out_dir / "pilot_unreduced.json"
    pool_unred_path.write_text(json.dumps(pool_unred), encoding="utf-8")
    y_unred = out_dir / "y_unreduced.bits"
    if y_unred.exists():
        y_unred.unlink()
    c_u, o_u, e_u = run_cmd([sys.executable, str(pool_py), str(pool_unred_path), str(y_unred)], cwd=pilot_dir)
    meta_u = json.loads(o_u)
    assert c_u == 0 and meta_u["status"] == "CANDIDATE", (c_u, o_u, e_u)
    c_ua, o_ua, e_ua = run_external_check(args.lake, args.project, lean_path, ext_check, x_unred, y_unred)
    assert c_ua == 0 and o_ua == "ACCEPT", (c_ua, o_ua, e_ua)
    records.append({
        "test": "unreduced_denominators", "solver": meta_u,
        "x_sha256": sha256_file(x_unred), "y_sha256": sha256_file(y_unred),
        "verify_exit": c_ua, "verdict": o_ua,
    })

    # 9. Zero routes (m=0, empty certificate) -> ACCEPT
    x_m0 = out_dir / "zero_routes.bits"
    make_input(make_extra, x_m0, "zero-routes")
    pool_m0 = {
        "root": 1, "parents": [1, 1, 0], "H": [0, 0, 0], "routes": 0,
        "fees": [[2, 1], [100, 1], [-3, 1]], "T": [-5, 1], "columns": [],
    }
    pool_m0_path = out_dir / "pilot_m0.json"
    pool_m0_path.write_text(json.dumps(pool_m0), encoding="utf-8")
    y_m0 = out_dir / "y_m0.bits"
    if y_m0.exists():
        y_m0.unlink()
    c_z, o_z, e_z = run_cmd([sys.executable, str(pool_py), str(pool_m0_path), str(y_m0)], cwd=pilot_dir)
    meta_z = json.loads(o_z)
    assert c_z == 0 and meta_z["reason"] == "zero_routes" and meta_z["support"] == 0, (c_z, o_z, e_z)
    c_za, o_za, e_za = run_external_check(args.lake, args.project, lean_path, ext_check, x_m0, y_m0)
    assert c_za == 0 and o_za == "ACCEPT", (c_za, o_za, e_za)
    records.append({
        "test": "zero_routes_m0", "solver": meta_z,
        "x_sha256": sha256_file(x_m0), "y_sha256": sha256_file(y_m0),
        "verify_exit": c_za, "verdict": o_za,
    })

    # 10. High multiplicity m = 2^60 (single-column exact branch, never expanding m rows) -> ACCEPT
    m_big = 2 ** 60
    x_big = out_dir / "high_mult_2_60.bits"
    make_input(make_extra, x_big, "high-mult")
    pool_big = {
        "root": 1, "parents": [1, 1, 0], "H": [m_big, 0, 2 * m_big], "routes": m_big,
        "fees": [[2, 1], [100, 1], [-3, 1]], "T": [0, 1], "columns": [[1, 0, 2]],
    }
    pool_big_path = out_dir / "pilot_high_mult.json"
    pool_big_path.write_text(json.dumps(pool_big), encoding="utf-8")
    y_big = out_dir / "y_high_mult.bits"
    if y_big.exists():
        y_big.unlink()
    c_h, o_h, e_h = run_cmd([sys.executable, str(pool_py), str(pool_big_path), str(y_big)], cwd=pilot_dir)
    meta_h = json.loads(o_h)
    assert c_h == 0 and meta_h["reason"] == "single_column_exact" and meta_h["support"] == 1, (c_h, o_h, e_h)
    c_ha, o_ha, e_ha = run_external_check(args.lake, args.project, lean_path, ext_check, x_big, y_big)
    assert c_ha == 0 and o_ha == "ACCEPT", (c_ha, o_ha, e_ha)
    records.append({
        "test": "high_mult_2_60_single_column_exact", "solver": meta_h,
        "x_sha256": sha256_file(x_big), "y_sha256": sha256_file(y_big),
        "x_bits": len(x_big.read_text("ascii")), "y_bits": len(y_big.read_text("ascii")),
        "verify_exit": c_ha, "verdict": o_ha,
    })

    report_path = out_dir / "pilot_verification_report.json"
    report_path.write_text(json.dumps({"status": "PASS", "records": records}, indent=2) + "\n", encoding="utf-8")
    for r in records:
        verdict = r.get("verdict", r.get("solver", {}).get("status"))
        print(f"[PASS] {r['test']:<36} -> {verdict}")
    print(f"ALL {len(records)} PILOT CHECKS PASSED | report={report_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
