"""Untrusted finite-column integer master. Emits only CANDIDATE or UNKNOWN.
Input: an experiment driver's view of the instance and an externally supplied column pool.
The original x.bits is provided directly to Lean by the driver; this program never writes it.
"""
import argparse
import json
import math
import sys
from fractions import Fraction
from pathlib import Path


def nat(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected natural number")
    return value


def rational(pair):
    if not isinstance(pair, list) or len(pair) != 2:
        raise ValueError("expected [integer numerator, positive denominator]")
    a, b = pair
    if type(a) is not int or type(b) is not int or b <= 0:
        raise ValueError("invalid rational")
    return Fraction(a, b)


def nat_bits(n):
    nat(n)
    digits = []
    while n:
        digits.append("11" if n & 1 else "10")
        n >>= 1
    return "".join(digits) + "0"


def encode_candidate(entries):
    chunks = [nat_bits(len(entries))]
    for count, p in entries:
        chunks.extend((nat_bits(count), nat_bits(len(p))))
        chunks.extend(nat_bits(v) for v in p)
    return "".join(chunks)


def make_pool(data):
    root = nat(data["root"])
    parent = [nat(x) for x in data["parents"]]
    H = [nat(x) for x in data["H"]]
    fees = list(map(rational, data["fees"]))
    T = rational(data["T"])
    m = nat(data["routes"])
    n = len(parent)
    if len(H) != n or len(fees) != n or root >= n or any(v >= n for v in parent):
        raise ValueError("inconsistent vertex indexing")
    if parent[root] != root:
        raise ValueError("root must be its own parent")
    # Input sanity; the authoritative instance parser is in Package A.
    for start in range(n):
        v = start
        for _ in range(n):
            if v == root:
                break
            v = parent[v]
        else:
            raise ValueError("cycle away from root")
    verts = [v for v in range(n) if v != root]
    root_children = [v for v in verts if parent[v] == root]
    weights = {v: fees[v] + (fees[parent[v]] if parent[v] != root else 0) for v in verts}
    columns = {}
    for row in data["columns"]:
        p = tuple(nat(v) for v in row)
        if len(p) != n:
            raise ValueError("column dimension differs from instance")
        if p[root] or any(p[v] > H[v] for v in verts):
            continue
        if sum(p[v] for v in root_children) != 1:
            continue
        if any(p[v] and parent[v] != root and not p[parent[v]] for v in verts):
            continue
        if sum(weights[v] * p[v] for v in verts) <= T:
            columns[p] = None
    return m, H, verts, list(columns)


def solve(data, seconds):
    m, H, verts, columns = make_pool(data)
    if m == 0:
        return ([], "zero_routes") if all(H[v] == 0 for v in verts) else (None, "zero_mass_mismatch")
    for p in columns:
        if all(m * p[v] == H[v] for v in verts):
            return [(m, p)], "single_column_exact"
    if not columns:
        return None, "empty_pool"
    # This floating backend is for proposals. Large coefficients can use a different producer.
    if max([m] + [H[v] for v in verts]) > 2**53 - 1:
        return None, "beyond_pilot_float_range"
    import numpy as np
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csc_matrix
    A = csc_matrix([[1] * len(columns)] + [[p[v] for p in columns] for v in verts],
                   dtype=float)
    b = np.array([m] + [H[v] for v in verts], dtype=float)
    result = milp(np.zeros(len(columns)), integrality=np.ones(len(columns)),
                  bounds=Bounds(0.0, float(m)), constraints=LinearConstraint(A, b, b),
                  options={"time_limit": seconds})
    if result.x is None:
        return None, f"no_incumbent_status_{result.status}"
    if len(result.x) != len(columns) or not all(math.isfinite(t) for t in result.x):
        return None, "invalid_backend_vector"
    counts = [round(float(t)) for t in result.x]
    if any(k < 0 for k in counts) or sum(counts) != m:
        return None, "candidate_mass_mismatch"
    for v in verts:
        if sum(k * p[v] for k, p in zip(counts, columns)) != H[v]:
            return None, "candidate_column_mismatch"
    return [(k, p) for k, p in zip(counts, columns) if k], f"milp_incumbent_status_{result.status}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pool", type=Path)
    parser.add_argument("new_witness", type=Path)
    parser.add_argument("--seconds", type=float, default=10.0)
    args = parser.parse_args()
    if args.new_witness.exists():
        parser.error("choose a new witness path for each run")
    if not math.isfinite(args.seconds) or args.seconds <= 0:
        parser.error("a positive finite time limit is required")
    data = json.loads(args.pool.read_text(encoding="utf-8"))
    entries, reason = solve(data, args.seconds)
    if entries is None:
        print(json.dumps({"status": "UNKNOWN", "reason": reason}))
        return 3
    bits = encode_candidate(entries)
    with args.new_witness.open("xb") as f:
        f.write(bits.encode("ascii"))
    print(json.dumps({"status": "CANDIDATE", "reason": reason, "support": len(entries),
                      "wire_bits": len(bits)}))
    return 0


if __name__ == "__main__":
    sys.exit(main())

