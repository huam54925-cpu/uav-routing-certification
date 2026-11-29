#!/usr/bin/env python3
"""Build the unchanged Lean C dependency closure and run the Round 18 experiment.

All generated C, objects, executable, logs and measurements stay in --scratch
(default: LOCALAPPDATA/brain/c4-round18/scratch).  Compilation is resumable and
content-addressed; no generated C is edited and all module initializers remain.
Timing uses the uninstrumented entry points.  Statistics and cold-process peak
working sets are separate runs.  Positive paired differences mean one-opt was
slower/larger.  Python 3.10+, pinned native Windows Lean, no extra Python packages.

Requires pinned transitive Lean/C artifacts. A repository's default Lake target
may not build these modules: explicitly request
  lake build +LeanCompletion.UAV.TreeBudgetCertificate:c
  lake build +LeanCompletion.UAV.TreeBudgetBranchExamples:c
  lake build +LeanCompletion.UAV.TreeBudgetSparseVerifier:c +Mathlib.Data.Sym.Card:c
  lake build +LeanCompletion.UAV.TreeBudgetParentArray:c
  lake build +LeanCompletion.UAV.TreeBudgetSubtreeCompact:c +LeanCompletion.UAV.TreeBudgetSubtreeDP:c
The optional historical Package A worktree supplies already-built artifacts when
present; its real package-prefixed C symbols are retained separately.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import ctypes
from ctypes import wintypes
from fractions import Fraction
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import random
import re
import statistics
import subprocess
import sys
import time
import uuid

HERE = Path(__file__).resolve().parent
DEFAULT_PROJECT = HERE.parents[2]
CASES = {
    "depot_only_m0": (0, (0,), [0], [0], 0),
    "two_leaves_neg_m2": (1, (1, 1, 1), [1, 0, 1], [-3, 0, -2], 2),
    "root_mismatch": (1, (1, 1, 1), [1, 0, 1], [-3, 0, -2], 3),
    "hub_order_10_3_m2": (0, (0, 0, 1, 1, 1), [0, 2, 1, 1, 0], [0, 0, 10, 3, 0], 2),
    "hub_order_3_10_m2": (0, (0, 0, 1, 1, 1), [0, 2, 1, 1, 0], [0, 0, 3, 10, 0], 2),
    "dup_rich_uniform_m4": (0, (0, 0, 1, 1, 1), [0, 4, 2, 2, 2], [0, 0, 5, 5, 5], 4),
    "distinct_prime_m4": (0, (0, 0, 1, 1, 1), [0, 4, 2, 2, 2], [0, 1, 7, 11, 13], 4),
    "signed_path_m2": (0, (0, 0, 1, 2), [0, 2, 2, 1], [0, 0, 6, -8], 2),
    "deep_infeasible_hub": (0, (0, 0, 1, 1, 1, 1, 5), [0, 4, 2, 2, 2, 0, 1], [0, 0, 5, 5, 5, 0, 7], 4),
    "join_collision_m3": (0, (0, 0, 1, 1, 1), [0, 3, 3, 3, 0], [0, 0, 1, 1, 0], 3),
}


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write_json(path, value):
    Path(path).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def command(args, cwd, env=None, timeout=3600):
    p = subprocess.run([str(x) for x in args], cwd=cwd, env=env, capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=timeout,
                       creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0)
    if p.returncode:
        raise RuntimeError(f"command failed ({p.returncode}): {args}\n{p.stdout}\n{p.stderr}")
    return p.stdout


class NativeBuild:
    def __init__(self, project, scratch, workers):
        self.project, self.scratch, self.workers = project, scratch, workers
        self.scratch.mkdir(parents=True, exist_ok=True)
        self.lake = Path.home() / ".elan/bin/lake.exe"
        probe = command([self.lake, "env", sys.executable, "-c",
                         "import os,json; print(json.dumps(dict(os.environ)))"], project)
        self.env = json.loads(probe)
        self.oleandir = scratch / "olean"
        self.oleandir.mkdir(exist_ok=True)
        self.env["LEAN_PATH"] = str(self.oleandir) + os.pathsep + str(HERE) + os.pathsep + self.env.get("LEAN_PATH", "")
        a4 = project / "verification/runs/a4-verifier-20261121/worktree"
        self.env["LEAN_PATH"] += os.pathsep + str(a4 / ".lake/build/lib/lean")
        self.prefix = Path(command([self.lake, "env", "lean", "--print-prefix"], project).strip())
        self.lean, self.leanc = self.prefix / "bin/lean.exe", self.prefix / "bin/leanc.exe"
        self.index = {}
        self.modules = {}
        self.cdir, self.odir = scratch / "c", scratch / "obj"
        self.cdir.mkdir(exist_ok=True)
        self.odir.mkdir(exist_ok=True)
        roots = [("jsp001022extension", project / ".lake/build/ir")]
        roots += [(p.name, p / ".lake/build/ir") for p in (project / ".lake/packages").iterdir()
                  if p.is_dir()]
        roots.append(("uavroutingcertification", a4 / ".lake/build/ir"))
        roots.append(("supplemental", scratch / "supplemental"))
        for package, root in roots:
            if root.exists():
                for c in root.rglob("*.c"):
                    mod = ".".join(c.relative_to(root).with_suffix("").parts)
                    # Package identities are embedded in generated C, including
                    # the independently named Package A build. Read actual exports
                    # rather than guessing identities from directory/package names.
                    with c.open("rb") as handle:
                        handle.seek(max(0, c.stat().st_size - 262144))
                        tail = handle.read().decode("utf-8", errors="replace")
                    exports = re.findall(r"LEAN_EXPORT lean_object\* (?:runtime_|meta_)?initialize_([A-Za-z0-9_]+)\s*\(", tail)
                    if not exports:
                        exports = re.findall(r"LEAN_EXPORT lean_object\* (?:runtime_|meta_)?initialize_([A-Za-z0-9_]+)\s*\(", c.read_text(encoding="utf-8", errors="replace"))
                    for symbol in exports:
                        self.index.setdefault(symbol, c)
                    self.modules.setdefault(mod, c)
        self.generated = set()
        self.graph = {}

    def require_module(self, name):
        if name not in self.modules:
            raise RuntimeError(f"missing generated C for {name}; populate pinned artifacts with "
                               f"lake build +{name}:c (default Lake targets may omit it)")
        return self.modules[name]

    def generate_custom(self, mod):
        if mod in self.generated:
            return
        src = HERE / (mod + ".lean")
        if not src.exists():
            return
        for dep in re.findall(r"^import\s+([\w.]+)", src.read_text(encoding="utf-8"), re.M):
            self.generate_custom(dep)
        out = self.cdir / (mod + ".c")
        olean_out = self.oleandir / (mod + ".olean")
        # Includes dependency olean timestamps: an interface/code change must rebuild C.
        imports = re.findall(r"^import\s+([\w.]+)", src.read_text(encoding="utf-8"), re.M)
        input_hashes = {"leanSource": digest(src), "importOleans": {},
                        "codegenRoot": str(HERE), "flags": ["-R", str(HERE), "-o", str(olean_out), "-c"]}
        for dep in imports:
            for root in self.env["LEAN_PATH"].split(os.pathsep):
                olean = Path(root).joinpath(*dep.split(".")).with_suffix(".olean")
                if olean.exists():
                    input_hashes["importOleans"][dep] = digest(olean)
                    break
        provenance = out.with_suffix(".provenance.json")
        previous = json.loads(provenance.read_text(encoding="utf-8")) if provenance.exists() else {}
        changed_inputs = previous.get("inputs") != input_hashes
        changed_outputs = (not out.exists() or not olean_out.exists() or
            previous.get("generatedCSHA256") != digest(out) or
            previous.get("generatedOleanSHA256") != digest(olean_out))
        newest = max([src.stat().st_mtime] + [(HERE / (d + ".olean")).stat().st_mtime
                     for d in imports if (HERE / (d + ".olean")).exists()])
        if changed_outputs or out.stat().st_mtime < newest or changed_inputs:
            print(f"generate C: {mod}", flush=True)
            log = command([self.lean, "-R", HERE, "-o", olean_out, "-c", out, src], self.project, self.env)
            (self.scratch / (mod + ".compile.log")).write_text(log, encoding="utf-8")
        header = out.read_text(encoding="utf-8", errors="replace").splitlines()[:3]
        if "// Module: " + mod not in header:
            raise RuntimeError(f"generated C module name does not match import name {mod}: {header}")
        write_json(provenance, {"inputs": input_hashes, "generatedCSHA256": digest(out),
                                "generatedOleanSHA256": digest(olean_out)})
        self.index[mod.replace("_", "__").replace(".", "_").replace("'", "_x27")] = out
        self.modules[mod] = out
        self.generated.add(mod)

    def closure(self, entry):
        pending, seen = [entry], set()
        # Runtime, metaprogram and ordinary initializers all matter. Core libraries
        # are supplied by leanc; every external initializer must resolve to a C file.
        pattern = re.compile(r"\b(?:runtime_|meta_)?initialize_([A-Za-z0-9_]+)\s*\(")
        while pending:
            c = pending.pop()
            if c in seen:
                continue
            seen.add(c)
            if str(c) in self.graph:
                pending.extend(Path(p) for p in self.graph[str(c)])
                continue
            deps = []
            for symbol in set(pattern.findall(c.read_text(encoding="utf-8", errors="replace"))):
                target = self.index.get(symbol)
                if target is not None:
                    if target != c:
                        deps.append(target)
                        pending.append(target)
                elif symbol.split("_", 1)[0] not in {"Init", "Std", "Lean", "Lake", "LeanIR"}:
                    raise RuntimeError(f"unresolved initializer {symbol} in {c}. "
                        "Rebuild the original module using pinned lean -R ORIGINAL_ROOT -c "
                        "SCRATCH/supplemental/MODULE.c ORIGINAL_SOURCE (without rewriting C symbols); "
                        "then rerun. Supplemental C is indexed by its actual initializer exports.")
            self.graph[str(c)] = [str(p) for p in sorted(set(deps))]
        return sorted(seen)

    def compile_one(self, c):
        fingerprint = hashlib.sha256((str(self.prefix) + "\n-O3\n" + digest(c)).encode()).hexdigest()
        obj = self.odir / (fingerprint + ".o")
        if not obj.exists():
            temporary = self.odir / (fingerprint + "." + uuid.uuid4().hex + ".pending.o")
            log = command([self.leanc, "-O3", "-c", c, "-o", temporary], self.project, self.env)
            temporary.replace(obj)
            if log.strip():
                (self.odir / (fingerprint + ".log")).write_text(log, encoding="utf-8")
        return obj

    def build(self, dependency_only=False):
        if dependency_only:
            # Start rebuilding existing runtime dependencies while new Lean proofs compile.
            entries = [self.require_module(name) for name in [
                "LeanCompletion.UAV.TreeBudgetCertificate", "Mathlib.Data.Sym.Card",
                "LeanCompletion.UAV.TreeBudgetBranchExamples", "LeanCompletion.UAV.TreeBudgetSparseVerifier"]]
        else:
            self.generate_custom("TreeBudgetC4PairedBench")
            entries = [self.modules["TreeBudgetC4PairedBench"]]
        files = sorted(set(c for entry in entries for c in self.closure(entry)))
        print(f"native closure: {len(files)} unchanged C modules, {self.workers} compiler workers", flush=True)
        write_json(self.scratch / "native-dependency-graph.json", self.graph)
        objects = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.workers) as pool:
            tasks = {pool.submit(self.compile_one, c): c for c in files}
            for i, future in enumerate(concurrent.futures.as_completed(tasks), 1):
                objects.append(future.result())
                if i % 100 == 0 or i == len(files):
                    print(f"native objects: {i}/{len(files)}", flush=True)
        if dependency_only:
            return None
        exe = self.scratch / "c4-round18.exe"
        rsp = self.scratch / "link.rsp"
        rsp.write_text("\n".join('"' + str(p).replace("\\", "/") + '"' for p in sorted(objects)), encoding="utf-8")
        command([self.leanc, "-O3", "@" + str(rsp), "-o", exe], self.project, self.env)
        write_json(self.scratch / "native-build.json", {
            "lean": command([self.lean, "--version"], self.project, self.env).strip(),
            "leanExecutableSHA256": digest(self.lean),
            "leanc": str(self.leanc), "compilerFlags": ["-O3"], "moduleCount": len(files),
            "compilerVersion": command([self.leanc, "--version"], self.project, self.env).strip(),
            "generatedCUnmodified": True, "exeSHA256": digest(exe),
            "leanSourceSHA256": {p.name: digest(p) for p in HERE.glob("*.lean")},
            "sources": {str(c): digest(c) for c in files},
            "supplementalProvenance": {p.name: json.loads(p.read_text(encoding="utf-8"))
                for p in (self.scratch / "supplemental").glob("*.json")},
        })
        return exe


class PROCESS_MEMORY_COUNTERS(ctypes.Structure):
    _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD)] + [
        (name, ctypes.c_size_t) for name in ["PeakWorkingSetSize", "WorkingSetSize",
        "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
        "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage"]]


def run_native(exe, args, timeout, peak=False, env=None):
    p = subprocess.Popen([str(exe), *map(str, args)], stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, env=env,
                         creationflags=subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0)
    try:
        out, err = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.kill()
        p.communicate()
        raise
    if p.returncode:
        raise RuntimeError(f"native failed {args}: {err.decode(errors='replace')}")
    data = json.loads(out.decode("utf-8"))
    if peak:
        if os.name != "nt":
            raise RuntimeError("PeakWorkingSetSize experiment requires native Windows")
        pmc = PROCESS_MEMORY_COUNTERS()
        pmc.cb = ctypes.sizeof(pmc)
        psapi = ctypes.WinDLL("psapi", use_last_error=True)
        get = psapi.GetProcessMemoryInfo
        get.argtypes = [wintypes.HANDLE, ctypes.POINTER(PROCESS_MEMORY_COUNTERS), wintypes.DWORD]
        get.restype = wintypes.BOOL
        # CPython retains its process handle after wait; Windows retains accounting
        # until that handle is closed, including very short-lived noop processes.
        if not get(wintypes.HANDLE(int(p._handle)), ctypes.byref(pmc), pmc.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        data["PeakWorkingSetSize"] = int(pmc.PeakWorkingSetSize)
    return data


def oracle_check(name, actual):
    assert actual["case"] == name
    assert actual["resultShapeChecked"] is True
    spec = importlib.util.spec_from_file_location("c4_oracle", HERE / "check_package_c_oracle.py")
    oracle = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = oracle
    spec.loader.exec_module(oracle)
    root, parents, H, fees, m = CASES[name]
    R = oracle.RootedTree(len(parents), root, parents)
    mapping = {"rootDirectCalls": "root_direct", "rootSourcedCalls": "root_sourced",
               "nodeDirectCalls": "node_direct", "nodeSourcedCalls": "node_sourced",
               "seedsRaw": "seeds_raw", "seedsUnique": "seeds_unique", "pairCalls": "pair_calls",
               "tableCalls": "table_calls", "tableBranches": "table_branches",
               "rowEnumStarts": "row_enum_starts", "rowCalls": "row_calls", "rowBranches": "row_branches",
               "tablesEmitted": "tables_emitted", "rawA": "raw_a", "pairUniqueB": "pair_unique_b",
               "prefixUniqueD": "prefix_unique_d", "canonComps": "canon_comps", "dedupProbes": "dedup_probes",
               "replayRawSegments": "replay_raw_segs"}
    for mode, fn in [("two", oracle.solve_orbit_opt_cert_counted),
                     ("one", oracle.solve_orbit_opt_cert_single_pass_counted)]:
        observations = {"created": 0, "entries": 0, "nodes": 0, "depth": 0}
        original_sourced = oracle.orbit_table_sourced_counted
        def observe_sourced(*call_args):
            st = call_args[-1]
            before = st.seeds_raw + st.raw_a
            observations["depth"] += 1
            table = original_sourced(*call_args)
            observations["depth"] -= 1
            observations["entries"] += len(table)
            observations["nodes"] += sum(oracle.source_unfolded_nodes(sh[1]) for sh in table)
            if observations["depth"] == 0:
                observations["created"] += st.seeds_raw + st.raw_a - before
            return table
        oracle.orbit_table_sourced_counted = observe_sourced
        reg, cert, stats = fn(R, H, list(map(Fraction, fees)), m)
        oracle.orbit_table_sourced_counted = original_sourced
        assert actual["result"]["region"]["kind"] == reg.kind, (name, mode, "region")
        if reg.kind == "lower":
            assert Fraction(actual["result"]["region"]["q"]) == reg.q
        expected_cert = None if cert is None else [[list(p), k] for p, k in cert]
        assert actual["result"]["certificate"] == expected_cert, (name, mode, "certificate")
        expected_check = None if cert is None else True
        assert actual["checkCertificate"] is expected_check
        assert actual["packageAVerify"] is expected_check
        assert actual[mode]["certRows"] == (0 if cert is None else len(cert))
        for key, attr in mapping.items():
            assert actual[mode][key] == getattr(stats, attr), (name, mode, key, actual[mode][key], getattr(stats, attr))
        for key, counter in [("sourcedNodesCreated", "created"),
                             ("summedSourcedEntriesAtReturn", "entries"),
                             ("summedUnfoldedSourceNodesAtReturn", "nodes")]:
            assert actual[mode][key] == observations[counter], (name, mode, key)
        seeds, joins = stats.replay_seeds, stats.replay_joins
        selected = {
            "selectedSeedCount": len(seeds), "selectedJoinCount": len(joins),
            "selectedSeedEntries": sum(s.d_s for s in seeds),
            "selectedPosCells": sum(j.z_j for j in joins),
            "selectedPosAxes": sum(j.a_j + j.b_j for j in joins),
            "selectedDepthSeedEntries": sum(s.delta_s * s.d_s for s in seeds),
            "selectedDepthCells": sum((j.delta_j + 1) * j.z_j for j in joins),
            "selectedDepthAxes": sum((j.delta_j + 1) * (j.a_j + j.b_j) for j in joins),
        }
        for key, expected in selected.items():
            assert actual[mode][key] == expected, (name, mode, key, actual[mode][key], expected)
        if cert is not None:
            oracle.assert_replay_forest_laws(R, m, cert, stats)


def summary(values):
    q1, _, q3 = statistics.quantiles(values, n=4, method="inclusive") if len(values) > 1 else [values[0]] * 3
    return {"median": statistics.median(values), "q1": q1, "q3": q3, "iqr": q3 - q1}


def experiment(exe, args):
    rng = random.Random(args.seed)
    run_file = args.scratch / ("measurement-" + time.strftime("%Y%m%dT%H%M%SZ", time.gmtime()) + f"-{os.getpid()}.json")
    report = {"metadata": {"platform": platform.platform(), "processor": platform.processor(),
        "sourceDirectory": str(HERE), "projectRoot": str(args.project),
        "python": sys.version, "logicalCPUCount": os.cpu_count(), "seed": args.seed,
        "pairs": args.pairs, "innerReps": args.inner_reps, "exeSHA256": digest(exe),
        "sourceSHA256": {p.name: digest(p) for p in HERE.glob("*.lean")},
        "experimentSourceSHA256": {p: digest(HERE / p) for p in [
            "run_c4_round18_bench.py", "check_package_c_oracle.py"]},
        "algorithmBaseline": "777c0fd99e2c7449d860a5620effe886e672a1fd",
        "mathlibManifestSHA256": digest(args.project / "lake-manifest.json"),
        "pairedDeltaDefinition": "one-opt minus two-opt", "memoryUnit": "bytes",
        "quartileMethod": "inclusive linear interpolation",
        "processCreationFlags": "CREATE_NO_WINDOW" if os.name == "nt" else "default",
        "timingUnit": "ns per solve", "timeUTC": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())},
        "noop": [], "cases": {}}
    report["metadata"]["sampleDefinition"] = "Each process reports an innerReps mean; summarize the randomized matched process pairs by median and inclusive IQR."
    report["metadata"]["materializationScope"] = "solvePlusMaterializeCertNs includes ordered certificate materialization, JSON construction, UTF-8 serialization and the output forcing IO.Ref."
    build_manifest = args.scratch / "native-build.json"
    if not build_manifest.exists():
        raise RuntimeError("native-build.json is required; build before measuring")
    runtime_env = os.environ.copy()
    if build_manifest.exists():
        build = json.loads(build_manifest.read_text(encoding="utf-8"))
        if build["exeSHA256"] != digest(exe):
            raise RuntimeError("executable differs from native-build.json; rebuild before measuring")
        if build["leanSourceSHA256"] != report["metadata"]["sourceSHA256"]:
            raise RuntimeError("Lean sources changed since native build; rebuild before measuring")
        report["metadata"]["nativeBuild"] = {k: v for k, v in build.items() if k != "sources"}
        toolchain_bin = str(Path(build["leanc"]).parent)
        runtime_env["PATH"] = toolchain_bin + os.pathsep + runtime_env.get("PATH", "")
        report["metadata"]["runtimeToolchainBin"] = toolchain_bin
        report["metadata"]["runtimePathSHA256"] = hashlib.sha256(runtime_env["PATH"].encode()).hexdigest()
    manifest = json.loads((args.project / "lake-manifest.json").read_text(encoding="utf-8"))
    report["metadata"]["dependencyPins"] = [{k: p.get(k) for k in ["name", "url", "rev"]}
                                            for p in manifest.get("packages", [])]
    if os.name == "nt":
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE,
                            r"HARDWARE\DESCRIPTION\System\CentralProcessor\0") as key:
            report["metadata"]["cpuModel"] = winreg.QueryValueEx(key, "ProcessorNameString")[0].strip()
    for _ in range(args.pairs):
        report["noop"].append(run_native(exe, ["noop"], args.timeout, peak=True, env=runtime_env)["PeakWorkingSetSize"])
    report["noopSummary"] = summary(report["noop"])
    for name in args.cases:
        stats = run_native(exe, ["stats", name], args.timeout, env=runtime_env)
        oracle_check(name, stats)
        row = {"stats": stats, "oracleMatch": True, "timingPairs": [], "memoryPairs": []}
        for _ in range(args.pairs):
            order = ["two-opt", "one-opt"]
            rng.shuffle(order)
            pair = {"order": order}
            for mode in order:
                pair[mode] = run_native(exe, [mode, name, args.inner_reps], args.timeout, env=runtime_env)
            assert pair["two-opt"]["checksum"] == pair["one-opt"]["checksum"]
            row["timingPairs"].append(pair)
        # Distinct cold processes, one solver invocation per process; no counters.
        for _ in range(args.pairs):
            order = ["two-opt", "one-opt"]
            rng.shuffle(order)
            pair = {"order": order}
            for mode in order:
                pair[mode] = run_native(exe, [mode, name, 1], args.timeout, peak=True, env=runtime_env)
            assert pair["two-opt"]["checksum"] == pair["one-opt"]["checksum"]
            row["memoryPairs"].append(pair)
        row["summary"] = {}
        for field, collection, divisor in [("solveNs", "timingPairs", args.inner_reps),
                ("solvePlusMaterializeCertNs", "timingPairs", args.inner_reps),
                ("PeakWorkingSetSize", "memoryPairs", 1)]:
            samples = {mode: [p[mode][field] / divisor for p in row[collection]]
                       for mode in ["two-opt", "one-opt"]}
            row["summary"][field] = {mode: summary(v) for mode, v in samples.items()}
            row["summary"][field]["pairedDelta"] = summary([a-b for a, b in zip(samples["one-opt"], samples["two-opt"])])
        report["cases"][name] = row
        write_json(run_file, report)
        write_json(args.scratch / "paired-results.json", report)
        print(f"measured {name}: {json.dumps(row['summary'])}", flush=True)
    print(f"results: {args.scratch / 'paired-results.json'}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=DEFAULT_PROJECT)
    parser.add_argument("--scratch", type=Path, default=Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / "brain/c4-round18/scratch")
    parser.add_argument("--workers", type=int, default=min(8, max(1, (os.cpu_count() or 2) // 2)))
    parser.add_argument("--build-only", action="store_true")
    parser.add_argument("--dependencies-only", action="store_true")
    parser.add_argument("--skip-build", action="store_true")
    parser.add_argument("--pairs", type=int, default=15)
    parser.add_argument("--inner-reps", type=int, default=5)
    parser.add_argument("--seed", type=int, default=20261129)
    parser.add_argument("--timeout", type=int, default=300)
    parser.add_argument("--cases", nargs="+", choices=list(CASES), default=list(CASES))
    args = parser.parse_args()
    if args.pairs < 1 or args.inner_reps < 1 or args.workers < 1:
        parser.error("pairs, inner-reps and workers must be positive")
    args.project, args.scratch = args.project.resolve(), args.scratch.resolve()
    args.scratch.mkdir(parents=True, exist_ok=True)
    exe = args.scratch / "c4-round18.exe" if args.skip_build else NativeBuild(args.project, args.scratch, args.workers).build(args.dependencies_only)
    if not args.build_only and not args.dependencies_only:
        experiment(exe, args)


if __name__ == "__main__":
    main()
