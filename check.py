"""Verify the frozen v2.1.0 inputs, then rebuild in an empty directory."""
import argparse
import graphlib
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone

try:
    import psutil
except ImportError:
    psutil = None

ROOT = Path(__file__).resolve().parent
PIN = 'c44e0c8ee63ca166450922a373c7409c5d26b00b'
DEFAULT = Path(os.environ.get("LOCALAPPDATA", ".")) / "WilsonLean419"
TARGET = "Randic.maximal_randic : Randic.MaximalRandic"
sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def git(folder, *args):
    return subprocess.check_output(["git", "-C", str(folder), *args], text=True).strip()


def checkout(folder, rev):
    require(git(folder, "rev-parse", "HEAD") == rev, f"Wrong revision in {folder}")
    require(not git(folder, "status", "--porcelain", "--untracked-files=normal"),
            f"Modified checkout: {folder}")
    return folder / ".lake/build/lib/lean"


def inputs(root):
    pins = json.loads((root / "verification/inputs.json").read_text())
    files = [*root.glob("Proof/**/*.lean"), *root.glob("certificates/*"),
             root / "verification/claims.txt", root / "lean-toolchain",
             root / "lakefile.toml", root / "lake-manifest.json"]
    actual = {p.relative_to(root).as_posix(): sha(p) for p in files}
    require(pins == actual, "Input mismatch: " + str(sorted(
        k for k in pins.keys() | actual.keys() if pins.get(k) != actual.get(k))))
    require(sum(n.endswith(".lean") for n in pins) == 95, "Unexpected module count")
    return pins


def audit(output, expected):
    require(TARGET in output.splitlines(), "Wrong theorem type")
    claims = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    require(len(expected) == len(set(expected)) == 121 and
            [n for n, _ in claims] == expected, "Missing, duplicated or reordered report")
    results = {n: ax.split(", ") for n, ax in claims}
    standard = {"propext", "Classical.choice", "Quot.sound"}
    for name, deps in results.items():
        require(set(deps) <= standard | {"Lean.ofReduceBool"}, name + str(deps))
        if name in ("Randic.Global.graph_deficit", "Randic.Global.Site.charge_bound"):
            require(set(deps) <= standard, name + " uses native evaluation")
    require("Randic.maximal_randic" in results, "No final axiom report")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=DEFAULT / "mathlib")
    parser.add_argument("--lean", type=Path, default=DEFAULT / "lean-4.19.0-windows/bin/lean.exe")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    require(args.jobs >= 1, "Need at least one worker")
    start = time.monotonic()
    stamp = datetime.now(timezone.utc).isoformat()
    ml, lean = args.mathlib.resolve(), args.lean.resolve()
    pins = inputs(ROOT)
    lib = checkout(ml, PIN)
    require((lib / "Mathlib").is_dir(), "Missing compiled mathlib")
    manifest = json.loads((ml / "lake-manifest.json").read_text())
    revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
    paths = [checkout(ml / ".lake/packages" / n, r) for n, r in revisions.items()]
    env = os.environ.copy()
    env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    version = subprocess.check_output([str(lean), "--version"], env=env, text=True).strip()
    require("version 4.19.0," in version and "commit 6caaee842e94" in version, version)
    print(stamp, platform.platform(), "Python", platform.python_version(), "jobs", args.jobs)
    print(version)
    print("mathlib", PIN, "and", len(paths), "clean pinned dependencies")
    print("Input manifest SHA256", sha(ROOT / "verification/inputs.json"))
    if args.preflight:
        print("Preflight only. No proofs compiled.")
        return
    with tempfile.TemporaryDirectory(prefix="Randic-") as tmp:
        work = Path(tmp)
        src = work / "Proof"
        for name, digest in pins.items():
            dest = work / name
            dest.parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(ROOT / name, dest)
            require(sha(dest) == digest, "Copy differs: " + name)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [src, lib, *paths]))
        expected = (work / "verification/claims.txt").read_text().splitlines()
        deps = {p.stem: re.findall(r"^import (Randic\w+)", p.read_text(encoding="utf8"), re.M)
                for p in src.glob("*.lean")}
        require(all(set(v) <= deps.keys() for v in deps.values()), "Missing project import")
        require("RandicCheck" in deps, "Missing final module")
        metrics = {}

        def compile_one(name):
            then = time.monotonic()
            out = src / (name + ".olean")
            with tempfile.TemporaryFile() as log:
                proc = subprocess.Popen([str(lean), "-j2", "-DwarningAsError=true", "-o",
                                         out.name, "./" + name + ".lean"],
                                        cwd=src, env=env, stdout=log, stderr=subprocess.STDOUT)
                peak = 0
                if psutil:
                    try:
                        monitor = psutil.Process(proc.pid)
                        while proc.poll() is None:
                            peak = max(peak, monitor.memory_info().rss)
                            time.sleep(0.25)
                    except psutil.Error:
                        pass
                code = proc.wait()
                log.seek(0)
                output = log.read().decode("utf8", "replace")
            require(code == 0 and out.is_file() and "sorryAx" not in output,
                    f"Rejected {name}\n{output}")
            return output, {"seconds": round(time.monotonic() - then, 3),
                            "sampled_peak_rss_bytes": peak or None,
                            "sha256": sha(src / (name + ".lean"))}

        order = graphlib.TopologicalSorter(deps)
        order.prepare()
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            pending = {}
            while order.is_active():
                for name in order.get_ready():
                    pending[pool.submit(compile_one, name)] = name
                completed, _ = wait(pending, return_when=FIRST_COMPLETED)
                for job in completed:
                    name = pending.pop(job)
                    output, metrics[name] = job.result()
                    print("Accepted", name, metrics[name]["sha256"])
                    if name == "RandicCheck":
                        print(output.strip())
                        results = audit(output, expected)
                    order.done(name)
        require(set(metrics) == set(deps), "Incomplete build")
        require(inputs(ROOT) == pins, "Inputs changed during build")
        report = dict(start_utc=stamp, seconds=round(time.monotonic() - start, 3),
                      platform=platform.platform(), python=platform.python_version(),
                      jobs=args.jobs, lean=version, mathlib=PIN, dependencies=revisions,
                      inputs=pins, modules=metrics, axioms=results, verified=TARGET)
        if args.report:
            args.report.write_bytes((json.dumps(report, indent=2, sort_keys=True) + "\n").encode())
        print("Checked", len(metrics), "modules and", len(results), "axiom reports in",
              report["seconds"], "seconds")
        print("Verified", TARGET)


if __name__ == "__main__":
    main()
