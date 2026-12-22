"""Recompile all modules in an empty directory with Lean 4.19.0.

Python is only a launcher. Lean evaluates all certificate tests.
Run python -I check.py with the local Windows installation or
python -I check.py --mathlib PATH --lean PATH in another environment.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import argparse
import graphlib
import sys
sys.stdout.reconfigure(encoding='utf8')
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

base = Path(__file__).resolve().parent
default = Path(os.environ.get("LOCALAPPDATA", ".")) / "WilsonLean419"
parser = argparse.ArgumentParser()
parser.add_argument("--mathlib", type=Path, default=default / "mathlib")
parser.add_argument("--lean", type=Path, default=default / "lean-4.19.0-windows/bin/lean.exe")
parser.add_argument("--jobs", type=int, default=3)
args = parser.parse_args()
ml = args.mathlib.resolve()
lean = args.lean.resolve()
csvHash = "c408d4a5924d7400b5699a5afcb7c2a8eab67ad43adbf2ba694f6ba0728fb024"

def check(test,msg):
    if not test:
        raise SystemExit(msg)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

check(lean.is_file(), "Pass --lean with a path to the Lean 4.19.0 executable.")
check((ml / ".lake/build/lib/lean/Mathlib").is_dir(), "Missing compiled Mathlib modules.")
check(digest(base / "cases.csv")==csvHash, "Wrong cases.csv hash.")
env = os.environ.copy()
env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")
version = subprocess.check_output([str(lean),"--version"],env=env,text=True).strip()
check("version 4.19.0," in version, version)
print(version,flush=True)
print("Certificate SHA256",csvHash,flush=True)
for name,expected_hash in [
    ("RandicTarget.lean","63ed14fb5a9a4c60748de8db212db0011e6c666ce4ed930d1f2dd55b8c5b2204"),
    ("gram.txt","7a0a264e6c80b10af174eae144a5720e75fa4b826baa72d3e94790f1d9679e2c"),
    ("extensions.txt","ccbb378e67ab2412d894f434fb6acfa9f369b2e616f48dc0ce2863198f0e15c0")]:
    check(digest(base/name)==expected_hash,"Unexpected bytes in "+name)
    print(name,expected_hash,flush=True)

with tempfile.TemporaryDirectory(prefix="RandicLean-") as tmp:
    work = Path(tmp)
    for f in [*base.glob("Randic*.lean"),base / "cases.csv",base / "gram.txt",base / "extensions.txt"]:
        shutil.copyfile(f,work/f.name)
    deps = [d / ".lake/build/lib/lean" for d in sorted((ml / ".lake/packages").iterdir()) if d.is_dir()]
    env["LEAN_PATH"] = os.pathsep.join(map(str,[work,ml / ".lake/build/lib/lean",*deps]))
    def compile_module(name):
        result = subprocess.run([str(lean),"-DwarningAsError=true","-o",name+".olean","./"+name+".lean"],
                                cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                                encoding="utf-8",errors="replace")
        check(result.returncode==0 and (work/(name+".olean")).is_file(),result.stdout)
        check("sorryAx" not in result.stdout, result.stdout)
        print("Accepted",name,digest(work/(name+".lean")),flush=True)
        return result.stdout
    deps = {p.stem:re.findall(r"^import (Randic\w+)", p.read_text(encoding="utf8"),re.M)
            for p in work.glob("Randic*.lean") if p.stem!="RandicCheck"}
    order = graphlib.TopologicalSorter(deps)
    order.prepare()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        pending = {}
        while order.is_active():
            for name in order.get_ready():
                pending[pool.submit(compile_module,name)] = name
            completed,_ = wait(pending,return_when=FIRST_COMPLETED)
            for job in completed:
                job.result()
                order.done(pending.pop(job))

    final = compile_module("RandicCheck")
    claims = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", final)
    expected = re.findall(r"^#print axioms (\S+)",(work/"RandicCheck.lean").read_text(encoding="utf8"),re.M)
    check(len(expected)==len(set(expected)) and [c for c,_ in claims]==expected, final)
    native = []
    for name,ax in claims:
        used = set(ax.split(", "))
        check(used <= {"propext","Classical.choice","Quot.sound","Lean.ofReduceBool"},name+ax)
        if "Lean.ofReduceBool" in used:
            native.append(name)
    check(len([n for n in expected if n.startswith(("RandicAnalytic.","RandicRefExtended."))])==34,"original list changed")
    print(final.strip())
    print("Checked",len(expected),"axiom reports. Compiler-trusting results:",", ".join(native))
    check("Randic.maximal_randic" in expected,"Missing final theorem report")
    print("Verified Randic.maximal_randic : Randic.MaximalRandic")

