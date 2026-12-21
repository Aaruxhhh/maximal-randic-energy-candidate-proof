"""Recompile all modules in an empty directory with Lean 4.19.0.

Python is only a launcher. Lean evaluates all certificate tests.
Run python -I check.py with the local Windows installation or
python -I check.py --mathlib PATH --lean PATH in another environment.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse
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

groups = [
  ["RandicBoxes","RandicArithmetic","RandicReplay","RandicCertificate","RandicTests","RandicBounds"],
  ["RandicAnalytic","RandicReduction","RandicAnalyticExtended","RandicCommon","RandicForest"],
  ["RandicSpectral","RandicIntegral","RandicDeterminant","RandicTarget"]
]
with tempfile.TemporaryDirectory(prefix="RandicLean-") as tmp:
    work = Path(tmp)
    for f in [*base.glob("Randic*.lean"),base / "cases.csv"]:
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
    def build(names):
        for name in names:
            compile_module(name)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(build,groups))
        list(pool.map(compile_module, ["RandicBridge","RandicComplex"]))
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
    print("Open proposition: Randic.MaximalRandic. No end-to-end proof.")
