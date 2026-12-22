"""Read-only consistency check for an extracted archive. Does not run Lean."""
import importlib.util
import json
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("checker", root / "check.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)

lines = (root / "SHA256SUMS").read_text(encoding="utf8").splitlines()
paths = set()
for line in lines:
    h, name = line.split("  ", 1)
    f = (root / name).resolve()
    check.require(root in f.parents and name not in paths, "Invalid entry " + name)
    check.require(check.sha(f) == h, "Digest mismatch " + name)
    paths.add(name)

here = root / "verification"
report = json.loads((here / "build.json").read_text(encoding="utf8"))
log = (here / "full-build.log").read_text(encoding="utf8")
names = (here / "claims.txt").read_text().splitlines()
check.require(check.audit(log, names) == report["axioms"], "Axiom report mismatch")
pins = check.inputs(root)
check.require(report["inputs"] == pins and set(pins) <= paths, "Input mismatch")
check.require("Input manifest SHA256 " + check.sha(here / "inputs.json") in log,
              "Different input manifest")
entries = re.findall(r"^Accepted (\w+) ([a-f0-9]{64})$", log, re.M)
reported = {k: v["sha256"] for k, v in report["modules"].items()}
sources = {Path(k).stem: v for k, v in pins.items() if k.endswith(".lean")}
check.require(len(entries) == 95 and dict(entries) == reported == sources,
              "Source inventory mismatch")
check.require(report["verified"] == check.TARGET and
              log.strip().endswith("Verified " + check.TARGET), "Final result missing")
check.require(report["mathlib"] == check.PIN and check.PIN in log, "Wrong mathlib")
print(f"Matched {len(paths)} digests, {len(entries)} Lean modules and {len(names)} axiom reports.")
print("Evidence consistency only. Run check.py for fresh verification.")
