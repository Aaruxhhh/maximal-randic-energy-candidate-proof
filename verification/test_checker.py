"""Exercise verifier failure cases without changing a release input."""
import importlib.util
from pathlib import Path
import shutil
import tempfile
import unittest

base = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("checker", base / "check.py")
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class CheckVerifier(unittest.TestCase):
    def test_reports(self):
        names = (base / "verification/claims.txt").read_text().splitlines()
        rows = [checker.TARGET] + [f"'{n}' depends on axioms: [propext]" for n in names]
        output = "\n".join(rows)
        self.assertEqual(len(checker.audit(output, names)), 121)
        for bad in (output.replace(checker.TARGET, 'Randic.maximal_randic : True'),
                    output.replace('propext', 'sorryAx', 1),
                    output.replace('propext', 'otherAxiom', 1),
                    output.replace('Randic.Global.Site.charge_bound\' depends on axioms: [propext]',
                                   'Randic.Global.Site.charge_bound\' depends on axioms: [Lean.ofReduceBool]'),
                    "\n".join(rows[:-1]), output + "\n" + rows[-1]):
            with self.assertRaises(RuntimeError):
                checker.audit(bad, names)

    def test_frozen_files(self):
        pins = checker.inputs(base)
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            for name in [*pins, "verification/inputs.json"]:
                (work / name).parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(base / name, work / name)
            self.assertEqual(checker.inputs(work), pins)
            for name in ["Proof/RandicSpectral.lean", "Proof/RandicTarget.lean",
                         "Proof/RandicStatementAudit.lean", "Proof/RandicCheck.lean",
                         "verification/claims.txt", "certificates/gram.txt"]:
                f = work / name
                f.write_bytes(f.read_bytes() + b" ")
                with self.assertRaises(RuntimeError):
                    checker.inputs(work)
                shutil.copyfile(base / name, f)
            (work / "Proof/RandicCorollaries.lean").unlink()
            with self.assertRaises(RuntimeError):
                checker.inputs(work)


if __name__ == "__main__":
    unittest.main()
