# Local verification notes

The combined v2.1.0 revision was checked on Windows. The main evidence is the fresh [build transcript](full-build.log) and [machine-readable report](build.json). Files under [previous](previous/) are historical evidence from earlier versions.

| Check | Observed result |
|---|---|
| Lean build from an empty project directory | 95 modules, 121 axiom reports, 512.438 seconds |
| Largest sampled resident set for one Lean process | 1,866,002,432 bytes, while compiling RandicStatementAudit |
| New Gram corruption controls | Lean accepted the theorem that all seven modified inputs fail |
| CSV generator | Identical SHA-256 to the archived 461-row certificate |
| Python audit | 95 starting boxes, 10,632 exact inertia calculations |
| C# verifier | 461 records, 278 terminal boxes, 149 with unbounded intervals, both root-count methods passed 10,632 queries |
| Sturm and block-congruence cross-check | Both methods passed all 10,632 queries |
| Supplementary regression suite | Rejected 12 CSV corruptions and confirmed C# benchmark enclosures at orders 6, 8 and 10 |
| Small connected graphs | All 27,476 labeled graphs of orders 1 through 6 agreed with the predicted maximizers within numerical tolerance |

The local launcher was refined during compilation to check the full name of the local charge theorem, `Randic.Global.Site.charge_bound`. The final launcher audit was replayed on the complete transcript and matched the JSON axiom sets. The Lean sources, frozen input manifest and claim list were unchanged throughout compilation.

The historical root-bracket calculation and the Gram proof use different witnesses. The root checks help detect numerical and implementation errors. They do not replace the formal proof of coverage. The small-graph enumeration uses floating point and is diagnostic only.

## Trust boundary

Lean verifies a formal proposition with the axioms listed in the report. Native evaluation relies on Lean's compiler and runtime. The checkout checks identify dependency sources but do not authenticate prebuilt objects. The Python tests check input integrity and report handling. They do not implement a second kernel.

This is a local project audit. No hosted runner has been triggered and no outside referee has signed off. See [reproduction instructions](../LEAN.md) and the [statement audit](../docs/STATEMENT-AUDIT.md).
