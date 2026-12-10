# Verification report

## Historical checks

The source library preceding this package passed a clean build of all 100 owned modules on Lean 4.35.0, completing 5,820 Lake jobs including cached dependencies. The production audit reported 205 standard-only axiom closures. Comparator matched 15 expanded statements and their defining dependencies, permitted only `propext`, `Classical.choice` and `Quot.sound`, and obtained acceptance from Lean’s default kernel, Lean Paranoid and Lean4Lean. Lean4Lean checked 87,996 declarations in the solution closure.

The native Bubblewrap launcher failed. The successful arrangement compiled and exported both modules separately in offline rootless containers, then judged the exports in another container. The transcript preserves the warning for disabling the unavailable inner sandbox. The outer container remained active. A repeat produced identical exports and passed the default comparator. Its duplicate extended run was stopped after Lean Paranoid accepted, with exit 137 recorded.

## Relation to the package

Copied library and Comparator Lean source preserves executable tokens from fixed input revisions. The prior statements, defining expressions, configurations and resolved dependency versions were compared with the package. Companion dependencies now use bundled source paths. Lean and public package pins are fixed. Comments, source positions, manifests and verification entry points differ from the historical checkout.

The historical exports describe the original compiled environments. Their byte hashes do not certify a fresh compilation of this packaged snapshot. Suitable transcript copies are in `verification/evidence/`, with their hashes recorded in `verification/source.json`. Large NDJSON exports are represented by their original SHA-256 digests. No new proof exports or kernel runs were performed during packaging.

## Preparation checks

Source preservation, transitive source availability, public dependency pins, inventory and hashes, documentation links, shell and Python syntax, content review and consistency of claims with evidence were checked. Only designated Challenge theorem bodies have intentional placeholders. Verification scripts were inspected without invoking compilation or kernel stages.

A fresh Comparator verdict for the packaged snapshot has not been performed. The clean build below checks the bundled path arrangement. The partial Proposition 2.5, conditional Proposition 1.6 and other scope limits remain as recorded in `CORRESPONDENCE.md`.

## Clean checkout build, 10 December 2026

Tested source commit `376f2c46f69eac9068b5e73b0a275893fec45cc7` in a fresh isolated Linux x86_64 checkout using Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Python 3.12.14, two CPUs and `LEAN_NUM_THREADS=2`. All nine public package revisions were fetched exactly as pinned. Their existing public compilation caches were copied into the isolated checkout. No project or companion build artifacts were present before compilation. All required companion code came from the bundled `vendor/` source.

| Command | Exit status | Seconds |
| --- | --- | --- |
| `python3 -B verification/check.py` | 0 | 27.486 |
| `lake --no-ansi build` | 0 | 3542.15 |
| `lake --no-ansi build JointMoments +Solution` | 0 | 16.556 |
| `lake env lean verification/Check.lean` | 0 | 6.505 |

The default library build and the existing Solution target passed. The exact-type consumer in `verification/Check.lean` elaborated and printed fifteen transitive axiom closures, all contained in `propext`, `Classical.choice` and `Quot.sound`. Lean search paths resolved only within the fresh checkout and the fixed toolchain. These checks preserve the explicit hypotheses and scope qualifications of the statements.

The first source-check attempt on `e013fc9d64104e3e7e23cffa2895bca4074c394f` exited 1 because its documentation scan traversed downloaded dependency documentation. Commit `376f2c46f69eac9068b5e73b0a275893fec45cc7` restricts that scan to the recorded release payload. The corrected check passed. This script fix and its checksum update changed no Lean source, mathematics or dependency pin.

[Build record](verification/evidence/release-build.json) records commands, timings, dependency revisions, axiom outputs and log hashes. The associated `release-*.log` transcripts replace checkout and toolchain paths where present. Original transcripts are retained separately. The transcripts retain module-system and style warnings. This build covers the mathematical source and build configuration of the tested commit. Subsequent report and evidence additions do not change those build inputs.

No new Comparator run, independent proof export, Lean Paranoid run or Lean4Lean run was performed. The historical results above retain their original scope. Compilation does not establish correspondence with the paper beyond the existing statement contracts and mathematical audit.

[Source record](verification/source.json) · [Contracts](verification/statements.json)
