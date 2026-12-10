# Verification report

## Historical checks

The source library preceding this package passed a clean build of all 100 owned modules on Lean 4.35.0, completing 5,820 Lake jobs including cached dependencies. The production audit reported 205 standard-only axiom closures. Comparator matched 15 expanded statements and their defining dependencies, permitted only `propext`, `Classical.choice` and `Quot.sound`, and obtained acceptance from Lean’s default kernel, Lean Paranoid and Lean4Lean. Lean4Lean checked 87,996 declarations in the solution closure.

The native Bubblewrap launcher failed. The successful arrangement compiled and exported both modules separately in offline rootless containers, then judged the exports in another container. The transcript preserves the warning for disabling the unavailable inner sandbox. The outer container remained active. A repeat produced identical exports and passed the default comparator. Its duplicate extended run was stopped after Lean Paranoid accepted, with exit 137 recorded.

## Relation to the package

Copied library and Comparator Lean source preserves executable tokens from fixed input revisions. The prior statements, defining expressions, configurations and resolved dependency versions were compared with the package. Companion dependencies now use bundled source paths. Lean and public package pins are fixed. Comments, source positions, manifests and verification entry points differ from the historical checkout.

The historical exports describe the original compiled environments. Their byte hashes do not certify a fresh compilation of this packaged snapshot. Suitable transcript copies are in `verification/evidence/`, with their hashes recorded in `verification/source.json`. Large NDJSON exports are represented by their original SHA-256 digests. No new proof exports or kernel runs were performed during packaging.

## Preparation checks

Source preservation, transitive source availability, public dependency pins, inventory and hashes, documentation links, shell and Python syntax, content review and consistency of claims with evidence were checked. Only designated Challenge theorem bodies have intentional placeholders. Verification scripts were inspected without invoking compilation or kernel stages.

A clean build and fresh Comparator verdict for this packaged snapshot have not been performed. The local path arrangement requires that later build check. The partial Proposition 2.5, conditional Proposition 1.6 and other scope limits are recorded in `CORRESPONDENCE.md`.

[Source record](verification/source.json) · [Contracts](verification/statements.json)
