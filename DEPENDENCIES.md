# Dependencies

Lean is fixed to `leanprover/lean4:v4.35.0`, compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib is fixed to `56a005855ea17e0b0958f73ec801ae140b0a1679`. The full public dependency revisions are in `verification/source.json`.

## Bundled source

- `vendor/leanISDE` contains the leanISDE mathematical library.
- `vendor/cauchyMoments` contains the cauchyMoments mathematical library.
- `vendor/huaPickrellDiffusions` contains the huaPickrellDiffusions mathematical library.
- `vendor/leanInterlacingDiffusions` contains the leanInterlacingDiffusions mathematical library.
- `vendor/lean-orbital-beta` contains the lean-orbital-beta mathematical library.
- `vendor/matrixBougerol` contains the matrixBougerol mathematical library.
- `vendor/laguerrePilot` contains the laguerrePilot mathematical library.

The Orbital Beta compatibility package is resolved at `vendor/lean-orbital-beta/compat/random-entire`, including `upstream/OV`. All eight companion package identities use local Lake paths. Content identifiers are in `verification/source.json`. All nested configurations use the same resolved companion source and public revisions as the root graph. Their original nested requests sometimes differed from that resolved graph.

All mathematical files in the configured library roots are included. No companion repository access or prebuilt companion artifacts are required. Public packages are fetched as full checkouts, including required non-Lean inputs. [Retained notices](THIRD_PARTY_NOTICES.md).
