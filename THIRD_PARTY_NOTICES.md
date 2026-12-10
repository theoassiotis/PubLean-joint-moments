# Source notices and licensing

The formalisation and included companion libraries are distributed under Apache License 2.0. The standard text is in `LICENSE`. Existing copyright and licence headers in Lean source are retained. Some comments have been removed to restrict documentation to mathematical and reproducibility information. Executable tokens were compared with the source snapshot.

The log-Gamma series and factorial limits in `JointMoments/BarnesShift.lean` derive from the Cauchy Moments library. The complex Andréief argument in `JointMoments/FiniteCharacteristicHankel.lean` derives from the moments lattice library. The `OV` compatibility source provides the Hermitian spaces used by the boundary libraries.

External Mathlib, Batteries, Aesop, Qq, ImportGraph, ProofWidgets, LeanSearchClient and Plausible use Apache License 2.0. Lean uses Apache License 2.0 and includes additional notices for bundled components. Cli uses MIT, copyright 2021 mhuisi. Those public packages and the toolchain are obtained separately and retain their own licence files. Their exact versions are in `verification/source.json`.
