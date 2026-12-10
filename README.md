# Joint moments of characteristic polynomials of random unitary matrices

Lean formalisation of *On the joint moments of the characteristic polynomials of random unitary matrices* by Theodoros Assiotis, Jonathan P. Keating and Jon Warren, [arXiv:2005.13961v2](https://arxiv.org/abs/2005.13961v2).

The library proves Theorem 1.2 on its full parameter range with the kernel normalization described in [CORRECTIONS.md](CORRECTIONS.md). It constructs the Hua–Pickrell point law and proves strict positivity and the normalized joint-moment limit. It also proves Theorems 2.2 and 2.4, Propositions 1.4 and 2.7, and Lemmas 2.6, 2.13 and 2.14.

Proposition 2.5 is proved on the Hua–Pickrell probability range. Proposition 1.6 follows conditionally from the finite centered Painlevé V equation for the actual Cauchy Fourier determinant. Its finite equation, the additional strip of Proposition 2.5 and Corollaries 1.5 and 1.8 remain open.

## Build and check

Install the toolchain in `lean-toolchain` and use the pinned Lake manifest. Companion source is bundled under `vendor/`. Public packages are downloaded on first use.

```sh
lake build
python3 -B verification/check.py
bash scripts/verify.sh
```

The shell command builds the library and runs expanded statement and axiom consumers. Comparator verification is available separately.

```sh
bash scripts/verify-comparator.sh --native /path/to/new-results
```

[CORRESPONDENCE.md](CORRESPONDENCE.md) maps results and omissions. [VERIFICATION.md](VERIFICATION.md) gives reproduction commands. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) states the exact scope of recorded checks. [DEPENDENCIES.md](DEPENDENCIES.md) describes the source bundle and public pins.

The release is licensed under [Apache License 2.0](LICENSE). Applicable retained notices appear in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
