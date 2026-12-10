# Mathematical corrections and scope

The comparison concerns arXiv:2005.13961v2.

| Identifier and source | Printed issue | Formulation and justification | Implementation and effect |
| --- | --- | --- | --- |
| C01, Definition 1.1, p. 3 | The prefactor $1/(2\pi)$ with the displayed $P,Q$ gives half the limiting kernel. | Use $1/\pi$. Gamma duplication yields the Bessel coefficient $1/2$, matching Qiu (58). At $s=0$ the limiting diagonal is $1/(\pi x^2)$. | `huaPickrellKernel` and `huaPickrellKernel_eq_qiu`. Every infinite-law statement uses this kernel. Proposition 2.7 is unaffected. |
| C02, Proposition 1.4, p. 4, (5) | If zero belongs to $\mathbb N$, the sum is empty at $h=0$ while the moment is 1. | Require positive integer $h$. The zero moment follows separately from probability normalization. | `Proposition1_4` and `proposition1_4` use $h>0$. |
| C03, Lemma 2.12, p. 17 | Conditional variance integrability does not imply a finite uncentered $p$-moment. Conditionally deterministic $Y_i=m$ can have variance zero and infinite $p$-moment. | Add first-sample $p$-moment integrability for the finite-moment conclusion. The centered estimate remains valid. | `centeredAverage_rpow_le` and `conditional_absRpow_moment_transfer`. The Pearson marginal discharges the extra premise in Theorem 1.2. The generic full lemma remains partially formalised. |
| C04, proof of Lemma 2.14, pp. 21–23 | The trace bound applies to the two-sided exterior compression. | Use the positive trace-class compression and the Hilbert–Schmidt estimate on the one-sided cut. Tail trace below 1 supplies the inverse. | `exists_huaPickrell_cutProjection` and the conditional factorial-law construction. This alternative operator proof gives the same strict nontriviality. |
| C05, (28) and footnote 15, p. 27 | One finite coefficient lacks the subscript on $\Xi$. | Use $4s^2+4\Xi_N^{(s)}+t^2/N^2$. Basor et al. (3-88), (4-31)–(4-32) give this rescaling. | `scaledSigmaPainleveV_of_basorCenteredSigmaV`. The finite equation remains an explicit premise in the Proposition 1.6 implication. |

Lemma 2.13 uses $|x|^{2h}$ on the two-sided exterior, making explicit the nonnegative real-power convention of its proof. The Proposition 1.6 target states ambient $C^2$ at points of the closed interval. Reality and positivity of the characteristic function justify its real logarithm.

## Formalised scope limits

The Proposition 2.5 proof requires $s>-1/2$, while the printed inequalities also allow $-1<s\le-1/2$. The shifted Laguerre identification and centered finite Painlevé V equation for the actual determinant remain open. Corollaries 1.5 and 1.8 are absent. The jet convergence around (27) is checked for integers $s\ge2$, while the standalone printed paragraph allows real $s>1$. These coverage limits do not add a finite-equation premise to Theorem 1.2.
