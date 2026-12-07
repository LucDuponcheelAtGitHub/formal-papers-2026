# The Entropy Production Is Not Always Monotone for the Kac Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weinan Wang, *"The entropy production is not always monotone for the Kac equation"* (`arXiv:2609.06290v1`, 2026; source: `main0905.tex`).

## Overview

All declarations live in `namespace Papers.arxiv_2609_06290` and are re-exported from `Papers.arxiv_2609_06290`:

- `Papers.arxiv_2609_06290.Defs`: Kac post-collisional velocities $(v', v_*')$, uniform angular average $\langle \cdot \rangle_\theta$, gain operator $P$, collision operator $Q$, entropy production $D(f)$, time derivative $\dot{D}$, logarithmic functional $L_f$, and two-temperature Gaussian mixture $f_R = (1 - p)M_1 + p M_R$.
- `Papers.arxiv_2609_06290.Operators`: Measure-preserving collision rotation, $L^1(\mathbb{R})$ contraction bound $\|P(g, h)\|_{L^1} \le \|g\|_{L^1}\|h\|_{L^1}$, mild solutions `IsKacMildSolution`, Gaussian gain formula (`lem:gain`), weak formulation (`eq:weak`), entropy production nonnegativity (`eq:h-theorem`), and spatial dilation scaling laws.
- `Papers.arxiv_2609_06290.MeasureFlow`: Bilinear operator $\mathcal{B}$ on `RadonSignedMeasure (Set.Icc 1 R)`, contraction mild flow on $[0, h]$, global probability-measure solution $\mu_t$, positivity lower bound $\mu_t \ge e^{-t}\mu_0$, and $C^\infty$ total-variation regularity (`lem:flow`).
- `Papers.arxiv_2609_06290.KacFlow`: Global existence, Gronwall uniqueness among $L^1$ probability-density mild solutions, two-sided Gaussian bounds $p e^{-T_0} M_R \le f(t) \le \sqrt{R}\,M_R$, second-moment conservation $E_R = 1 - p + pR$, and Schwartz-space regularity (`lem:flow`).
- `Papers.arxiv_2609_06290.EntropyFlow`: $C^\infty$ smoothness and $\frac{\mathrm{d}}{\mathrm{d}t} H(f(t)) = D(f(t)) \ge 0$ on $[0, \infty)$, mild-solution invariance, and dilation invariance of $\dot{D}$.
- `Papers.arxiv_2609_06290.EntropyDerivative`: Time derivative of entropy production $\frac{\mathrm{d}}{\mathrm{d}t} D(f(t)) = -\int_{\mathbb{R}} Q^2 / f\,\mathrm{d}v + \int_{\mathbb{R}} Q L_f\,\mathrm{d}v$ (`lem:derivative`), $C^\infty$ regularity of $D(f(t))$, and evaluation at $t = 0$.
- `Papers.arxiv_2609_06290.GaussianReduction`: Temperature profile $T_R(\theta)$, angularly averaged Gaussian $G_R$, collision profile $A_R$, and uniform quadratic bound $\int_{\mathbb{R}} A_R^2 / f_R\,\mathrm{d}v \le C_p$ (`lem:quadratic`).
- `Papers.arxiv_2609_06290.LinearReduction`: Logarithmic decomposition $\log f_R$, second-stage gains $G_{2,R}^{(1)}, G_{2,R}^{(R)}$, $\Pi_R$, and the linear reduction identity $\int_{\mathbb{R}} A_R L_R\,\mathrm{d}v = \int_{\mathbb{R}} A_R \psi_R\,\mathrm{d}v - \int_{\mathbb{R}} \Pi_R \psi_R\,\mathrm{d}v$ (`lem:linear-reduction`).
- `Papers.arxiv_2609_06290.Asymptotics`: Logarithmic shift $c_R = \log(q\sqrt{R})$, $\Lambda_R = c_R - 1/2$, scalar estimate (`lem:scalar`), and vanishing remainder integrals (`lem:vanishing`).
- `Papers.arxiv_2609_06290.BoundedSignCascade`: Bounded $C^n([0, \infty))$ alternating-sign cascade (`lem:bounded`).
- `Papers.arxiv_2609_06290.MainResults`: Linear asymptotic (`prop:linear`), main counterexample asymptotic and refutation of McKean's conjecture (`thm:main`), unit-second-moment rescaled counterexamples, and higher-order entropy-derivative sign violations (`cor:higher`).

## Source Correspondence

| Source Label / Equation | Description | Lean Declaration(s) |
|---|---|---|
| `eq:kac`, `eq:rotation` | Kac equation, $P, Q$, rotation $(v', v_*')$ | `kacVel'`, `kacVelStar'`, `kacGain`, `kacCollision`, `IsKacMildSolution` |
| `eq:entropy`, `eq:conjecture` | Entropy $H(f)$, entropy production $D(f)$, McKean's conjecture | `InformationTheory.shannonDiffEntropy`, `kacEntropyProd`, `kacEntropyProdDeriv`, `not_mckean_entropyProd_monotone` |
| `eq:mixture` | Two-temperature Gaussian mixture $f_R = (1-p)M_1 + pM_R$ | `twoTempMixture`, `isProbabilityDensity_twoTempMixture`, `densitySecondMoment_twoTempMixture` |
| `thm:main`, `eq:main` | $\dot{D}(f_R) = \frac{1}{2}p(1-p)(1-2p)\log R + O_p(1)$, monotonicity signs, unit-second-moment scaling | `kacEntropyProdDeriv_asymptotic`, `kacEntropyProdDeriv_isBigO`, `kacEntropyProdDeriv_asymptotic_isKacMildSolution`, `kacEntropyProd_strictMonoOn_of_lt_half`, `kacEntropyProd_strictMonoOn_isKacMildSolution`, `kacEntropyProdDeriv_neg_eventually`, `exists_unitSecondMoment_counterexample`, `not_mckean_entropyProd_monotone_unitSecondMoment` |
| Section 1 scaling (L125–132) | Spatial dilation invariance of $Q, H, \dot{D}$ | `kacCollision_dilateDensity`, `InformationTheory.shannonDiffEntropy_dilateDensity`, `kacEntropyProdDeriv_dilateDensity` |
| `lem:gain`, `eq:gain` | Gaussian gain formula and even symmetry | `kacGain_isotropicGaussianPDF`, `kacGain_comm` |
| `lem:flow`, `eq:measure-ode`, `eq:flow-mixture`, `eq:flow-bounds` | Global unique Kac mild solution, measure representation, two-sided Gaussian bounds, $C^\infty$ entropy | `kacMeasureFlow_mild`, `kacFlow_isKacMildSolution`, `isKacMildSolution_unique`, `kacFlow_eq_integral`, `kacFlow_lower_bound_of_le`, `kacFlow_upper_bound`, `kacFlow_iteratedDerivWithin_time_le`, `shannonDiffEntropy_kacFlow_contDiffOn` |
| `eq:weak`, `eq:h-theorem` | Weak formulation and $H$-theorem $D(f) \ge 0$ | `integral_kacCollision_mul`, `kacEntropyProd_eq_symm`, `kacEntropyProd_nonneg`, `shannonDiffEntropy_kacFlow_hasDerivWithinAt` |
| `lem:derivative`, `eq:L`, `eq:derivative` | Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} D(f(t)) = -\int Q^2/f + \int Q L_f$ | `kacLOp`, `kacEntropyProd_kacFlow_hasDerivWithinAt`, `kacEntropyProdDeriv_kacFlow_zero` |
| `eq:G-A`, `eq:Q-A`, `eq:psi`, `eq:log-f`, `eq:L-psi` | $T_R$, $G_R$, $A_R$, $\psi_R$, and $\log f_R$ decomposition | `tempProfile`, `avgGaussian`, `collisionProfile`, `kacCollision_twoTempMixture`, `psiMix`, `log_twoTempMixture_eq`, `kacLOp_twoTempMixture_eq` |
| `lem:quadratic`, `eq:quadratic-bound`, `eq:gain-L2` | Uniform $L^2(1/f_R)$ bound $\int A_R^2 / f_R \le C_p$ | `integral_avgGaussian_sq_div_gaussian`, `quadratic_collisionProfile_bound` |
| `eq:second-gains`, `lem:linear-reduction`, `eq:Pi`, `eq:AL` | Second-stage gains and linear reduction identity | `secondGain1`, `secondGainR`, `piMix`, `piMix_eq`, `integral_collisionProfile_mul_kacLOp` |
| `lem:scalar`, `eq:cold-average`, `eq:scalar-bound` | Cold-Gaussian inner product and uniform upper bound | `tendsto_integral_gaussianOne_mul_psiMix_sub`, `integral_gaussian_mul_psiMix_bound` |
| `lem:vanishing`, `eq:vanishing` | Vanishing of $M_R, G_R, G_{2,R}^{(1)}, G_{2,R}^{(R)}$ integrals against $\psi_R$ | `tendsto_integral_gaussianR_mul_psiMix`, `tendsto_integral_avgGaussian_mul_psiMix`, `tendsto_integral_secondGain1_mul_psiMix`, `tendsto_integral_secondGainR_mul_psiMix` |
| `prop:linear`, `eq:linear-main` | $\int A_R L_R = (1/2 - p)\Lambda_R + o_p(1)$ | `tendsto_integral_collisionProfile_mul_kacLOp_sub` |
| `lem:bounded` | Bounded $C^n([0, \infty))$ alternating-sign cascade | `iteratedDerivWithin_alternating_nonneg_of_bounded`, `exists_pos_iteratedDeriv_alternating_neg_of_bounded` |
| `cor:higher`, `eq:initial-higher` | Higher-order entropy-derivative sign violations ($n \ge 2$) | `shannonDiffEntropy_kacFlow_bounds`, `exists_pos_entropy_higherDeriv_violation`, `exists_pos_entropy_higherDeriv_violation_isKacMildSolution`, `exists_unitSecondMoment_initial_higherDeriv_violation`, `not_mckean_higher_entropy_alternating` |

## Formalization Notes

None.

## Source & Attribution

- **Title:** The entropy production is not always monotone for the Kac equation
- **Author:** Weinan Wang
- **Source:** `arXiv:2609.06290v1` (<https://arxiv.org/abs/2609.06290>)
- **Copyright & License:** Original paper copyright (c) 2026 the author(s), licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation & Disclaimers:** This AI-generated Lean 4 formalization is an adapted work translating the mathematical statements and proofs of the source paper into Lean 4. It is provided on an "as-is" basis without warranties of any kind (see Section 5 of the CC BY 4.0 legalcode), and no endorsement by the original author(s) is implied.
