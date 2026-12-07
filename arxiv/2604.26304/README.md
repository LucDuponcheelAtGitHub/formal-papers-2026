# Optimization-Free Concentrated Matrix-Exponentials (`arXiv:2604.26304v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimization-Free Concentrated Matrix-Exponentials* by Maria Laura Battagliola and Oscar Peralta (`arXiv:2604.26304v1`).

## Source & Attribution

- **Title**: *Optimization-Free Concentrated Matrix-Exponentials*
- **Author(s)**: Maria Laura Battagliola, Oscar Peralta
- **Copyright**: Copyright © 2026 Maria Laura Battagliola, Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.26304 (`arXiv:2604.26304v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable mathematical definition, assumption, lemma, proposition, theorem, and corollary in the compiled preprint (`CME_arxiv_FINAL.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Foundational results on the squared coefficient of variation (`ProbabilityTheory.scv`), the Erlang baseline `1 / n` (`ProbabilityTheory.scv_gammaMeasure`), matrix-exponential representations (`ProbabilityTheory.MatrixExpRep`, `ProbabilityTheory.minimalMEOrder`), rational Laplace transform degree lower bounds, damped trigonometric moment integrals, and exact minimal order `2 * L + 1` for non-degenerate common-damping oscillatory densities reside in `PaperLib.Probability.Distributions.MatrixExponential`.
- All paper-specific constructions and theorems reside in `namespace Papers.arxiv_2604_26304` and are exported by [`Papers/arxiv_2604_26304.lean`](Papers/arxiv_2604_26304/).

## Overview of Formalized Results

1. **Common-damping matrix-exponential framework (Section 2)**:
   - Formalizes `trigPoly` and `commonDampingDensity` ($f(t) = \mathbf{1}_{t \ge 0} C e^{-t} G(\omega t + \phi)$), identifies them with phase-shifted damped trigonometric sums, and proves that their minimal matrix-exponential order is at most $2L + 1$ (`minimalMEOrder_commonDampingDensity_le`) and equals $2L + 1$ when $\omega > 0$, $C > 0$, $a_0 \ne 0$, and $(a_\ell, b_\ell) \ne (0, 0)$ for $1 \le \ell \le L$ (`minimalMEOrder_commonDampingDensity_eq`).
2. **PF-CME family, minimal order, and exact moments (Section 3)**:
   - Defines the Fejér kernel $\Phi_m$, parameters $r_m = \lceil \log m \rceil$, $h_m = 2 \log m + \log \log m$, $\omega_m = 2\pi / h_m$, $L_m = r_m (m - 1)$, $n_m = 2 r_m (m - 1) + 1$, $q_m = e^{-h_m}$, powered kernel $W_m = \Phi_m^{r_m}$, normalized density $f_m$, and probability law `pfMeasure m`.
   - Proves strict positivity of the $r_m$-fold discrete convolution coefficients $B_{\ell,m}$ on $[-L_m, L_m]$ (`iterConv_pos`), establishes the cosine-sine expansion of $f_m$, and proves that `pfDensity m` has exact minimal matrix-exponential order `pfOrder m = 2 r_m (m - 1) + 1` for every $m \ge 2$ (`minimalMEOrder_pfDensity`).
   - Derives the closed-form expressions for the normalizing constant $C_m = M_0(m)^{-1}$, first and second moments, and squared coefficient of variation $\mathrm{SCV}(X_m) = \frac{M_2(m) M_0(m)}{M_1(m)^2} - 1$ (`scv_pfMeasure_eq_momentSum`).
3. **Geometric cell decomposition, scaled kernel bounds, and concentration law (Section 4)**:
   - Constructs the independent coupling $(Y_m, K_m)$ on $\mathbb{R} \times \mathbb{N}$ with $K_m \sim \mathrm{Geom}(1 - q_m)$ and base-cell law $Y_m$ supported on $[0, h_m)$, proving $X_m \overset{d}{=} Y_m + K_m h_m$ (`map_add_mul_pfPeriod_pfDecompJointMeasure`) and the exact mean and variance decompositions (`integral_id_pfMeasure_eq`, `variance_id_pfMeasure_eq`).
   - Proves the three-regime scaled Fejér kernel bounds (`exists_scaled_fejerKernel_bounds`: two-sided Gaussian peak on $|x| \le 5/m$, transition cap $\frac{6}{25} m$ on $5/m \le |x| \le 20/m$, and periodic tail cap $\frac{\pi^2}{400} m$ on $20/m \le \mathrm{dist}(x, 2\pi\mathbb{Z}) \le \pi$).
   - Proves base-cell concentration $\mathrm{Var}(Y_m) = \Theta(\log m / m^2)$ and $\mathbb{E}[Y_m] = 1 + O(\log m / m^2)$ (`pfBaseCellMeasure_variance_isTheta`, `pfBaseCellMeasure_mean_sub_one_isBigO`), the full PF-CME concentration law $\mathrm{Var}(X_m) = \Theta(\log m / m^2)$, $\mathbb{E}[X_m] = 1 + O(\log m / m^2)$, and $\mathrm{SCV}(X_m) = \Theta(\log m / m^2) = \Theta(\log^3 n_m / n_m^2)$ (`pfMeasure_concentration_law`), asymptotic superiority over Erlang $\mathrm{SCV}(X_m) = o(1 / n_m)$ (`scv_pfMeasure_isLittleO_erlang`, `eventually_scv_pfMeasure_lt_erlang`), boundedness of the scaling diagnostics (`exists_scv_pfMeasure_diagnostic_bounds`), and a concrete witness at $m = 2$ (`pfMeasure_two_witness`).

## Source-to-Lean Correspondence

| Paper Location (`CME_arxiv_FINAL.tex`) | Module | Lean Declarations (`Papers.arxiv_2604_26304`) |
|:--- |:--- |:--- |
| Section 2, Eq. (1) | `MatrixExponential` | `ProbabilityTheory.scv`, `ProbabilityTheory.scv_gammaMeasure` |
| Section 2, Assumption 1 (Eq. (3)) | `Family.lean` | `trigPoly`, `commonDampingDensity`, `minimalMEOrder_commonDampingDensity_le`, `minimalMEOrder_commonDampingDensity_eq` |
| Section 3, Eq. (4) | `KernelBounds.lean` | `fejerKernel`, `fejerKernel_eq_div_sin_sq`, `fejerKernel_zero`, `fejerKernel_nonneg`, `fejerKernel_le` |
| Section 3, Eq. (5) | `Params.lean` | `pfPower`, `pfPeriod`, `pfFreq`, `pfDegree`, `pfOrder`, `pfGeomParam`, `pfGeomParam_eq_inv` |
| Section 3, Definition 1 (Eq. (6)) | `Params.lean` | `poweredFejerKernel`, `pfDensityUnnorm`, `pfNormConst`, `pfDensity`, `pfMeasure`, `isProbabilityMeasure_pfMeasure` |
| Section 3, Eqs. (7)–(8) | `Family.lean` | `fejerFourierCoeff`, `discreteConv`, `iterConv`, `pfConvCoeff`, `iterConv_pos`, `poweredFejerKernel_eq_cosine_sum`, `pfDensity_eq_oscillatoryDamped` |
| Section 3, Proposition 1 | `Family.lean` | `isMatrixExpDensity_pfDensity`, `isMatrixExp_pfDensity`, `minimalMEOrder_pfDensity` |
| Section 3, Eqs. (9)–(11) & Theorem 2 | `Family.lean` | `pfBasisJ`, `pfBasisS`, `pfMomentSum`, `pfNormConst_eq_inv_pfMomentSum`, `integral_id_pfMeasure_eq_momentSum`, `integral_sq_pfMeasure_eq_momentSum`, `scv_pfMeasure_eq_momentSum` |
| Section 4, Lemma 3 (Eq. (12)) | `GeometricDecomp.lean` | `pfBaseCellDensity`, `pfBaseCellMeasure`, `pfDecompJointMeasure`, `indepFun_fst_snd_pfDecompJointMeasure`, `map_add_mul_pfPeriod_pfDecompJointMeasure`, `integral_id_pfMeasure_eq`, `variance_id_pfMeasure_eq` |
| Section 4, Lemma 4 (Eqs. (13)–(15)) | `KernelBounds.lean` | `distTwoPiZ`, `fejerKernel_peak_lower`, `fejerKernel_peak_upper`, `fejerKernel_transition_le`, `fejerKernel_tail_le`, `exists_scaled_fejerKernel_bounds` |
| Section 4, Theorem 5 | `BaseCell.lean`, `Concentration.lean` | `exists_baseCell_moment_ratio_bounds`, `pfBaseCellMeasure_mean_sub_one_isBigO`, `pfBaseCellMeasure_variance_isTheta` |
| Section 4, Theorem 6 | `Concentration.lean` | `pfOrder_isTheta_mul_log`, `log_div_sq_isTheta_log_cube_div_pfOrder_sq`, `pfMeasure_variance_isTheta`, `pfMeasure_mean_sub_one_isBigO`, `scv_pfMeasure_isTheta_log_div_sq`, `scv_pfMeasure_isTheta_log_cube_div_order_sq`, `pfMeasure_concentration_law` |
| Section 4, Corollary 7 | `Concentration.lean` | `scv_pfMeasure_isLittleO_erlang`, `eventually_scv_pfMeasure_lt_erlang`, `exists_scv_pfMeasure_diagnostic_bounds`, `pfMeasure_two_witness` |
