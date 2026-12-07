# Critical Fractional Hardy Inequalities (`arXiv:2608.24389`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `cHi-3-arXiv.tex` (`arXiv:2608.24389`).

### 1. Section 5.3, line 1636: Printed parameter range `\alpha \in (0, 1]` for failure on `u(x) = e^{-x^2}`

- **Compiled source (`cHi-3-arXiv.tex`, lines 1635–1636, `arXiv:2608.24389v1`)**: Immediately after establishing the $L^2(\mathbb{R}, dx)$ Hardy inequality (Section 5.3, `equation: hardy inequality V dx`) for $\alpha < 1$, line 1636 states:
  > "The inequality and arguments clearly fail for $\alpha \in (0, 1]$, even for $u(x) = e^{-x^2}$, because the function is not square integrable with respect to $|x|^{-\alpha} dx$."
- **Note**: The printed interval `(0, 1]` is a typo for `[1, 2)`. For every $\alpha \in (0, 1)$, the Gaussian $u(x) = e^{-x^2}$ is in fact square integrable with respect to $|x|^{-\alpha} dx$ (and satisfies the fractional Laplacian Hardy inequality on $L^2(\mathbb{R}, dx)$). Conversely, for every $\alpha \in [1, 2)$, $e^{-x^2} \notin L^2(|x|^{-\alpha} dx)$, and for $\alpha \in (1, 2)$ its quadratic Dirichlet form is finite while its Hardy integral diverges to $+\infty$.
- **Lean witnesses and amended statements (`Papers/arxiv-2608.24389/ReferenceMeasure.lean`)**:
  - `Papers.arxiv_2608_24389.gaussian_memLp_weightMeasure_of_lt_one`: proves `MemLp (fun x ↦ Real.exp (-x ^ 2)) 2 (weightMeasure α)` for all `0 < α < 1`.
  - `Papers.arxiv_2608_24389.gaussian_not_memLp_weightMeasure_of_one_le`: proves `¬ MemLp (fun x ↦ Real.exp (-x ^ 2)) 2 (weightMeasure α)` for all `1 ≤ α`.
  - `Papers.arxiv_2608_24389.gaussian_quadDirichletForm_lt_top` and `Papers.arxiv_2608_24389.gaussian_refutes_volume_hardy_of_gt_one`: prove that for `1 < α < 2`, the fractional Laplacian Dirichlet form of `e^{-x^2}` is finite while the Hardy integral with weight `\kappa_{(1-\alpha)/2} |x|^{-\alpha}` is `⊤`.

### 2. Section 5.3, lines 1627–1635 (`equation: hardy inequality V dx`): Signed-weight integrability for `u ∈ L^2(\mathbb{R}, dx)`

- **Compiled source (`cHi-3-arXiv.tex`, lines 1627–1635, `arXiv:2608.24389v1`)**: For $\alpha \in (0, 1)$, $\beta \in (-2, 2\alpha)$, $s \in (0, \infty)$, and $k \in K_\alpha$, the $L^2(\mathbb{R}, dx)$ Hardy inequality (`equation: hardy inequality V dx`) states
  $$\frac{1}{2} \int_{\mathbb{R}} \int_{\mathbb{R}} |u(x) - u(y)|^2 k(x, y)\,dx\,dy \ge \int_{\mathbb{R}} |u(x)|^2 w_{k, 2, s, \beta}(x)\,dx, \qquad u \in L^2(\mathbb{R}, dx),$$
  derived by passing to the limit along the truncations $T_n(u) \in L^2(|x|^{-\alpha} dx)$ via monotone/self-dominated convergence for nonnegative measures $\mu$.
- **Note**: For general $s > 0$, the weight $w_{k, 2, s, \beta}$ can take opposite signs on $(0, \infty)$ and $(-\infty, 0)$ (i.e., $D_+ < 0 < D_-$ or $D_- < 0 < D_+$). When $u \in L^2(\mathbb{R}, dx)$ fails to lie in $L^2(|x|^{-\alpha} dx)$ on both half-lines simultaneously, both the positive and negative parts of $|u(x)|^2 w_{k, 2, s, \beta}(x)$ have infinite integral, so the Lebesgue integral on the right-hand side is undefined as an $\infty - \infty$ difference.
- **Lean witness and amended statements (`Papers/arxiv-2608.24389/ReferenceMeasure.lean`)**:
  - `Papers.arxiv_2608_24389.exists_signed_weight_nonintegrable_in_L2_volume`: at `α = 1/2`, `k = nuAlpha (1/2)` (in `K_{1/2}`), and `β = -1/2 ∈ (-2, 1)`, exhibits `s > 0` with `D_+ < 0 < D_-` and `u(x) = |x|^{-1/3} 1_{[-1, 1]}(x) ∈ L^2(ℝ, dx)` such that both `∫⁻ x, (u x)^2 * max (w x) 0` and `∫⁻ x, (u x)^2 * max (-w x) 0` equal `⊤` and `¬ Integrable (fun x ↦ (u x)^2 * w x) volume`.
  - Amended statements holding for all `0 < α < 1`, `-2 < β < 2α`, `0 < s`, `k ∈ K_\alpha`, and `u ∈ L^2(ℝ, dx)`:
    - `Papers.arxiv_2608_24389.hardy_inequality_volume_pos_neg_parts`: unconditionally proves `∫⁻ x, (u x)^2 * max (w x) 0 ≤ quadDirichletForm k u + ∫⁻ x, (u x)^2 * max (-w x) 0` in `ℝ≥0∞`.
    - `Papers.arxiv_2608_24389.hardy_inequality_volume_of_nonneg`: proves `∫⁻ x, (u x)^2 * w x ≤ quadDirichletForm k u` whenever `0 ≤ D_+` and `0 ≤ D_-`.
    - `Papers.arxiv_2608_24389.hardy_inequality_volume_of_integrable`: proves the signed Bochner-integral inequality `((∫ x, (u x)^2 * w x : ℝ) : EReal) ≤ (quadDirichletForm k u : EReal)` whenever `(u x)^2 * w x` is Lebesgue integrable.
    - `Papers.arxiv_2608_24389.fracLap_hardy_inequality_volume`: recovers (1.8) (`e:hardy-quad`) on `L^2(ℝ, dx)` for all `0 < α < 1`.

## Source & Attribution

- **Title**: *Critical fractional Hardy inequalities*
- **Author(s)**: Krzysztof Bogdan, Bartłomiej Dyda, Antoni Szczukiewicz
- **Copyright**: Copyright © 2026 Krzysztof Bogdan, Bartłomiej Dyda, Antoni Szczukiewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24389v1 (`arXiv:2608.24389v1`); arXiv math.AP (2026; manuscript dated October 7, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the one-dimensional theory of critical fractional Hardy inequalities for Dirichlet and Sobolev–Bregman forms from `cHi-3-arXiv.tex` (`arXiv:2608.24389`). All results are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

Every compiled definition, lemma, proposition, theorem, and corollary of the preprint is formalized inside `namespace Papers.arxiv_2608_24389`:

- Exact Doob-conditioned ground state representation for Sobolev–Bregman forms $\mathcal{E}_{k,p}[u]$ with symmetric $(-\alpha-1)$-homogeneous kernels $k \in K_\alpha$ ($\alpha \in (0, 2)$, $p \in (1, \infty)$) on $L^p(|x|^{-\alpha}\,dx)$, and the resulting Hardy inequalities.
- Criticality of the $(k,p)$-Hardy weights $W_{k,p,s}$ on $\mathbb{R}$ (via uniform bounds for tent cutoffs, completeness of $\mathbb{H}_{\alpha,p}$, weak sequential compactness, and Mazur's lemma) and of $\gamma_+(k, (\alpha-1)/p) x^{-\alpha}$ on $(0, \infty)$.
- Sign and balancing classification for $\alpha = 1$, reducible kernels, and irreducible kernels, together with the asymmetry functional $\mathcal{G}_{k,p}(u)$ and the improved critical Hardy inequality obtained by optimizing over $s > 0$.
- Specialization to $p = 2$, including the explicit symmetric constant formula for irreducible kernels and the fractional Laplacian ground state representation and criticality across the full range $\alpha \in (0, 2)$.
- Closed-form Beta–sine evaluation of $\gamma(\alpha, \rho)$, explicit critical constants for piecewise homogeneous kernels $\nu_\alpha^{(\mathbf{a})}$ and the Servadei–Valdinoci form, and the reference-measure analysis on $L^2(\mathbb{R}, dx)$ for $\alpha \in (0, 1)$.

Two statement discrepancies in Section 5.3 of `cHi-3-arXiv.tex` (lines 1627–1636) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`cHi-3-arXiv.tex`) | Lean module (`Papers.arxiv_2608_24389.*`) | Key formalized items |
|:--- |:--- |:--- |
| Sections 1–2, 4.1–4.2 (definitions & scalar bounds) | `Preliminaries.lean` | `signedPow`, `bregmanPow`, `bregmanSymm_bounds`, `bregmanPow_doob_identity`, `exists_bregmanPow_signedPow_two_div_le`, `nuAlpha`, `muAlpha`, `IsHomogKernel`, `IsMuBoundedKernel`, `IsReducibleKernel`, `sobolevBregmanForm`, `IsHardyWeight`, `IsCriticalHardyWeight`, `groundState` |
| Sections 1, 5.1 (Gamma/Beta constants) | `GammaBeta.lean` | `fracLapConst`, `kappaDelta`, `gammaConst`, `neg_gammaConst_eq_bogdanDyda`, `continuousOn_gammaConst`, `neg_gammaConst_eq` (Lemma 5.1), `gammaConst_symm`, `gammaConst_half_alpha`, `gammaConst_one`, `neg_gammaConst_le_neg_gammaConst_mid`, `fracLapConst_mul_neg_gammaConst_add_eq_kappaDelta` |
| Sections 2, 4.1 (constants & approximations) | `Constants.lean` | `gammaPlus`, `gammaMinus`, `constPlus`, `constMinus`, `coeffPlus`, `coeffMinus`, `hardyWeight`, `critHardyWeight`, integrability & finiteness (Lemma 4.1), `tendsto_constPlus_of_monotone` (Corollary 4.2), `approxKernel` & `exists_approxKernel_monotone` (Lemma 4.4), cross-sign inversion identities |
| Sections 3, 4.1 (ground state representation) | `GroundState.lean` | `integrable_doob_prod_of_isMuBoundedKernel` (Lemma 4.5), `integral_groundStateBase_sub_mul_kernel` (Lemma 4.6), `ground_state_representation` (Theorem 3.1), `hardy_inequality_of_memLp` (Corollary 3.2) |
| Section 4.2 (remainder form & Hilbert space) | `RemainderSpace.lean` | `remainderKernel`, `remainderForm`, `tentCutoff`, `exists_remainderForm_tentCutoff_le` (Lemma 4.7), `RemainderHilbertSpace`, `isClosed_remainderHilbertSubmodule`, `completeSpace_remainderHilbertSpace` (Lemma 4.8) |
| Sections 3, 4.2 (criticality) | `Criticality.lean` | `ae_eq_zero_of_lintegral_le_remainderForm` (Lemma 4.9), `exists_groundStateRemainder_signedPow_le_remainderForm` (Lemma 4.11), `isCriticalHardyWeight_critHardyWeight` (Theorem 3.3), `halfLine_hardy_inequality` & `isCriticalHardyWeightOnHalfLine_gammaPlus` (Corollary 3.4) |
| Sections 3, 3.1, 4.3 (balancing & improved Hardy) | `Balancing.lean` | `isCriticalHardyWeight_zero_of_alpha_one`, `critHardyWeight_reducible_properties`, `exists_balanced_critHardyWeight_of_irreducible` (Theorem 3.5), `crossMoment`, `asymmetryTerm`, `isLUB_integral_critHardyWeight` / `sSup_integral_critHardyWeight` (Proposition 3.7), `improved_critical_hardy_inequality` (Corollary 3.8) |
| Section 3.2 (case $p = 2$) | `QuadraticCase.lean` | `quadHardyWeight`, `quadCritHardyWeight`, `quad_ground_state_representation` (Corollary 3.9), `isCriticalHardyWeight_quadCritHardyWeight` (Corollary 3.10), `quadCritHardyWeight_balanced` (Corollary 3.11), `fracLap_ground_state_representation` & `isCriticalHardyWeight_fracLap` (Corollary 3.12) |
| Sections 5, 5.1–5.2 (piecewise & Servadei–Valdinoci kernels) | `PiecewiseKernels.lean` | `piecewiseNuAlpha`, `constPlus_piecewiseNuAlpha_mid` & `constMinus_piecewiseNuAlpha_mid` (Proposition 5.3), `servadeiValdinociKernel`, `servadeiValdinociForm`, `quadDirichletForm_servadeiValdinociKernel`, `svConstPlus_eq` & `svConstMinus_eq` (Corollary 5.4), `svPosInterval`, `svSymConst`, `svBalancedParam` |
| Sections 5.2–5.3 (criticality applications & $L^2(\mathbb{R}, dx)$) | `ReferenceMeasure.lean` | `isCriticalHardyWeight_piecewiseNuAlpha`, `isCriticalHardyWeight_servadeiValdinoci_sym`, `servadeiValdinoci_hardy_inequality`, `truncation`, `tendsto_quadDirichletForm_truncation`, `hardy_inequality_volume_pos_neg_parts`, `hardy_inequality_volume_of_nonneg`, `fracLap_hardy_inequality_volume`, Section 5.3 counterexamples & non-vacuity checks |

## Building

```bash
lake build
```
