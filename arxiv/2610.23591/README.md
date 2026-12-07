# Mutual Singularity of Gaussian Measures Under the Periodic Navier–Stokes and Heat Flows (`arXiv:2610.23591`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Niko Nikov and Leonardo Tolomeo, *"Gaussian measures under the Navier--Stokes and heat flows are mutually singular"* (`arXiv:2610.23591v1`, `draft_34_submission.tex`), in Lean 4 (`v4.36.0`, `module` system), along with paper-independent Fourier transference foundations in `PaperLib`.

## Formalization Notes

1. **$(2, 2, \infty)$ endpoint of Lemma 2.3 (i) (equation (2.4), `draft_34_submission.tex` lines 422–440):**
   In Lemma 2.3 (i), the paper defines $\|h\|_{\dot{W}^{s, p}} \coloneqq \||\nabla|^s h\|_{L^p}$ and states
   $$\bigl|\langle f, B(g, h) \rangle\bigr| \lesssim \|f\|_{L^{p_1}} \|g\|_{L^{p_2}} \|h\|_{\dot{W}^{1, p_3}}$$
   for $\frac{1}{p_1} + \frac{1}{p_2} + \frac{1}{p_3} = 1$ with $1 < p_1 < \infty$ or $\nabla \cdot f = 0$.
   - The trilinear gradient estimate $|\langle f, B(g, h) \rangle| \le \|f\|_{L^{p_1}} \|g\|_{L^{p_2}} \|\nabla h\|_{L^{p_3}}$ holds for all $1 \le p_1, p_2, p_3 \le \infty$ with $\frac{1}{p_1} + \frac{1}{p_2} + \frac{1}{p_3} = 1$ when $1 < p_1 < \infty$ or $\nabla \cdot f = 0$ (formalized in [`abs_l2InnerVec_smoothNseB_le_grad`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean#L165-L176) and [`abs_l2InnerVec_smoothNseB_le_grad_of_divFree`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean#L179-L186)).
   - For the fractional-Laplacian seminorm $\|h\|_{\dot{W}^{1, p_3}} = \||\nabla|^1 h\|_{L^{p_3}}$, the equivalence $\|\nabla h\|_{L^{p_3}} \lesssim \||\nabla|^1 h\|_{L^{p_3}}$ holds whenever $1 < p_3 < \infty$ by the periodic Mihlin–Hörmander theorem, yielding the repaired bound [`abs_l2InnerVec_smoothNseB_le_homogWspNorm`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean#L190-L207).
   - At the endpoint $(p_1, p_2, p_3) = (2, 2, \infty)$ (even when $\nabla \cdot f = 0$ and for every $d \ge 2$), the Riesz transform bound $\|\partial_j |\nabla|^{-1} u\|_{L^\infty} \lesssim \|u\|_{L^\infty}$ fails on $\mathbb{T}^d$. Formalized in [`errata_nse_hoelder_infty_counterexample`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean#L657-L678): taking $f_N(z) = \varphi_N(z) e_1$, $g_N(z) = \varphi_N(z) e_0$, $h_N(z) = u_N(z) e_1$ with $\varphi_N(z) = N^{-1/2} \sum_{m=1}^{2N} \cos(2\pi m z_0)$ and $u_N(z) = \sum_{k=1}^N k^{-2} \sin(2\pi k z_0)$, we have $\nabla \cdot f_N = 0$, $\|f_N\|_{L^2} \le 1$, $\|g_N\|_{L^2} \le 1$, and $\|h_N\|_{\dot{W}^{1,\infty}} = \||\nabla| h_N\|_{L^\infty} = \|\sum_{k=1}^N k^{-1} \sin(2\pi k z_0)\|_{L^\infty} \le 8$, whereas $|\langle f_N, B(g_N, h_N) \rangle| \ge \frac{1}{8} \sum_{k=1}^N k^{-1} \to \infty$ as $N \to \infty$ ([`ce_harmonic_lb`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean#L601-L652)). Note that Lemma 2.3 (ii) (the $L^2$ Fourier-space interpolation case used in the remainder of the paper) is unaffected and proved unconditionally in [`Hdot.norm_interpolation_le`](Papers/arxiv_2610_23591/HomogeneousInterpolation.lean).

## Scope & Source Correspondence

Every numbered definition, lemma, proposition, theorem, corollary, and remark in `draft_34_submission.tex` (`arXiv:2610.23591v1`) is formalized with zero `sorry` declarations under standard Lean axioms:

| Source Item (`draft_34_submission.tex`) | Lean 4 Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (lines 159–175) | `thm_main_precise`, `thm_main_precise_dist`, `singularity_of_isFiniteMeasure` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Corollary 1.2 (equation (1.3), lines 180–193) | `cor_extension`, `cor_extension_null` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Definition 1.3 (equation (1.8), lines 270–282) | `IsMildSolution`, `IsMildSolutionOn`, `isMildSolution_iff` | [`MildSolutions.lean`](Papers/arxiv_2610_23591/MildSolutions.lean) |
| Gaussian measure $\mu_0$, projectors $P_j$, norms $X_J^s(\lambda, t_0)$ (equations (1.10)–(1.12), lines 298–322) | `gaussianMeasureHdot`, `gaussianMeasureDist`, `projShell`, `projLe`, `projGt`, `xNorm`, `xMatNorm` | [`GaussianMeasure.lean`](Papers/arxiv_2610_23591/GaussianMeasure.lean), [`FrequencyShells.lean`](Papers/arxiv_2610_23591/FrequencyShells.lean), [`WeightedSpaces.lean`](Papers/arxiv_2610_23591/WeightedSpaces.lean) |
| Remark 1.4 (lines 326–328) | `l2DivDist`, `gaussianMeasureDist_l2DivDist_eq_one`, `rmk_d2` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Remark 1.5 (lines 329–331) | `rmk_nu0_eq_mu0` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Remark 1.6 (lines 333–338) | `tvDist_eq_two_of_mutuallySingular`, `iSup_abs_measure_sub_eq_one_of_mutuallySingular`, `rmk_Nickl` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Lemma 2.1 (equation (2.1), lines 357–362) | `projShellL2_heatSemigroupL2`, `heatSemigroupL2_projShellL2`, `norm_projShellL2_heatSemigroupL2` | [`FrequencyShells.lean`](Papers/arxiv_2610_23591/FrequencyShells.lean) |
| Lemma 2.2 (equation (2.2), lines 378–385) | `limsup_card_freqShell_eq_top`, `goodShellSeq`, `strictMono_goodShellSeq`, `one_le_card_goodShellSeq`, `summable_inv_card_goodShellSeq` | [`FrequencyShells.lean`](Papers/arxiv_2610_23591/FrequencyShells.lean) |
| Lemma 2.3 (equations (2.4)–(2.5), lines 422–436) | `abs_l2InnerVec_smoothNseB_le_grad`, `abs_l2InnerVec_smoothNseB_le_homogWspNorm`, `errata_nse_hoelder_infty_counterexample`, `homogWspNorm_interpolation`, `Hdot.norm_interpolation_le` | [`TrilinearCounterexample.lean`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean), [`HomogeneousInterpolation.lean`](Papers/arxiv_2610_23591/HomogeneousInterpolation.lean) |
| Lemma 2.4 (equations (2.7)–(2.8), lines 446–458) | `lambdaSet_inequalities`, `not_mem_lambdaSet_disjoint_sum`, `projShellMat_outerHdot_projShell_eq_zero`, `projGtMat_outerHdot_projShell_eq_zero` | [`FrequencyShells.lean`](Papers/arxiv_2610_23591/FrequencyShells.lean), [`SobolevAlgebra.lean`](Papers/arxiv_2610_23591/SobolevAlgebra.lean) |
| Lemma 2.5 (equations (2.9)–(2.10), lines 489–500) | `xNorm_nseB_projLeTo_le`, `xMatNorm_outerHdot_projGt_le` | [`WeightedSpaces.lean`](Papers/arxiv_2610_23591/WeightedSpaces.lean) |
| Lemma 2.6 (equation (2.11), lines 564–570) | `xNorm_nseB_sq_le`, `xNorm_nseB_sq_le_of_le` | [`WeightedSpaces.lean`](Papers/arxiv_2610_23591/WeightedSpaces.lean) |
| Lemma 2.7 (equations (2.12)–(2.13), lines 589–602) | `forcedHeat_energy_bound`, `xNorm_lerayProj_duhamelMatDiv_le` | [`WeightedSpaces.lean`](Papers/arxiv_2610_23591/WeightedSpaces.lean) |
| Theorem 2.8 (equation (2.14), lines 621–628) | `wick_isserlis_real`, `wick_isserlis_complex`, `wick_isserlis_complex_of_isGaussian` | [`WickIsserlis.lean`](Papers/arxiv_2610_23591/WickIsserlis.lean) |
| Proposition 3.1 (equations (3.3)–(3.4), lines 647–652) | `goodSet`, `prop_gaussian`, `prop_gaussian_dist` | [`GaussianConcentration.lean`](Papers/arxiv_2610_23591/GaussianConcentration.lean) |
| Lemma 3.2 (equations (3.5)–(3.8), lines 655–672) | `integral_exp_mul_norm_projShell_sq_heatGaussianMeasure`, `integral_abs_inner_projShell_nseB_le`, `integral_exp_mul_norm_projShell_nseB_sq_le`, `exists_le_integral_exp_mul_norm_projShell_nseB_sq`, `variance_exp_mul_norm_projShell_nseB_sq_le` | [`GaussianMeasure.lean`](Papers/arxiv_2610_23591/GaussianMeasure.lean), [`GaussianMoments.lean`](Papers/arxiv_2610_23591/GaussianMoments.lean), [`GaussianVariance.lean`](Papers/arxiv_2610_23591/GaussianVariance.lean) |
| Proposition 4.1 (local existence time and convexity estimate, lines 837–864) | `prop_localTheory_exist`, `prop_localTheory_convexity`, `localTheory_convexity` | [`LocalTheory.lean`](Papers/arxiv_2610_23591/LocalTheory.lean) |
| Proposition 4.2 (lines 870–878) | `prop_continuity_xNorm` | [`LocalTheory.lean`](Papers/arxiv_2610_23591/LocalTheory.lean) |
| Proposition 4.3 (shell-energy time derivatives and convexity lower bound, lines 921–946) | `hasDerivWithinAt_shellEnergy`, `hasDerivWithinAt_shellEnergyDeriv`, `localTheory_convexity`, `prop_localTheory_convexity` | [`LocalTheory.lean`](Papers/arxiv_2610_23591/LocalTheory.lean) |
| Measurability Properties `(M1)`–`(M5)` | `measurableSet_goodSet`, `measurable_nseFlow`, `measurableSet_joint_WPSetDist`, `measurable_joint_nseFlowDist`, `measurableSet_goodEventMk0Dist`, `measurable_flowMeasure_goodSet` | [`GaussianConcentration.lean`](Papers/arxiv_2610_23591/GaussianConcentration.lean), [`LocalWellPosedness.lean`](Papers/arxiv_2610_23591/LocalWellPosedness.lean), [`DensityMeasurability.lean`](Papers/arxiv_2610_23591/DensityMeasurability.lean) |
| Proposition 5.1 (lines 1097–1105) | `prop_lowerBound` | [`LowerBound.lean`](Papers/arxiv_2610_23591/LowerBound.lean) |
| Corollary 5.2 (lines 1184–1186) | `not_isLebesguePoint_goodTimes`, `cor_solnNotTooSmooth` | [`LowerBound.lean`](Papers/arxiv_2610_23591/LowerBound.lean) |
| Lemma 5.3 (lines 1240–1252) | `jumpTimes`, `lem_J_countable_countable`, `lem_J_countable_mem`, `lem_J_countable` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean) |
| Intended-domain joint non-vacuity witness | `witness_intended_domain_nonvacuous`, `zero_mem_WPSet`, `maxExistTime_zero_eq_top` | [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean), [`LocalWellPosedness.lean`](Papers/arxiv_2610_23591/LocalWellPosedness.lean) |

## Modules

### Paper-Specific Formalization (`Papers.arxiv_2610_23591`)

- `Papers/arxiv_2610_23591.lean`: Public root umbrella importing all 24 modules below.
- [`TorusCalculus.lean`](Papers/arxiv_2610_23591/TorusCalculus.lean): Periodic torus $\mathbb{T}^d$, Euclidean vector/matrix fibers, and normalized differential calculus.
- [`WickIsserlis.lean`](Papers/arxiv_2610_23591/WickIsserlis.lean): Real/complex Wick–Isserlis theorem and Hermitian Gaussian mode spaces.
- [`GaussianPairings.lean`](Papers/arxiv_2610_23591/GaussianPairings.lean): Leray projection pairing identities and 2D helicity/cancellation algebraic formulas.
- [`GaussianHypercontractivity.lean`](Papers/arxiv_2610_23591/GaussianHypercontractivity.lean): Fourth-moment hypercontractivity and lattice shifted-ball good-angle selection.
- [`Distributions.lean`](Papers/arxiv_2610_23591/Distributions.lean): Periodic vector distributions $\mathscr{D}'(\mathbb{T}^d; \mathbb{R}^d)$ and Borel measurability.
- [`Sobolev.lean`](Papers/arxiv_2610_23591/Sobolev.lean): Mean-zero homogeneous periodic Sobolev Hilbert spaces $\dot{H}^s(\mathbb{T}^d)$ and Parseval equivalence.
- [`LinearOperators.lean`](Papers/arxiv_2610_23591/LinearOperators.lean): Leray projector $\Pi$, heat semigroup $S(t)$, gradient, divergence, and Laplacian operators.
- [`FrequencyShells.lean`](Papers/arxiv_2610_23591/FrequencyShells.lean): Dyadic-shell projectors $P_j$, lattice-point shell unboundedness, and bilinear frequency support.
- [`HomogSobolev.lean`](Papers/arxiv_2610_23591/HomogSobolev.lean): Fractional gradient $|\nabla|^s$ and homogeneous Sobolev seminorms $\dot{W}^{s, p}(\mathbb{T}^d)$.
- [`HomogSobolevMihlin.lean`](Papers/arxiv_2610_23591/HomogSobolevMihlin.lean): Boundedness of Leray projection and Riesz transforms on $\mathbb{T}^d$ for $1 < p < \infty$.
- [`HomogeneousInterpolation.lean`](Papers/arxiv_2610_23591/HomogeneousInterpolation.lean): Homogeneous Sobolev interpolation inequalities.
- [`SobolevAlgebra.lean`](Papers/arxiv_2610_23591/SobolevAlgebra.lean): Product estimates in $\dot{H}^s(\mathbb{T}^d)$ ($s > d/2$) and the Navier–Stokes bilinear operator $B(u, v)$.
- [`TrilinearCounterexample.lean`](Papers/arxiv_2610_23591/TrilinearCounterexample.lean): Sharp gradient and $\dot{W}^{1, p_3}$ ($1 < p_3 < \infty$) trilinear bounds plus the $(2, 2, \infty)$ endpoint counterexample.
- [`GaussianMeasure.lean`](Papers/arxiv_2610_23591/GaussianMeasure.lean): Gaussian measures $\mu_0$ and $\mu_t = (\mathrm{e}^{t\Delta})_\# \mu_0$ on $\dot{H}^s(\mathbb{T}^d)$ and $\mathscr{D}'(\mathbb{T}^d)$.
- [`WeightedSpaces.lean`](Papers/arxiv_2610_23591/WeightedSpaces.lean): Exponentially weighted norms $X_J^s(\lambda, t_0)$, bilinear bounds, and forced-heat estimates.
- [`GaussianVariance.lean`](Papers/arxiv_2610_23591/GaussianVariance.lean): Variance bounds for shell-projected nonlinear Gaussian modes.
- [`GaussianMoments.lean`](Papers/arxiv_2610_23591/GaussianMoments.lean): First- and second-moment upper and lower bounds for $P_j B(u)$ under $\mu_t$.
- [`GaussianConcentration.lean`](Papers/arxiv_2610_23591/GaussianConcentration.lean): Full $\mu_t$-measure of the good Gaussian event $\mathscr{G}_t$ (Proposition 3.1).
- [`MildSolutions.lean`](Papers/arxiv_2610_23591/MildSolutions.lean): Mild solutions on $[t_0, T]$, uniqueness, concatenation, and $C^1 \cap C^2$ time regularity.
- [`LocalWellPosedness.lean`](Papers/arxiv_2610_23591/LocalWellPosedness.lean): Local well-posedness set $\mathrm{WP}(t)$, solution flow $\Phi_t$, blow-up alternative, and Borel measurability `(M3)`–`(M4)`.
- [`LocalTheory.lean`](Papers/arxiv_2610_23591/LocalTheory.lean): Semilinear existence time in $X_J^s(\lambda, t_0)$ and quantitative second-derivative convexity estimate.
- [`DensityMeasurability.lean`](Papers/arxiv_2610_23591/DensityMeasurability.lean): Lebesgue density points and joint Borel measurability `(M4)`–`(M5)`.
- [`LowerBound.lean`](Papers/arxiv_2610_23591/LowerBound.lean): Quantitative lower bound at Lebesgue density points and zero-measure conclusion.
- [`Singularity.lean`](Papers/arxiv_2610_23591/Singularity.lean): Main mutual singularity theorem (Theorem 1.1), countable jump-time lemma (Lemma 5.3), general flow extension corollary (Corollary 1.2), 2D/total-variation remarks, and intended-domain non-vacuity witness.

### Paper-Independent `PaperLib` Foundations

- `PaperLib/Analysis/Fourier/TorusGaussianWindow.lean`: $L^p(\mathbb{T}^d)$ density of trigonometric polynomials, $d$-dimensional Gaussian periodization, and Gaussian-windowed Fourier pairings.
- `PaperLib/Analysis/Fourier/TorusTransference.lean`: Gaussian-windowed de Leeuw transference from $\mathbb{R}^d$ to $\mathbb{T}^d$ and the torus Mihlin–Hörmander multiplier theorem for $1 < p < \infty$.

## Source & Attribution

- **Title:** Gaussian measures under the Navier--Stokes and heat flows are mutually singular
- **Authors:** Niko Nikov, Leonardo Tolomeo
- **Copyright:** Copyright (c) 2026 the author(s)
- **Source:** `arXiv:2610.23591v1` (https://arxiv.org/abs/2610.23591)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty disclaimer:** This work is adapted from the source above and is provided as-is without warranties of any kind (see Section 5 of the `CC BY 4.0` legal code).
- **Modifications & non-endorsement:** Mathematical definitions, statements, and proofs were translated and adapted into an AI-generated Lean 4 formalization; no endorsement by the original authors is implied.
