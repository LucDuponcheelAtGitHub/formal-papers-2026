# Formalization of Bildhauer–Fuchs (`arXiv:2610.14321`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Liouville property for entire local minimizers from the space $BV_{\mathrm{loc}}(\R^2,\R^N)$ of variational integrals with linear growth*
- **Author(s)**: Michael Bildhauer, Martin Fuchs
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.14321 (`arXiv:2610.14321v1`); arXiv math.AP (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the variational setup, first-variation identities, Caccioppoli estimates, Liouville theorems, and uniqueness results of Michael Bildhauer and Martin Fuchs (`arXiv:2610.14321`).

### Formalized Results

* **Admissible linear-growth integrands and recession function** (`Integrand.lean`):
  * Standing hypotheses `(1.2)`–`(1.4)` (`IsAdmissibleIntegrand f`) on $C^2(\mathbb{R}^{2 \times N}, [0, \infty))$ densities with linear growth, strict convexity away from the origin, $\nabla f(0) = 0$, and bounded Hessian;
  * Recession integrand $f_\infty(p) = \lim_{t \to \infty} t^{-1} f(tp)$ (`recessionIntegrand`), positive homogeneity, subadditivity, radial representation $f_\infty(p) = c |p|$ (`recessionIntegrand_radial_pos`), strict directional bound $Df(q)(p) < f_\infty(p)$ for $p \neq 0$ (`fderiv_lt_recessionIntegrand`), and concrete area-type models (`areaIntegrand`, `anisotropicAreaIntegrand`).
* **Total variation of weighted vector measures** (`MeasureHelpers.lean`):
  * **Lemma 3.3** (`variation_withDensity_nonneg`, `variation_withDensity_nonneg_euclidean`): for a finite $\mathbb{R}^m$-valued measure $\mu$ and nonnegative $g \in L^1(|\mu|)$, $|\mu \lfloor g| = |\mu| \lfloor g$.
* **Relaxed functional and entire local minimizers** (`Functional.lean`):
  * Lebesgue decomposition $\nabla u = \nabla^a u \, \mathcal{L}^2 + \frac{\nabla^s u}{|\nabla^s u|} |\nabla^s u|$ on bounded open sets $\Omega \subset \mathbb{R}^2$, the relaxed linear-growth functional $\hat{J}[u, \Omega]$ (`relaxedEnergy`, equation `(1.8)`), and **Definition 1.1** (`IsEntireLocalMinimizer`, equation `(1.9)`).
* **First variation and Caccioppoli estimates** (`FirstVariation.lean`, `Caccioppoli.lean`):
  * Multiplicative variation $v = u(1 + \varepsilon \eta)$ for $\eta \in C_0^1(\Omega)$, first-variation equation `(2.1)` (`firstVariation_eq_zero`), squared-cutoff identity `(2.2)` (`firstVariation_sq_eq_zero`), averaged Hessian forms (`hessianAvgBilin`, `hessianAvgForm`), and global Caccioppoli decay on concentric balls (`ae_eq_zero_of_caccioppoli_ball`, equations `(2.3)`–`(2.6)` and `(2.12)`).
* **Liouville theorems** (`Liouville.lean`):
  * **Corollary 1.5** (`liouville_of_isEntireLocalMinimizer_of_acGrad_eq_zero`, `liouville_of_isEntireLocalMinimizer_of_globalAcGrad_eq_zero`): every entire local minimizer $u \in BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)$ with $\nabla^a u = 0$ almost everywhere is almost everywhere constant;
  * **Theorem 1.2** (`liouville_of_isEntireLocalMinimizer_of_memLp_top`, `liouville_of_isEntireLocalMinimizer_of_isBounded`): every bounded entire local minimizer $u \in BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)$ is almost everywhere constant.
* **Uniqueness up to constants and rigidity of affine planes** (`Uniqueness.lean`, `AffineMinimizers.lean`):
  * **Theorem 2.1** and **Remark 2.2** (`uniqueness_of_isEntireLocalMinimizer`): if $u_1, u_2 \in BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)$ are entire local minimizers for an admissible integrand $f$ with $u_1 - u_2 \in L^\infty(\mathbb{R}^2, \mathbb{R}^N)$ and at least one $u_i \in C^2(\mathbb{R}^2, \mathbb{R}^N)$, then $u_1 - u_2$ is almost everywhere constant (generalizing both Theorem 2.1 and Remark 2.2 by removing the radiality and evenness assumptions);
  * **Non-vacuity and Remark 2.3** (`isEntireLocalMinimizer_const`, `isEntireLocalMinimizer_affine_fin_one`, `uniqueness_near_affine_fin_one`): for every $N \ge 1$ and admissible integrand $f$, constant maps $x \mapsto c \in \mathbb{R}^N$ are entire local minimizers; for $N = 1$, every affine function $v : \mathbb{R}^2 \to \mathbb{R}$ is an entire local minimizer, and no non-coplanar entire local $BV_{\mathrm{loc}}$-minimizer lies in an $L^\infty$-neighborhood of $v$.
* **One-sided Liouville theorem in the scalar case (`N = 1`)** (`ScalarBVBridge.lean`, `DyadicTruncation.lean`, `OneSidedVariation.lean`, `OneSidedLiouville.lean`):
  * **Theorem 3.1** (`liouville_of_isEntireLocalMinimizer_fin_one_oneSided`, `liouville_of_isEntireLocalMinimizer_fin_one_ae_oneSided`, `liouville_of_isEntireLocalMinimizer_fin_one_ae_bddBelow`, `liouville_of_isEntireLocalMinimizer_fin_one_ae_bddAbove`): for $N = 1$ and any radially symmetric admissible integrand $f(p) = g(|p|)$ (generalizing away the $g \in C^2([0,\infty))$ assumption), every entire local minimizer $u \in BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R})$ bounded from one side (pointwise or $\mathcal{L}^2$-almost everywhere) is almost everywhere constant, proved via dyadic staircase truncation and Stampacchia level-set/truncation calculus.

## Formalization Notes

This formalization establishes all results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and includes the following mild generalizations of the source statements:

* **Theorem 2.1 and Remark 2.2 (`uniqueness_of_isEntireLocalMinimizer` in `Uniqueness.lean`)**: The uniqueness result—that $u_1 - u_2$ is almost everywhere constant whenever $u_1, u_2 \in BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)$ are entire local minimizers with $u_1 - u_2 \in L^\infty(\mathbb{R}^2, \mathbb{R}^N)$ and at least one $u_i \in C^2(\mathbb{R}^2, \mathbb{R}^N)$—is proved for any `IsAdmissibleIntegrand f` without requiring radiality ($f(p) = g(|p|)$) or evenness ($f(-p) = f(p)$). The proof combines the `BV` Gauss–Green integration-by-parts identity (`bv_gauss_green_gradMatrix`) with the strict directional bound $Df(q)(p) < f_\infty(p)$ for $p \neq 0$ (`fderiv_lt_recessionIntegrand`).
* **Theorem 3.1 (`liouville_of_isEntireLocalMinimizer_fin_one_oneSided` and variants in `OneSidedLiouville.lean`)**: In the scalar case $N = 1$ with a radially symmetric admissible integrand $f(p) = g(\|p\|)$, the formalization drops the extra $g \in C^2([0,\infty))$ assumption (requiring only `IsAdmissibleIntegrand f` on $\mathbb{R}^{2 \times 1}$) and covers both pointwise and $\mathcal{L}^2$-almost-everywhere one-sided bounds via finite dyadic staircase truncation and Stampacchia level-set/band calculus.
* **Lemma 3.3 (`variation_withDensity_nonneg` in `MeasureHelpers.lean`)**: The total-variation density identity $|\mu \lfloor g| = |\mu| \lfloor g$ is proved for arbitrary Banach-valued vector measures and specialized to `EuclideanSpace ℝ (Fin m)` in `variation_withDensity_nonneg_euclidean`.

## Module Map

* `Papers/arxiv-2610.14321.lean`: root umbrella importing all public modules in `Papers/arxiv-2610.14321/`.
* `Papers/arxiv-2610.14321/MeasureHelpers.lean`: total variation of density-weighted vector measures (Lemma 3.3), radial cutoff functions, fundamental lemma of calculus of variations, and $BV$ matrix decompositions.
* `Papers/arxiv-2610.14321/Integrand.lean`: standing hypotheses `(1.2)`–`(1.4)`, Hessian estimates, recession function $f_\infty$, and concrete area-type examples.
* `Papers/arxiv-2610.14321/Functional.lean`: $BV_{\mathrm{loc}}(\mathbb{R}^2, \mathbb{R}^N)$, relaxed functional $\hat{J}[u, \Omega]$, and Definition 1.1 (`IsEntireLocalMinimizer`).
* `Papers/arxiv-2610.14321/FirstVariation.lean`: product-rule distributional derivatives for $\eta u$ and first-variation equations `(2.1)` and `(2.2)`.
* `Papers/arxiv-2610.14321/Caccioppoli.lean`: averaged Hessian bilinear/quadratic forms and global Caccioppoli decay (`(2.3)`–`(2.6)`, `(2.12)`).
* `Papers/arxiv-2610.14321/Liouville.lean`: Corollary 1.5 and Theorem 1.2.
* `Papers/arxiv-2610.14321/SmoothEulerLagrange.lean`: $C^2$ Euler–Lagrange equations and distributional integration by parts against $BV_{\mathrm{loc}}$ perturbations.
* `Papers/arxiv-2610.14321/Uniqueness.lean`: Theorem 2.1 and Remark 2.2.
* `Papers/arxiv-2610.14321/AffineMinimizers.lean`: general-$N$ constant minimizers and Remark 2.3 (minimality and $L^\infty$-rigidity of scalar affine functions).
* `Papers/arxiv-2610.14321/ScalarBVBridge.lean`: internal bridge for Stampacchia level-set vanishing, band-truncation `acGrad` identities, finite-sum `gradMeasure` linearity, and weighted polar variation bounds for $N = 1$.
* `Papers/arxiv-2610.14321/DyadicTruncation.lean`: dyadic staircase truncation of $t \mapsto 1/t$ and exact additivity of singular total variation and `acGrad`.
* `Papers/arxiv-2610.14321/OneSidedVariation.lean`: first-order dyadic-band variational inequality for one-sided scalar minimizers.
* `Papers/arxiv-2610.14321/OneSidedLiouville.lean`: dyadic weighted Caccioppoli estimate and Theorem 3.1.
