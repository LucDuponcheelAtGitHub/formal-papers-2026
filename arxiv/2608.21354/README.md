# Formalization of `arXiv:2608.21354` — Almost Sure Upper Bound for Sums of Random Multiplicative Functions and Critical Chaos

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Almost sure upper bound for sums of random multiplicative functions and critical chaos*
- **Author(s)**: William Verreault
- **Copyright**: Copyright © 2026 William Verreault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.21354 (`arXiv:2608.21354v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Conditional Hypotheses

This directory (`Papers/arxiv-2608.21354/` and umbrella `Papers/arxiv-2608.21354.lean`) contains a complete Lean 4 formalization of all compiled theorems, corollaries, lemmas, definitions, and open conjectures in `main.tex` inside `namespace Papers.«arxiv-2608.21354»`.

- **Open conjecture**: Conjecture 1.4 (`main.tex:314-322`) is formalized as a `Prop`-valued predicate `SteinhausCriticalChaosLILConjecture` (aliasing `RandomMultiplicative.SteinhausCriticalChaosLILConjecture`), together with a proved almost-sure uniqueness theorem `steinhausCriticalChaosLIL_unique_ae` showing that any random limit $V_\infty$ satisfying the conjecture is almost surely unique.

## Paper-to-Lean Mapping

All declarations below reside in `namespace Papers.«arxiv-2608.21354»`.

| Paper Reference (`main.tex`) | Mathematical Content | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Section 1.1 (`main.tex:80`) | Iterated natural logarithms $\log_2 x$, $\log_3 x$, $\log_k x$ | `log2`, `log3`, `iterLog` | `Arithmetic.lean` |
| **Theorem 1.1** (`thm:main`, `main.tex:82-94`, `1227-1391`) | Almost sure upper bound $\|M_f(x)\| \le C \sqrt{x} (\log_2 x)^{1/4} G(\log_3 x)$ under $\sum_{\ell \ge 3} \frac{\ell \log \ell}{G(\ell)^2} < \infty$ | `theorem_main` | `MainTheorem.lean` |
| Section 1.1 (`main.tex:98-101`) | Integral-test equivalence $\sum_{\ell \ge 3} \frac{\ell \log \ell}{G(\ell)^2} < \infty \iff \int_3^\infty \frac{t \log t}{G(t)^2}\,dt < \infty$ | `summable_main_iff_integrableOn` | `MainTheorem.lean` |
| **Corollary 1.2** (`main.tex:190-218`) | Explicit bound $\sqrt{x}(\log_2 x)^{1/4}\log_3 x \log_4 x (\log_5 x)^{1/2+\varepsilon}$, $(\log_3 x)^{1+o(1)}$ form, and Harper's conjecture | `corollary_explicit_bound`, `corollary_iterated_log_o1`, `corollary_harper_conjecture_uniform`, `corollary_harper_conjecture` | `Corollaries.lean` |
| **Corollary 1.3** (`main.tex:228-235`) | Exact almost sure exponent $\limsup_{x \to \infty} \frac{\log(1 + \|M_f(x)\|/\sqrt{x})}{\log_3 x} = \frac{1}{4}$ | `corollary_limsup_quarter` (`EReal`), `corollary_limsup_quarter_real` (`ℝ` + boundedness witnesses) | `Corollaries.lean` |
| Section 1.3 (Canonical models) | Non-vacuity instantiations of Theorem 1.1 and Corollaries 1.2–1.3 on Haar-Steinhaus and product-Rademacher spaces | `steinhaus_main_and_corollaries_witness`, `rademacher_main_and_corollaries_witness` | `Corollaries.lean` |
| **Conjecture 1.4** (`conj:chaos-lil`, `main.tex:314-322`) | Critical-chaos law of the iterated logarithm conjecture in the Steinhaus model and a.s. uniqueness of $V_\infty$ | `SteinhausCriticalChaosLILConjecture`, `steinhausCriticalChaosLILConjecture_iff`, `steinhausCriticalChaosLIL_unique_ae` | `CriticalChaos.lean` |
| **Lemma 2.1** (`lem:subgaussian`, `main.tex:362-415`) | Stopped Freedman–Pinelis concentration for complex martingales with conditional sign or unit-circle increments | `lemma_subgaussian` | `Arithmetic.lean` |
| **Lemma 2.2** (`lem:vector-doob`, `main.tex:417-460`) | Weighted $\ell^2$-valued Doob maximal inequality | `lemma_vector_doob`, `lemma_vector_doob_integral` | `Arithmetic.lean` |
| **Lemma 2.3** (`lem:arithmetic`, `main.tex:466-515`) | Mertens prime-reciprocal sum, prime-Euler products, Brun–Titchmarsh/Selberg short-interval prime sum, and Rankin smooth-number bound | `lemma_arithmetic`, `lemma_arithmetic_mertens_sum`, `lemma_arithmetic_prod_one_add_inv`, `lemma_arithmetic_prod_inv_one_sub_inv`, `lemma_arithmetic_short_interval_prime_sum`, `lemma_arithmetic_smooth_count` | `Arithmetic.lean` |
| **Lemma 2.4** (`lem:sparse-grid`, `main.tex:521-600`) | Lau–Tenenbaum–Wu sparse-grid interpolation along $x_i = \lfloor \exp(i^{c_0}) \rfloor$ | `lemma_sparse_grid`, `lemma_sparse_grid_sSup` | `CriticalChaos.lean` |
| **Lemma 2.5** (`lem:critical-energy`, `main.tex:606-698`) | Parseval–Plancherel identity, positivity, normalization, and martingale property of normalized smooth energy $Z_y$ | `lemma_critical_energy` | `CriticalChaos.lean` |
| **Lemma 2.6** (`lem:critical-moment`, `main.tex:700-804`) | Uniform fractional-moment bound $\mathbb{E}[Z_y^q] \le C D_q(y)^q$ for $2/3 \le q < 1$, including Rademacher prime-$2$ and high-frequency reductions | `lemma_critical_moment` | `CriticalChaos.lean` |
| Section 3 (`main.tex:808-840`) | Macroblock scales $\Lambda_\ell, X_\ell, \tau_0, J_\ell, y_j$, sparse-grid macroblock sets, and cardinality bound `(3.1)` | `macroLambda`, `macroEndpoint`, `macroTau0`, `macroJ`, `layerTau`, `layerCutoff`, `macroGridIndices`, `card_macroGridIndices_le`, `card_macroGridIndices_le_exp_macroLambda` | `PrimeMartingale.lean` |
| **Lemma 3.1** (`lem:largest-prime`, `main.tex:844-862`) | Largest-prime decomposition $M_f(x) = \Psi_f(x, y_0) + \mathcal{M}_\ell(x) + \mathcal{R}_\ell(x)$ and $L^2$ remainder bound | `primeMartingale`, `primeRemainder`, `primeQuadraticClock`, `lemma_largest_prime` | `PrimeMartingale.lean` |
| **Lemma 3.2** (`lem:negligible`, `main.tex:864-874`) | Almost sure negligibility of $\Psi_f(x_i, y_0)$ and $\mathcal{R}_\ell(x_i)$ on sparse-grid test points | `lemma_negligible` | `PrimeMartingale.lean` |
| Section 3.1 (`eq:main-subgaussian`, `main.tex:876-880`) | Stopped subgaussian tail bound for $\mathcal{M}_\ell(x)$ controlled by $V_\ell(x)$ | `measureReal_primeMartingale_gt_and_clock_le` | `PrimeMartingale.lean` |
| Section 3.2 (`main.tex:881-948`) | Maximal layer energies $\mathcal{U}_j$, near-layer window $\mathcal{N}_\ell(x)$ of width $K_\ell = 2\ell + 2$, and short-interval clock splitting `(eq:clock-split)` | `layerMaxEnergy`, `macroLayerEnergy`, `nearLayerIndices`, `macroWindowWidth`, `nearLayerIndices_subset_window`, `primeQuadraticClock_le_split` | `LayerEnergy.lean` |
| **Lemma 3.3** (`lem:smoothing`, `main.tex:887-1049`) | Smoothing the quadratic clock $V_\ell(x_i)/x_i$ into consecutive windows of $\mathcal{U}_j$ up to a summable exceptional event | `lemma_smoothing` | `ClockSmoothing.lean` |
| Section 4 (`main.tex:1070-1221`) | Stopping time $\sigma_a$, optional sampling along prime filtrations, stopped layer energies $\mathcal{U}_j^{(a)}$, and concave Doob tail bound for $Z_{\sigma_a}$ | `stoppedCutoffNat`, `optional_sampling_nat`, `stoppedLayerEnergy`, `stopped_terminal_partial_sum_le`, `stopped_criticalEnergy_tail_le` | `StoppedEnergy.lean` |
| **Lemma 4.1** (`lem:windows`, `main.tex:1055-1225`) | Conditional exponential-moment iteration and tail estimate for consecutive windows of maximal layer energies | `lemma_windows_finset`, `lemma_windows` | `WindowEstimate.lean` |

## Supporting `PaperLib` Infrastructure Added

- `PaperLib.Probability.Martingale.StoppedSubgaussian` — Stopped Freedman–Pinelis concentration for complex martingales with conditional symmetric-sign or uniform unit-circle increments.
- `PaperLib.Probability.Martingale.VectorDoob` — Weighted finite-horizon $\ell^2$-valued Doob maximal inequality.
- `PaperLib.NumberTheory.ArithmeticFunction.PiltzDivisor` — Piltz $k$-fold divisor function $d_k(n)$, multiplicativity, prime-power binomial formula, and prime-power moment bounds.
- `PaperLib.NumberTheory.Multiplicative.Random.Orthogonality` — Pairwise orthogonality and $L^2$ isometry for random multiplicative functions.
- `PaperLib.NumberTheory.Multiplicative.Random.FourthMoments` — Fourth-moment bounds for sums of Steinhaus and Rademacher random multiplicative functions via $d_k$ divisor majorants.
- `PaperLib.NumberTheory.Multiplicative.Random.Models` — Steinhaus and Rademacher random multiplicative function models, canonical Haar/infinite-product realizations, and joint-law uniqueness.
- `PaperLib.NumberTheory.Multiplicative.Random.SmoothFiltrations` — Prime filtrations $\mathcal{F}_y$, conditional expectations of smooth partial sums, and conditional Rademacher/Haar symmetry.
- `PaperLib.NumberTheory.Multiplicative.Random.SparseGrid` — Dyadic maximal $L^4$ chaining and Lau–Tenenbaum–Wu sparse-grid interpolation.
- `PaperLib.NumberTheory.Multiplicative.Random.EulerProduct` — Truncated random Euler products, vertical periodicity, Parseval–Plancherel whole-line identity, and Steinhaus Fourier-shift invariance.
- `PaperLib.NumberTheory.Multiplicative.Random.EulerEnergy` — Normalized whole-line smooth energy $Z_y$, martingale property, prime jump bound $Z_p \le 6 Z_{p-1}$, and critical-chaos scale $D_q(y)$.
- `PaperLib.NumberTheory.Multiplicative.Random.CriticalChaosPillars` — Rademacher prime-$2$ removal, punctured high-frequency local energy moments, and the three published Harper megatheorems.
