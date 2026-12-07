# Formalization of *On a conjecture of Goldmakher* (`arXiv:2605.29111`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander P. Mangerel, *"On a conjecture of Goldmakher"*, `arXiv:2605.29111v1`, formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Lemma 3.2**: The literal $O(V(\phi))$ error term in equation (17) is amended to $O(V(\phi) + 1)$ (`exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit`), accompanied by the counterexample `not_exists_tenenbaum_pure_variation_error` (detailed below).
- **Proposition 3.1**: The manuscript states $\xi \in [-1, 1]$ and $1 \le y \le x$, whereas $1/|\xi|$ is undefined at $\xi = 0$ and $\log \log y \to -\infty$ as $y \to 1^+$ while $\mathcal{R}_f(y) = 0$ on $[1, 2)$. The formalization (`exists_primeReSum_counterFunc_small_range`, `exists_primeReSum_counterFunc_large_range`, and `exists_primeReSum_counterFunc_estimate` in `Papers/arxiv_2605_29111/PrimeSumEstimate.lean`) clarifies the domain of definition to $\xi \ne 0$ and $2 \le y$ (and drops the redundant upper cap $y \le x$ in `exists_primeReSum_counterFunc_estimate`).
- **Theorem 1.3 and Remark 4.3**: Because $f \in \mathcal{F}$ is complex-valued (while Conjecture 1.1 holds for real-valued $f \in \mathcal{F}_{[-1, 1]}$), the magnitude of $L_f(x)$ is formalized via the complex norm `‖logPartialSum f x‖` (matching $|L_f(y)|$ in Section 4). In Section 4, negating the bound uniformly over $y \ge 1$ directly yields a counterexample scale $x^\ast \in (\exp((\log x)^{(1+2\beta)/3}), x^{4 \log \log x}]$ as observed in Remark 4.3 (`exists_window_counterexample_counterFunc`). In addition, `PointwiseCounterexample.lean` proves `exists_counterexample_at_every_scale` at every prescribed scale $x \ge x_0(C)$ by combining an $L^1$ Mellin integral lower bound at an auxiliary scale $Z = \exp(\log x / (16 \log \log x))$ with large-prime phase alignment over $(\sqrt{x}, x]$.

Source: Alexander P. Mangerel, *"On a conjecture of Goldmakher"*, `arXiv:2605.29111v1` (`GoldConjV3.tex`, submitted 2026-05-27, updated 2026-05-29).

### 1. Constant-Component Remainder in Lemma 3.2 (`GoldConjV3.tex`, lines 365–372)

- **Source statement**: For $t \in [-1, 1] \setminus \{0\}$, $z > w \ge e^{1/|t|}$, and any $1$-bounded $2\pi$-periodic function $\phi$ of bounded variation, equation (17) states
  $$\sum_{w < p \le z} \frac{\phi(t \log p)}{p} = \left(\frac{1}{2\pi} \int_0^{2\pi} \phi(u)\,du\right) \log\left(\frac{\log z}{\log w}\right) + O\bigl(V(\phi)\bigr),$$
  where $V(\phi)$ denotes the total variation of $\phi$ on a period.
- **Note**: When $\phi$ is a nonzero constant function, its total variation $V(\phi)$ vanishes while the prime reciprocal sum on $(w, z]$ still carries a nonzero Mertens remainder. Concretely, taking $\phi(u) = 1$ for all $u \in \mathbb{R}$, $t = 1$, $w = 3 \ge e^1$, and $z = 4$ satisfies every hypothesis of Lemma 3.2 with $V_{[0, 2\pi]}(\phi) = 0$, while $(3, 4]$ contains no primes and the main term equals $\log(\log 4 / \log 3) > 0$.
- **Lean counterexample**: `Papers.arxiv_2605_29111.not_exists_tenenbaum_pure_variation_error` in `Papers/arxiv_2605_29111/PrimeSumEstimate.lean`.
- **Formalized statement**: Replacing $O(V(\phi))$ by $O(V(\phi) + 1)$ (compare R. R. Hall and G. Tenenbaum, *Divisors*, Cambridge Tracts in Mathematics 90, 1988, Lemma 30.1) absorbs the Mertens remainder of the mean term for $1$-bounded $\phi$ and suffices for all applications in Sections 3–5, where each test function has bounded variation $O(1)$. Proved under standard Lean axioms as `Papers.arxiv_2605_29111.exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit` in `Papers/arxiv_2605_29111/PrimeSumEstimate.lean` (from the frequency-uniform periodic bounded-variation prime-averaging bound `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le` in `PaperLib/NumberTheory/Pretentious/BoundedVariationAveraging.lean`).

## Source & Attribution

- **Title**: *On a conjecture of Goldmakher*
- **Author(s)**: Alexander P. Mangerel
- **Copyright**: Copyright © 2026 Alexander P. Mangerel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29111 (`arXiv:2605.29111v1`); arXiv math.NT (submitted 2026-05-27, updated 2026-05-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, corollaries, remarks, and main theorems of `arXiv:2605.29111v1` are formalized and proved under standard Lean axioms on canonical `ArithmeticFunction ℂ`, `LSeries`, `riemannZeta`, and `Pretentious` carriers, with no additional axioms or unproved hypotheses:

- **Goldmakher's conjecture and its convolution consequence** (Section 1, Conjecture 1.1, Conjecture 1.4, equation (4)): formal definitions `GoldmakherConjecture` and `AltGoldmakherConjecture` on $1$-bounded completely multiplicative functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, the hyperbola bound $\|L_f(x) - \tilde{M}_{1 \ast f}(x)\| \le 1$, and the implication `GoldmakherConjecture → AltGoldmakherConjecture`.
- **Unimodular counterexample construction** (Section 2, equation (10), Proposition 2.1): explicit unimodular completely multiplicative functions $f_{\xi, \delta}$ with $\|f_{\xi, \delta}(p)\| = 1$ at all primes $p$ and $\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p))) \le 0$, together with the exact equality characterization $\cos(\xi \log p) \in \{0, 1\} \cup [-1, -1/(1 + \delta)]$.
- **Prime real-part sum asymptotics and $L$-function peak** (Section 3, Lemma 3.2, Proposition 3.1, Corollary 3.3, Proposition 3.4): Hall–Tenenbaum periodic bounded-variation prime-phase averaging (derived from the classical Prime Number Theorem, Jordan decomposition, and Fubini's theorem), asymptotic evaluation of $\mathcal{R}_{f_{\xi, \delta}}(y) = \sum_{p \le y} \mathrm{Re}(f_{\xi, \delta}(p))/p$ across $y \le e^{1/|\xi|}$ and $e^{1/|\xi|} < y \le x$, logarithmic growth $\mathcal{R}_f(x) \gg \log \log x$, and the off-real peak lower bound $\|L(\sigma + i\xi, f)\zeta(\sigma + i\xi)\| \gg (\sigma - 1)^{-c\delta} \|L(\sigma, f)\| \|\zeta(\sigma)\|$.
- **Finite-scale window and pointwise counterexamples** (Section 4, Lemma 4.1, Lemma 4.2, Remark 4.3, Theorem 1.3): divisor-sum upper bound $\|\tilde{M}_{1 \ast f}(X)\| \ll \log X$, the $L^2$ Mellin–Plancherel identity, the Section 4 contradiction yielding a counterexample scale $x^\ast \in (\exp((\log x)^{(1+2\beta)/3}), x^{4 \log \log x}]$, and the pointwise counterexample theorem at every prescribed scale $x \ge x_0(C)$.
- **Single-function infinite-scale disproof** (Section 5, Theorem 1.2): coherent inductive prime-patching producing a single unimodular $f \in \mathcal{F}$ for which
  $$\limsup_{x \to \infty} \frac{\|L_f(x)\|}{1 + (\log x) e^{-\mathbb{D}(f, 1; x)^2}} = \infty \quad \text{and} \quad \limsup_{x \to \infty} \frac{\|L_f(x)\|}{1 + \exp(\mathcal{R}_f(x))} = \infty$$
  in `EReal`, thereby refuting both `AltGoldmakherConjecture` and `GoldmakherConjecture`.

## Section-to-Module Mapping

| Paper section / results | Module | Key declarations |
|:--- |:--- |:--- |
| Shared Euler-product & Mertens bridges (equation (8)) | `PaperLib/NumberTheory/Pretentious/EulerProductBridge.lean` | `Pretentious.LSeries_eulerProduct_exp_log_of_isCompletelyMultiplicative`, `Pretentious.exists_norm_LSeries_bounds_of_isCompletelyMultiplicative`, `Pretentious.exists_norm_LSeries_zeta_mul_shift_bounds`, `Pretentious.exists_log_mul_exp_neg_distanceSq_bounds` |
| Shared periodic BV prime-phase averaging (Lemma 3.2 engine) | `PaperLib/NumberTheory/Pretentious/BoundedVariationAveraging.lean` | `Pretentious.exists_abs_sum_primesInRange_log_div_sub_log_unif_le`, `Pretentious.exists_abs_sum_primesInRange_periodic_bv_div_sub_le` |
| Section 1 (Conjecture 1.1, Conjecture 1.4, equation (4)) | `Papers/arxiv_2605_29111/Defs.lean` | `ofPrimes`, `IsOneBoundedCompMult`, `logPartialSum`, `avgPartialSum`, `primeReSum`, `smoothLogPartialSum`, `GoldmakherConjecture`, `AltGoldmakherConjecture`, `norm_logPartialSum_sub_avgPartialSum_le` |
| Section 2 (equation (10), Proposition 2.1) | `Papers/arxiv_2605_29111/Construction.lean` | `counterRealPart`, `counterImagPart`, `counterPrimeVal`, `counterFunc`, `norm_counterPrimeVal_eq_one`, `isOneBoundedCompMult_counterFunc`, `re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos`, `re_one_sub_cpow_mul_one_add_counterPrimeVal_eq_zero_iff` |
| Section 3.1 (Lemma 3.2, Proposition 3.1, Corollary 3.3) | `Papers/arxiv_2605_29111/PrimeSumEstimate.lean` | `exists_abs_sum_primesInRange_periodic_bv_div_sub_le_unit`, `not_exists_tenenbaum_pure_variation_error`, `phiParam`, `alpha0Param`, `betaParam`, `exists_primeReSum_counterFunc_estimate`, `exists_primeReSum_counterFunc_ge_at_top`, `exists_primeReSum_counterFunc_large` |
| Section 3.2 & Section 5 (Proposition 3.4, equations (31)–(32)) | `Papers/arxiv_2605_29111/PeakEstimate.lean` | `phaseGain`, `exists_sum_phaseGain_counterFunc_ge`, `exists_LSeries_mul_riemannZeta_ratio_bounds`, `exists_LSeries_mul_riemannZeta_peak`, `exists_LSeries_mul_riemannZeta_peak_perturbed` |
| Section 1 & Section 4 (Lemma 4.1, Lemma 4.2, equations (25) and (27)) | `Papers/arxiv_2605_29111/PlancherelBounds.lean` | `norm_avgPartialSum_zeta_mul_le_mul_log`, `goldmakherConjecture_imp_altGoldmakherConjecture`, `plancherel_avgPartialSum_zeta_mul`, `norm_avgPartialSum_zeta_mul_sub_le_of_le_mul_exp`, `norm_LSeries_zeta_mul_div_le_integral_avgPartialSum` |
| Section 4 & Section 5 (equations (23)–(29), Remark 4.3) | `Papers/arxiv_2605_29111/WindowCounterexample.lean` | `alpha0Param_lt_one_third`, `exists_admissible_counter_params`, `exists_perturbed_window_counterexample`, `exists_window_counterexample_counterFunc` |
| Section 1 & Section 4 (Theorem 1.3) | `Papers/arxiv_2605_29111/PointwiseCounterexample.lean` | `exists_counterexample_at_every_scale`, `exists_avgPartialSum_counterexample_at_every_scale` |
| Section 1 & Section 5 (Theorem 1.2, equation (30)) | `Papers/arxiv_2605_29111/InfiniteScales.lean` | `exists_infinite_scales_counterexample`, `exists_limsup_logPartialSum_ratio_eq_top`, `not_altGoldmakherConjecture`, `not_goldmakherConjecture` |
| Paper umbrella export | `Papers/arxiv_2605_29111.lean` | Re-exports all paper modules |
