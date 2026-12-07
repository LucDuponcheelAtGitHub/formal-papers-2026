# Formalization of `arXiv:2604.15042v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Cheuk Fung (Joshua) Lau, *"On the number of prime factors of
consecutive integers"* ([arXiv:2604.15042v3](https://arxiv.org/abs/2604.15042), Journal of the
London Mathematical Society, DOI [10.1112/jlms.70761](https://doi.org/10.1112/jlms.70761)).

## Source & Attribution

- **Title**: *On the number of prime factors of consecutive integers*
- **Author(s)**: Cheuk Fung (Joshua) Lau
- **Copyright**: Copyright © 2026 Cheuk Fung (Joshua) Lau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15042 (`arXiv:2604.15042v3`); DOI: https://doi.org/10.1112/jlms.70761
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article (`arXiv:2604.15042v3`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2604_15042.WeakAverageNumbersConjecture` (assumed in `Papers.arxiv_2604_15042.false_erdos679_of_weakAverageNumbers`, `Papers.arxiv_2604_15042.not_erdos679ConjecturePart1_of_weakAverageNumbers`, and `Papers.arxiv_2604_15042.not_erdos679Conjecture_of_weakAverageNumbers`); `Papers.arxiv_2604_15042.StrongAverageNumbersConjecture` (assumed in `Papers.arxiv_2604_15042.mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers` and `Papers.arxiv_2604_15042.mainThmMinusSharpnessConjecture_of_strongAverageNumbers`); `Papers.arxiv_2604_15042.DivisorOptimalityConjecture` (assumed in `Papers.arxiv_2604_15042.not_divisor_sublinear_of_conjecture` and `Papers.arxiv_2604_15042.not_exists_divisor_sublinear_infinite_of_conjecture`).

## Scope Overview

Every compiled definition, lemma, proposition, theorem, conjecture, and corollary in
`main__1_.tex` (`arXiv:2604.15042v3`) is formalized without `sorry`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Open conjectures from
the paper (Erdős Problems #413, #826, and #679 in `PaperLib`, and sharpness/short-interval
conjectures in [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean)) are formalized as explicit
`Prop` definitions and passed as explicit hypotheses where conditional consequences are proved.

## Main Results (`Papers.arxiv_2604_15042`)

| Paper result (`arXiv:2604.15042v3`) | Lean declaration | Module |
| :--- | :--- | :--- |
| Conjecture 1 (Erdős #248 / Tao–Teräväinen) | `erdos_248_tao_teravainen` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Conjecture 2 (Erdős #413) | `ArithmeticFunction.Erdos413Conjecture` | [`ConsecutiveFactorsConjectures.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/ConsecutiveFactorsConjectures.lean) |
| Conjecture 3 (Erdős #826) | `ArithmeticFunction.Erdos826Conjecture` | [`ConsecutiveFactorsConjectures.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/ConsecutiveFactorsConjectures.lean) |
| Conjecture 4 (Erdős #679) | `ArithmeticFunction.Erdos679Conjecture` (`Part1`, `Part2`) | [`ConsecutiveFactorsConjectures.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/ConsecutiveFactorsConjectures.lean) |
| Theorem 1.1 | `main_theorem_plus`, `main_theorem_plus_zero` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Conjecture 5 | `MainThmSharpnessConjecture` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |
| Corollary 1.2 | `cor_826_divisor` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Theorem 1.3 | `main_theorem_minus`, `main_theorem_minus_zero` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Conjecture 6 | `MainThmMinusSharpnessConjecture` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |
| Proposition 1.4 (Section 1, `Ω` sharpness) | `prop_sharpness_cardFactors` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Corollary 1.5 (Section 1, `ω(n - k) ≤ k`) | `cor_413_weak` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Proposition 5.1 (Eq. (5.1)) | `prop_mainlargedeviations`, `prop_mainlargedeviations_sharp` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Proposition 5.2 (Eqs. (5.2)–(5.5)) | `eventually_prop_largedeviations` | [`PowerTailBounds.lean`](Papers/arxiv_2604_15042/PowerTailBounds.lean) |
| Lemma 5.3 (Eqs. (5.7)–(5.10)) | `eventually_moment_medium_primes_le`, `eventually_moment_large_primes_le`, `eventually_moment_power_primes_medium_le`, `eventually_moment_medium_large` | [`MomentBounds.lean`](Papers/arxiv_2604_15042/MomentBounds.lean), [`PowerMomentBounds.lean`](Papers/arxiv_2604_15042/PowerMomentBounds.lean) |
| Lemma 5.4 | `stirling_second_kind_bounds`, `stirlingSecond_le_div_log_pow`, `hasSum_stirlingSecond_mul_pow_div_factorial`, `sum_stirlingSecond_mul_pow_le` | [`StirlingMoments.lean`](Papers/arxiv_2604_15042/StirlingMoments.lean) |
| Proposition 5.5 | `eventually_prop_mainpropaxioms` | [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) |
| Subsection 6.1 (Sieve setup & Prop. 5.5(A)) | `Gevrey.gevreyAutoconvBumpTilted`, `Gevrey.gevreySieveKernel`, `sieveWeight`, `sieveMeasure`, `ae_sieveMeasure_support` | [`FourierDecay.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/GevreyBump/FourierDecay.lean), [`Parameters.lean`](Papers/arxiv_2604_15042/Parameters.lean), [`SieveMeasure.lean`](Papers/arxiv_2604_15042/SieveMeasure.lean) |
| Lemma 6.1 (Eq. (6.2), Eq. (6.3)) | `eventually_sieveSum_crt_approx`, `eventually_sieveMass_asymp`, `sieveMainTerm_eq_integral_normEuler`, `eventually_sieveMeasure_dvd_integral_le` | [`CRTExpansion.lean`](Papers/arxiv_2604_15042/CRTExpansion.lean), [`SieveMeasure.lean`](Papers/arxiv_2604_15042/SieveMeasure.lean), [`SieveIntegral.lean`](Papers/arxiv_2604_15042/SieveIntegral.lean), [`SieveDivisibilityIntegral.lean`](Papers/arxiv_2604_15042/SieveDivisibilityIntegral.lean) |
| Lemma 6.2 | `eventually_sieveMeasure_large_dvd_le` | [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) |
| Lemma 6.3 | `eventually_sum_sieveMeasure_medium_trunc_le`, `eventually_sum_sieveMeasure_medium_le` | [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) |
| Lemma 6.4 | `eventually_sieveMeasure_primePow_cancel`, `eventually_sieveMeasure_tiny_primePow_cancel` | [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) |
| Lemma 6.5 | `eventually_sieveMeasure_tiny_valuation_le` | [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) |
| Eq. (5.10) / Prop. 5.5(E) & Section 1 ($k = 1$ first-moment control) | `eventually_expected_cardFactors_one_le` | [`ShiftOneMoment.lean`](Papers/arxiv_2604_15042/ShiftOneMoment.lean) |
| Lemma 7.1 | `probability_largest_gap`, `probability_largest_gap_of_smooth` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |
| Theorem 7.2 | `density_semiprimes` | [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean) |
| Conjecture 7 | `StrongAverageNumbersConjecture` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |
| Conjecture 8 | `WeakAverageNumbersConjecture` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |
| Theorem 7.3 & conditional deductions | `false_erdos679_of_weakAverageNumbers`, `not_erdos679ConjecturePart1_of_weakAverageNumbers`, `not_erdos679Conjecture_of_weakAverageNumbers`, `mainThmMinusSharpnessConjecture_strong_of_strongAverageNumbers`, `mainThmMinusSharpnessConjecture_of_strongAverageNumbers`, `DivisorOptimalityConjecture`, `not_divisor_sublinear_of_conjecture`, `not_exists_divisor_sublinear_infinite_of_conjecture` | [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean) |

## Module Structure

### Reusable `PaperLib` Foundations

- [`PaperLib/Analysis/Calculus/GevreyBump/FourierDecay.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/GevreyBump/FourierDecay.lean):
  autoconvolution Gevrey-2 bump, nonnegative Fourier transform with half-exponential decay,
  exponentially tilted bump `Gevrey.gevreyAutoconvBumpTilted`, Selberg sieve kernel
  `Gevrey.gevreySieveKernel`, and shifted bivariate integral identity and uniform bound.
- [`PaperLib/NumberTheory/EulerProduct/MeisselMertens.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/EulerProduct/MeisselMertens.lean),
  [`PaperLib/NumberTheory/ExplicitPrimeAbundancy/ZetaBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ExplicitPrimeAbundancy/ZetaBounds.lean),
  & [`PaperLib/NumberTheory/ExplicitPrimeBounds/Mertens.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ExplicitPrimeBounds/Mertens.lean):
  explicit Mertens prime sum estimates, Euler-product reciprocal bounds, and quantitative bounds
  on `riemannZeta` near `s = 1`.
- [`PaperLib/NumberTheory/SelbergDelange/SatheSelbergLower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/SelbergDelange/SatheSelbergLower.lean):
  elementary uniform Sathe–Selberg lower bound for squarefree integers and all integers `≤ x` with
  `ω(m) = k` in the range `1 ≤ k ≤ A log (log x)` for `x ≥ X₀(A)`.
- [`PaperLib/NumberTheory/ArithmeticFunction/ConsecutiveFactorsConjectures.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/ConsecutiveFactorsConjectures.lean):
  canonical `Prop` predicates `Erdos413Conjecture`, `Erdos826Conjecture`, and
  `Erdos679Conjecture{Part1,Part2}`.

### Paper Modules (`Papers/arxiv_2604_15042/`)

- [`Parameters.lean`](Papers/arxiv_2604_15042/Parameters.lean): signed shifts `signedShift σ n k` (`n ± k`), sieve
  parameters `wParam`, `KParam`, `KPlusParam`, `RParam`, `TParam`, modulus `modulusW`, unique
  shift-matching index `matchIndex`, sieve weights `sieveWeight`, and asymptotic bounds including
  `eventually_modulusW_le` (`W ≤ x^{0.61}`).
- [`CRTExpansion.lean`](Papers/arxiv_2604_15042/CRTExpansion.lean): CRT interval congruence counting, admissible divisor
  tuples `IsAdmissibleTuple`, main CRT sum `sieveMainTerm`, `eventually_sieveSum_crt_approx`, and
  prime-power cancellation (`eventually_sieveSum_primePow_cancel`,
  `eventually_sieveSum_tiny_primePow_cancel`).
- [`LocalEulerProduct.lean`](Papers/arxiv_2604_15042/LocalEulerProduct.lean): local Euler factors `eulerLocalFactor`, zeta
  multipliers `zetaLocalMultiplier`, normalized factors `normEulerLocalFactor`, Euler-product
  factorization of `tsum admissibleSummand`, and the zeta Euler-product bridge.
- [`DirichletAlgebra.lean`](Papers/arxiv_2604_15042/DirichletAlgebra.lean) & [`DirichletSeries.lean`](Papers/arxiv_2604_15042/DirichletSeries.lean):
  multivariate exponent-monoid $L^1$ Dirichlet convolution and absolutely convergent
  Dirichlet-series expansions for $\prod_{p > w} \widetilde{E}_p$.
- [`MediumPrimeSeries.lean`](Papers/arxiv_2604_15042/MediumPrimeSeries.lean), [`MediumPrimeFactor.lean`](Papers/arxiv_2604_15042/MediumPrimeFactor.lean),
  [`MediumPrimeOne.lean`](Papers/arxiv_2604_15042/MediumPrimeOne.lean), & [`MediumPrimeSieve.lean`](Papers/arxiv_2604_15042/MediumPrimeSieve.lean):
  inverse Euler-factor defect coefficients, subset-indexed factorization of `sieveMainTerm` over
  medium-prime subsets, singleton $k = 1$ bound, and factorial-weighted medium-prime sum bound.
- [`ZetaLocalFactor.lean`](Papers/arxiv_2604_15042/ZetaLocalFactor.lean) &
  [`CoordIntegralAsymptotics.lean`](Papers/arxiv_2604_15042/CoordIntegralAsymptotics.lean): quantitative pole bounds for
  `riemannZeta`, separable 2D coordinate kernels `coordKernel` and `coordIntegral`, uniform
  box approximation by `gevreySieveKernel`, and complex-analytic shifted integral estimates.
- [`SieveOneDim.lean`](Papers/arxiv_2604_15042/SieveOneDim.lean), [`SieveIntegral.lean`](Papers/arxiv_2604_15042/SieveIntegral.lean),
  [`SieveMeasure.lean`](Papers/arxiv_2604_15042/SieveMeasure.lean), &
  [`SieveDivisibilityIntegral.lean`](Papers/arxiv_2604_15042/SieveDivisibilityIntegral.lean): one-dimensional Euler product
  and local sieve integrals (`oneDimSieveIntegral`, `sieveLocalIntegral`), normalizing product
  `sieveMainProd`, discrete sieve probability measure `sieveMeasure σ x A`, normalization asymptotic
  `eventually_sieveMass_asymp`, and divisibility bound `eventually_sieveMeasure_dvd_integral_le`
  (Eq. (6.3)).
- [`SieveAsymptotics.lean`](Papers/arxiv_2604_15042/SieveAsymptotics.lean) & [`ShiftOneMoment.lean`](Papers/arxiv_2604_15042/ShiftOneMoment.lean):
  Proposition 5.5 (`eventually_prop_mainpropaxioms`), tiny-prime valuation
  bounds (`eventually_sieveMeasure_tiny_valuation_le`), and the $k = 1$ first-moment bound
  `eventually_expected_cardFactors_one_le`.
- [`StirlingMoments.lean`](Papers/arxiv_2604_15042/StirlingMoments.lean), [`MomentBounds.lean`](Papers/arxiv_2604_15042/MomentBounds.lean),
  [`PowerMomentBounds.lean`](Papers/arxiv_2604_15042/PowerMomentBounds.lean), & [`PowerTailBounds.lean`](Papers/arxiv_2604_15042/PowerTailBounds.lean):
  Stirling second-kind bounds and generating functions, medium-, large-, and prime-power high-moment
  bounds (`eventually_moment_medium_large`), and Proposition 5.2
  (`eventually_prop_largedeviations`).
- [`MainTheorem.lean`](Papers/arxiv_2604_15042/MainTheorem.lean): `prop_mainlargedeviations_sharp`,
  `prop_mainlargedeviations`, `main_theorem_plus`, `main_theorem_plus_zero`, `cor_826_divisor`,
  `erdos_248_tao_teravainen`, `main_theorem_minus`, `main_theorem_minus_zero`,
  `prop_sharpness_cardFactors`, `cor_413_weak`, `density_semiprimes`, and sanity witness
  `signedShift_cardFactors_witness_twelve`.
- [`ConditionalFalsity.lean`](Papers/arxiv_2604_15042/ConditionalFalsity.lean): Section 7 Borel–Cantelli largest-gap
  lemma (`probability_largest_gap`, `probability_largest_gap_of_smooth`), conditional disproof of
  Erdős #679 (`false_erdos679_of_weakAverageNumbers`, `not_erdos679Conjecture_of_weakAverageNumbers`),
  conditional proof of `MainThmMinusSharpnessConjecture`, and conditional divisor-exponent
  optimality (`not_divisor_sublinear_of_conjecture`,
  `not_exists_divisor_sublinear_infinite_of_conjecture`).
- [`../arxiv_2604_15042.lean`](Papers/arxiv_2604_15042/): root module exporting all submodules.

## Formalization Notes

None.
