# A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S. Decennial Census (`arXiv:2606.29835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of the mathematical definitions, privacy
accounting reductions, sieve-accelerated trapezoidal quadrature algorithm, and uniform Edgeworth
error analysis from Buxin Su, Weijie Su, and Chendi Wang, *A Sieve-Accelerated Quadrature Method
for Exact Privacy Accounting in the 2020 U.S. Decennial Census* (`arXiv:2606.29835v1`).

All declarations in `Papers/arxiv_2606_29835/` live inside `namespace Papers.arxiv_2606_29835`
and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in the 2020 U.S.
  Decennial Census*
- **Author(s)**: Buxin Su, Weijie Su, Chendi Wang
- **Copyright**: Copyright © 2026 Buxin Su, Weijie Su, Chendi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29835 (`arXiv:2606.29835v1`); arXiv cs.CR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every definition, proposition, lemma, theorem, and numerical fact in
  Sections 2, 3, 4, and 6 and Appendices A–E of `arXiv:2606.29835v1`, including:
  - Differential privacy definitions (`IsApproxDP`, `IsZCDP`), discrete Gaussian Rényi divergence and
    product zCDP guarantees (`discreteGaussian_renyiDiv_le`, `censusPair_isZCDP`), the 80-entry 2020
    Census DHC allocation from Table 1 (`dhcTypicalAllocation`, `dhcTypicalAllocation_sum`,
    `tab_PLB_typical_latticeScale`), and parallel composition (`prop_parallel_comp_fdp`,
    `prop_parallel_comp_eps_delta`, `census_parallel_comp_fdp`, `census_parallel_comp_eps_delta`
    for `censusBlockMechanism` under `BlockPairAdj`).
  - Privacy-profile, $(\varepsilon, \delta)$-DP, and parametric Neyman–Pearson $f$-DP tail
    reductions (`lemma_privacy_profile`, `prop_eps_delta_curve`, `prop_f_dp_curve`,
    `prop_f_dp_curve_interior`).
  - Sub-Gaussian concentration (`prop_subgaussian_mgf`, `prop_subgaussian_tail`,
    `weightedDiscreteGaussianSum_abs_ge_le`), rational lattice scaling (`existsUnique_latticeScale`,
    `support_weightedDiscreteGaussianSum_eq_univ`), tail truncation (`prop_choice_U`), repaired
    Fourier inversion (`prop_fourier`), periodic analytic trapezoidal quadrature and optimality of
    $4\pi$ (`lemma_trapezoidal_error`, `lemma_trapezoidal_error_optimal`, `prop_choice_N`),
    characteristic-function sieving in both coordinatewise and multiplicity-grouped forms
    (`lemma_char_property`, `charFilterCandidateSet`, `prop_C`, `charFilterCandidateSetGrouped`,
    `prop_C_grouped`, `F_real_eq_grouped`), trigonometric weight evaluation (`weightTrig_eq`,
    `F_real_eq_trig`, `F_real_eq_zero_of_ge`), the complete quadrature-sieve method (`thm_method`,
    `thm_method_grouped`), and negative-threshold symmetry (`prob_weightedSum_gt_symm`).
  - Analytic Edgeworth remainder theory: $\theta_0$ root existence/bounds (`theta0`,
    `theta0_gt_399`, `theta0_lt_4`), Shevtsova's cubic cosine bound (`lemma_cos`), discrete and
    Edgeworth Fourier identities (`eqn_discrete_fourier_general`, `eqn_edgeworth_fourier_general`,
    `eqn_char_func`), Appendix E remainder bounds (`lemma_omega2`, `lemma_omega3`,
    `lemma_omega4`), the explicit uniform Edgeworth bound (`thm_edgeworth_bound`), the asymptotic
    $O(m^{-3/2})$ rate (`thm_edgeworth_order`), and all seven benchmark fourth cumulant ratio
    enclosures (`fact_lambda_4`).
  - Repaired formulations from Sections 4 and 6 / Appendix E together with compiling
    counterexamples on discrete Gaussian carriers in [Formalization Notes](#formalization-notes),
    [ErrataCounterexamples.lean](Papers/arxiv_2606_29835/ErrataCounterexamples.lean),
    [EdgeworthErrata.lean](Papers/arxiv_2606_29835/EdgeworthErrata.lean), and
    [EdgeworthLargeErrata.lean](Papers/arxiv_2606_29835/EdgeworthLargeErrata.lean).
- **Non-formalized empirical/narrative sections**: Sections 1 and 7 (prose introduction and
  discussion) and Section 5 (numerical evaluation across 43 Census DHC paths and empirical
  observation `eqn:sensitivity_bound`) describe computational experiments rather than proved
  theorems and are out of scope beyond the exact Table 1 allocation and lattice-scaling results.

## Section-to-Module Map

| Paper Section / Labels | Lean Module | Key Declarations |
|---|---|---|
| Sec. 2 (`eq:dp_def`, `eqn:DG`–`eqn:noise`, `tab:PLB_typical`), Sec. 3.1 (`eqn:hypo_test`, `prop:parallel_comp`) | [PrivacyFoundations.lean](Papers/arxiv_2606_29835/PrivacyFoundations.lean) | `dhcTypicalAllocation`, `IsApproxDP`, `IsZCDP`, `discreteGaussian_renyiDiv_le`, `censusPair_isZCDP`, `censusBlockMechanism`, `BlockPairAdj`, `census_parallel_comp_fdp`, `census_parallel_comp_eps_delta` |
| Sec. 3.2, App. B (`lemma:privacy-profile`, `prop:eps_delta_curve`, `prop:f_dp_curve`) | [PrivacyCurves.lean](Papers/arxiv_2606_29835/PrivacyCurves.lean) | `censusNullMeasure`, `censusAltMeasure`, `lemma_privacy_profile`, `prop_eps_delta_curve`, `alphaCurve`, `betaCurve`, `prop_f_dp_curve` |
| App. A.1 (`prop:subgaussian`), Sec. 4 Steps 1–2, App. C.1 (`prop:choice_U`, `prop:fourier`) | [LatticeSieve.lean](Papers/arxiv_2606_29835/LatticeSieve.lean) | `prop_subgaussian_mgf`, `prop_subgaussian_tail`, `existsUnique_latticeScale`, `support_weightedDiscreteGaussianSum_eq_univ`, `practicalU`, `prop_choice_U`, `F_complex`, `F_real`, `prop_fourier` |
| Sec. 4 Steps 3–4, App. C.2–C.3 (`lemma:trapezoidal_error`, `prop:choice_N`, `alg:char_filter`, `prop:C`, `lemma:char_property`, `thm:method`), Sec. 3 (`eqn:conv`) | [QuadratureSieve.lean](Papers/arxiv_2606_29835/QuadratureSieve.lean) | `lemma_trapezoidal_error`, `lemma_trapezoidal_error_optimal`, `dOpt`, `practicalNLowerBound`, `prop_choice_N`, `lemma_char_property`, `charFilterCandidateSet`, `prop_C`, `charFilterCandidateSetGrouped`, `prop_C_grouped`, `F_real_eq_grouped`, `weightTrig_eq`, `F_real_eq_trig`, `thm_method`, `thm_method_grouped`, `prob_weightedSum_gt_symm` |
| Sec. 6 (`eqn: theta_0`), App. E (`lemma: cos`, `eqn:discrete_fourier_general`, `eqn:edgeworth_fourier_general`) | [EdgeworthCosine.lean](Papers/arxiv_2606_29835/EdgeworthCosine.lean) | `thetaEq`, `theta0`, `theta0_gt_399`, `theta0_lt_4`, `shevtsovaA`, `shevtsovaB`, `lemma_cos`, `stdScale`, `eqn_discrete_fourier_general`, `eqn_edgeworth_fourier_general` |
| Sec. 6 & App. E (`lemma: omega2`, `lemma: omega3`, `lemma: omega4`, `eqn: U^m bound`, `eqn:U_m_bound`, `omega5`–`omega7`) | [EdgeworthBounds.lean](Papers/arxiv_2606_29835/EdgeworthBounds.lean) | `cumulantRatio`, `absMomentRatio`, `absMomentRatio_mono_prod`, `edgeworthRemainder`, `edgeworthUpperUm`, `edgeworthUm`, `edgeworthLambda5'`–`7'`, `lemma_omega2`, `lemma_omega3`, `lemma_omega4` |
| Sec. 6 & App. A.1 (`eqn:char_func`, `thm:edgeworth`, `eqn:edgeworth_bound`, `eqn:edgeworth_order`) | [EdgeworthExpansion.lean](Papers/arxiv_2606_29835/EdgeworthExpansion.lean) | `eqn_char_func`, `edgeworthBound`, `thm_edgeworth_bound`, `thm_edgeworth_order` |
| App. A.1 (`fact:lambda_4`) | [CumulantBenchmarks.lean](Papers/arxiv_2606_29835/CumulantBenchmarks.lean) | `fact_lambda_4` |
| Sec. 2 (`tab:PLB_typical`), Sec. 4 (`eqn:F`, `prop:fourier`, `prop:choice_N`, `thm:method`) | [ErrataCounterexamples.lean](Papers/arxiv_2606_29835/ErrataCounterexamples.lean) | `F_source_real`, `erratum_ceil_prop_fourier`, `erratum_ceil_thm_method`, `erratum_neg_t0_mem_candidateSet`, `erratum_neg_t0_prop_choice_N`, `erratum_neg_t0_thm_method`, `erratum_empty_sum_weightTrig`, `tab_PLB_typical_latticeScale` |
| Sec. 6 & App. E (`lemma: omega3`, `thm:edgeworth`, `eqn:edgeworth_bound`) | [EdgeworthErrata.lean](Papers/arxiv_2606_29835/EdgeworthErrata.lean) | `erratum_neg_c_lemma_omega3`, `erratum_neg_c_thm_edgeworth_bound` |
| Sec. 6 & App. E (`lemma: omega4`, `thm:edgeworth`, `eqn:edgeworth_bound`) | [EdgeworthLargeErrata.lean](Papers/arxiv_2606_29835/EdgeworthLargeErrata.lean) | `erratum_large_c_lemma_omega4`, `erratum_large_c_thm_edgeworth_bound` |
| Umbrella export | [Papers/arxiv_2606_29835.lean](Papers/arxiv_2606_29835/) | Re-exports all 11 modules above |

## Shared Mathematical Foundations

General paper-independent prerequisites used across this formalization live in `TauCeti` and
`PaperLib`:

- [`PaperLib/NumericalAnalysis/Quadrature/PeriodicAnalyticTrapezoid.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/PeriodicAnalyticTrapezoid.lean):
  Cauchy/contour-based exponential error bound and constant optimality ($4\pi$) for the periodic
  trapezoidal rule on analytic strips (Trefethen–Weideman Theorem 3.2).
- [`PaperLib/InformationTheory/DifferentialPrivacy/TradeOffFunction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/DifferentialPrivacy/TradeOffFunction.lean):
  Blackwell–Neyman–Pearson trade-off functions, data processing, $f$-DP, $(\varepsilon, \delta)$-DP
  characterizations, and hockey-stick privacy profiles.
- [`PaperLib/Probability/Distributions/DiscreteGaussianSubgaussian.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/DiscreteGaussianSubgaussian.lean):
  Sub-Gaussian moment generating and tail bounds, characteristic-function Poisson representation,
  strict monotonicity and positivity of the real discrete Gaussian characteristic function, and
  cumulants of $\mathcal{N}_{\mathbb{Z}}(0, \sigma^2)$.

## Verification

Built and checked against the frozen `HEAD` commit with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_29835'
```

## Formalization Notes

This document records three mathematical discrepancies observed when formalizing Buxin Su,
Weijie Su, and Chendi Wang, *A Sieve-Accelerated Quadrature Method for Exact Privacy Accounting in
the 2020 U.S. Decennial Census* (`arXiv:2606.29835v1`). Each item cites the exact compiled LaTeX
source in `arxiv_sections/04_numerical.tex`, `arxiv_sections/06_theory.tex`, or
`arxiv_sections/08_appendix.tex` and is paired with compiling Lean counterexamples on genuine
discrete Gaussian product measures in [ErrataCounterexamples.lean](Papers/arxiv_2606_29835/ErrataCounterexamples.lean),
[EdgeworthErrata.lean](Papers/arxiv_2606_29835/EdgeworthErrata.lean), and
[EdgeworthLargeErrata.lean](Papers/arxiv_2606_29835/EdgeworthLargeErrata.lean), together with sharp repaired theorems in
[LatticeSieve.lean](Papers/arxiv_2606_29835/LatticeSieve.lean), [QuadratureSieve.lean](Papers/arxiv_2606_29835/QuadratureSieve.lean),
[EdgeworthBounds.lean](Papers/arxiv_2606_29835/EdgeworthBounds.lean), and [EdgeworthExpansion.lean](Papers/arxiv_2606_29835/EdgeworthExpansion.lean).

---

### 1. Boundary integer inclusion in Eq. `(eqn:F)`, Proposition `prop:fourier`, and Theorem `thm:method`

- **Compiled source (`arXiv:2606.29835v1`)**: `arxiv_sections/04_numerical.tex`, Eq. `(eqn:F)`,
  Proposition `prop:fourier`, and Theorem `thm:method` (`weight(\zeta)`).
- **Discrepancy**: The truncated strict tail event is
  $$t_0 \cdot L < \sum_{i=1}^{m} w_i X_i \le U \qquad (w_i = a_i L \in \mathbb{N}_+).$$
  However, the paper defines the Fourier integrand $F(\zeta)$ in `(eqn:F)` and `thm:method` with
  lower summation index $\lceil t_0 \cdot L \rceil$:
  $$F_{\text{source}}(\zeta) = \frac{1}{2\pi} \left[\sum_{t = \lceil t_0 \cdot L \rceil}^{U} \cos(\zeta t)\right] \mathbb{E}[e^{i\zeta X}].$$
  When $t_0 \cdot L \in \mathbb{Z}$ and $t_0 \cdot L \le U$, the index $t = \lceil t_0 \cdot L \rceil = t_0 \cdot L$
  is included in the sum even though $t_0 \cdot L$ is excluded by the strict inequality
  $\sum_{i=1}^m w_i X_i > t_0 \cdot L$. Consequently,
  $$\int_{-\pi}^{\pi} F_{\text{source}}(\zeta)\,d\zeta = \mathbb{P}\!\left(\sum_{i=1}^m w_i X_i \in [t_0 L, U]\right) = \mathbb{P}\!\left(\sum_{i=1}^m w_i X_i \in (t_0 L, U]\right) + \mathbb{P}\!\left(\sum_{i=1}^m w_i X_i = t_0 L\right).$$
- **Counterexample ([ErrataCounterexamples.lean](Papers/arxiv_2606_29835/ErrataCounterexamples.lean))**:
  - `integral_F_source_real_sub_F_real` proves the exact discrepancy identity
    $\int_{-\pi}^{\pi} F_{\text{source}}(\zeta)\,d\zeta - \int_{-\pi}^{\pi} F_{\text{repaired}}(\zeta)\,d\zeta = \mathbb{P}(\sum_i w_i X_i = k)$
    whenever $t_0 L = k \in \mathbb{Z}$ and $k \le U$.
  - Taking $m = 1$, $a = \sigma = w = (1)$, $t_0 = 0$, $L = 1$, $\Delta = 1/10$, and
    $U = 3 = \mathrm{practicalU}(a, \sigma, L, \Delta)$, we have
    $\mathbb{P}_{\mathcal{N}_{\mathbb{Z}}(0, 1)}(X_1 = 0) > 1/3 > \Delta$, so
    `erratum_ceil_prop_fourier` shows Proposition `prop:fourier` fails by more than $\Delta$ and
    `erratum_ceil_thm_method` shows Theorem `thm:method` fails by more than $\Delta$ for every
    $N \ge \mathrm{practicalNLowerBound}$.
- **Repaired formalization**: Replacing the lower summation limit $\lceil t_0 \cdot L \rceil$ by
  $\lfloor t_0 L \rfloor + 1$ in `F_real`, `F_complex`, and `weightTrig_eq` ensures
  $\{t \in \mathbb{Z} : t_0 L < t \le U\} = [\lfloor t_0 L \rfloor + 1, U] \cap \mathbb{Z}$ for all
  $t_0, L \in \mathbb{R}$, restoring `prop_fourier` in [LatticeSieve.lean](Papers/arxiv_2606_29835/LatticeSieve.lean) and
  `thm_method` in [QuadratureSieve.lean](Papers/arxiv_2606_29835/QuadratureSieve.lean).

---

### 2. Omitted threshold bounds $-U \le t_0 L$ and $t_0 L < U$ in `prop:choice_N` and `thm:method`

- **Compiled source (`arXiv:2606.29835v1`)**: `arxiv_sections/04_numerical.tex`, Section 4 opening
  paragraph ("for any threshold $t_0$"), Proposition `prop:choice_N` (`eqn:choice_N`), and Theorem
  `thm:method` (`weight(\zeta)`).
- **Discrepancy**:
  1. In `prop:choice_N`, the practical node lower bound
     $$N \ge 2(U + 1) + d L \log(2 d L)$$
     controls the periodic analytic strip bound on $F(\zeta)$ under the assumption that the sum
     over $t \in [\lfloor t_0 L \rfloor + 1, U]$ contains at most $2U + 1$ terms
     (`|w(ζ)| ≤ (2U+1) cosh(...)`). This estimate relies on $-U \le t_0 L$ (since when
     $t_0 L < -U$, the summation range $[\lfloor t_0 L \rfloor + 1, U]$ contains
     $U - \lfloor t_0 L \rfloor > 2U + 1$ terms, and at $\zeta = 2\pi$ the Dirichlet kernel evaluates
     to $U - \lfloor t_0 L \rfloor$). Without $-(U : \mathbb{R}) \le t_0 L$, Proposition
     `prop:choice_N` and Theorem `thm:method` fail for small valid $N$ even using the repaired
     integrand `F_real` from Item 1.
  2. In `thm:method`, the closed-form trigonometric expression for `weight(\zeta)` when
     $\zeta \notin \{0, 2\pi\}$ omits the non-emptiness guard $t_0 L < U$ (equivalently
     $a \le b$ for $\sum_{t=a}^b \cos(\zeta t)$). When $t_0 L > U$, the summation interval is empty
     (`= 0`), whereas the closed form evaluates to $-1$ at $\zeta = \pi/2$ for both
     $\lceil t_0 L \rceil$ and $\lfloor t_0 L \rfloor + 1$.
- **Counterexamples ([ErrataCounterexamples.lean](Papers/arxiv_2606_29835/ErrataCounterexamples.lean))**:
  - Taking $m = 1$, $a = \sigma = w = (1)$, $L = 1$, $\Delta = 1/10$, $U = 3 = \mathrm{practicalU}$,
    $t_0 = -200$, and $N = 10$ (where `erratumWitness_practicalNLowerBound_lt` proves
    $\mathrm{practicalNLowerBound} < 8 \le 10$ and `erratum_neg_t0_mem_candidateSet` proves
    $10 \in \mathcal{C}$), `erratum_neg_t0_prop_choice_N` proves that the trapezoidal error of
    `F_real` on both $[0, 2\pi]$ and $[-\pi, \pi]$ strictly exceeds $\Delta/4$, and
    `erratum_neg_t0_thm_method` proves that the sieved sum strictly exceeds the true tail
    probability by more than $\Delta$.
  - Taking $t_0 = 5$, $L = 1$, $U = 3$, and $\zeta = \pi / 2$, `erratum_empty_sum_weightTrig` proves
    that both discrete cosine sums vanish while the closed-form formula evaluates to `-1`.
- **Repaired formalization**: Enforcing $-(U : \mathbb{R}) \le t_0 L$ makes `prop_choice_N`,
  `prop_C`, and `thm_method` valid in [QuadratureSieve.lean](Papers/arxiv_2606_29835/QuadratureSieve.lean), while
  `prob_weightedSum_gt_symm` reduces negative thresholds $t_0 L < -U$ cleanly via reflection symmetry:
  $$\mathbb{P}\!\left(\sum_{i=1}^m a_i X_i > t_0\right) = 1 - \mathbb{P}\!\left(\sum_{i=1}^m a_i X_i > -t_0\right) - \mathbb{P}\!\left(\sum_{i=1}^m a_i X_i = -t_0\right).$$
  The Dirichlet weight formula is split into `weightTrig_eq` (`a ≤ b`), `F_real_eq_trig` ($t_0 L < U$),
  and `F_real_eq_zero_of_ge` ($U \le t_0 L$).

---

### 3. Omitted threshold guards $0 \le c$ and $c\sqrt{\log m} \le \pi B_m$ in `lemma: omega3`, `lemma: omega4`, and `thm:edgeworth` (`eqn:edgeworth_bound`)

- **Compiled source (`arXiv:2606.29835v1`)**: `arxiv_sections/06_theory.tex` (`thm:edgeworth`,
  Eq. `(eqn:edgeworth_bound)`) and `arxiv_sections/08_appendix.tex` (`lemma: omega3`,
  `lemma: omega4`).
- **Discrepancy**: Both `lemma: omega3` (`08_appendix.tex`) and `thm:edgeworth`
  Eq. `(eqn:edgeworth_bound)` (`06_theory.tex`) state only the hypothesis $U^m(c) < 1$ without
  requiring $0 \le c$ (even though `08_appendix.tex` notes $c > 0$ after Eq. `(omega3 + omega4)`).
  Moreover, `lemma: omega4` (`08_appendix.tex`) and Eq. `(eqn:edgeworth_bound)` (`06_theory.tex`)
  omit the upper threshold guard $c\sqrt{\log m} \le \pi B_m$ needed so that
  $[c\sqrt{\log m}, \pi B_m] \subseteq [0, \pi B_m]$ when applying `lemma:char_property`.
  1. **Negative $c$ ($c < 0$)**: Since $U^m(c)$ is an even polynomial in $c$, any $c < 0$ with
     $U^m(|c|) < 1$ satisfies $U^m(c) < 1$ when $m \ge 2$ ($\log m > 0$). The oriented central
     integral $\int_0^{c\sqrt{\log m}} (\dots)\,d\zeta = -\int_0^{|c|\sqrt{\log m}} (\dots)\,d\zeta$
     reverses sign, making the upper bound in `lemma: omega3` strictly smaller than $\Lambda_3$ and
     driving `edgeworthBound m σ c` below zero (hence below `edgeworthRemainder m σ 0` and
     $\sup_y R_m(y)$).
  2. **Large $c$ ($c\sqrt{\log m} > \pi B_m$)**: Fixing $m \ge 2$ and taking $\sigma$ small makes
     $B_m = \sqrt{m\,\mathrm{Var}(X_1)}$ arbitrarily small so that $0 \le c$ and $U^m(c) < 1$ can
     hold jointly with $c\sqrt{\log m} > \pi B_m$. The outer integral
     $\int_{c\sqrt{\log m}}^{\pi B_m} (\dots)\,d\zeta$ in `lemma: omega4` is then negative of order
     $1/B_m$, making the unguarded right-hand side of `lemma: omega4` strictly less than
     $\Lambda_4$ and `edgeworthBound m σ c` strictly less than `edgeworthRemainder m σ 0` and
     $\sup_y R_m(y)$.
- **Counterexamples**:
  - [EdgeworthErrata.lean](Papers/arxiv_2606_29835/EdgeworthErrata.lean) (`c < 0`):
    - `erratum_neg_c_lemma_omega3`: for $m = 2$, $\sigma = 1$, and $c = -1$, $U^2(-1) < 1/4 < 1$,
      yet the central upper-bound integral is strictly smaller than `edgeworthLambda3 2 1 (-1)`.
    - `erratum_neg_c_thm_edgeworth_bound`: for $m = 2$, $\sigma = 1$, there exists
      $c \in (-10, -1)$ with $U^2(c) = 9999/10000 < 1$ such that
      `edgeworthBound 2 1 c < 0 ≤ edgeworthRemainder 2 1 0 ≤ sSup (Set.range ...)`.
  - [EdgeworthLargeErrata.lean](Papers/arxiv_2606_29835/EdgeworthLargeErrata.lean) ($c\sqrt{\log m} > \pi B_m$):
    - `erratum_large_c_lemma_omega4`: for $m = 2$, $\sigma = 1/10$, and
      $c = 10\pi B_2 / \sqrt{\log 2}$, we have $0 \le c$ and $U^2(c) < 10^{-12} < 1$, yet the
      reversed tail integral makes the right-hand side of `lemma: omega4` strictly smaller than
      `edgeworthLambda4 2 (1/10) c`.
    - `erratum_large_c_thm_edgeworth_bound`: under the same valid parameters,
      `edgeworthBound 2 (1/10) c` falls strictly below both `edgeworthRemainder 2 (1/10) 0` and
      $\sup_y R_2(y)$.
- **Repaired formalization**: `lemma_omega3` ([EdgeworthBounds.lean](Papers/arxiv_2606_29835/EdgeworthBounds.lean)) adds
  `0 ≤ c`, and both `lemma_omega4` ([EdgeworthBounds.lean](Papers/arxiv_2606_29835/EdgeworthBounds.lean)) and
  `thm_edgeworth_bound` ([EdgeworthExpansion.lean](Papers/arxiv_2606_29835/EdgeworthExpansion.lean)) require both
  `0 ≤ c` and `c * Real.sqrt (Real.log m) ≤ Real.pi * stdScale m σ`. The unconditional asymptotic
  $O(m^{-3/2})$ rate `thm_edgeworth_order` (`eqn:edgeworth_order`, which instantiates $c = 2$ for
  sufficiently large $m$) holds without extra restrictions.
