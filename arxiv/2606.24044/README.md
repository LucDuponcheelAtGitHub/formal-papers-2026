# Weighted Hardy Inequalities for Nested Averages (`arXiv:2606.24044v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weighted Hardy Inequalities for Nested Averages* by Ludovick Bouthat and
Pierre-Olivier Parisé (`arXiv:2606.24044v1`).

## Formalization Notes

The notes below record four compiled statement and calculation discrepancies encountered while
formalizing Ludovick Bouthat and Pierre-Olivier Parisé, *Weighted Hardy Inequalities for Nested
Averages*, `arXiv:2606.24044v1`, together with the corresponding counterexample declarations and
amended theorems in `namespace Papers.arxiv_2606_24044`.

### 1. Corollary 2 (Section 2, Muckenhoupt–Bradley characterization)

- **Source statement**: Corollary 2 states the Muckenhoupt–Bradley characterization for an arbitrary
  measurable function $m$ on a measure space $(X, \mu)$, assuming $\mu$ is semifinite only when
  $p = 1$, whereas Proposition 1 (Section 2) additionally assumed $w_n < \infty$ via
  $m \in L^{p'}(X_n)$ (or semifiniteness of $\mu$).
- **Note**: On a non-semifinite measure space with $1 < p \le q < \infty$, a partition block
  $X_0$ consisting solely of an infinite-measure atom gives $w_0 = \|m\|_{L^{p'}(X_0)} = \infty$
  when $m = 1$, forcing $\beta = \infty$; however, every $f \in L^p(\mu)$ must vanish on that atom,
  so $\int_{X_0} m f \, \mathrm{d}\mu = 0$ and the measure-level Hardy inequality can still hold
  with a finite constant.
- **Counterexample and amended theorems**:
  - `Papers.arxiv_2606_24044.cor_charac_erratum_counterexample` (`Characterization.lean`): on
    `ℕ` equipped with `erratum1Measure` ($\mu(\{0\}) = \infty$, $\mu(\{n+1\}) = 1$), singleton
    partition $X_n = \{n\}$, $p = q = 2$, $b_n = 1$, $M_n = 2^{n+1}$, and $m \equiv 1$, proves that
    the nested-average Hardy inequality holds for every $f : \mathbb{N} \to \mathbb{C}$ with
    constant $C = 2 < \infty$ while `weightBradleyConst` equals $\infty$.
  - `Papers.arxiv_2606_24044.cor_charac_of_weightSeq_ne_top` and
    `Papers.arxiv_2606_24044.cor_charac_of_isSemifinite` (`Characterization.lean`): establish the
    characterization across $1 \le p \le q \le \infty$ under either finiteness of each block norm
    `∀ n, weightSeq μ X_set m p n ≠ ∞` or semifiniteness `[IsSemifinite μ]`.

### 2. Remark 4 (Section 3, non-necessity of the local condition)

- **Source statement**: For $X = \mathbb{N}$ with counting measure, $X_n = \{n\}$, $p = q > 1$,
  $b_n \equiv 1$, $M_n = \alpha^n$, and $m_n = \beta^{-n}$ ($1$-indexed) with $\alpha, \beta > 1$
  and $\frac{\beta}{q} + \frac{1}{\alpha q'} = 1$, Remark 4 displays
  $\frac{1}{q} \frac{M_n(\gamma_n - \gamma_{n+1})}{b_n} + \frac{1}{q'} \frac{\gamma_n(M_n - M_{n-1})}{b_n} = 0$
  without restricting the index to $n \ge 2$.
- **Note**: Under the boundary convention $M_0 = 0$ introduced in the proof of Theorem 3
  (Section 3), the $1$-indexed $n = 1$ ($0$-indexed $n = 0$) expression evaluates to
  $\frac{1}{p} \alpha \beta (1 - \beta) + \frac{1}{p'} \alpha \beta = \frac{\beta}{p'} > 0$,
  while every subsequent term ($1$-indexed $n \ge 2$, i.e., $0$-indexed $n + 1$) vanishes
  identically. Because the expression vanishes for all $1$-indexed $n \ge 2$, no finite constant
  $\rho > 0$ can satisfy the uniform lower bound $\ge 1/\rho$, so Remark 4's non-necessity
  conclusion holds unchanged.
- **Formalized evaluation and non-necessity proof**:
  - `Papers.arxiv_2606_24044.rem_counter_example` (paired with parameter existence in
    `Papers.arxiv_2606_24044.exists_rem_counter_example_params`, `LocalExamples.lean`): proves
    both `localConditionExpr ... 0 = β / (ENNReal.conjExponent p).toReal > 0` and
    `∀ n, localConditionExpr ... (n + 1) = 0`, deduces non-existence of any finite $\rho > 0$
    satisfying the local condition, and verifies boundedness via `weightBradleyConst < ∞`.

### 3. Section 3, Particular Case 3 (dyadic partition example)

- **Source statement**: For $p = q = 2$, $X = \mathbb{N}$ with counting measure, $b_n \equiv 1$,
  dyadic blocks $X_n = \{2^{n-1}, \dots, 2^n - 1\}$ ($1$-indexed), $m|_{X_n} \equiv n$, and
  $M_n = \sum_{k=1}^n k \cdot 2^{(k-1)/2}$, Section 3, Particular Case 3 writes $2^{+n/2}$ instead
  of $2^{-n/2}$ when factoring $w_n^{-1} M_n$, evaluating the $n = 1$ term to
  $\frac{6 - \sqrt{2}}{4}$ and claiming the Hardy bound holds with constant
  $\rho = \frac{4}{6 - \sqrt{2}} \approx 0.87226 < 1$.
- **Note**: Since $X_1 = \{1\}$, $m(1) = 1$, and $M_1 = 1$, testing the indicator sequence
  $f = \delta_1$ yields $\|f\|_{\ell^2} = 1$ while the first summand on the left-hand side already
  equals $1$, so no constant $\rho < 1$ can satisfy the Hardy inequality. With the corrected factor
  $2^{-n/2}$, the $1$-indexed $n = 1$ ($0$-indexed $n = 0$) local expression evaluates to
  $\frac{8 - \sqrt{2}}{8}$, which remains the global minimum over all $n$ and yields the valid
  constant $\rho = \frac{8}{8 - \sqrt{2}} = \frac{4(8 + \sqrt{2})}{31} \approx 1.21474$.
- **Counterexample and amended theorem**:
  - `Papers.arxiv_2606_24044.bouthat2023_example1_erratum_counterexample`
    (`LocalComparisonExamples.lean`): proves `localConditionExpr ... 0 = (8 - √2) / 8 ≠ (6 - √2) / 4`
    and exhibits $f = \delta_1$ violating the stated bound with $\rho = 4 / (6 - \sqrt{2})$.
  - `Papers.arxiv_2606_24044.dyadic_localConditionExpr_ge` and
    `Papers.arxiv_2606_24044.bouthat2023_example1_repaired` (`LocalComparisonExamples.lean`):
    prove `(8 - √2) / 8 ≤ localConditionExpr ... n` for all $n$ and establish the resulting Hardy
    inequality with constant $\rho = 8 / (8 - \sqrt{2})$.

### 4. Proposition 3 (Section 3, divergence comparison)

- **Source statement**: Under the hypotheses of Theorem 3 with $X = \mathbb{N}$,
  counting measure $\mu$, an arbitrary partition $X = X_1 \cup X_2 \cup \cdots$, $1 < p = q < \infty$,
  $b_n \equiv 1$, $M_n = \sum_{k=1}^n w_k$, and strict positivity
  $\frac{1}{p}\bigl(\frac{1}{w_n} - \frac{1}{w_{n+1}}\bigr) M_n + \frac{1}{p'} > 0$ for all $n \ge 1$,
  Proposition 3 states that if the local-condition constant satisfies $\rho = \infty$ (i.e., the
  infimum of the local expression is $0$), then the cumulative-sum constant satisfies
  $\rho' = \sup_{n \ge 1} \bigl(w_n \sum_{j \ge n} M_j^{-1}\bigr) = \infty$.
- **Note**: In the limit-inferior equivalence displayed in the proof of Proposition 3, rearranging
  $\frac{1}{p'} + \frac{1}{p} \liminf_{n \to \infty} \bigl(\frac{1}{w_n} - \frac{1}{w_{n+1}}\bigr) M_n = 0$
  negates the sequence inside $\liminf$ without turning $\liminf$ into $\limsup$, writing
  $\liminf_{n \to \infty} \bigl(\frac{1}{w_{n+1}} - \frac{1}{w_n}\bigr) M_n = p - 1$ instead of
  $\limsup_{n \to \infty} \bigl(\frac{1}{w_{n+1}} - \frac{1}{w_n}\bigr) M_n = p - 1$. Even in the
  singleton-partition special case $X_n = \{n\}$, an unbounded weight sequence oscillating between
  geometric growth and sporadic downward steps can drive the infimum of the local expression to $0$
  ($\rho = \infty$) while $M_j$ grows exponentially fast, keeping $\rho' < \infty$.
- **Counterexample and amended theorems**:
  - `Papers.arxiv_2606_24044.prop_infty_erratum_counterexample` (`LocalDivergence.lean`): for
    every $1 < p < \infty$, constructs a positive weight sequence $w : \mathbb{N} \to \mathbb{R}$
    (realized on `(ℕ, Measure.count)` by singleton blocks $X_n = \{n\}$ and $m(n) = w_n$) with
    $M_n = \sum_{k \le n} w_k$ satisfying `∀ n, 0 < reducedLocalExpr w p n` and
    `⨅ n, reducedLocalExpr w p n = 0` ($\rho = \infty$) while `bouthat2023DivergenceConst w ≤ 3 < ∞`.
  - `Papers.arxiv_2606_24044.prop_infty_of_bddAbove`,
    `Papers.arxiv_2606_24044.prop_infty_of_liminf_pos`,
    `Papers.arxiv_2606_24044.prop_infty_of_tendsto_zero`, together with the general-partition
    measure-level theorems `Papers.arxiv_2606_24044.prop_infty_weightSeq_of_bddAbove`,
    `Papers.arxiv_2606_24044.prop_infty_weightSeq_of_liminf_pos`,
    `Papers.arxiv_2606_24044.prop_infty_weightSeq_of_localConditionExpr_tendsto_zero`, and the
    singleton corollary `Papers.arxiv_2606_24044.prop_infty_of_localConditionExpr_tendsto_zero`
    (`LocalDivergence.lean`): establish $\rho' = \infty$ (and `vincentSohaniConst = ∞`) across
    arbitrary partitions when $w$ is bounded above, when $(w_{n+1}^{-1} - w_n^{-1}) M_n$ has a
    positive eventual lower bound, or when the local expression tends to $0$ as $n \to \infty$.

## Source & Attribution

- **Title**: *Weighted Hardy Inequalities for Nested Averages*
- **Author(s)**: Ludovick Bouthat, Pierre-Olivier Parisé
- **Copyright**: Copyright © 2026 Ludovick Bouthat, Pierre-Olivier Parisé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24044 (`arXiv:2606.24044v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled definition, theorem, proposition, corollary, remark, and worked example
in Sections 1–3 of `arXiv:2606.24044v1` (Section 4 consists of qualitative open directions for
future work) is formalized in Lean 4 inside `namespace Papers.arxiv_2606_24044` and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture or preprint hypotheses.

Statements use Mathlib's measure-theoretic and function-space carriers (`MeasureTheory.Measure`,
`MeasureTheory.eLpNorm`, `MeasureTheory.eLpNormEssSup`, `MeasureTheory.IntegrableOn`,
`ENNReal.conjExponent`, `EuclideanSpace ℝ (Fin m)`, `Measure.count`, and `riemannZeta`), together
with two paper-independent `PaperLib` leaf modules proved under standard Lean axioms:

- `PaperLib/MeasureTheory/Measure/SemifiniteDual.lean`: semifinite finite-measure subset
  approximation for `L^∞` essential suprema, blockwise `L^p`/`L^{p'}` norming witnesses across
  `1 ≤ p ≤ ∞`, and countable disjoint partition gluing.
- `PaperLib/MeasureTheory/Integral/TwoWeightHardy/Discrete.lean`: weighted sequence `ℓ^p`
  quasinorms across `1 ≤ p ≤ ∞` and the discrete two-weight Muckenhoupt–Bradley criterion for
  `1 ≤ p ≤ q ≤ ∞`, including the factor `p^{1/q} (p')^{1/p'} ∈ [1, 2]`.

Four compiled statement and calculation discrepancies identified during formalization are documented
with counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2606_24044.lean`](Papers/arxiv_2606_24044/): top-level umbrella re-exporting all
  nine paper modules.
- [`Section1.lean`](Papers/arxiv_2606_24044/Section1.lean): nested prefix unions `nestedUnion`, extended measure-level Hardy
  functionals `eHardyMeasureLHS` and `eHardyMeasureRHS`, block dual norms `weightSeq`, and the
  background nested-average inequalities of Vincent–Sohani (`vincentSohani_theorem`) and
  Bouthat–Mashreghi–Morneau-Guérin (`bouthat2023_discrete_hardy`).
- [`Equivalence.lean`](Papers/arxiv_2606_24044/Equivalence.lean): equivalence between the measure-theoretic nested-average
  Hardy inequality and the discrete weighted Hardy inequality (`prop_equiv_of_weightSeq_lt_top`,
  `prop_equiv`, `rem_explain`), equality of optimal constants
  (`measureOptConst_eq_discreteNestedOptConst`), and the discrete Muckenhoupt–Bradley criterion
  (`prop_old`, `prop_old_optConst_bounds`, `rem_beta_one`).
- [`Characterization.lean`](Papers/arxiv_2606_24044/Characterization.lean): Muckenhoupt–Bradley characterization of
  nested-average Hardy boundedness (`cor_charac_of_weightSeq_ne_top`, `cor_charac_of_isSemifinite`,
  `cor_charac_b_one`), two-sided factor-of-`2` bounds (`measureOptConst_bounds`,
  `cor_charac_factor_bounds`), and the non-semifinite counterexample when `w_n = ∞`
  (`cor_charac_erratum_counterexample`).
- [`CharacterizationExamples.lean`](Papers/arxiv_2606_24044/CharacterizationExamples.lean): monotonicity of
  `classicalDiscreteHardySeq` (`classicalDiscreteHardySeq_antitone`) and evaluation of the
  characterization constant `β = ζ(p)^{1/p}` and series bound `(p / (p - 1))^p (p - 1) ζ(p)` on the
  classical discrete Hardy benchmark (`classical_discrete_hardy_example`,
  `classical_discrete_hardy_series_le`).
- [`LocalSufficiency.lean`](Papers/arxiv_2606_24044/LocalSufficiency.lean): Broadbent-type local sufficient condition for
  `1 < p ≤ q < ∞` (`localGamma`, `localConditionExpr`, `thm_main`, `thm_main_b_one`) and its
  simplified cumulative-weight expression (`reducedLocalExpr`,
  `localConditionExpr_sum_weightSeq_eq_reduced`, `localConditionExpr_eq_reduced`).
- [`LocalExamples.lean`](Papers/arxiv_2606_24044/LocalExamples.lean): geometric counterexample showing non-necessity of the
  local sufficient condition (`exists_rem_counter_example_params`, `rem_counter_example`), Copson's
  weighted discrete Hardy inequality with sharp constant `p / (p - 1)`
  (`copson_weighted_hardy_example`, `copson_weighted_hardy_series_le`), and the sharp classical
  discrete specialization (`classical_discrete_hardy_sharp_example`,
  `classical_discrete_hardy_sharp_series_le`, `vincentSohaniConst_classical_eq_top`).
- [`GeometricHardy.lean`](Papers/arxiv_2606_24044/GeometricHardy.lean): geometric partition `geomPartition` of `ℕ+` for
  integer base `b ≥ 2`, characterization bound `4b / (b - 1)` (`geometric_hardy_charac_example`,
  `geometric_hardy_charac_finset_series_le`), sharp local-condition bound `(√b + 1) / (√b - 1)`
  (`geometric_hardy_local_example`, `geometric_hardy_local_finset_series_le`), and strict inequality
  `(√b + 1) / (√b - 1) < 4b / (b - 1)` (`geometric_hardy_sharp_lt_charac`).
- [`LocalComparisonExamples.lean`](Papers/arxiv_2606_24044/LocalComparisonExamples.lean): dyadic partition
  `dyadicPartition`, counterexample to the stated constant `4 / (6 - √2)` and repaired sharp bound
  `8 / (8 - √2)` (`bouthat2023_example1_erratum_counterexample`, `bouthat2023_example1_repaired`),
  and base-`2` exponential example `m_n = 2^{n+1}` (`1`-indexed `m_n = 2^n`) where the
  cumulative-sum bound improves upon the local condition (`example_bouthat2023_sharper`).
- [`LocalDivergence.lean`](Papers/arxiv_2606_24044/LocalDivergence.lean): divergence comparison between the local sufficient
  constant and the cumulative-sum constant (`bouthat2023DivergenceConst`), counterexample for
  oscillating unbounded weights (`prop_infty_erratum_counterexample`), and repaired divergence
  implications (`prop_infty_of_bddAbove`, `prop_infty_of_liminf_pos`, `prop_infty_of_tendsto_zero`,
  `prop_infty_weightSeq_of_bddAbove`, `prop_infty_weightSeq_of_liminf_pos`,
  `prop_infty_weightSeq_of_localConditionExpr_tendsto_zero`).
