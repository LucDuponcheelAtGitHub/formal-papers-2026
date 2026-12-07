# Jensen-type inequalities on pairs of measure spaces and their applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, and David Guinovart,
*Jensen-type inequalities on pairs of measure spaces and their applications* (`arXiv:2609.14359v1`,
compiled source `jensen.tex`, lines 1–830).

All declarations live in `namespace Papers.arxiv_2609_14359` and are proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Jensen-type inequalities on pairs of measure spaces and their applications*
- **Author(s)**: Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, David Guinovart
- **Copyright**: Copyright © 2026 Shankhadeep Mondal, P. D. Johnson, R. N. Mohapatra, David Guinovart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14359 (`arXiv:2609.14359v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2609_14359.lean`](Papers/arxiv_2609_14359/): top-level umbrella re-exporting all six formalization modules.
- [`Papers/arxiv_2609_14359/MeasureSpaceJensen.lean`](Papers/arxiv_2609_14359/MeasureSpaceJensen.lean): Section 1 matrix and measure-space Jensen-type inequalities (Theorems 1.1, 1.2, and 1.3), equality criteria under strict convexity, and the counterexample for the transposed almost-everywhere quantifiers in Theorem 1.3.
- [`Papers/arxiv_2609_14359/PositiveIntegralOperators.lean`](Papers/arxiv_2609_14359/PositiveIntegralOperators.lean): Section 2.1 two-sided $L^p$-estimates and equality criteria for doubly stochastic positive integral operators (Theorem 2.1, paired with its probability-space specialization Remark 2.2) and $L^2$ adjoint and Loewner operator-order lower bounds (Proposition 2.3).
- [`Papers/arxiv_2609_14359/FejerKernel.lean`](Papers/arxiv_2609_14359/FejerKernel.lean): Section 2.2 Fejér kernel definition, nonnegativity, upper bound, continuity, cosine-polynomial expansion, and Haar normalization on $\mathbb{R} / 2\pi\mathbb{Z}$.
- [`Papers/arxiv_2609_14359/FejerMeans.lean`](Papers/arxiv_2609_14359/FejerMeans.lean): Section 2.2 $L^p$-norm and entropy bounds for Fejér means on $\mathbb{R} / 2\pi\mathbb{Z}$ (Proposition 2.4) and the cosine-mode analysis (Example 2.5).
- [`Papers/arxiv_2609_14359/ProbabilityAndEntropy.lean`](Papers/arxiv_2609_14359/ProbabilityAndEntropy.lean): Section 2.3 probabilistic moment (Proposition 2.6), relative-entropy (Corollary 2.7), and variance-gap (Proposition 2.8) estimates.
- [`Papers/arxiv_2609_14359/ErasureRobustness.lean`](Papers/arxiv_2609_14359/ErasureRobustness.lean): Section 2.4 expected $L^2$-error decomposition for independent Bernoulli erasures (Theorem 2.9), deterministic post-erasure $L^p$ lower bounds (Proposition 2.10), and uniform erasure robustness (Corollary 2.11).
- [Formalization Notes](#formalization-notes): mathematical discrepancy observed in the compiled source text and its formalization.

Supporting reusable real-interval Jensen inequalities (without closedness or continuity hypotheses)
and second-derivative variance bounds are imported from
`PaperLib/Analysis/IntervalJensen/Basic.lean` and extended in
`PaperLib/Analysis/Convex/IntervalJensen.lean`.

## Theorem Correspondence

| Source (`jensen.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 | `matrix_row_sum_jensen`, `strictConvexOn_matrix_row_sum_jensen_eq_iff` |
| Theorem 1.2 | `weighted_matrix_row_sum_jensen`, `strictConvexOn_weighted_matrix_row_sum_jensen_eq_iff` |
| Theorem 1.3 | `measureSpace_jensen`, `strictConvexOn_measureSpace_jensen_eq_iff` |
| Theorem 2.1 | `doublyStochastic_eLpNorm_le`, `doublyStochastic_eLpNorm_top_le`, `doublyStochastic_lower_bound`, `doublyStochastic_lower_bound_eq_iff` |
| Remark 2.2 | `doublyStochastic_prob_norm_bounds` |
| Proposition 2.3 | `integralOp_adjoint_one_eq_one`, `integralOp_l2_norm_sq_ge`, `integralOp_adjoint_comp_self_ge_rankOne` |
| Proposition 2.4 | `fejerMean_eLpNorm_ge`, `fejerMean_eLpNorm_eq_iff`, `fejerMean_entropy_nonneg`, `fejerMean_entropy_eq_iff` |
| Example 2.5 | `fejerMean_cosineTestFn_of_le`, `fejerMean_cosineTestFn_of_gt`, `fejerMean_cosineTestFn_eLpNorm_ge`, `fejerMean_cosineTestFn_entropy_nonneg`, `fejerMean_cosineTestFn_eLpNorm_gt`, `fejerMean_cosineTestFn_eq_of_gt` |
| Proposition 2.6 | `probability_moment_lower_bound`, `probability_moment_eq_iff` |
| Corollary 2.7 | `normalizedDegreeDensity_integral_eq_one`, `uniformDensity_integral_eq_one`, `klDivergenceDensity_nonneg`, `klDivergenceDensity_eq_zero_iff` |
| Proposition 2.8 | `measureSpace_jensen_variance_gap` |
| Theorem 2.9 | `expected_randomErasureError_norm_sq` |
| Proposition 2.10 | `deterministic_erasure_eLpNorm_ge`, `deterministic_erasure_eLpNorm_eq_iff` |
| Corollary 2.11 | `uniform_erasure_robustness` |

## Formalization Notes

Compiled source: `jensen.tex` (`arXiv:2609.14359v1`, lines 1–830).

### 1. Transposed almost-everywhere quantifiers in Theorem 1.3

#### Compiled statement

Item `(iv)` of Theorem 1.3 (`jensen.tex`, lines 132–136) reads:

> For some real number $c$ and for almost all $v \in V$,
> $$\int_V M(v, e)\,d\mu(v) = c,\qquad \delta(v) = \int_E M(v, e)\,wt(e)\,d\tau(e) \in I,$$
> for almost all $e \in E$.

#### Mathematical issue

The almost-everywhere quantifiers on $v \in V$ and $e \in E$ are transposed in the display:
$\int_V M(v, e)\,d\mu(v) = c$ is a condition on $e \in E$ (requiring $\tau$-almost everywhere
constancy of column integrals), whereas $\delta(v) \in I$ is a condition on $v \in V$ (requiring
$\mu$-almost everywhere membership of the generalized degree in $I$). If $\tau$-almost everywhere
column constancy is omitted, the inequality
$$\frac{1}{s}\int_{V \times E} \varphi(\delta(v))\,M(v, e)\,wt(e)\,d(\mu \times \tau) \ge c\,\varphi(\bar{\delta})$$
need not hold even when $\int_V M(v, e)\,d\mu(v) = c$ holds on a subset of $E$ of positive measure
and $\delta(v) \in I$ holds everywhere on $V$.

#### Counterexample

Take $V = E = \{0, 1\}$ with counting measure $\mu = \tau$, weight $wt(e) \equiv 1$ ($s = 2 > 0$),
constant $c = 4$, interval $I = (0, \infty)$, function $\varphi(t) = \log t$ (so $f(t) = t \log t$
is strictly convex on $I$), and kernel $M(v, 0) = 2$, $M(v, 1) = 0$ for all $v \in V$. Then
$0 < \mu(V) = 2 < \infty$, $\delta(v) = 2 \in I$ for every $v \in V$, $\bar{\delta} = 2$, and
$\int_V M(v, 0)\,d\mu(v) = 4 = c$ on $\{0\}$, yet
$$\frac{1}{s}\int_{V \times E} \varphi(\delta(v))\,M(v, e)\,wt(e)\,d(\mu \times \tau)
= \frac{1}{2}(4 \log 2) = 2 \log 2 < 4 \log 2 = c\,\varphi(\bar{\delta}).$$

This counterexample is formalized and verified in
`Papers.arxiv_2609_14359.transposed_ae_quantifiers_counterexample` in
[`Papers/arxiv_2609_14359/MeasureSpaceJensen.lean`](Papers/arxiv_2609_14359/MeasureSpaceJensen.lean).

#### Formalized repair

`Papers.arxiv_2609_14359.measureSpace_jensen` and
`Papers.arxiv_2609_14359.strictConvexOn_measureSpace_jensen_eq_iff` in
[`Papers/arxiv_2609_14359/MeasureSpaceJensen.lean`](Papers/arxiv_2609_14359/MeasureSpaceJensen.lean) state the two
hypotheses with their intended quantifiers:
`∀ᵐ e ∂τ, ∫ v, M v e ∂μ = c` and `∀ᵐ v ∂μ, generalizedDegree M wt τ v ∈ I` (matching equations
`(1)` and `(2)` in Section 2 of `jensen.tex`).
