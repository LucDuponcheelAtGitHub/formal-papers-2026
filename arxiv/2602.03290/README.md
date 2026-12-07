# Universal Approximation of Continuous Functionals on Compact Subsets of $H^n$ via Linear Measurements and Scalar Nonlinearities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrey Krylov and Maksim Penkin, *Universal Approximation of Continuous Functionals on Compact Subsets of $H^n$ via Linear Measurements and Scalar Nonlinearities* (`arXiv:2602.03290v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Status

All mathematical theorems, corollaries, proof stages, and formalizable applications in `colt2026-sample.tex` (`arXiv:2602.03290v1`) are formalized and proved under standard Lean axioms with no additional axioms or external pillars:

- **Section 2 (Main result)**: Theorem 1 (Approximation on a compact set) and all five proof steps (uniform continuity, finite-dimensional orthogonal projection, partition-of-unity proxy on $P(K)$, complex Stone--Weierstrass trigonometric ridge approximation, and dual decomposition $(H^n)^* \simeq (H^*)^n$), in both `ContinuousOn` and bundled $C(K, \mathbb{R})$ norm formulations.
- **Section 3 (Quantitative corollaries — metric entropy view)**: The finite-dimensional proxy corollary via a minimal $\delta/3$-net of cardinality $\mathcal{N}(K, \delta/3)$, proved both in the repaired Step 3 proxy form $F(P x)$ and in the direct-composition form $f(P x)$ under ambient uniform continuity or $P(K) \subseteq K$, together with a formal counterexample (`Papers.arxiv_2602_03290.corollary_direct_composition_counterexample`) to the literal unmodified direct-composition display $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ under Step 1 alone (see `## Formalization Notes`).
- **Section 4 (Applications)**: Riesz inner-product representation of Theorem 1 on complete Hilbert spaces, Section 4.1 (integral-type functionals on $L^2(0, 1)^2$), and Section 4.3 (density of the two-layer KAN model class in $C(K, \mathbb{R})$). Sections 4.2 (tomography / linear inverse problems) and 5 (Conclusion) are expository prose discussions of Theorem 1.
- **Appendix A (Operator-valued extension)**: Theorem 2 (Finite-rank approximation of $Y$-valued maps) and Steps 1--4 of its proof, in both `ContinuousOn` and bundled $C(K, Y)$ norm formulations, plus the single-input ($n = 1$) specialization.
- **Appendices B and C (Applications to computer vision and AI)**: Specializations of Theorem 2 to image-to-image maps on $L^2(\Omega)$ ($\Omega \subseteq \mathbb{R}^2$) and operator-learning maps from $L^2(\Omega, \mu)$ to a Banach space $Y$, together with infinite-dimensional $L^2$ non-vacuity witnesses.

The formalization naturally generalizes Theorems 1 and 2 slightly beyond complete spaces: Theorem 1 holds on any real inner product space $H$ (finite-dimensional subspaces automatically admit orthogonal projections; completeness is only used for the Riesz inner-product form in Section 4.1), and Theorem 2 holds for any real normed space $Y$ (in particular any real Banach space).

## Module Map

| Module | Contents | Source lines (`colt2026-sample.tex`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2602_03290.lean`](Papers/arxiv_2602_03290/) | Root umbrella re-exporting all paper modules | Entire paper |
| [`Papers/arxiv_2602_03290/Defs.lean`](Papers/arxiv_2602_03290/Defs.lean) | Product Hilbert space `HilbertProd H n`, dual decomposition `piLpDualEquiv`, models (`scalarMeasurementModel`, `innerMeasurementModel`, `banachMeasurementModel`, `kanModelSet`), compact-set supremum bound `sSup_image_lt_of_forall_lt` | Lines 59, 77, 86--89, 199--210, 257, 312 |
| [`Papers/arxiv_2602_03290/ScalarApproximation.lean`](Papers/arxiv_2602_03290/ScalarApproximation.lean) | Section 2: `step1_uniform_continuity`, `step2_finite_dimensional_projection`, `step3_partition_of_unity_proxy`, `expRidgeStarSubalgebra`, `step4_trigonometric_ridge_approximation`, `theorem1_approximation_on_compact_set`, `theorem1_approximation_continuousMap` | Lines 74--215 |
| [`Papers/arxiv_2602_03290/MetricEntropyAndApplications.lean`](Papers/arxiv_2602_03290/MetricEntropyAndApplications.lean) | Section 3 via `Metric.internalOpenCoveringNumber` (`corollary_finite_dimensional_proxy_via_net`, `corollary_finite_dimensional_proxy_direct_composition`, `corollary_finite_dimensional_proxy_of_mapsTo`, `corollary_direct_composition_counterexample`), Section 4.1 (`riesz_inner_product_approximation`, `application_l2_integral_functional`), Section 4.3 (`kan_model_class_dense`) | Lines 217--262 |
| [`Papers/arxiv_2602_03290/OperatorValued.lean`](Papers/arxiv_2602_03290/OperatorValued.lean) | Appendix A (`operator_step1_range_cover`, `operator_step2_partition_of_unity`, `theorem2_finite_rank_approximation`, `theorem2_finite_rank_approximation_continuousMap`, `theorem2_single_input`), Appendix B (`application_computer_vision_l2`), Appendix C (`application_ai_operator_learning`), and non-vacuity witnesses (`nonvacuity_l2_integral_functional`, `nonvacuity_operator_valued_l2`) | Lines 303--400 |

## Formalization Notes

Below we record one local discrepancy identified between the LaTeX source (`colt2026-sample.tex`, `arXiv:2602.03290v1`) and the formally verified statements in `Papers/arxiv_2602_03290/`, together with a formal counterexample and amended statements proved under standard Lean axioms.

### 1. Section 3 Corollary: Direct composition $f(P x)$ versus Step 3 proxy $F(P x)$

- **Location**: Section 3, *Corollary (finite-dimensional proxy via a net)* (`colt2026-sample.tex:220-231`, `arXiv:2602.03290v1`).
- **Source statement**: For $\varepsilon > 0$ and $\delta > 0$ chosen as in Step 1 (so that $\|x - x'\| < \delta \implies |f(x) - f(x')| < \varepsilon/3$ for all $x, x' \in K$), the Corollary asserts the existence of a subspace $V \subset H^n$ with $\dim V \le \mathcal{N}(K, \delta/3)$ and orthogonal projector $P : H^n \to V$ such that $\sup_{x \in K} \|x - P x\| < \delta/3$ and
  $$\sup_{x \in K} |f(x) - f(P x)| < \varepsilon / 3.$$
- **Note**: For a general compact subset $K \subset H^n$, the orthogonal projection $P x$ need not lie in $K$. Consequently, (i) if $f$ is only defined on $K$, the expression $f(P x)$ is not defined off $K$, and (ii) even when $f$ is continuous on all of $H^n$, the Step 1 modulus $\delta > 0$ constrains $|f(x) - f(x')|$ only for pairs $x, x' \in K$, so $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ can fail for every subspace $V \subset H^n$ with $\dim V \le \mathcal{N}(K, \delta/3)$. Note that in the proof of Theorem 1 (Step 3, `colt2026-sample.tex:126-147`), the paper constructs a continuous partition-of-unity proxy $F \in C(P(K))$ precisely to avoid evaluating $f$ at $P x$, proving $\sup_{x \in K} |f(x) - F(P x)| < \varepsilon/3$.
- **Formal counterexample (standard Lean axioms)**: `Papers.arxiv_2602_03290.corollary_direct_composition_counterexample` in `Papers/arxiv_2602_03290/MetricEntropyAndApplications.lean`. Taking $H = \mathbb{R}$, $n = 2$, $K = \{(1/2, 0), (0, 1/2)\} \subset H^2$, $f(z) = 8(\|z\|^2 - 1/4)$ (which is continuous on all of $H^2$ and vanishes identically on $K$), $\varepsilon = 3$, and $\delta = 3$:
  1. $K$ is compact and nonempty, $f$ is continuous on $H^2$, and $\delta = 3$ satisfies Step 1 on $K$ ($\forall x, x' \in K, |f(x) - f(x')| = 0 < \varepsilon/3 = 1$).
  2. $\mathcal{N}(K, \delta/3) = \mathcal{N}(K, 1) = 1$, because $\|(1/2, 0) - (0, 1/2)\| = 1/\sqrt{2} < 1$.
  3. For every subspace $V \subset \mathbb{R}^2$ of dimension $\le 1$ with orthogonal projector $P$, $\|P(1/2, 0)\|^2 + \|P(0, 1/2)\|^2 \le 1/4$, so at least one $x \in K$ satisfies $\|P x\|^2 \le 1/8$ and hence $|f(x) - f(P x)| \ge 1 = \varepsilon/3$, giving a counterexample to $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$.
- **Amended formal statements**:
  1. `Papers.arxiv_2602_03290.corollary_finite_dimensional_proxy_via_net` replaces $f(P x)$ with the continuous Step 3 proxy $F(P x)$ on $P(K)$, giving $\dim V \le \mathcal{N}(K, \delta/3)$, $\sup_{x \in K} \|x - P x\| < \delta/3$, and $\sup_{x \in K} |f(x) - F(P x)| < \varepsilon/3$ under the exact Step 1 hypotheses.
  2. `Papers.arxiv_2602_03290.corollary_finite_dimensional_proxy_direct_composition` proves the direct-composition bound $\sup_{x \in K} |f(x) - f(P x)| < \varepsilon/3$ when $f : H^n \to \mathbb{R}$ is continuous and $\delta > 0$ satisfies $|f(x) - f(y)| < \varepsilon/3$ for all $x \in K$ and ambient $y \in H^n$ with $\|x - y\| < \delta/3$.
  3. `Papers.arxiv_2602_03290.corollary_finite_dimensional_proxy_of_mapsTo` proves the direct-composition bound under the Step 1 hypothesis on $K$ whenever $P(K) \subseteq K$.
- **Impact on downstream results**: None. Theorem 1 (Section 2), Section 4, and Appendices A--C do not depend on direct composition $f(P x)$; Theorem 1 already uses the Step 3 partition-of-unity proxy $F(P x)$.

## Source & Attribution

- **Title**: *Universal Approximation of Continuous Functionals on Compact Subsets via Linear Measurements and Scalar Nonlinearities*
- **Author(s)**: Andrey Krylov, Maksim Penkin
- **Copyright**: Copyright © 2026 Andrey Krylov, Maksim Penkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.03290 (`arXiv:2602.03290v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
