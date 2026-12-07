# Optimal Inference with Black-box Predictions (`arXiv:2608.10155`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the minimax hypothesis-testing theory for Gaussian sequence models with
multiple black-box predictions of known (oracle) and unknown (adaptive) accuracy. All results are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or open-conjecture hypotheses.

## Formalization Notes

During the formalization of `arXiv:2608.10155` (*"Optimal Inference with Black-box Predictions"*,
compiled source `guess.tex`), five edge cases were identified where
the literal statements in the preprint require an additional side condition or adjusted infimum
domain. Each item below cites the exact compiled location, explains the discrepancy, points to a
compiling Lean 4 counterexample on genuine Gaussian sequence models, and gives the sharp repaired
statement formalized in `Papers/arxiv_2608_10155/`.

---

### 1. Zero-variance equality boundary in Proposition A.1

- **Source location**: Appendix A, Proposition A.1 (`\label{prop:chebyshev_bound}`, Eqs. (A.1) and
  (A.2), `\eqref{eq:power_condition_for_test_statistic}` and `\eqref{eq:moment_condition}`,
  `guess.tex:849–865`, `arXiv:2608.10155`).
- **Note**: The quantile test rejects when $T(X) > q_{1-\alpha}(\mathcal{P}_0, T)$ (strict
  inequality), while the sufficient power conditions in Eqs. (A.1) and (A.2) are stated with
  non-strict inequalities ($\le$). When $T$ has zero variance under both $P_0$ and $P_1$ (for
  example, the constant statistic $T \equiv 0$), the threshold equals $\mathbb{E}_{P_1}[T] = 0$,
  both non-strict inequalities hold with $0 \le 0$, yet the strict-inequality test never rejects
  and has type-II error $1 > \beta$.
- **Lean counterexample**: `exists_chebyshev_bound_zero_variance_counterexample` in
  `Papers/arxiv_2608_10155/TestingBounds.lean`, on $\mathbb{R}^1$ with
  $P_0 = \{\mathcal{N}(0, 1)\}$, $P_1 = \{\mathcal{N}(e_1, 1)\}$, $\alpha = \beta = 1/4$, and
  $T \equiv 0$.
- **Formalized statement**: `quantileTest_isPowerfulTest_of_moment_cond` and
  `thresholdTest_worstCaseTypeIIError_le` in `Papers/arxiv_2608_10155/TestingBounds.lean` use a
  strict inequality in the zero-variance boundary case (equivalently valid whenever the
  alternative variance is positive or the mean gap is strictly greater than the standard-deviation
  margin).

---

### 2. Internal-tangency singleton case in Remark 3

- **Source location**: Section 3.1, Remark 3 (`\label{remark:parametric}`, `guess.tex:615–618`,
  `arXiv:2608.10155`).
- **Note**: Remark 3 states that whenever $S_\epsilon \cap B_r$ is empty or a singleton,
  no valid test can be powerful for $n \le C / \|\theta_*(r)\|_2^2$, where
  $\theta_*(r) = \arg\min_{\theta \in B_r} \|\theta\|_2$. When $S_\epsilon \cap B_r = \emptyset$
  (and $H_1(\epsilon, r) \neq \emptyset$) or when $B_r$ is externally tangent to $S_\epsilon$,
  $\theta_*(r)$ indeed belongs to $H_1(\epsilon, r)$. However, $S_\epsilon \cap B_r = \{\theta_0\}$
  can also occur under *internal* tangency, where $B_r$ extends inside $B_\epsilon^\circ$ so
  $\theta_*(r) \notin H_1(\epsilon, r)$ and $\|\theta_*(r)\|_2 \ll \epsilon$. In that case every
  alternative point satisfies $\|\theta\|_2 \ge \epsilon \gg \|\theta_*(r)\|_2$, and the
  chi-squared test can remain powerful even for $n \le C / \|\theta_*(r)\|_2^2$.
- **Lean counterexample**: `exists_remark_parametric_internal_tangency_counterexample` in
  `Papers/arxiv_2608_10155/Oracle.lean`, which for any $d \ge 1$, $\alpha, \beta > 0$ with
  $\alpha + \beta < 1$, and any $C > 0$, constructs $n = 1$, a nonzero prediction $\hat{\theta}_1$,
  radius $r_1$, and $\epsilon > 0$ with $S_\epsilon \cap B_r = \{\theta_0\}$ and
  $n \le C / \|\theta_*(r)\|_2^2$, yet `chiSqTest d n α` is valid and powerful against
  $\mathcal{P}(\epsilon, r)$.
- **Formalized statement**: `remark_parametric` in `Papers/arxiv_2608_10155/Oracle.lean` proves the
  minimax lower bound for $n \|\theta_{\mathrm{alt},*}(\epsilon, r)\|_2^2 \le C$ (using the
  closest point in $H_1(\epsilon, r)$), and recovers $n \|\theta_*(r)\|_2^2 \le C$ whenever
  $\theta_*(r) \in H_1(\epsilon, r)$ (in particular when $S_\epsilon \cap B_r = \emptyset$ or under
  external tangency).

---

### 3. Disjoint regime in Lemma 4 and Theorem 4

- **Source location**: Section 1.1, Theorem 4
  (`\label{thm:lowerbound_adaptive_test_orthogonal_predictions}`, `guess.tex:455–462`),
  Section 4.1, Lemma 4 (`\label{lemma:lowerbound_adaptive_test_orthogonal_predictions}`,
  `guess.tex:677–684`), and Appendix D.2 (`guess.tex:1140–1151`, `arXiv:2608.10155`).
- **Note**: The proof in Appendix D.2 invokes Lemma D.2, which requires the spherical-cap
  intersection $S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} \neq \emptyset$ (equivalently
  $\gamma_*(\tilde{\epsilon}(r_*), r_*) \le \tilde{\epsilon}(r_*)$). The statements of Lemma 4
  and Theorem 4 omit this nonemptiness condition for the witness $r_*$. When
  $S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} = \emptyset$, the cap-based threshold
  $\epsilon_{\mathrm{cap},*}(r_*)$ can exceed $\tilde{\epsilon}(r_*)$ while every point in
  $H_1(\tilde{\epsilon}(r_*), r_*)$ lies in $B_{r_*}$ at large distance from the origin and is
  readily detected by the chi-squared test.
- **Lean counterexample**: `exists_orth_adaptive_lb_disjoint_counterexample` in
  `Papers/arxiv_2608_10155/Orthogonal.lean`, which for any $\alpha, \beta > 0$ with
  $\alpha + \beta < 1$, any $d \ge 2$ ($m = 1$, $2 m \le d$), and any $C, C' > 0$, constructs
  $(n, \hat{\theta}, \tilde{\epsilon}, r_*)$ satisfying Property 1 with
  $S_{\tilde{\epsilon}(r_*)} \cap B_{r_*} = \emptyset$ and
  $\tilde{\epsilon}(r_*) < C \cdot \epsilon_{\mathrm{cap},*}(r_*)$, yet `chiSqTest d n α` is
  valid and powerful against $\mathcal{P}(\tilde{\epsilon})$.
- **Amended statements**: `lemma_lowerbound_adaptive_test_orthogonal_predictions` and
  `thm_lowerbound_adaptive_test_orthogonal_predictions` in
  `Papers/arxiv_2608_10155/Orthogonal.lean` include the hypothesis
  $(S_{\tilde{\epsilon}(r_*)} \cap B_{r_*}).\text{Nonempty}$.

---

### 4. Spherical-boundary vs. full-alternative intrinsic projection infimum in Theorem 5 and Lemma 6

- **Source location**: Section 1.1, Theorem 5
  (`\label{thm:upperbound_adaptive_test_arbitrary_predictions}`, `guess.tex:473–482`),
  Section 5, Lemma 6 (`\label{lemma:upperbound_adaptive_test_arbitrary_predictions}`,
  `guess.tex:733–744`), and Appendix E.1, Eq. (E.5) (`\eqref{eq:minimum_projection}`,
  `guess.tex:1314–1326`, `arXiv:2608.10155`).
- **Note**: In Appendix E.1, Eq. (E.5) asserts that whenever
  $S_\epsilon \cap B_r \neq \emptyset$,
  $$\inf_{\theta \in H_1(\epsilon, r)} \|\hat{U}^\top \theta\|_2^2
    = \inf_{\theta \in S_\epsilon \cap B_r} \|\hat{U}^\top \theta\|_2^2.$$
  For orthogonal predictions ($\hat{U}^\top \hat{U} = I_m$), this identity holds
  (`minIntrinsicProjNormSq_eq_of_orthogonal` in `Papers/arxiv_2608_10155/Arbitrary.lean`).
  However, for anisotropic correlated predictions, the quadratic form
  $\theta \mapsto \|\hat{U}^\top \theta\|_2^2$ weights orthogonal directions unequally, so a point
  $\theta \in B_r$ with $\|\theta\|_2 > \epsilon$ can trade a large-weight component for a
  small-weight component and achieve strictly smaller $\|\hat{U}^\top \theta\|_2^2$ than any point
  on the spherical boundary $S_\epsilon \cap B_r$. Consequently, replacing the infimum over
  $H_1(\epsilon, r)$ by the infimum over $S_\epsilon \cap B_r$ produces a separation curve on which
  no valid test achieves type-II error $\le \beta$.
- **Lean counterexample**: `exists_anisotropic_intrinsic_proj_counterexample` in
  `Papers/arxiv_2608_10155/ArbitraryWitnesses.lean`, which for any $\alpha, \beta > 0$ with
  $\alpha + \beta < 1$ and any $C > 0$, constructs correlated nonzero predictions in
  $\mathbb{R}^{k+1}$ ($m = 2k$) and an accuracy vector $r_0$ with $S_1 \cap B_{r_0} \neq \emptyset$,
  $$\inf_{\theta \in H_1(1, r_0)} \|\hat{U}^\top \theta\|_2^2
    < \inf_{\theta \in S_1 \cap B_{r_0}} \|\hat{U}^\top \theta\|_2^2,$$
  and minimax testing risk strictly exceeding $\beta$ for the spherical-boundary curve
  $\epsilon_{*,\mathrm{sphere}}$.
- **Amended statements**: `lemma_upperbound_adaptive_test_arbitrary_predictions` and
  `thm_upperbound_adaptive_test_arbitrary_predictions` in
  `Papers/arxiv_2608_10155/Arbitrary.lean` define the adaptive rate using
  `minIntrinsicProjNormSqAlt` ($\inf_{\theta \in H_1(\epsilon, r)} \|\hat{U}^\top \theta\|_2^2$),
  which coincides with the spherical-boundary infimum for orthogonal predictions and makes the
  intrinsic-projection Bonferroni test valid and powerful for all nonzero predictions.

---

### 5. Feasibility condition in Lemma 7

- **Source location**: Section 5.1, Lemma 7
  (`\label{lemma:lb_union_multiple_gaussian_seq_l2_testing}`, Eq. (34), `guess.tex:758–761`) and
  Appendix E.2 (`guess.tex:1363–1396`, `arXiv:2608.10155`).
- **Note**: The mixture construction in Appendix E.2 (Lemma E.1) sets the orthogonal-complement
  component norm to $\sqrt{\epsilon^2 - \tilde{\gamma}(\epsilon, r)^2 m / \mathrm{Int}(\Sigma^2)}$,
  which requires the feasibility condition
  $$\tilde{\gamma}(\tilde{\epsilon}(r), r)\sqrt{\frac{m}{\mathrm{Int}(\Sigma^2)}}
    \le \tilde{\epsilon}(r).$$
  This feasibility condition is omitted from the statement of Lemma 7. When it fails at $r_*$,
  even if $H_1(\tilde{\epsilon}(r_*), r_*) \neq \emptyset$ and
  $\tilde{\epsilon}(r_*) < C \cdot \tilde{\epsilon}_*(r_*)$, the chi-squared test can still be
  valid and powerful against $\mathcal{P}(\tilde{\epsilon})$ for sufficiently large $n$.
- **Lean counterexample**: `exists_arb_adaptive_lb_infeasible_counterexample` in
  `Papers/arxiv_2608_10155/Arbitrary.lean`, which for any $\alpha \in (0, 1)$, $\beta > 0$,
  $C > 0$, and $C' > 0$, constructs $(n, \hat{\theta}, \tilde{\epsilon}, r_*)$ on $d = 2, m = 1$
  satisfying Property 2, $2\,\mathrm{rank}(\hat{U}) \le d$,
  $H_1(\tilde{\epsilon}(r_*), r_*) \neq \emptyset$, and
  $\tilde{\epsilon}(r_*) < C \cdot \tilde{\epsilon}_*(r_*)$ while
  $\tilde{\gamma}(\tilde{\epsilon}(r_*), r_*)\sqrt{m / \mathrm{Int}(\Sigma^2)} > \tilde{\epsilon}(r_*)$,
  yet `chiSqTest 2 n α` is valid and powerful against $\mathcal{P}(\tilde{\epsilon})$.
- **Formalized statement**: `lemma_lb_union_multiple_gaussian_seq_l2_testing` in
  `Papers/arxiv_2608_10155/ArbitraryLower.lean` (built on Lemma E.1,
  `lemma_alt_point_lb_union_multiple_gaussian_seq_l2_testing`) includes the feasibility hypothesis
  $\tilde{\gamma}(\tilde{\epsilon}(r), r)\sqrt{m / \mathrm{Int}(\Sigma^2)} \le \tilde{\epsilon}(r)$.

## Source & Attribution

- **Title**: *Optimal Inference with Black-box Predictions*
- **Author(s)**: Lucas Kania, Abhinav Chakraborty, Edward Kennedy, Larry Wasserman, Sivaraman Balakrishnan
- **Copyright**: Copyright © 2026 Lucas Kania, Abhinav Chakraborty, Edward Kennedy, Larry Wasserman, Sivaraman Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10155 (`arXiv:2608.10155v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered**: All mathematical definitions, properties, remarks, propositions, lemmas, and theorems
  in Sections 1–5 and Appendices A–E of the compiled source (`guess.tex`):
  - **Section 1.1 & Section 2**: Overview main results (Theorems 1–5) and minimax adaptation
    framework (Definitions 1–2).
  - **Section 3 & Appendix C**: Oracle minimax testing with single and multiple arbitrary predictions
    (Remarks 1–3, Lemmas 1–2, Lemmas C.1–C.2, Proposition C.1, Theorems 1–2).
  - **Section 4 & Appendix D**: Adaptive testing with orthogonal predictions (Property 1,
    Property 3, Lemmas 3–4, Lemmas D.1–D.2, Proposition D.1, Theorems 3–4).
  - **Section 5 & Appendix E**: Adaptive testing with arbitrary correlated predictions via
    intrinsic projection and intrinsic dimension $\mathrm{Int}\,\Sigma^2$ (Property 2, Lemmas 5–7,
    Lemma E.1, Theorem 5).
  - **Appendices A–B**: General Chebyshev testing upper bounds (Proposition A.1), Bonferroni
    aggregation (Proposition A.2), and two-fuzzy-hypotheses chi-squared lower bounds
    (Proposition B.1).
- **Out of scope**: Section 6 (`\ref{sec:simulations_blackbox}`) consists of empirical Monte Carlo
  simulations and plots, and Section 7 (`\ref{sec:discussion_blackbox}`) consists of qualitative
  discussion.
- **Refined statements**: Five edge-case discrepancies in the preprint statements (Proposition A.1,
  Remark 3, Lemma 4 / Theorem 4, Theorem 5 / Lemma 6, and Lemma 7) were identified during
  formalization. Each is accompanied by a compiling Lean counterexample on genuine Gaussian
  sequence models and a sharp amended theorem; see `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2608_10155` and are re-exported from
`Papers/arxiv_2608_10155.lean`.

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Sections 1–5 (foundations) | `Papers/arxiv_2608_10155/Defs.lean` | `IsValidTest`, `IsPowerfulTest`, `minimaxTestingRisk`, `gaussianSeqMeasure`, `predSpan`, `predIntrinsicDim`, `altParamSet`, `IsOracleSeparation` (Def. 1), `IsSeparationCurve` (Def. 2) |
| Sections 1–5 (tests & rates) | `Papers/arxiv_2608_10155/TestDefs.lean` | `minProjNorm`, `worstCosineSim`, `closestBallPoint`, `closestAltPoint`, `HasSameSeparationForEquivAccuracies` (Property 1), `HasIntrinsicSameSeparation` (Property 2), `HasLooseSameSeparationForEquivAccuracies` (Property 3), `oracleTest`, `adaptiveStdProjTest`, `adaptiveIntrinsicProjTest`, `oracleCapRate`, `orthAdaptiveCapRate`, `intrinsicAdaptiveRateAlt` |
| Appendices A–B | `Papers/arxiv_2608_10155/TestingBounds.lean` | `quantileTest_isPowerfulTest_of_moment_cond` (Prop. A.1), `exists_chebyshev_bound_zero_variance_counterexample`, `bonferroniTest_family_isPowerfulTest` (Prop. A.2), `prop_two_fuzzy_hypotheses` (Prop. B.1) |
| Appendices C–D (mixtures) | `Papers/arxiv_2608_10155/MixtureBounds.lean` | `one_add_chiSqDiv_bind_gaussianSeqMeasure` (Prop. C.1), `integral_exp_inner_uniformSphereMeasure_le`, `prop_convex_ordering` (Prop. D.1) |
| Sections 3–5 & Appendix C.1 | `Papers/arxiv_2608_10155/GaussianTests.lean`, `Papers/arxiv_2608_10155/ProjTests.lean` | `lemma_chi_squared_test` (Lemma C.1), `dirStat_quantileTest_worstCaseTypeIIError_le`, `projTest_worstCaseTypeIIError_le`, `orthProjTest_worstCaseTypeIIError_le`, `intrinsicProjTest_worstCaseTypeIIError_le` |
| Sections 3–5 & Appendix C | `Papers/arxiv_2608_10155/PredGeometry.lean`, `Papers/arxiv_2608_10155/PredOrthSVD.lean` | `remark_A_plus_definition` (Remark 1), `lemma_Astar` (Lemma C.2), `minProjNorm_eq_norm_coordLowerPosVec`, `predIntrinsicDim_and_proj_eq_of_orthogonal`, `canonicalThinSVD_predDirMatrix_sums` |
| Section 1.1, Section 3, Appendix C | `Papers/arxiv_2608_10155/Oracle.lean`, `Papers/arxiv_2608_10155/OracleRates.lean` | `lemma_upperbound_oracle_test_arbitrary_predictions` (Lemma 1), `remark_nonparametric` (Remark 2), `remark_parametric` (Remark 3), `exists_remark_parametric_internal_tangency_counterexample`, `lemma_lowerbound_oracle_test_arbitrary_predictions` (Lemma 2), `thm_oracle_rates_single_prediction` (Theorem 1), `thm_oracle_rates_orthogonal_predictions` (Theorem 2) |
| Section 1.1, Section 4, Appendix D | `Papers/arxiv_2608_10155/OrthogonalLower.lean`, `Papers/arxiv_2608_10155/Orthogonal.lean` | `lemma_upperbound_adaptive_test_orthogonal_predictions` (Lemma 3), `thm_upperbound_adaptive_test_orthogonal_predictions` (Theorem 3), `lemma_alt_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing` (Lemma D.1), `lemma_point_lb_union_multiple_orthogonal_gaussian_seq_l2_testing` (Lemma D.2), `exists_orth_adaptive_lb_disjoint_counterexample`, `lemma_lowerbound_adaptive_test_orthogonal_predictions` (Lemma 4), `thm_lowerbound_adaptive_test_orthogonal_predictions` (Theorem 4) |
| Section 1.1, Section 5, Appendix E | `Papers/arxiv_2608_10155/Arbitrary.lean`, `Papers/arxiv_2608_10155/ArbitraryLower.lean`, `Papers/arxiv_2608_10155/ArbitraryWitnesses.lean` | `lemma_performance_adaptive_test_with_standard_projection` (Lemma 5), `lemma_upperbound_adaptive_test_arbitrary_predictions` (Lemma 6), `thm_upperbound_adaptive_test_arbitrary_predictions` (Theorem 5), `exists_anisotropic_intrinsic_proj_counterexample`, `lemma_alt_point_lb_union_multiple_gaussian_seq_l2_testing` (Lemma E.1), `exists_arb_adaptive_lb_infeasible_counterexample`, `lemma_lb_union_multiple_gaussian_seq_l2_testing` (Lemma 7), `intended_domain_nonvacuity_witnesses` |
