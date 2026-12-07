# Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector Products (`arXiv:2606.22629v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, and Shashanka Ubaru,
> *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector Products*,
> `arXiv:2606.22629v1` (2026).

Staged source: `Triangle_Counting_submission.tex` (`arXiv:2606.22629v1`, compiled text strictly preceding `\end{document}`).

## Source & Attribution

- **Title**: *Counting Triangles of Graphs via Randomized Trace Estimation with Incomplete Matrix-Vector Products*
- **Author(s)**: Soumyadip Ghosh, Lior Horesh, Vasileios Kalantzis, Yingdong Lu, Tomasz Nowicki, Shashanka Ubaru
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.22629 (`arXiv:2606.22629v1`); arXiv math.NA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematics (Sections 1–3 and Section 4 metrics)**:
  - Deterministic triangle-count adjacency cube identity $\Delta(G) = \frac{1}{6}\mathrm{Tr}(A^3)$ (`SimpleGraph.cliqueFinset 3`, `SimpleGraph.triangleCount`, `G.adjMatrix ℝ`) and classical Hutchinson unbiasedness (`K_n`) under isotropic and Rademacher probes.
  - Pairwise-symmetric coordinate selection (`ProbabilityTheory.IsPairwiseSymmSubset`), canonical uniform $t$-subset and independent Bernoulli ensembles, row-block projector moments (Lemmas 3–4), and Rademacher/Gaussian fourth-moment outer-product sandwiches (Lemma 2 and repaired Remark 1).
  - Asynchronous partial-observation quadratic-form estimators (`partialTraceEstByProb` and fixed-cardinality `partialTraceEst`), unbiasedness (Lemma 1), and canonical joint product measure (`partialTraceProdMeasure`).
  - Masked Rademacher second moment (Lemma 5, Eq. (2), and the subsequent remark, Eq. (3)), four intermediate trace expectations, exact repaired second-moment and variance identities for $Y_1$ and $L_n$ (repaired Proposition 1 / Eq. (4)), and $O(p_1^3)$ / $O(p_1^{-3})$ scaling under $p_2 \le p_1^2$ (the remark following Proposition 1).
  - Zhou (2019) Lemma 3.2 squared sub-Gaussian exponential moment bound, repaired Hoeffding sample complexity $O(p_1^{-6} \varepsilon^{-2} \log(2/\delta))$, and variance-improved Bernstein sample complexity $O(p_1^{-3}(\varepsilon^{-2} + \varepsilon^{-1})\log(2/\delta))$ (repaired Proposition 2 / Eq. (5)).
  - Section 4 evaluation-metric definitions (`triangleRelError`, `confidenceIntervalHalfWidth`) and compiling counterexamples for four statement discrepancies (detailed in [Formalization Notes](#formalization-notes)).
- **Scope boundary**: The empirical MATLAB R2025a numerical experiments reported in Section 4 (`Erdos971`, random $N=5000$ graph, and `Harvard500`) are experimental plots rather than formal theorems and are not executed in Lean.

## Source-to-Module Mapping

| Source Section / Item | Formalized Declarations & Module |
| :--- | :--- |
| Section 1 (`lines 305–325`): $\Delta(G) = \frac{1}{6}\mathrm{Tr}(A^3)$ & isotropic Hutchinson | [`TriangleCountTrace.lean`](Papers/arxiv_2606_22629/TriangleCountTrace.lean) |
| Section 2 intro (`lines 406–413`): classical estimator $K_n$ | [`TriangleCountTrace.lean`](Papers/arxiv_2606_22629/TriangleCountTrace.lean) |
| Section 2 (`lines 415–429`, Assumption 1) & Section 3.1 (`lines 457–537`, Lemmas 2–4, Remark 1) | [`SketchMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/SketchMoments.lean) |
| Section 2 & 2.1 (`lines 415–446`, $L_n$ & Lemma 1 unbiasedness) | [`Estimator.lean`](Papers/arxiv_2606_22629/Estimator.lean) |
| Section 2 & 2.1 (`lines 415–446`, joint product space & finite-graph unbiasedness witnesses) | [`EstimatorSpace.lean`](Papers/arxiv_2606_22629/EstimatorSpace.lean) |
| Section 3.2.1 (`lines 555–582`, Lemma 5 / Eq. (2) & subsequent remark / Eq. (3)) | [`RowBlockSecondMoment.lean`](Papers/arxiv_2606_22629/RowBlockSecondMoment.lean) |
| Section 3.2.2 (`lines 584–698`, Terms 1–4 trace expectations) | [`TraceExpectations.lean`](Papers/arxiv_2606_22629/TraceExpectations.lean) |
| Section 3.2.2 (`lines 699–708`, repaired Proposition 1 / Eq. (4), scaling remark, & $K_3$ witnesses) | [`SecondMoment.lean`](Papers/arxiv_2606_22629/SecondMoment.lean) |
| Section 3.3 (`lines 725–729`, Zhou 2019 Lemma 3.2 & empirical concentration helpers) | [`SubGaussianMoment.lean`](Papers/arxiv_2606_22629/SubGaussianMoment.lean) |
| Section 3.3 (`lines 710–844`, repaired Proposition 2 / Eq. (5) Hoeffding & Bernstein $O(p_1^{-3})$ bounds) | [`SampleComplexity.lean`](Papers/arxiv_2606_22629/SampleComplexity.lean) |
| Section 3.3 (`lines 710–844`, concrete finite-$n$ graph sample-complexity & exponent witnesses) | [`SampleComplexityWitnesses.lean`](Papers/arxiv_2606_22629/SampleComplexityWitnesses.lean) |
| Section 4 (`lines 857–872`, relative error & 95% CI half-width) | [`TriangleCountTrace.lean`](Papers/arxiv_2606_22629/TriangleCountTrace.lean) |
| Compiled statement discrepancies & genuine-carrier counterexamples | [`ErrataWitnesses.lean`](Papers/arxiv_2606_22629/ErrataWitnesses.lean), [Formalization Notes](#formalization-notes) |
| Top-level umbrella export | [`arxiv_2606_22629.lean`](Papers/arxiv_2606_22629/) |

## Formalization Notes

This note records four mathematical discrepancies found in the compiled LaTeX source `Triangle_Counting_submission.tex` (`arXiv:2606.22629v1`, `2026-06-21`, strictly before `\end{document}`), together with the repaired Lean theorems and compiling counterexamples on genuine graphs and probability spaces.

### 1. Normalization Factor of the Classical Estimator $K_n$ (Section 2, `lines 407–413`)

- **Statement discrepancy**: Section 2 states that $K_n = \frac{1}{n}\sum_{k=1}^n \mathbf{x}_k^\top \mathbf{A}^3 \mathbf{x}_k$ provides an unbiased estimation of $\Delta(\mathcal{G})$. Since $\Delta(\mathcal{G}) = \frac{1}{6}\mathrm{Tr}(\mathbf{A}^3)$ (Section 1, `line 307`) whereas $\mathbb{E}[K_n] = \mathrm{Tr}(\mathbf{A}^3)$, $K_n$ estimates $\mathrm{Tr}(\mathbf{A}^3) = 6\Delta(\mathcal{G})$, and the unbiased triangle-count estimator is $\frac{1}{6}K_n$ (as is consistent with Lemma 1 and Proposition 2, which take $\mathrm{Tr}(\mathbf{A}^3)$ as the target).
- **Counterexample (`Papers.arxiv_2606_22629.classicalTriangleTraceEst_vs_cliqueFinset_card_erratum_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2606_22629/ErrataWitnesses.lean))**: On `G = (⊤ : SimpleGraph (Fin 3))` (`K₃`), `(G.cliqueFinset 3).card = 1`, whereas for every $n > 0$ under product Rademacher probing, $\mathbb{E}[K_n] = 6 \ne 1$.
- **Repaired theorem**: `Papers.arxiv_2606_22629.integral_one_sixth_classicalTriangleTraceEst_eq_card_cliqueFinset` in [`TriangleCountTrace.lean`](Papers/arxiv_2606_22629/TriangleCountTrace.lean) proves $\mathbb{E}[\frac{1}{6}K_n] = ((G.\mathrm{cliqueFinset}\;3).\mathrm{card} : \mathbb{R})$ (and similarly `Papers.arxiv_2606_22629.integral_one_sixth_partialTraceEst_eq_card_cliqueFinset` in [`Estimator.lean`](Papers/arxiv_2606_22629/Estimator.lean) for $\frac{1}{6}L_n$).

### 2. Covariance-Trace Coefficient in Gaussian Fourth-Moment Sandwiches (Section 3.1, Remark 1, `lines 487–496`)

- **Statement discrepancy**: Remark 1 writes $\mathbb{E}[(\mathbf{y}\mathbf{y}^\top)\mathbf{Z}(\mathbf{y}\mathbf{y}^\top)] = \mathbf{\Lambda}(\mathbf{Z} + \mathbf{Z}^\top)\mathbf{\Lambda} + \mathrm{Tr}(\mathbf{Z})\mathbf{\Lambda}$ for a centered Gaussian vector $\mathbf{y}$ with covariance matrix $\mathbf{\Lambda}$. By Isserlis' theorem, the trace coefficient multiplying $\mathbf{\Lambda}$ is $\mathrm{Tr}(\mathbf{Z}\mathbf{\Lambda})$ rather than $\mathrm{Tr}(\mathbf{Z})$; the two agree when $\mathbf{\Lambda} = \mathbf{I}$ (standard normal probes), but differ in general.
- **Counterexample (`Papers.arxiv_2606_22629.gaussian_outer_sandwich_cov_trace_erratum_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2606_22629/ErrataWitnesses.lean), building on `Matrix.exists_not_isPairwiseSymmSubset_and_gaussian_cov_trace_witness_fin_two` in [`SketchMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/SketchMoments.lean))**: On $\mathbb{R}^2$ with positive-definite covariance $\mathbf{\Lambda} = \mathrm{diag}(2, 1)$ and symmetric $\mathbf{Z} = \mathrm{diag}(1, 0)$, the $(0, 0)$ entry of $\mathbb{E}[(\mathbf{y}\mathbf{y}^\top)\mathbf{Z}(\mathbf{y}\mathbf{y}^\top)]$ equals $12$, whereas the $(0, 0)$ entry of $\mathbf{\Lambda}(\mathbf{Z} + \mathbf{Z}^\top)\mathbf{\Lambda} + \mathrm{Tr}(\mathbf{Z})\mathbf{\Lambda}$ equals $10$.
- **Repaired theorem**: `Matrix.matrixExpectation_gaussian_outer_sandwich` in [`SketchMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/SketchMoments.lean) establishes $\mathbb{E}[(\mathbf{y}\mathbf{y}^\top)\mathbf{Z}(\mathbf{y}\mathbf{y}^\top)] = \mathbf{\Lambda}(\mathbf{Z} + \mathbf{Z}^\top)\mathbf{\Lambda} + \mathrm{Tr}(\mathbf{Z}\mathbf{\Lambda})\mathbf{\Lambda}$ for every symmetric positive-semidefinite $\mathbf{\Lambda}$.

### 3. Term 3 Trace and Estimator Normalization in the Second Moment (Section 3.2.2, `lines 646–659`, and Proposition 1 / Eq. (4), `lines 699–705`)

- **Statement discrepancy**: Two issues affect Proposition 1 and its displayed formula Eq. (4):
  1. In Term 3 (`lines 656–658`), the $(p_1 - p_2)^2$ contribution to $\mathbb{E}[\mathrm{Tr}(\mathbf{A}\mathbf{B}\mathbf{B}^\top\mathbf{A}^\top)]$ equals $(p_1 - p_2)^2 \mathrm{Tr}(\mathrm{Diag}(\mathbf{A}\mathrm{Diag}(\mathbf{A}^2)\mathbf{A})\mathbf{A}^2) = (p_1 - p_2)^2 \sum_{i,j} A_{ij}^2 (\mathbf{A}^2)_{ii} (\mathbf{A}^2)_{jj}$, rather than $(p_1 - p_2)^2 \mathrm{Tr}(\mathrm{Diag}(\mathbf{A}^4)\mathbf{A}^2) = (p_1 - p_2)^2 \sum_i (\mathbf{A}^4)_{ii} (\mathbf{A}^2)_{ii}$. Thus the $p_1(p_1^2 - p_2^2)\mathrm{Tr}(\mathbf{A}^2\mathrm{Diag}(\mathbf{A}^4))$ term in Eq. (4) splits into $2 p_1 p_2 (p_1 - p_2)\mathrm{Tr}(\mathbf{A}^2\mathrm{Diag}(\mathbf{A}^4)) + p_1(p_1 - p_2)^2 \mathrm{Tr}(\mathrm{Diag}(\mathbf{A}\mathrm{Diag}(\mathbf{A}^2)\mathbf{A})\mathbf{A}^2)$.
  2. The derivation computes the second moment $\mathbb{E}[Y_1^2]$ of the unscaled single-sample quadratic form $Y_1 = \mathbf{x}^\top \mathbf{I}_{T_1}\mathbf{A}\mathbf{I}_{T_2}\mathbf{A}\mathbf{I}_{T_3}\mathbf{A}\mathbf{x}$ rather than $\mathbb{E}[L_n^2] = (n p_1^6)^{-1}\mathbb{E}[Y_1^2] + (1 - n^{-1})\mathrm{Tr}(\mathbf{A}^3)^2$ (omitting both the $(N/T)^6 = p_1^{-6}$ scaling factor and the cross-sample term for $n \ge 2$).
- **Counterexamples (`Papers.arxiv_2606_22629.completeGraph_fin_three_secondMoment_erratum_witness` in [`SecondMoment.lean`](Papers/arxiv_2606_22629/SecondMoment.lean) and `Papers.arxiv_2606_22629.second_moment_formula_erratum_witness` in [`ErrataWitnesses.lean`](Papers/arxiv_2606_22629/ErrataWitnesses.lean))**: On `G = (⊤ : SimpleGraph (Fin 3))` (`K₃`) with deterministic uniform $2$-subsets ($T = 2 \in \{1, 2, 3\}$, $p_1 = 2/3$, $p_2 = 1/3$), $\mathrm{Tr}(\mathrm{Diag}(\mathbf{A}\mathrm{Diag}(\mathbf{A}^2)\mathbf{A})\mathbf{A}^2) = 24 \ne 36 = \mathrm{Tr}(\mathbf{A}^2\mathrm{Diag}(\mathbf{A}^4))$, Proposition 1's verbatim expression in Eq. (4) evaluates to $50/3$, whereas the exact unscaled single-sample second moment is $142/9 \ne 50/3$, $\mathbb{E}[L_1^2] = 5751/32 \ne 50/3$, and $\mathbb{E}[L_2^2] = 6903/64 \ne 50/3$.
- **Repaired theorems**: `Papers.arxiv_2606_22629.integral_trace_ABBtAt_eq` in [`TraceExpectations.lean`](Papers/arxiv_2606_22629/TraceExpectations.lean), together with `Papers.arxiv_2606_22629.integral_sq_partialTraceSample_eq`, `Papers.arxiv_2606_22629.integral_sq_partialTraceEstByProb_eq`, and `Papers.arxiv_2606_22629.integral_sq_partialTraceEst_eq` in [`SecondMoment.lean`](Papers/arxiv_2606_22629/SecondMoment.lean).

### 4. Inverted $p_1^6$ Exponent and Small-$\log(\delta^{-1})$ Boundary in Sample Complexity (Section 3.3, Proposition 2 / Eq. (5), `lines 715–723` and `lines 832–842`)

- **Statement discrepancy**: Proposition 2 states a sample-complexity threshold $n_0 = C p_1^6 \varepsilon^{-2} \log(\delta^{-1})$ for a constant $C > 0$, placing $p_1^6$ in the numerator instead of $p_1^{-6}$ (or $p_1^{-3}$ under variance scaling) and using $\log(\delta^{-1})$ rather than $\log(2/\delta)$ (in the proof, `lines 836, 840` also omit the factor of $n$ in the denominator variance sum, and `line 776` omits the linear $(p_1 - p_1^3)\mathrm{Tr}(\mathbf{A}^3)\gamma$ discrepancy in $\Omega(\gamma)$). As $p_1 \to 0^+$ (or as $\delta \to 1^-$), $C p_1^6 \varepsilon^{-2} \log(\delta^{-1}) \to 0$, so $n = 1 \ge n_0$ holds while $L_1$ fails $(\varepsilon, \delta)$-accuracy in Eq. (5).
- **Counterexamples ([`ErrataWitnesses.lean`](Papers/arxiv_2606_22629/ErrataWitnesses.lean) and [`SampleComplexityWitnesses.lean`](Papers/arxiv_2606_22629/SampleComplexityWitnesses.lean))**:
  - `Papers.arxiv_2606_22629.sample_complexity_bernoulli_inverted_exponent_erratum` (and `Papers.arxiv_2606_22629.completeGraph_fin_three_sampleComplexity_erratum_witness`): on `K₃` with $\varepsilon = 1$, $\delta = 1/2$, and independent Bernoulli($p$) row masks ($p_1 = p$), for every $C > 0$ there exists $p \in (0, 1)$ with $C p^6 \log 2 \le 1$, yet at $n = 1$ the concentration probability $\mathsf{P}(|L_1 - 6| \le 1)$ is strictly below $1/2$.
  - `Papers.arxiv_2606_22629.sample_complexity_fixed_card_inverted_exponent_erratum`: under deterministic fixed cardinality $T = 1$ (`uniformBoolSubsetMeasure (Fin N) 1`, $p_1 = 1/N$) on `k3PlusIsolated N` (one triangle and $N - 3$ isolated vertices, constant $\Delta = 1$ and $\mathrm{Tr}(\mathbf{A}^3) = 6$), for every $C > 0$ there exists $N \ge 7$ with $C (1/N)^6 \log 2 \le 1$, yet $\mathsf{P}(|L_1 - 6| \le 1) = 0 < 1/2$ at $n = 1$.
  - `Papers.arxiv_2606_22629.sample_complexity_delta_near_one_erratum`: on fixed `K₃` ($N = 3$) and fixed $T = 1$ ($p_1 = 1/3$), every realization of $L_1$ is an integer multiple of $27$, so $\mathsf{P}(|L_1 - 6| \le 1) = 0$; hence for every $C > 0$ there exists $\delta \in (0, 1)$ with $C (1/3)^6 \log(\delta^{-1}) \le 1$ yet $\mathsf{P}(|L_1 - 6| \le 1) = 0 < 1 - \delta$.
- **Repaired theorems**: [`SampleComplexity.lean`](Papers/arxiv_2606_22629/SampleComplexity.lean) proves the Hoeffding bound with $n_0 = 2 M_A^2 p_1^{-6} \varepsilon^{-2} \log(2/\delta)$ (`Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta`, plus the $0 < \delta \le 1/2$ form with $\log(\delta^{-1})$ and fixed-cardinality form `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEst_sub_trace_le_ge_delta`) as well as the variance-improved Bernstein bound with $O(p_1^{-3}(\varepsilon^{-2} + \varepsilon^{-1})\log(2/\delta))$ when $p_2 \le p_1^2$ (`Papers.arxiv_2606_22629.measureReal_abs_partialTraceEstByProb_sub_trace_le_ge_delta_bernstein`, `Papers.arxiv_2606_22629.measureReal_abs_partialTraceEst_sub_trace_le_ge_delta_bernstein`).
