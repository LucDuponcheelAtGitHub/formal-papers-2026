# Formalization of `arXiv:2605.23362v1`: Instance-Optimal Estimation with Multiple LLM Judges on a Budget

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **arXiv:2605.23362v1** (*Instance-Optimal Estimation with Multiple LLM
Judges on a Budget*), verifying the bounded-score and Gaussian-score estimation algorithms, minimax
lower bounds, non-degenerate joint-hypothesis witnesses, and repaired statements with explicit
counterexamples under standard Lean axioms.

## Source & Attribution

- **Title**: *Instance-Optimal Estimation with Multiple LLM Judges on a Budget*
- **Author(s)**: Junghyun Lee, Sanghwa Kim, Yassir Jedra, Alexandre Proutière, Se-Young Yun
- **Copyright**: Copyright © 2026 Junghyun Lee, Sanghwa Kim, Yassir Jedra, Alexandre Proutière, Se-Young Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23362 (`arXiv:2605.23362v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- Every declaration in `Papers.arxiv_2605_23362` and its supporting reusable `PaperLib/`
  leaves uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s, zero external megatheorem axioms, and zero conjecture axioms.
- Several results in `arXiv:2605.23362v1` omit regularity, interiority, or integrality
  hypotheses as stated in the manuscript (Theorem 5.2, Lemma F.3, Theorem F.5, Theorem F.7). Both
  explicit counterexamples demonstrating necessity of the missing conditions and repaired theorems
  under the sharp hypotheses (together with all downstream theorems) are formalized under standard
  Lean axioms and documented under [Formalization Notes](#formalization-notes).
- Experimental sections (`007Experiments.tex` and `908Experiments.tex`) report empirical synthetic
  and HelpSteer2 benchmark evaluations rather than formal mathematical theorems and proofs.

## Module Map

### Supporting Reusable Library Modules (`PaperLib/`)

| Module | Formalized Content |
| --- | --- |
| `PaperLib/Probability/Concentration/SampleStdDev.lean` | Maurer–Pontil upper-tail sub-Gamma variance concentration and upper & two-sided sample standard deviation concentration for i.i.d. bounded random variables (`mgf_sampleSumSqDev_div_sub_variance_le`, `measureReal_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_le_exp_two`, `measureReal_abs_sqrt_sampleSumSqDev_div_sub_sqrt_variance_gt_quantile_le`). |
| `PaperLib/InformationTheory/KullbackLeibler/Beta.lean` | Trigamma monotonicity/rational bounds, Radon–Nikodym log-likelihood ratios and closed-form KL divergence between $\mathrm{Beta}(\alpha, \beta)$ and affine-rescaled Beta measures (`klDiv_betaMeasure`, `klDiv_map_affine_betaMeasure`), and quadratic trigamma/rational KL perturbation bounds (`toReal_klDiv_map_affine_betaMeasure_le_mul_one_div_add_sq`). |
| `PaperLib/InformationTheory/FisherInformation/LpVanTrees.lean` | $L_p$ max-entropy partition constant $C_{\mathrm{ME}}(p)$ (`lpMaxEntropyConst`), cosine-squared prior Fisher information (`cosineSqPriorMeasure`, `locationFisherInfo_cosineSqPriorMeasure`), and scalar $L_p$-van Trees / Efroimovich inequality (`lp_van_trees_cosineSqPriorMeasure`). |

### Paper Formalization (`Papers/arxiv_2605_23362/`)

Root umbrella: `Papers/arxiv_2605_23362.lean`.

| Module | Formalized Content |
| --- | --- |
| `Model.lean` | Bounded (`IsBoundedScoreEnv`) & Gaussian (`gaussianScoreEnv`, Assumption F.1) score environments, sequential adaptive algorithms (`SequentialAlgorithm`), canonical bandit trajectory/run laws (`trajMeasure`, `runMeasure`), and `(B, δ, ℓ_p)`-budget efficiency (`IsEnvBudgetEfficient`, Definition 2.1). |
| `Defs.lean` | Allocation simplices (`allocSimplex`, `knapsackSimplex`), allocation objectives (`allocObjective`, `allocObjectiveENNReal`, `bernsteinObjective`), optimal judge/allocation (`optimalJudge`, `oracleAlloc`, `optimalAllocObj`), **IVWE** (`ivweCombine`, `ivweAlgorithm`), **Est-IVWE** (`estIvweAlgorithm`), and **Est-IVWE-Gaussian** (`estIvweGaussianAlgorithm`). |
| `KnownUpper.lean` | **IVWE** schedule law, sub-Gamma concentration, Proposition 3.1 / A.1 (`ivwe_bounded_budgetEfficient`, `ivwe_rate_sub_leading_isBigO`, `eventually_ivwe_bounded_budgetEfficient_isBigO`), and Theorem 3.2 KKT/Hölder optimality (`isLeast_allocObjectiveENNReal_allocSimplex`, `isLeast_allocObjectiveENNReal_knapsackSimplex`, sparsity). |
| `BetaPerturbation.lean` | Trajectory KL decomposition, Garivier–Ménard–Stoltz binary KL data processing (`binaryKLDiv_event_le_toReal_klDiv`), and Proposition C.1 four-parameter Beta perturbation family (`prop_beta_construction`). |
| `TwoPhase.lean` | Shared algebraic inequality (`rpow_neg_half_one_sub_le`), `PiLp` measurability/monotonicity helpers, and two-phase Phase-I/Phase-II Markov kernel disintegration (`trajMeasure_estIvweAlgorithm`, `trajMeasure_estIvweGaussianAlgorithm`, `ae_totalCost_twoPhase_le`). |
| `UnknownConcentration.lean` | Lemma B.1 Maurer–Pontil variance concentration (`empirical_bernstein_phaseOne`), Lemma B.2 optimistic easy/hard sandwich (`easy_hard_phaseOne_sandwich`), and Phase-II deterministic error algebra (`estIvwe_error_algebra`). |
| `UnknownUpper.lean` | Finite-sample and asymptotic rates of **Est-IVWE** (`estIvwe_budgetEfficient_explicit`, `estIvwe_budgetEfficient`, `estIvwe_budgetEfficient_of_two_le`, `estIvwe_budgetEfficient_of_lt_two`; Theorem 4.1). |
| `LowerWhp.lean` | Lemma C.2 dense & sparse hard instances (`infimum_hard_lt_two`, `infimum_hard_ge_two`), Eqn. (3) error-probability optimization (`infimum_p_lower_bound`), and Theorem 5.1 high-probability local lower bound (`lower_bound_whp`, `lower_bound_whp_exists`). |
| `LowerInExp.lean` | Lemma D.1 Assouad's lemma (`assouad_lemma`), Lemma D.2 adaptive Assouad (`assouad_adaptive`), Lemma D.3 (`sign_error_le`), repaired Theorem 5.2 expected/moment lower bounds (`lower_bound_exp_lintegral`, `lower_bound_exp_integral`, `lower_bound_exp_moment_lintegral`, `lower_bound_exp_moment_integral`), Bhatia–Davis inequality (`bhatia_davis_variance_le`), and counterexample (`lower_bound_exp_bhatia_davis_counterexample`). |
| `GaussianVariance.lean` | Repaired Lemma F.3 (`gaussian_sample_variance_concentration`, `estIvweGaussian_phaseOne_variance_concentration`) and `N₀ = 2` counterexample (`gaussian_variance_counterexample_small_N0`). |
| `GaussianKnownUpper.lean` | Lemma F.1 (`gaussian_tail_bound`), Proposition F.2 (`ivwe_gaussian_budgetEfficient`, `ivwe_gaussian_optimalAlloc_budgetEfficient`), Theorem F.7 integer-exact & floor-rounded moment bounds (`ivwe_gaussian_optimalAlloc_lp_moment_le`, `ivwe_gaussian_floorOptimalAlloc_lp_moment_le`), and non-integer counterexample (`ivwe_gaussian_noninteger_counterexample`). |
| `GaussianEstUpper.lean` | Theorem F.4 **Est-IVWE-Gaussian** finite-sample and asymptotic error rates (`estIvweGaussian_budgetEfficient_explicit`, `estIvweGaussian_budgetEfficient`). |
| `GaussianLowerWhp.lean` | Repaired Theorem F.5 for `δ ∈ (0, e⁻²]` (`lower_bound_whp_gaussian`, `lower_bound_whp_gaussian_exists`) and `δ = 1/2` counterexample (`lower_bound_whp_gaussian_half_counterexample`). |
| `GaussianLikelihood.lean` | Adaptive Gaussian trajectory Radon–Nikodym likelihood factorization (`trajMeasure_gaussianScoreEnv_eq_withDensity`, `runMeasure_gaussianScoreEnv_eq_withDensity`), measurable kernels (`gaussTrajKernel`, `gaussRunKernel`), and sufficient-statistic quadratic score/precision decompositions (`gaussPrefixLogLik_zero_eq`, `gaussPrefixLogLik_update`). |
| `GaussianPosteriorLower.lean` | Lemma G.1 exact Gaussian posterior (`gaussPriorRunDisintegration`, `gaussPosterior_bayes_eq`) and Theorem F.6 global in-expectation & $p$-th moment minimax lower bounds (`gaussian_global_exp_lower_lintegral`, `gaussian_global_exp_lower_integral`, `gaussian_global_moment_lower_lintegral`, `gaussian_global_moment_lower_integral`). |
| `GaussianVanTreesLower.lean` | Coordinate regular score channel verification, Theorem F.8 global $L_p$ van Trees lower bound (`gaussian_van_trees_lower_lintegral`, `gaussian_van_trees_lower_integral`), and $p = 2$ constant-wise optimality (`gaussianMomentConst_two_eq_vanTrees`). |
| `Witnesses.lean` | Concrete non-degenerate (`K = 2, J = 2`) joint-hypothesis witnesses for bounded and Gaussian environments, upper bounds, lower bounds, and repaired statements (`boundedScoreEnv_witness_nondegenerate`, `knownUpper_witness_nondegenerate`, `unknownUpper_witness_nondegenerate`, `lowerWhp_and_lowerExp_witness_nondegenerate`, `gaussian_witness_nondegenerate`). |

## Source Correspondence

| Source Item | Location | Lean Formalization |
| --- | --- | --- |
| Def. 2.1 | `002ProblemSetting.tex:18-30` | `IsEnvBudgetEfficient`, `IsBoundedBudgetEfficient`, `IsGaussianBudgetEfficient` (`Model.lean`) |
| Prop. 3.1 & Prop. A.1 | `003KnownUpper.tex:18-25`, `901Proof-Known.tex:5-44` | `ivwe_bounded_budgetEfficient`, `ivwe_rate_sub_leading_isBigO`, `eventually_ivwe_bounded_budgetEfficient_isBigO` (`KnownUpper.lean`) |
| Thm. 3.2 | `003KnownUpper.tex:27-35`, `901Proof-Known.tex:48-165` | `isLeast_allocObjectiveENNReal_allocSimplex`, `isLeast_allocObjectiveENNReal_knapsackSimplex`, `optimalAllocObj_le_allocObjective`, `eq_zero_of_minCostVar_lt_of_allocObjective_le` (`KnownUpper.lean`) |
| Alg. 1 & Lem. B.1 | `004UnknownUpper.tex:8-30`, `902Proof-Unknown.tex:27-33` | `estIvweAlgorithm` (`Defs.lean`), `empirical_bernstein_phaseOne` (`UnknownConcentration.lean`) |
| Lem. B.2 & Lem. B.3 | `902Proof-Unknown.tex:36-54, 195-206` | `easy_hard_phaseOne_sandwich` (`UnknownConcentration.lean`), `rpow_neg_half_one_sub_le` (`TwoPhase.lean`) |
| Thm. 4.1 | `004UnknownUpper.tex:47-60`, `902Proof-Unknown.tex:1-194` | `estIvwe_budgetEfficient_explicit`, `estIvwe_budgetEfficient`, `estIvwe_budgetEfficient_of_two_le`, `estIvwe_budgetEfficient_of_lt_two` (`UnknownUpper.lean`) |
| Prop. C.1, Lem. C.3 | `903Proof-Lower-whp.tex:22-31, 71-79`, `905BetaConstruction.tex` | `prop_beta_construction`, `binaryKLDiv_event_le_toReal_klDiv` (`BetaPerturbation.lean`) |
| Lem. C.2, Eqn., Thm. 5.1 | `005Lower.tex:13-22`, `903Proof-Lower-whp.tex:49-311` | `infimum_hard_lt_two`, `infimum_hard_ge_two`, `infimum_p_lower_bound`, `lower_bound_whp`, `lower_bound_whp_exists` (`LowerWhp.lean`) |
| Lem. D.1, Lem. D.2, Lem. D.3 | `904Proof-Lower-inexp.tex:12-45, 113-170` | `assouad_lemma`, `assouad_adaptive`, `sign_error_le` (`LowerInExp.lean`) |
| Thm. 5.2 + Bhatia–Davis counterexample | `005Lower.tex:48-62`, `904Proof-Lower-inexp.tex:49-137` | `lower_bound_exp_{lintegral,integral}`, `lower_bound_exp_moment_{lintegral,integral}`, `lower_bound_exp_bhatia_davis_counterexample` (`LowerInExp.lean`; Note 1) |
| Assump. F.1, Lem. F.1 | `906Gaussian.tex:5-12` | `gaussianScoreEnv` (`Model.lean`), `gaussian_tail_bound` (`GaussianKnownUpper.lean`) |
| Prop. F.2 | `906Gaussian.tex:30-43` | `ivwe_gaussian_budgetEfficient`, `ivwe_gaussian_optimalAlloc_budgetEfficient` (`GaussianKnownUpper.lean`) |
| Lem. F.3 + `N₀ = 2` counterexample | `906Gaussian.tex:47-53` | `gaussian_sample_variance_concentration`, `estIvweGaussian_phaseOne_variance_concentration`, `gaussian_variance_counterexample_small_N0` (`GaussianVariance.lean`; Note 2) |
| Alg. 2 & Thm. F.4 | `906Gaussian.tex:56-92`, `907Proof-Gaussian.tex:4-61` | `estIvweGaussianAlgorithm` (`Defs.lean`), `estIvweGaussian_budgetEfficient_explicit`, `estIvweGaussian_budgetEfficient` (`GaussianEstUpper.lean`) |
| Thm. F.5 + `δ = 1/2` counterexample | `906Gaussian.tex:97-108` | `lower_bound_whp_gaussian`, `lower_bound_whp_gaussian_exists`, `lower_bound_whp_gaussian_half_counterexample` (`GaussianLowerWhp.lean`; Note 3) |
| Lem. G.1 & Thm. F.6 | `906Gaussian.tex:113-129`, `907Proof-Gaussian.tex:64-193` | `gaussPriorRunDisintegration`, `gaussPosterior_bayes_eq`, `gaussian_global_exp_lower_{lintegral,integral}`, `gaussian_global_moment_lower_{lintegral,integral}` (`GaussianPosteriorLower.lean`) |
| Thm. F.7 + non-integer counterexample | `906Gaussian.tex:132-147` | `ivwe_gaussian_optimalAlloc_lp_moment_le`, `ivwe_gaussian_floorOptimalAlloc_lp_moment_le`, `ivwe_gaussian_noninteger_counterexample` (`GaussianKnownUpper.lean`; Note 4) |
| Lem. G.2 & Thm. F.8 | `906Gaussian.tex:151-164`, `907Proof-Gaussian.tex:196-258` | `lp_van_trees_cosineSqPriorMeasure` (`LpVanTrees.lean`), `gaussian_van_trees_lower_{lintegral,integral}`, `gaussianMomentConst_two_eq_vanTrees` (`GaussianVanTreesLower.lean`) |

## Formalization Notes

During formalization of `arXiv:2605.23362v1`, four statements in the manuscript were found to omit
regularity, interiority, or integrality hypotheses used in their proofs. For each of the four items,
we formalized under standard Lean axioms both a concrete counterexample showing necessity of the
omitted condition and the sharp repaired statement (plus non-degenerate `K = 2, J = 2`
joint-hypothesis witnesses in `Papers/arxiv_2605_23362/Witnesses.lean`).

### 1. Theorem 5.2 (`005Lower.tex:48-62`): Missing Interiority and Variance Feasibility Hypotheses

- **Source statement**: Theorem 5.2 defines $R_k \coloneq \min\{s_k^\star, R - s_k^\star\}$ and asserts an $\Omega(\sqrt{\mathcal{A}_p^*(\boldsymbol{\sigma}, \mathbf{c}) / B})$ local minimax lower bound for $B \ge B_0$ (and $B \ge p B_0$ for the $p$-th moment bound) without assuming $s_k^\star \in (0, R)$ or $\max_j \sigma_{k,j}^2 \le R_k^2 / 2$.
- **Mathematical discrepancy**: If $s_k^\star \in \{0, R\}$, then $R_k = 0$ and the denominator $4 R_k^2$ in $B_0$ vanishes; even when $s_k^\star \in (0, R)$, the proof in `904Proof-Lower-inexp.tex:32` silently imposes $\max_j \sigma_{k,j}^2 \le R_k^2 / 2$ (matching Theorem 5.1 `005Lower.tex:16` and needed for the Beta perturbation family of `903Proof-Lower-whp.tex:22-31`). When $\sigma_{k,j}^2 \in (R_k^2 / 2, R^2 / 4]$, the Bhatia–Davis variance inequality (`Papers.arxiv_2605_23362.bhatia_davis_variance_le`) constrains $s_0 - 1/2$ quadratically in perturbations of $Y(x) = x(2 - x)$ near $\sigma^2 = 3/4, s^\star = 1/2, R = 2$, yielding an $O(B^{-3/4})$ estimator across the entire $\xi(B)$-ball.
- **Formalized counterexample & repair**: `Papers.arxiv_2605_23362.lower_bound_exp_bhatia_davis_counterexample` (`Papers/arxiv_2605_23362/LowerInExp.lean`) constructs a realizable instance ($K = 1, J = 1, R = 2, p = 2, s^\star = 1/2, \sigma = \sqrt{3}/2, c_1 = 1$) with $s^\star \in (0, R)$ and $R_0 = 1/2 > 0$ achieving strictly smaller expected error than $C \sqrt{\mathcal{A}_p^*(\boldsymbol{\sigma}, \mathbf{c}) / B}$ for every $C > 0$; `Papers.arxiv_2605_23362.lower_bound_exp_lintegral`, `Papers.arxiv_2605_23362.lower_bound_exp_integral`, `Papers.arxiv_2605_23362.lower_bound_exp_moment_lintegral`, and `Papers.arxiv_2605_23362.lower_bound_exp_moment_integral` formalize the repaired statements under $s_k^\star \in (0, R)$ and $\sigma_{k,j}^2 \le R_k^2 / 2$ (witnessed on $K = 2, J = 2$ in `Papers.arxiv_2605_23362.lowerWhp_and_lowerExp_witness_nondegenerate`). In addition, `904Proof-Lower-inexp.tex:122` omits the coordinate subscript in $|\hat{s}_k - \mathbf{s}(\mathbf{v})|$ (meaning $(\mathbf{s}(\mathbf{v}))_k$ as on line 115).

### 2. Lemma F.3 (`906Gaussian.tex:47-53`): Omitted Denominator Positivity Condition $4 \epsilon_0 < N_0 - 1$

- **Source statement**: Lemma F.3 asserts that with probability at least $1 - \delta$, $\sigma_{k,j}^2 \le \hat{\sigma}_{k,j}^2 / (1 - 2\sqrt{\epsilon_0 / (N_0 - 1)})$ for $\epsilon_0 \triangleq \log(2KJ / \delta)$, without requiring $4\epsilon_0 < N_0 - 1$.
- **Mathematical discrepancy**: Whenever $4\epsilon_0 \ge N_0 - 1$, the denominator $1 - 2\sqrt{\epsilon_0 / (N_0 - 1)}$ is non-positive, making the upper bound non-positive (or undefined at equality) while $\sigma_{k,j}^2 > 0$.
- **Formalized counterexample & repair**: `Papers.arxiv_2605_23362.gaussian_variance_counterexample_small_N0` (`Papers/arxiv_2605_23362/GaussianVariance.lean`) exhibits $K = 1, J = 1, N_0 = 2, \delta = 1/2, \sigma = 1$ ($\epsilon_0 = \log 4 > 1$), where the event in Lemma F.3 is empty (probability $0 < 1 - \delta = 1/2$). `Papers.arxiv_2605_23362.gaussian_sample_variance_concentration` and `Papers.arxiv_2605_23362.estIvweGaussian_phaseOne_variance_concentration` formalize the repaired concentration bounds under $4 \epsilon_0 < N_0 - 1$ (witnessed on $K = 2, J = 2$ in `Papers.arxiv_2605_23362.gaussian_witness_nondegenerate`).

### 3. Theorem F.5 (`906Gaussian.tex:97-105`): Confidence Range $\delta \in (0, e^{-2}]$ vs. $\delta \in (0, 1/2]$

- **Source statement**: Theorem F.5 assumes $\delta \in (0, 1/2]$ (differing from Theorem 5.1's $\delta \in (0, e^{-2}]$ in `005Lower.tex:15`) and claims $\varepsilon_p \ge \sqrt{\frac{\log(1/\delta)}{C_2 B} \mathcal{A}_\infty^*(\boldsymbol{\sigma}, \mathbf{c})}$ for $p \ge 2$.
- **Mathematical discrepancy**: At $\delta = 1/2$, $\log(1/\delta) = \log 2 > 0$, whereas $\kl(1 - \delta, \delta) = 0$; a zero-query randomized estimator returning $+\varepsilon_p \mathbf{1}$ or $-\varepsilon_p \mathbf{1}$ with probability $1/2$ each is $(B, 1/2, \ell_p)$-budget efficient on the $2\varepsilon_p$-ball around $\mathbf{s} = \mathbf{0}$ for arbitrarily small $\varepsilon_p > 0$.
- **Formalized counterexample & repair**: `Papers.arxiv_2605_23362.lower_bound_whp_gaussian_half_counterexample` (`Papers/arxiv_2605_23362/GaussianLowerWhp.lean`) disproves the $\delta = 1/2, p \ge 2$ case for every $C_2 > 0$, while `Papers.arxiv_2605_23362.lower_bound_whp_gaussian` and `Papers.arxiv_2605_23362.lower_bound_whp_gaussian_exists` establish Theorem F.5 for $\delta \in (0, e^{-2}]$ matching Theorem 5.1.

### 4. Theorem F.7 (`906Gaussian.tex:132-138`): Non-Integer Oracle Pull Counts at Finite Budget

- **Source statement**: Theorem F.7 states that under known variances, **IVWE** with the optimal allocation achieves $\mathbb{E}[\|\hat{\mathbf{s}} - \mathbf{s}\|_p^p]^{1/p} \le m_p \sqrt{\mathcal{A}_p^*(\boldsymbol{\sigma}, \mathbf{c}) / B}$ without requiring $B \omega_{k,j}^*(p) / c_j$ to be integer-valued.
- **Mathematical discrepancy**: Whenever $B \omega_{k,j}^*(p) / c_j$ is non-integer, no integer allocation $(N_{k,j}) \in \mathbb{N}^{K \times J}$ with $\sum_{k,j} c_j N_{k,j} \le B$ achieves objective $\mathcal{A}_p^*(\boldsymbol{\sigma}, \mathbf{c})$.
- **Formalized counterexample & repair**: `Papers.arxiv_2605_23362.ivwe_gaussian_noninteger_counterexample` (`Papers/arxiv_2605_23362/GaussianKnownUpper.lean`) proves that at $K = 2, J = 1, p = 2, B = 3, c_1 = 1, \sigma_{k,1} = 1$, we have $\mathcal{A}_2^* = 4$ and $m_2 \sqrt{4/3} = \sqrt{4/3}$, yet every non-degenerate budget-feasible integer allocation ($N_{k,1} \ge 1$) over any horizon $T \ge N_{1,1} + N_{2,1}$ has strictly larger $L^2$ error than $\sqrt{4/3}$. `Papers.arxiv_2605_23362.ivwe_gaussian_optimalAlloc_lp_moment_le` proves the exact bound when $c_j N_{k,j} / B = \omega_{k,j}^*$ is integer-realizable (witnessed on $K = 2, J = 2, B = 9$ in `Papers.arxiv_2605_23362.gaussian_witness_nondegenerate`), and `Papers.arxiv_2605_23362.ivwe_gaussian_floorOptimalAlloc_lp_moment_le` proves the $(1 + \eta)$ floor-rounded finite-budget bound for integer pull counts $N_{k,j} = \lfloor B \omega_{k,j}^* / c_j \rfloor$.

### 5. Minor Proof and Indexing Clarifications

- **Midpoint/closed-ball overlap in `903Proof-Lower-whp.tex:84-97, 138-149` (proof of Theorem 5.1)**: Comparing $\mathbf{s}^\star$ and $\mathbf{s}$ at separation $\|\mathbf{s} - \mathbf{s}^\star\|_p = 2\varepsilon_p$ (and at $p = \infty$ with $\|\mathbf{s}^{(k)} - \mathbf{s}^{(k')}\|_\infty = 2\varepsilon_\infty$) with closed $\varepsilon_p$-balls allows boundary intersection at the midpoint. `Papers/arxiv_2605_23362/LowerWhp.lean` establishes Theorem 5.1 without weakening its statement by using midpoint-disjoint symmetric pairs $\mathbf{s} \pm \Delta$ of norm $(3/2)\varepsilon_p \le 2\varepsilon_p$.
- **Rounding of $N_0$ in Theorem 4.1 (`004UnknownUpper.tex:47-59`) and $\log(4KJ/\delta)$ in `902Proof-Unknown.tex:55`**: `004UnknownUpper.tex:50` omits ceiling rounding on the exploratory sample count $N_0$; `UnknownUpper.lean` formalizes integer $N_0(B) = \lceil \cdot \rceil$ via `estIvweExplorePulls` ($N_0(B) \ge 2$ for large $B$ via `estIvwe_ceil_eventual`, and arbitrary finite $N_0 \ge 2$ via `estIvwe_budgetEfficient_explicit`). Also `902Proof-Unknown.tex:55` prints $2KJ/\delta$ in $\tau$ instead of $4KJ/\delta$ (`004UnknownUpper.tex:50`), which `UnknownUpper.lean` (`estIvweBias`) resolves using $4KJ/\delta$ so both Phase-I and Phase-II failure probabilities are bounded by $\delta/2$.
- **Index typo in KKT proof (`901Proof-Known.tex:113`)**: Prints $\sigma_{k', j^*(k)}^2$ in the denominator instead of $\sigma_{k', j^*(k')}^2$ (matching `901Proof-Known.tex:155` and `003KnownUpper.tex:33`).
- **Fractional allocations in Proposition 3.1 / Proposition F.2 (`003KnownUpper.tex:6`, `901Proof-Known.tex:5-19`, `906Gaussian.tex:30-40`)**: The finite-budget propositions are formalized directly for integer pull counts $N \in \mathbb{N}^{K \times J}$ via their normalized budget weights $\omega_{k,j} = c_j N_{k,j} / B$.
- **Phase-II budget and notation in Theorem F.4 (`906Gaussian.tex:84-92`, `907Proof-Gaussian.tex:8-35`)**: In `estIvweGaussian_budgetEfficient_explicit`, the implicit positive remaining-budget condition $B > N_0 K \sum_{j \in [J]} c_j$ ($B' > 0$) required for Phase II to execute is stated explicitly; in `907Proof-Gaussian.tex:8-16`, line 15 prints $\underline{\sigma}_{k,j}^2 \le \sigma_{k,j}^2 \le \underline{\sigma}_{k,j}^2$ where the upper bound is $\overline{\sigma}_{k,j}^2$, lines 8–10 write $n_0$ for $N_0$, and line 12 uses $\epsilon_0 = \log(4KJ/\delta)$ matching `906Gaussian.tex:87`.
