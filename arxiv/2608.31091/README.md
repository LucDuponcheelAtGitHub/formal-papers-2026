# Minimax Bounds for Watermarked and Masked Recursive Discrete Distribution Estimation (`arXiv:2608.31091v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Minimax bounds for watermarked and masked recursive discrete distribution estimation* by Millen Kanabar and Michael Gastpar (`arXiv:2608.31091v1`), carried out strictly inside `namespace Papers.arxiv_2608_31091` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `watermarking_arxiv.tex` (`arXiv:2608.31091v1`). Every discrepancy listed below is backed by a compiling Lean 4 counterexample on genuine simplex distributions and sampling kernels in `Papers/arxiv_2608_31091/` together with the corresponding amended statement.

### 1. Claim 1 (Binary Erasure Channel $\chi^2$-divergence)

- **Source location**: Section 4.1 (`watermarking_arxiv.tex`, lines 279–281, Claim 1).
- **Note**: The source states that for $Q_0, Q_1$ arising from a binary erasure channel $\mathrm{BEC}(\epsilon)$, $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = \frac{1 - \epsilon}{\alpha}$. Evaluating the $\chi^2$-divergence explicitly over $\{0, 1, \mathrm{e}\}$ gives
  $$1 + \chi^2(Q_1 \Vert \bar{Q}_\alpha) = 0 + \frac{(1 - \epsilon)^2}{\alpha (1 - \epsilon)} + \frac{\epsilon^2}{\epsilon} = \frac{1 - \epsilon}{\alpha} + \epsilon,$$
  so $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = \frac{(1 - \epsilon)(1 - \alpha)}{\alpha}$.
- **Lean counterexample**: `Papers.arxiv_2608_31091.bec_claim_counterexample` in [Discussion.lean](Papers/arxiv_2608_31091/Discussion.lean) evaluates at $\alpha = 1/2$, $\epsilon = 1/2$, where $\chi^2(Q_1 \Vert \bar{Q}_\alpha) = 1/2 \neq 1 = (1 - \epsilon)/\alpha$.
- **Formalized statement**: `Papers.arxiv_2608_31091.bec_chiSqSimplex_eq` in [Discussion.lean](Papers/arxiv_2608_31091/Discussion.lean).

### 2. Proof of Theorem 2: Unprojected Simplex Containment (Eq. (8))

- **Source location**: Section 3.1 (`watermarking_arxiv.tex`, lines 222–228, Eq. (8)) and Appendix B.2 (lines 444–445).
- **Note**: Line 228 explains that the right-hand sample-size upper bound $n_t \le \frac{1}{\alpha_t}\sum_{i=0}^t n_i \alpha_i^2$ in Eq. (8) ensures that the recursive linear combination lies in the probability simplex $\Delta_k$ with probability $1$. However, even when both inequalities of Eq. (8) hold strictly, the inverse-variance linear combination of $\hat{P}_{t-1}^{(\mathrm{w})}$ with the stage-$t$ debiased intermediate estimate can take strictly negative coordinates (both on the high-concentration event $E_t$ using realized weights $S_N$, and on the fallback event $E_t^c$ using weights $d_t/3$ or $d_t$).
- **Lean counterexample**: `Papers.arxiv_2608_31091.watermark_eq8_unprojected_simplex_counterexample` in [WatermarkErrata.lean](Papers/arxiv_2608_31091/WatermarkErrata.lean) exhibits $k = 2$, $k_W = 2$, $n_0 = 9$, $n_1 = 100$, $\alpha_0 = 1$, $\alpha_1 = 1/10$, $Q_0 = (9/10, 1/10)$, $Q_1 = (1/10, 9/10)$ satisfying both Eq. (8) inequalities at stage $t = 1$, yet producing negative coordinate $0$ (equal to $-8/17$ on $W_1 \equiv 1 \in E_1$, and strictly negative on $W_1 \equiv 0 \in E_1^c$) on $X_0 \equiv 0$, $X_1 \equiv 1$.
- **Amended construction & theorem**: `watermarkDetEst` in [WatermarkEstimator.lean](Papers/arxiv_2608_31091/WatermarkEstimator.lean) projects each recursive combine onto $\Delta_k$ via the 1-Lipschitz Euclidean simplex projection `simplexProj` (`LinearEstimators.lean`), preserving the $\ell_2^2$ distance inequality `l2Sq_simplexProj_le`. Theorem 2 holds both under the left-hand condition alone (`watermark_minimaxRisk_upper_bound_of_lower`) and under both Eq. (8) conditions (`watermark_minimaxRisk_upper_bound`) in [WatermarkUpperBound.lean](Papers/arxiv_2608_31091/WatermarkUpperBound.lean).

### 3. Proof of Theorem 2: Pre-Release Estimator Bias and Correlation

- **Source location**: Appendix B.2 (`watermarking_arxiv.tex`, lines 434–445).
- **Note**: Line 444 states that the pre-release estimator $\hat{P}_{t,\mathrm{pre}}$ defined at lines 435–439 (switching between $\hat{P}_{t,\mathrm{int}}$ on $E_t = \{S_N > d_t/2\}$ and $\hat{p}_{t,\mathrm{int}}(X_t^{n_t})$ on $E_t^c$) is unbiased and component-wise uncorrelated with $\hat{P}_{t-1}^{(\mathrm{w})}$, citing Lemma 5 and Lemma 6 unconditionally. On the fallback event $W_t \in E_t^c$, however, the marginal sample distribution conditioned on $W_t$ mixes $p$ with effective rate $\frac{1}{n_t}\sum_r \tilde{\alpha}_{t, W_t[r]} \neq \alpha_t$, so $\hat{p}_{t,\mathrm{int}}(X_t^{n_t})$ (which debiases using $1 - \alpha_t$) is biased toward $\hat{P}_{t-1}^{(\mathrm{w})}$; consequently $\hat{P}_{t,\mathrm{pre}}$ has nonzero conditional bias for every prior realization $X_0$ and strictly positive covariance with $\hat{P}_{t-1}^{(\mathrm{w})}$.
- **Lean counterexample**: `Papers.arxiv_2608_31091.watermark_pre_release_biased_and_correlated_counterexample` in [WatermarkErrata.lean](Papers/arxiv_2608_31091/WatermarkErrata.lean) verifies on $p = (3/4, 1/4)$ under the stage-1 parameters above that $\mathrm{Cov}(\hat{P}_{1,\mathrm{pre}}[0], \hat{P}_0[0]) > 0$, $\mathbb{E}[\hat{P}_{1,\mathrm{pre}}[0] \mid X_0] \neq p[0]$ for every $X_0$, and $\mathbb{E}[\hat{P}_{1,\mathrm{pre}}[0] \mid X_0 \equiv 0, W_1 \in E_1^c] > p[0]$.
- **Amended proof**: [WatermarkEstimator.lean](Papers/arxiv_2608_31091/WatermarkEstimator.lean) and [WatermarkUpperBound.lean](Papers/arxiv_2608_31091/WatermarkUpperBound.lean) condition directly on the watermark realization $W_t$ via posterior disintegration (`integral_watermarkBatchMeasure_eq_pi`), combine `prev` with `watermarkIntVec` using conditional weights $(D_{t-1}/3, S_N)$ inside `watermarkDetEst_succ_cond_mse_le`, and close the stage recursion using the exact Laplace expectation bound `integral_inv_add_three_mul_le`.

### 4. Proof of Theorem 3: Unprojected Pre-Release Estimator

- **Source location**: Appendix B.3 (`watermarking_arxiv.tex`, lines 467–470).
- **Note**: Appendix B.3 defines $\hat{P}_t^{(\mathrm{pre})}$ as an unprojected inverse-variance linear combination of $\hat{P}_{t-1}^{(\mathrm{pre})}$ and the debiased estimator $\hat{P}_{t,\mathrm{int}}$ so that the subsequent masking step can sample $S_t \sim \hat{P}_t^{(\mathrm{pre})}$. Even on $B_0 = 0$, this unprojected linear combination can take strictly negative coordinates outside $\Delta_k$, so sampling $S_t \sim \hat{P}_t^{(\mathrm{pre})}$ is not everywhere well-defined without projection onto $\Delta_k$. (In the surrounding algebraic display of Appendix B.3, note also the minor indexing/arithmetic slips: line 469 prints $1 - (1 - \alpha_i^2)\eta_{i-1}^2[x]$ rather than $1 - (1 - \alpha_i)^2\eta_{i-1}^2[x]$ from line 465, line 479 writes $1 - (1 - \alpha_i)^2\eta_{i-1}^2[x] = 2\alpha_i$ where the exact value at $\eta_{i-1}^2[x] = 1$ is $2\alpha_i - \alpha_i^2 \le 2\alpha_i$, and line 485 indexes the stage-$i$ summand by $u_i$ rather than $u_{i-1}$ / $B_{i-1}$ as in Eq. (10).)
- **Lean counterexample**: `Papers.arxiv_2608_31091.unprojected_masking_pre_release_counterexample` in [MaskingErrata.lean](Papers/arxiv_2608_31091/MaskingErrata.lean) exhibits $k = 2$, $n_0 = 1$, $n_1 = 10$, $\alpha_1 = 1/2$, $X_0 = (0)$, $X_1 = (1, \dots, 1)$, where both unsharpened and sharpened inverse-variance linear combinations yield negative coordinate $0$ ($-3/7$ and $-7/13$, respectively).
- **Amended construction & theorem**: `maskingPreEst` in [MaskingEstimator.lean](Papers/arxiv_2608_31091/MaskingEstimator.lean) projects onto $\Delta_k$ via `simplexProj` and `maskingEst` samples $S_t$ from the unbiased stage-0 empirical distribution `empiricalDist hn0 (stage0X i h)` via the measurable inverse-CDF sampler `sampleFromSimplex`, establishing Theorem 3 in `maskingEst_integral_l2Sq_le` and `masking_minimaxRisk_upper_bound` ([MaskingUpperBound.lean](Papers/arxiv_2608_31091/MaskingUpperBound.lean)).

### 5. Section 4.2 Expected Masking Denominator (Eq. (12))

- **Source location**: Section 4.2.2 (`watermarking_arxiv.tex`, lines 306–310, Eq. (12)).
- **Note**: For a masking process $B_t \sim \mathrm{Ber}(b_t)$ with $b_i = \sigma_i^2$, Eq. (12) writes
  $$\mathbb{E}\!\left[n_0 + \sum_{i=1}^t \bigl(n_i\alpha_i^2(1 - B_{i-1}) + n_i\alpha_i B_{i-1}\bigr)\right] = \sum_{i=0}^t n_i\alpha_i^2 + \sum_{i=1}^t n_i\alpha_i \sigma_i^2.$$
  Expanding $n_i\alpha_i^2(1 - b_{i-1}) + n_i\alpha_i b_{i-1}$ instead gives $n_i\alpha_i^2 + n_i\alpha_i(1 - \alpha_i)b_{i-1}$ with $b_{i-1} = \sigma_{i-1}^2$ (and $n_0$ rather than $n_0\alpha_0^2$ when $\alpha_0 \neq 1$), so the coefficient of the second sum carries an extra factor $(1 - \alpha_i)$ and index shift $i - 1$.
- **Lean counterexample**: `Papers.arxiv_2608_31091.section42_eq12_counterexample` in [MaskingErrata.lean](Papers/arxiv_2608_31091/MaskingErrata.lean) evaluates at $k = 2$, $n_0 = n_1 = 2$, $\alpha_0 = 1$, $\alpha_1 = 1/2$, $t = 1$ under the self-consistent Bernoulli product process satisfying $b_i = \sigma_i^2$ for all $i$: the true expectation is $21/8$, whereas Eq. (12)'s right-hand side equals $323/120 \neq 21/8$.
- **Amended identity**: `Papers.arxiv_2608_31091.section42_expected_denominator_eq` in [MaskingErrata.lean](Papers/arxiv_2608_31091/MaskingErrata.lean).

## Source & Attribution

- **Title**: *Minimax bounds for watermarked and masked recursive discrete distribution estimation*
- **Author(s)**: Millen Kanabar, Michael Gastpar
- **Copyright**: Copyright © 2026 Millen Kanabar, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.31091 (`arXiv:2608.31091v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical results in `watermarking_arxiv.tex` (`arXiv:2608.31091v1`)—Definitions 1–2, Theorems 1–3, Proposition 1, Claims 1–2, Lemmas 4–6, and the Section 4.2 formal variance and deviation bounds—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

Mathematical constructions and bounds are stated on canonical `ProbabilityTheory.IsProbDist` simplices (`Simplex k`), `ProbabilityTheory.Kernel` recursive joint sampling kernels (`unassistedKernel`, `watermarkKernel`, `oracleKernel`), `InformationTheory.chiSqDiv` / `InformationTheory.klDiv`, and `ProbabilityTheory.minimaxRisk`. Every main theorem is paired with a concrete intended-domain non-vacuity witness (`exists_nontrivial_watermarkKernel_witness`, `exists_watermark_minimaxRisk_lower_bound_witness`, `exists_watermark_upper_bound_witness`, `exists_masking_upper_bound_witness`).

Minor domain conventions and totalization guards made explicit in the Lean statements:

- `watermarkStage0Measure` uses the deterministic stage-0 sentinel `W_0 ≡ 0` (analogous to the paper's constant stage-0 sentinel convention, as stage-0 estimation depends only on $X_0^{n_0}$), and Theorems 1–2 use constant $(Q_0, Q_1)$ matching Eqs. (6)–(8) (`watermarking_arxiv.tex`, lines 161 and 208–226);
- Theorems 1–3 state explicitly the paper's implicit domain and totalization hypotheses: `2 ≤ k` in Theorem 1 (nontrivial Paninski coordinate pairs), `(α 0 : ℝ) = 1` in Theorems 1–2 (pure real stage-0 sampling $X_0^{n_0} \sim p^{n_0}$), `0 < n 0` in Theorems 2–3 (guarding division by zero), and `∀ w, 0 < (watermarkMarginal (α i) Q₀ Q₁).1 w` whenever `0 < (α i : ℝ)` in Theorem 2 (guarding the denominator $\min_w \bar{Q}_{\alpha_t}[w]$ in Eq. (8)).

Five statement and proof discrepancies identified in `arXiv:2608.31091v1`—in Claim 1 (BEC), two steps in the proof of Theorem 2 (unprojected simplex containment and conditional unbiasedness/uncorrelatedness of the fallback estimator defined at lines 435–439), the unprojected pre-release recursion in Appendix B.3 for Theorem 3, and Eq. (12) in Section 4.2—are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`. In particular:

- `watermarkDetEst` uses Euclidean simplex projection (`simplexProj`) onto `Simplex k` and conditions directly on watermark realizations $W_t$, establishing Theorem 2 both under only the left-hand sample-size condition of Eq. (8) (`watermark_minimaxRisk_upper_bound_of_lower`) and under the full two-sided Eq. (8) conditions (`watermark_minimaxRisk_upper_bound`);
- `maskingPreEst` applies `simplexProj` onto `Simplex k` to keep intermediate iterates in $\Delta_k$ while preserving the $\ell_2^2$ risk recursion via the 1-Lipschitz / Pythagorean property `l2Sq_simplexProj_le`, and `maskingEst` draws masking spikes $S_t$ from the unbiased stage-0 empirical distribution `empiricalDist hn0 (stage0X i h)`.

## Module Map

| Module | Source section / labels (`arXiv:2608.31091v1`) | Key Lean declarations (`Papers.arxiv_2608_31091`) |
|:--- |:--- |:--- |
| [Setup.lean](Papers/arxiv_2608_31091/Setup.lean) | Section 2, Defs. 1–2 (`def:minimax-loss`, `def:error-term-lb`, Eqs. (1)–(5)), Eq. (17) | `Simplex`, `l2Sq`, `l2Loss`, `watermarkMarginal`, `tildeAlpha`, `chiSqSimplex`, `unassistedKernel`, `watermarkKernel`, `oracleKernel`, `unassistedMinimaxRisk`, `watermarkMinimaxRisk`, `oracleMinimaxRisk`, `memTermG`, `memTermH`, `watermarkMemTermG`, `watermarkMemTermH`, `exists_nontrivial_watermarkKernel_witness` |
| [Discussion.lean](Papers/arxiv_2608_31091/Discussion.lean) | Section 4.1 (Prop. 1 Eq. (11), Claim 1 BEC, Claim 2 BSC), Section 4.2 (Eq. (13)) | `minRatioQ0Q1`, `one_add_chiSq_watermarkMarginal_le`, `chiSq_watermarkMarginal_le_of_minRatio`, `mul_one_add_chiSq_watermarkMarginal_le_one`, `becDist₀`, `becDist₁`, `bec_chiSqSimplex_eq`, `bec_claim_counterexample`, `bscDist₀`, `bscDist₁`, `bsc_chiSqSimplex_eq`, `bsc_chiSqSimplex_le`, `unassisted_memTermG_le_chebyshev`, `masked_coord_empirical_variance_eq` |
| [LinearEstimators.lean](Papers/arxiv_2608_31091/LinearEstimators.lean) | Appendix B.1 (`lem:upper-bound-uncombined`, `lem:linear-combinations`), simplex projection | `indicatorVec`, `empiricalDist`, `intermediateEst`, `lemma_upper_bound_uncombined`, `lemma_upper_bound_uncombined_le`, `linearCombine`, `lemma_linear_combinations`, `l2Sq_convexCombine_integral_le`, `l2Sq_inverseVarCombine_integral_le`, `simplexProj`, `l2Sq_simplexProj_le`, `l2Sq_simplexProj_sub_simplexProj_le` |
| [LowerBound.lean](Papers/arxiv_2608_31091/LowerBound.lean) | Theorem 1 (`thm:watermark-lb`, Eq. (6)), Lemma 4 (`lem:lower-bound-partial`), Appendix A.1 | `paninskiDist`, `paninskiCoordLoss`, `chiSqSimplex_paninski_eq`, `paninski_assouad_lower_bound`, `lemma_lower_bound_partial`, `unassistedMinimaxRisk_lower_bound_partial`, `klDiv_watermarkPosteriorX_le_sharp`, `klDiv_watermarkSingleSample_paninski_le`, `klDiv_watermarkBatchMeasure_paninski_le`, `klDiv_watermarkKernel_paninski_le`, `watermark_minimaxRisk_lower_bound`, `exists_watermark_minimaxRisk_lower_bound_witness` |
| [WatermarkEstimator.lean](Papers/arxiv_2608_31091/WatermarkEstimator.lean) | Appendix B.2 recursive watermark estimator & conditional MSE recursion | `watermarkStageWeight`, `watermarkCumWeight`, `watermarkIntVec`, `watermarkDetEst`, `integral_watermarkBatchMeasure_eq_pi`, `integral_watermarkIntVec_apply`, `integral_l2Sq_watermarkIntVec_le`, `watermarkDetEst_succ_cond_mse_le` |
| [WatermarkUpperBound.lean](Papers/arxiv_2608_31091/WatermarkUpperBound.lean) | Theorem 2 (`thm:watermark-ub`, Eqs. (7)–(8)), Appendix B.2 Laplace concentration | `supportSimplex_nonempty`, `integral_inv_add_three_mul_le`, `watermarkStageWeight_ge_eight_log_two_mul_sup`, `watermark_minimaxRisk_upper_bound_of_lower`, `watermark_minimaxRisk_upper_bound` |
| [WatermarkErrata.lean](Papers/arxiv_2608_31091/WatermarkErrata.lean) | Theorem 2 witness & Eq. (8) / lines 435–445 counterexamples | `exists_watermark_upper_bound_witness`, `watermark_eq8_unprojected_simplex_counterexample`, `watermark_pre_release_biased_and_correlated_counterexample` |
| [MaskingEstimator.lean](Papers/arxiv_2608_31091/MaskingEstimator.lean) | Section 3.2, Eq. (10), Appendix B.3 inverse-CDF sampler & masked recursion | `maskingDenom`, `maskingSigmaSq`, `simplexCum`, `sampleFromSimplex`, `uniform01`, `map_sampleFromSimplex_uniform01`, `maskingAuxType`, `uniform01Pi`, `maskingAuxMeasure`, `stage0X`, `maskingStepWeight`, `maskingWeightSum`, `maskingPreEst`, `maskingEst`, `measurable_maskingPreEst`, `measurable_maskingEst` |
| [MaskingUpperBound.lean](Papers/arxiv_2608_31091/MaskingUpperBound.lean) | Theorem 3 (`thm:masking estimator`), Eqs. (9)–(10), Appendix B.3 | `maskingEst_integral_l2Sq_le`, `masking_minimaxRisk_upper_bound`, `masking_unassistedMinimaxRisk_le` |
| [MaskingErrata.lean](Papers/arxiv_2608_31091/MaskingErrata.lean) | Theorem 3 witness, Appendix B.3 & Section 4.2 Eq. (12) counterexamples | `unprojected_masking_pre_release_counterexample`, `section42_expected_denominator_eq`, `exists_masking_upper_bound_witness`, `section42_eq12_counterexample` |
