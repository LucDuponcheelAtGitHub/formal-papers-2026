# Limiting Moments of Sample Covariance Matrices from Large Fold Tensor Vectors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wangjun Yuan, *Limiting moments of sample covariance matrices from large fold tensor vectors* (`arXiv:2610.33687v1`).

## Source & Attribution

- **Title**: *Limiting moments of sample covariance matrices from large fold tensor vectors*
- **Author(s)**: Wangjun Yuan
- **Copyright**: Copyright © 2026 Wangjun Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.33687 (`arXiv:2610.33687v1`); arXiv math.PR (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in `arXiv:2610.33687v1` are mathematically sound and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

All definitions, assumptions, intermediate lemmas, propositions, theorems, corollaries, and mathematical remarks of `arXiv:2610.33687v1` are formalized inside `namespace Papers.arxiv_2610_33687` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture hypotheses.

Specifically, the formalization covers:
- **Tensor sample covariance model & standing assumptions** (Section 1): $k$-fold Kronecker tensor vectors $Y_\alpha = y_\alpha^{(1)} \otimes \cdots \otimes y_\alpha^{(k)}$, unnormalized and normalized sample covariance matrices $M_{n,k,m} = \sum_{\alpha=1}^m \tau_\alpha Y_\alpha Y_\alpha^*$ and $\widetilde{M}_{n,k,m} = n^{-k} M_{n,k,m}$, empirical and expected spectral distributions, largest eigenvalue $\lambda_{\max}(\widetilde{M}_{n,k,m})$, admissible base-entry assumptions (`IsAdmissibleBaseEntry`), unit-difference and full off-diagonal mixed-moment assumptions (`IsUnitDiffMixedMomentZero`, `IsOffDiagMixedMomentZero`) together with their implication and strict separation, asymptotic dimension ratio $m(n)/n^{k(n)} \to c \in (0,\infty)$ (`IsAsymptoticTensorRegime`), convergent weight moments (`IsConvergentWeightSeq`), and the partition-sum polynomial $H_n(d)$ (`normMomentSum`, `normMomentPoly`).
- **Moment-graph combinatorics** (Section 2): decomposition of $[m]^p$ into $s$-sequences and canonical sequence embeddings, directed $\Delta(p;\alpha)$ edge multiplicities, $i$-vertex splitting and partition-gluing operations and their mutual inversion, balanced and unbalanced graph classes $\Delta^{(1)}(p;\alpha)$ and $\Delta^{(2)}(p;\alpha)$, simplified bipartite graphs $g^{\mathrm{simp}}(i,\alpha)$, leading-order tree graphs $\Delta_0^{(1)}(p;\alpha)$, uniqueness of the leading tree sequence $i_0 \in \mathcal{C}_{p+1-s,p}$, non-crossing characterization of $\mathcal{C}_{s,p}^{(1)}$, Narayana and Catalan enumerations, edge-imbalance dichotomy $|e_u(a,b) - e_d(a,b)| = 1$, and the partition-gluing bijection onto balanced canonical sequences.
- **Exact moment calculation & norm-moment polynomials** (Section 3): closed-walk moment evaluation $E(i,\alpha)$ under both unit-difference and full off-diagonal mixed-moment vanishing, interior consecutive-block existence and block-deletion recursion for $S_n(\alpha)$, exact non-crossing product formula $S_n(\alpha) = n^{1-s} \prod_{a=1}^s H_n(\deg_a(\alpha))$, identification $H_n(d) = \mathbb{E}[\|y\|^{2d}]$, monicity and degree $d$ of $H_n(d)$, exponential generating function degree recurrence, vertex-sum bounds $r + s \le p + 1$ (and $r + s \le p$ for crossing sequences), crossing single-factor bound $|S_n(\alpha)| \le C_p n^{p-s}$, and the exact decomposition of $n^{-k}\mathbb{E}[\mathrm{Tr}\,M_{n,k,m}^p]$ with crossing remainder $R_{n,k,m}^{(p)}$.
- **Asymptotic moment expansion & variance bound** (Sections 4–5): injective weight collision bounds, quantitative relative-error expansion (`exists_isBigO_integral_re_trace_tensorSampleCov_pow`), Main Theorem 1 (`tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm` and `(1 + o(1))` / `~` forms), joined bipartite moment-graph connectivity and vertex bound $r + s - 1 \le 2p$, Main Theorem 2 variance bound $\mathrm{Var}(n^{-k}\mathrm{Tr}\,M_{n,k,m}^p) \le C_p^k n^{(2p-1)k}$ (`exists_variance_trace_tensorSampleCov_pow_le`), variance summability for $\widetilde{M}_{n,k,m}$, and simultaneous almost sure centering and asymptotic moment formulas across all fixed orders $p \ge 1$ (`Corollary 6.1`).
- **Spectral regimes & concrete probability models** (Section 6):
  - *Unit modulus ($|\xi_1| = 1$ a.s., equivalently $m_4 = 1$)*: limiting non-crossing moments and Carleman weak convergence of expected and empirical spectral distributions without restrictions on the growth of $k(n)$, plus identification with the scaled Marchenko–Pastur distribution when $\tau_\alpha \equiv 1$.
  - *Sublinear fold growth ($k(n)/n \to 0$)*: $O(n^{-2})$ expansions for $H_n(d)/n^d$ and $\log(H_n(d)/n^d)$, limiting non-crossing moments, and Carleman weak convergence of expected and empirical spectral distributions.
  - *Linear fold growth ($k(n)/n = O(1)$ and $k(n)/n \to d$)*: $o(1)$ approximation and convergence to the fourth-moment exponentially deformed non-crossing moments, reducing at $d = 0$ to the sublinear limit.
  - *Superlinear fold growth ($m_4 > 1$ and $k(n)/n \to \infty$)*: singleton ($s = 1$) moment dominance, exponential $(k/n)$ and $n^{a-1}$ expansions and super-polynomial moment growth when $k(n)/n^a \to 1$ ($a > 1$), positive-semidefinite trace-ratio monotonicity, quadratic lower bound $\liminf \lambda_{\max}(\widetilde{M}_{n,k,m}) / (1 + (m_4 - 1)/n)^k \ge m_2^{(\tau)} / m_1^{(\tau)}$ a.s., and higher-order trace-ratio divergence $(n/k)\log\lambda_{\max}(\widetilde{M}_{n,k,m}) \to +\infty$ a.s.
  - *Concrete realizations*: infinite-product probability spaces (`Measure.infinitePi`), continuous and discrete complex entry laws, non-constant Carleman weight sequences, and explicit quadratic, linear, and logarithmic fold schedules jointly inhabiting every theorem's hypotheses.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2610_33687.lean` | Umbrella module re-exporting all formalization modules |
| `Papers/arxiv_2610_33687/Defs.lean` | Tensor sample covariance matrices, spectral measures, largest eigenvalue, standing assumptions, $H_n(d)$, and moment-graph definitions |
| `Papers/arxiv_2610_33687/MomentGraphReduction.lean` | Canonical sequence factorization, moment-graph invariance, $i$-vertex splitting/gluing recovery, vertex bounds, and consecutive-block deletion |
| `Papers/arxiv_2610_33687/GraphCombinatorics.lean` | Non-crossing sequence characterization of $\mathcal{C}_{s,p}^{(1)}$, unique leading tree $i_0$, edge-imbalance dichotomy, gluing bijection, and Narayana/Catalan counts |
| `Papers/arxiv_2610_33687/NormMoments.lean` | Norm-moment polynomial $H_n(d) = \mathbb{E}[\|y\|^{2d}]$, monicity/degree, EGF recurrence, $m_4 = 1 \iff |\xi_1| = 1$ a.s., and $O(n^{-2})$ expansions |
| `Papers/arxiv_2610_33687/ExactMoments.lean` | Non-crossing walk expectations, block-deletion recursion, exact non-crossing $S_n(\alpha)$ formula, crossing bounds, and exact raw-moment decomposition |
| `Papers/arxiv_2610_33687/MainTermAsymptotics.lean` | Weight collision bounds, main-term positivity/scaling, Carleman series bounds, regime limits of normalized main terms, and PSD trace-ratio monotonicity |
| `Papers/arxiv_2610_33687/Variance.lean` | Joined bipartite moment graphs, Main Theorem 2 variance bound, variance summability, and simultaneous almost sure centering |
| `Papers/arxiv_2610_33687/AsymptoticMoments.lean` | First-moment limit, quantitative relative-error moment theorem, Main Theorem 1, and Corollary 6.1 normalized expectation and a.s. asymptotics |
| `Papers/arxiv_2610_33687/LimitingSpectrum.lean` | Unit-modulus, sublinear ($k/n \to 0$), and linear ($k/n = O(1)$, $k/n \to d$) moment limits, Carleman ESD weak convergence, and Marchenko–Pastur specialization |
| `Papers/arxiv_2610_33687/SuperlinearGrowth.lean` | Superlinear ($m_4 > 1$, $k/n \to \infty$) moment growth, polynomial fold blow-up, and $\lambda_{\max}(\widetilde{M}_{n,k,m})$ lower bounds and logarithmic divergence |
| `Papers/arxiv_2610_33687/IntendedDomainModels.lean` | Infinite-product probability models, concrete complex entry laws, non-constant weights, and dimension schedules inhabiting all regimes |

## TeX-to-Lean Correspondence

| Paper Item (`Limiting_moments_20261024_arXiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2610_33687.*`) |
| :--- | :--- |
| Eq. (1.1) ($M_{n,k,m}$, $\widetilde{M}_{n,k,m}$) | `tensorFoldVec`, `scaledTensorFoldVec`, `tensorSampleCov`, `normalizedTensorSampleCov` |
| Assumption 1 | `IsAdmissibleBaseEntry`, `IsIIDBaseCopyFamily`, `absMoment_zero` |
| Assumption 2 | `IsUnitDiffMixedMomentZero` |
| Assumption 2$'$ & Remark 1.1 | `IsOffDiagMixedMomentZero`, `IsOffDiagMixedMomentZero.isUnitDiffMixedMomentZero`, `not_isOffDiagMixedMomentZero_fourPhaseEntry` |
| Assumption 3 | `IsAsymptoticTensorRegime` |
| Eq. (1.2) & Remark 1.2 (Eq. (1.5)) | `normMomentSum`, `normMomentPoly`, `normMomentSum_rec`, `normMomentSum_zero`, `normMomentSum_one` |
| Theorem 1 (Eqs. (1.3)–(1.4)) | `IsConvergentWeightSeq`, `tendsto_integral_re_trace_tensorSampleCov_pow_div_mainTerm`, `isEquivalent_integral_re_trace_tensorSampleCov_pow`, `exists_isLittleO_integral_re_trace_tensorSampleCov_pow`, `exists_isLittleO_integral_trace_tensorSampleCov_pow` |
| Theorem 2 (Eq. (1.6)) | `exists_variance_trace_tensorSampleCov_pow_le`, `exists_variance_trace_normalizedTensorSampleCov_pow_le` |
| Eq. (1.7) | `integral_re_trace_normalizedTensorSampleCov_eq_sum`, `tendsto_integral_re_trace_normalizedTensorSampleCov_and_pos` |
| Section 2.1 definitions & Remarks 2.1–2.2 (splitting/gluing inversion) | `sSeqFinset`, `seqDeg`, `downEdgeMult`, `upEdgeMult`, `MomentGraphEquiv`, `splitIVertexSeq`, `glueIVerticesByPartition`, `exists_glueIVerticesByPartition_splitIVertexSeq_val_eq`, `splitIVertexSeq_glueIVerticesByPartition_val_eq` |
| Remark 2.3 & Remark 2.6 | `IsBalancedMomentGraph.glueIVerticesByPartition`, `isBalancedMomentGraph_splitIVertexSeq_iff`, `connected_simplifiedGraph`, `sum_reducedEdgeMult_eq` |
| Lemma 2.7 | `subsingleton_leadingTree_of_mem_canonicalSeqFinset`, `card_leadingCanonicalSeqFinset_eq_real`, `sum_card_leadingCanonicalSeqFinset_eq_catalan` |
| Definition 2.8 & Lemma 2.9 | `IsCrossingSeq`, `IsNoncrossingSeq`, `mem_leadingCanonicalSeqFinset_iff_isNoncrossingSeq` |
| Lemma 2.10 | `dichotomy_of_isNoncrossingSeq`, `dichotomy_of_mem_leadingCanonicalSeqFinset` |
| Lemma 2.11 | `uniqueLeadingTreeSeq`, `gluingPartitionEquivBalancedSeq`, `filter_isBalancedMomentGraph_eq_empty_of_gt` |
| Lemma 3.1 & Remark 3.2 (Assumption 2$'$) | `walkEntryMoment_of_mem_leadingCanonicalSeqFinset`, `walkEntryMoment_of_isOffDiagMixedMomentZero` |
| Proposition 3.3 | `exists_consecutive_block_of_mem_leadingCanonicalSeqFinset`, `deleteBlock_mem_leadingCanonicalSeqFinset`, `singleFactorMoment_deleteBlockCanonicalSeq`, `singleFactorMoment_eq_integral_div_mul_deleteBlock` |
| Corollary 3.4 | `singleFactorMoment_eq_of_mem_leadingCanonicalSeqFinset`, `singleFactorMoment_eq_prod_integral_of_mem_leadingCanonicalSeqFinset` |
| Lemma 3.5 | `normMomentSum_eq_integral_sum_norm_sq_pow`, `integral_sum_norm_sq_pow_eq_normMomentSum`, `monic_normMomentPoly`, `degree_normMomentPoly`, `normMomentSum_rec` |
| Lemma 3.6 | `vertex_sum_le_succ_of_isBalancedMomentGraph`, `isBalancedMomentGraph_and_vertex_sum_eq_iff_isLeadingTreeMomentGraph`, `vertex_sum_le_of_isUnbalancedMomentGraph` |
| Corollary 3.7 & Remark 3.8 (Assumption 2$'$) | `vertex_sum_le_succ_of_walkEntryMoment_ne_zero`, `isLeadingTreeMomentGraph_of_walkEntryMoment_ne_zero_of_vertex_sum_eq`, `vertex_sum_le_of_isCrossingSeq_of_walkEntryMoment_ne_zero`, `isBalancedMomentGraph_of_isOffDiagMixedMomentZero_of_ne_zero` |
| Corollary 3.9 | `crossingMomentBoundConst`, `norm_singleFactorMoment_le_crossingMomentBoundConst`, `exists_norm_singleFactorMoment_le_of_isCrossingSeq` |
| Theorem 3.10 | `integral_trace_tensorSampleCov_pow_eq_leading_add_remainder`, `integral_re_trace_tensorSampleCov_pow_eq_leading_add_remainder`, `norm_crossingMomentRemainder_le_pow`, `exists_norm_crossingMomentRemainder_le` |
| Theorem 4.1 | `isBigO_integral_re_trace_tensorSampleCov_pow_div_mainTerm_sub_one`, `exists_isBigO_integral_re_trace_tensorSampleCov_pow`, `exists_isBigO_integral_trace_tensorSampleCov_pow` |
| Corollary 6.1 | `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_mainTerm`, `exists_isLittleO_integral_re_trace_normalizedTensorSampleCov_pow`, `exists_isLittleO_integral_trace_normalizedTensorSampleCov_pow`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_mainTerm`, `ae_forall_exists_isLittleO_re_trace_normalizedTensorSampleCov_pow`, `ae_forall_exists_isLittleO_trace_normalizedTensorSampleCov_pow` |
| Proposition 6.2 | `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_ae_norm_eq_one`, `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_absMoment_four_eq_one`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_absMoment_four_eq_one` |
| Corollary 6.3 & Marchenko–Pastur remark | `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_ae_norm_eq_one`, `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_absMoment_four_eq_one`, `tendsto_tensorESD_map_marchenkoPastur_of_ae_norm_eq_one` |
| Proposition 6.6 | `isBigO_normMomentSum_div_pow_sub`, `isBigO_log_normMomentSum_div_pow_sub`, `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero` |
| Corollary 6.7 | `existsUnique_limitingMeasure_and_tendsto_tensorESD_of_tendsto_div_zero` |
| Proposition 6.9 & $d = 0$ remark | `deformedNoncrossingMoment`, `deformedNoncrossingMoment_zero_right`, `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_sub_exp_of_isBigO`, `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div`, `tendsto_deformedNoncrossingMoment_integral_of_tendsto_div`, `ae_forall_tendsto_deformedNoncrossingMoment_of_tendsto_div`, `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_of_tendsto_div_zero_of_linear` |
| Proposition 6.12 | `tendsto_integral_re_trace_normalizedTensorSampleCov_pow_div_dominant`, `ae_forall_tendsto_re_trace_normalizedTensorSampleCov_pow_div_dominant`, `exists_exp_expansion_integral_re_trace_normalizedTensorSampleCov_pow`, `ae_forall_exists_exp_expansion_re_trace_normalizedTensorSampleCov_pow`, `exists_exp_rpow_integral_re_trace_normalizedTensorSampleCov_pow`, `ae_forall_polynomial_growth_re_trace_normalizedTensorSampleCov_pow` |
| Corollary 6.13 & Remark | `ae_le_liminf_tensorMaxEigenvalue_div_one_add_pow`, `ae_tendsto_tensorMaxEigenvalue_div_one_add_pow_atTop`, `ae_forall_lt_eventually_le_div_mul_log_tensorMaxEigenvalue_quad`, `ae_le_liminf_div_mul_log_tensorMaxEigenvalue`, `ae_le_liminf_div_mul_log_tensorMaxEigenvalue_and_pos` |
| Section 6.4 PSD trace-ratio monotonicity remark | `div_re_trace_pow_le_div_re_trace_pow`, `div_re_trace_normalizedTensorSampleCov_pow_mono` |
| Corollary 6.15 | `ae_forall_le_liminf_tensorMaxEigenvalue_div_ratio_pow`, `ae_forall_tendsto_tensorMaxEigenvalue_div_ratio_pow_atTop`, `ae_tendsto_div_mul_log_tensorMaxEigenvalue_atTop` |
| Concrete intended-domain probability & weight models | `exists_jointModel_mainTheorems`, `exists_jointModel_unitModulus_offDiag_injectiveWeights`, `exists_jointModel_of_superlinear_growth`, `exists_jointModel_nonUnitModulus_superlinear`, `exists_unitModulus_quadFold_esd_convergence`, `exists_nonUnitModulus_sublinear_esd_convergence`, `exists_nonUnitModulus_linear_moment_convergence`, `exists_concrete_superlinear_moment_and_top_eigenvalue_blowup`, `exists_concrete_cor_quadratic_and_higher_order_top` |
