# Rank-One Fluctuations in Averaging-Learning Dynamics (`arXiv:2607.18690v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Rank-One Fluctuations in Averaging-Learning Dynamics* by Ionel Popescu
and Tushar Vaidya (`arXiv:2607.18690v1`).

## Source & Attribution

- **Title**: Rank-One Fluctuations in Averaging-Learning Dynamics
- **Authors**: Ionel Popescu and Tushar Vaidya
- **Copyright**: Copyright © 2026 Ionel Popescu, Tushar Vaidya (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2607.18690 (`arXiv:2607.18690v1`, manuscript `version5.tex`,
  submitted 2026-07-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: https://creativecommons.org/licenses/by/4.0/, full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind
  as set forth in Section 5 of the CC BY 4.0 Legal Code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2607_18690/`,
  `Papers/arxiv_2607_18690.lean`, and `README.md` constitute an AI-generated machine-checked
  formalization adapted from the source preprint `arXiv:2607.18690v1`, translating its informal
  mathematical definitions, statements, and proofs into Lean 4. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete, unconditional formalization of every compiled definition,
lemma, proposition, theorem, and quantitative remark in `arXiv:2607.18690v1`, proved in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero additional axioms or
unformalized sections.

The paper studies discrete-time endogenous averaging-learning dynamics on a finite population
indexed by a nonempty finite type `ι`:
$$X_t = A_t X_{t-1} + \mathcal{E}_t\bigl(\Delta_t X_{t-1} - X_{t-1} + \gamma_t\bigr) = B_t X_{t-1} + \mathcal{E}_t \gamma_t, \qquad B_t := A_t + \mathcal{E}_t(\Delta_t - I),$$
where $A_t$ is an averaging matrix, $\Delta_t$ is an endogenous learning-source matrix,
$\mathcal{E}_t$ is a deterministic learning-intensity matrix, and $\gamma_t$ is a random
perturbation vector:

1. **Oscillation and Dobrushin contraction**: Equivalence of oscillation with the disagreement
   norm on $H = \{x : \mathbf{1}^\top x = 0\}$, total-variation Dobrushin contraction
   $\mathrm{osc}(My) \le \delta(M)\,\mathrm{osc}(y)$ and submultiplicativity
   $\delta(MN) \le \delta(M)\delta(N)$ for constant-row-sum matrices, and exponential decay
   $D_{t,s+1} \le C e^{-c(t-s)}$ under uniform backward-product summability
   $A_* = \sup_{t \ge 1} \sum_{k=1}^t D_{t,k} < \infty$.
2. **Deterministic consensus and rank-one backward limits**: Asymptotic agreement when
   $D_{t,1} \to 0$, consensus convergence $X_t \to \lambda \mathbf{1}$ when either each $B_t$ is
   row-stochastic or $\sup_t \|B_t\|_\infty < \infty$ and $\sum_{t \ge 1} D_{t,1} < \infty$, and
   uniform exponential convergence $\|B_{t:s} - F_s\|_\infty \le C e^{-c(t-s)}$ to rank-one
   matrices $F_s = \mathbf{1}\nu_s$ satisfying $\nu_s \mathbf{1} = 1$, $F_s = F_{s+1} B_s$, and
   $\nu_s = \nu_{s+1} B_s$.
3. **Summable perturbations**: Exponentially weighted convolution bounds for $\mathrm{osc}(X_t)$,
   pointwise series and $L^p$ bounds, uniform $L^1$ disagreement control for identically
   distributed perturbations, almost-sure random consensus $X_t \to Z\mathbf{1}$ under a.s.
   summable perturbations, and $L^p$ consensus for every $1 \le p \le \infty$.
4. **Central limit theorem and rank-one fluctuations**: Under i.i.d. square-integrable
   perturbations with covariance matrix $\Sigma$, $\mathcal{E}_t \to \mathcal{E}_\infty$, and
   Cesàro convergence $t^{-1}\sum_{s=1}^t \nu_s^\top \nu_s \to \mathcal{C}$, both the finite-time
   rescaled covariance convergence $t^{-1}\Gamma_t \to \sigma^2 J$ (from the first proof) and the
   scalar-projection Lindeberg–Feller plus Slutsky argument for $Y_t = \nu_{t+1} X_t$ (from the
   second proof) establish
   $$\frac{X_t - \mathbb{E}[X_t]}{\sqrt{t}} \Longrightarrow N(0, \sigma^2 J), \qquad \sigma^2 = \mathrm{Tr}(\mathcal{C}\mathcal{E}_\infty \Sigma \mathcal{E}_\infty^\top), \qquad J = \mathbf{1}\mathbf{1}^\top,$$
   with limiting Gaussian measure supported on the one-dimensional agreement line
   $\mathbb{R}\mathbf{1}$.
5. **Pairwise Dobrushin geometry and two-agent benchmark**: Pairwise row distances
   $\Theta_{ij}(t,s)$, their variational formula, the dynamic agreement equivalence relation
   $\sim_s$ and its collapse to a single class under $A_* < \infty$, and an explicit two-agent
   (`Fin 2`) Rademacher model realizing $\delta(B_t) = 1/4$ and non-degenerate limiting variance
   $\sigma^2 = 1/32 > 0$.

## Section-to-Module Mapping

All paper declarations listed below live in `namespace Papers.arxiv_2607_18690`.

| Source section (`version5.tex`) | Lean module | Principal declarations |
|:--- |:--- |:--- |
| §1 Introduction (Eqs. (1.2)–(1.4)) & §2 Oscillation and Dobrushin contraction (Lemma 2.1, Eqs. (2.1)–(2.5)) | `Papers/arxiv_2607_18690/DobrushinContraction.lean` | `disagreementSubspace`, `vecMean`, `disagreementPart`, `rowTvDobrushin`, `spanSeminorm_mulVec_le_rowTvDobrushin_mul`, `rowTvDobrushin_eq_sSup_spanSeminorm`, `rowTvDobrushin_mul_le`, `learningSystemMatrix`, `averagingLearningSeq`, `dobProd`, `backwardProd`, `exists_dobProd_succ_le_exp_neg` |
| §3 Agreement, consensus, and backward-product limits (Theorem 3.1, Proposition 3.2, Eqs. (3.1)–(3.4)) & §5 Dynamic agreement classes (Remark 5.4) | `Papers/arxiv_2607_18690/BackwardProductLimit.lean` | `tendsto_spanSeminorm_zero_of_tendsto_dobProd`, `exists_tendsto_consensus_of_rowStochastic`, `exists_tendsto_consensus_of_summable_dobProd`, `exists_tendsto_consensus_deterministic`, `limitRowWeight`, `limitBackwardMatrix`, `exists_norm_backwardProd_sub_limitBackwardMatrix_le`, `limitRowWeight_eq_vecMul`, `pairwiseDobrushin`, `dynamicAgreeSetoid`, `subsingleton_quotient_dynamicAgreeSetoid` |
| §4 Summable perturbations (Lemma 4.1, Theorem 4.2, Eqs. (4.1)–(4.4)) | `Papers/arxiv_2607_18690/SummablePerturbations.lean` | `exists_spanSeminorm_averagingLearningSeq_le_exp_conv`, `exists_summable_and_tsum_spanSeminorm_le`, `memLp_tsum_spanSeminorm_of_memLp`, `bddAbove_integral_spanSeminorm_of_identDistrib`, `exists_tendsto_consensus_ae_of_summable`, `exists_tendsto_consensus_lp_of_tendsto_sum` |
| §5 Central limit theorem — Cesàro square control, scalar Lindeberg CLT & rank-one Gaussian line support (Lemma 5.1, Theorem 5.2) | `Papers/arxiv_2607_18690/CesaroGaussian.lean` | `tendsto_div_sqrt_zero_of_tendsto_cesaro_sq`, `tendsto_fold_max_div_sqrt_zero_of_tendsto_cesaro_sq`, `tendsto_cesaro_shifted_quadForm`, `asymptoticFluctuationVar`, `isLindebergArray_scalarProjection`, `tendstoInDistribution_scalarProjection`, `agreementLine`, `map_smul_one_gaussianReal`, `support_multivariateGaussian_rankOne_eq` |
| §5 Central limit theorem — covariance limit, transverse $L^1$ vanishing, Fluctuation Theorem & `Fin 2` Rademacher witness (Theorem 5.2, Eqs. (5.1)–(5.2)) | `Papers/arxiv_2607_18690/CentralLimitTheorem.lean` | `scalarProjection`, `scalarProjection_eq_add_sum`, `covMatrix_averagingLearningSeq_eq_sum`, `tendsto_inv_smul_covMatrix_averagingLearningSeq`, `tendstoInMeasure_centered_sub_scalarProjection`, `tendsto_probabilityMeasure_centered_averagingLearningSeq`, `tendstoInDistribution_centered_averagingLearningSeq`, `fluctuation_clt_and_line_support`, `tendsto_probabilityMeasure_centered_avm2`, `finTwo_rademacher_averagingLearning_clt` |
| Paper umbrella | `Papers/arxiv_2607_18690.lean` | Re-exports all five modules under `Papers.arxiv_2607_18690` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2607_18690
```
