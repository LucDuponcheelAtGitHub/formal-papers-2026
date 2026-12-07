# Hierarchical Mixture-of-Experts with Two-Stage Optimization (`arXiv:2605.08292v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Hierarchical Mixture-of-Experts with Two-Stage
Optimization* (`arXiv:2605.08292v1`) by Gleb Molodtsov, Alexander Miasnikov, and Aleksandr
Beznosikov.

## Formalization Notes

The notes below record one mathematical normalization discrepancy encountered while formalizing the
compiled LaTeX source `main_arxiv.tex` of Gleb Molodtsov, Alexander Miasnikov, and Aleksandr
Beznosikov, *Hierarchical Mixture-of-Experts with Two-Stage Optimization* (`arXiv:2605.08292v1`).

### 1. Support Normalization vs. Softmax-Then-Mask Renormalization in Group `CV` Control

- **Compiled source locations (`arXiv:2605.08292v1`)**:
  - `main_arxiv.tex:328-337`, defining post-selection weights by applying
    group-local Top-$K_m$ masks after a global softmax (`softmax-then-mask`):
    $$\widetilde{\boldsymbol{\pi}}(\mathbf{x}) := \bigoplus_{m=1}^{M} \bigl(\mathbf{p}_{\mathcal{G}_m}(\mathbf{x}) \odot \mathbf{1}_{\mathrm{Top}\text{-}K_m(\mathbf{p}_{\mathcal{G}_m}(\mathbf{x}))}\bigr).$$
  - `main_arxiv.tex:424-461`, defining
    $r_g(\mathbf{x}) := \bigl(\sum_{e \in \mathcal{G}_g} \widetilde{\pi}_e(\mathbf{x})\bigr) / \bigl(\sum_{e=1}^N \widetilde{\pi}_e(\mathbf{x})\bigr)$
    from `\eqref{eq:topk_pi}` and stating
    $$\|\bar{r}\|_2^2 \le \mathbb{E}\bigl[\|r(\mathbf{X})\|_2^2\bigr] \le S_{\max}\,\mathbb{E}\bigl[\|\widetilde{\boldsymbol{\pi}}(\mathbf{X})\|_2^2\bigr], \qquad \mathrm{CV}_{\text{group}}^2 + 1 = M\|\bar{r}\|_2^2 \le M S_{\max}\,\mathbb{E}\bigl[\|\widetilde{\boldsymbol{\pi}}(\mathbf{X})\|_2^2\bigr].$$
  - `main_arxiv.tex:1175-1181` and `main_arxiv.tex:1203-1234`,
    defining $r_g(\mathbf{x}) := \sum_{e \in \mathcal{G}_g} \widetilde{\pi}_e(\mathbf{x})$ when
    $\widetilde{\boldsymbol{\pi}}(\mathbf{x})$ is normalized on the selected support so that
    $\sum_{e=1}^N \widetilde{\pi}_e(\mathbf{x}) = 1$, and adding in `main_arxiv.tex:1180-1181`:
    *"(If one uses the softmax-then-mask variant in (3), one may equivalently work with the
    normalized vector $r(\mathbf{x})/\sum_h r_h(\mathbf{x})$; the inequalities below then hold
    verbatim for the normalized version.)"*

- **Mathematical observation**:
  - Under the **Top-$K$-softmax (support-normalized) convention** of `main_arxiv.tex:1178-1179`,
    where $\sum_{e=1}^N \widetilde{\pi}_e(\mathbf{x}) = 1$, the unnormalized group sum
    $\sum_{e \in \mathcal{G}_g} \widetilde{\pi}_e(\mathbf{x})$ and the ratio
    $\bigl(\sum_{e \in \mathcal{G}_g} \widetilde{\pi}_e(\mathbf{x})\bigr) / \bigl(\sum_e \widetilde{\pi}_e(\mathbf{x})\bigr)$
    coincide, and the proof in `main_arxiv.tex:1227-1234` applies verbatim. This exact statement is
    proved in `Papers.arxiv_2605_08292.inter_controls_cv`.
  - Under the **softmax-then-mask convention** `\eqref{eq:topk_pi}` (`postTopKWeights`), the
    retained mass $Z(\mathbf{x}) := \sum_{e=1}^N \widetilde{\pi}_e(\mathbf{x})$ is strictly less
    than $1$ whenever unselected experts carry positive softmax probability. Dividing $r(\mathbf{x})$
    by $Z(\mathbf{x})$ scales $\|r(\mathbf{x})\|_2^2$ by $Z(\mathbf{x})^{-2}$, whereas leaving the
    unnormalized $\widetilde{\boldsymbol{\pi}}(\mathbf{x})$ on the right-hand side omits this
    $Z(\mathbf{x})^{-2}$ factor.

- **Counterexample on genuine carriers**:
  - `Papers.arxiv_2605_08292.counterexample_unnormalized_postTopK_cv_bound` (in
    `Papers/arxiv_2605_08292/GroupBalance.lean`) instantiates the `nanoGPT` group geometry
    ($M = 4$ disjoint groups of $2$ experts each, $N = 8$, $S_{\max} = 2$, $K_g = 1$), distinct
    tokens in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) under a uniform two-point probability
    measure, and an affine `softmax` router realizing the strictly separated routing vector
    $$\mathbf{p} = \Bigl(\frac{46}{100},\,\frac{44}{100},\,\frac{3}{100},\,\frac{1}{100},\,\frac{3}{100},\,\frac{1}{100},\,\frac{3}{200},\,\frac{1}{200}\Bigr) \in \Delta^7.$$
    Group-local Top-$1$ masking yields $\widetilde{\boldsymbol{\pi}} = (\frac{46}{100}, 0, \frac{3}{100}, 0, \frac{3}{100}, 0, \frac{3}{200}, 0)$
    with total mass $\frac{107}{200}$ and $\|\widetilde{\boldsymbol{\pi}}\|_2^2 = \frac{8545}{40000}$,
    while the normalized group distribution $r = (\frac{92}{107}, \frac{6}{107}, \frac{6}{107}, \frac{3}{107}) \in \Delta^3$
    satisfies $\sum_{g=1}^4 r_g = 1$ and $\|\bar{r}\|_2^2 = \frac{8545}{11449} \approx 0.7464$,
    strictly exceeding $S_{\max} \mathbb{E}[\|\widetilde{\boldsymbol{\pi}}\|_2^2] = \frac{8545}{20000} = 0.42725$
    (and $\mathrm{CV}(\bar{r})^2 + 1 = 4 \cdot \frac{8545}{11449} > 4 \cdot \frac{8545}{20000}$).

- **Formalized repairs**:
  - `Papers.arxiv_2605_08292.inter_controls_cv`: proves the verbatim bound when
    $\widetilde{\boldsymbol{\pi}}(\mathbf{x}) \in \Delta^{N-1}$ is support-normalized
    ($\sum_{e=1}^N \widetilde{\pi}_e(\mathbf{x}) = 1$).
  - `Papers.arxiv_2605_08292.norm_sq_normalizedGroupAssignment_le` and
    `Papers.arxiv_2605_08292.inter_controls_cv_ratio`: prove the sharp denominator-scaled
    pointwise bound $\|r(\mathbf{x})\|_2^2 \le S_{\max} \|\widetilde{\boldsymbol{\pi}}(\mathbf{x})\|_2^2 / (\sum_e \widetilde{\pi}_e(\mathbf{x}))^2$
    and corresponding expectation / $\mathrm{CV}^2 + 1$ upper bounds with factor $S_{\max} / z_{\min}^2$
    whenever $\sum_e \widetilde{\pi}_e(\mathbf{x}) \ge z_{\min} > 0$, paired with the universal
    retention bound `Papers.arxiv_2605_08292.inv_maxGroupSize_le_sum_postTopKWeights` showing
    $z_{\min} = S_{\max}^{-1}$ always holds for group-local Top-$K_g$ with $K_g \ge 1$.

## Source & Attribution

- **Title**: *Hierarchical Mixture-of-Experts with Two-Stage Optimization*
- **Author(s)**: Gleb Molodtsov, Alexander Miasnikov, Aleksandr Beznosikov
- **Copyright**: Copyright © 2026 Gleb Molodtsov, Alexander Miasnikov, Aleksandr Beznosikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08292 (`arXiv:2605.08292v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Covers all mathematical definitions, routing architectures, regularizers,
  propositions, lemmas, theorems, corollaries, and proofs in Sections 2--4 and Appendix B
  (`Supplementary analysis`) of `main_arxiv.tex` (`arXiv:2605.08292v1`).
- **Empirical sections**: Sections 5--6 (Swin-MoE on Tiny ImageNet, nanoGPT on OpenWebText, and
  OLMoE-7B vs. `Hi-MoE`-7B empirical evaluations) and Appendix A (hyperparameter tables, CUDA
  profiling, and hardware notes) report experimental benchmark measurements rather than
  mathematical theorems.
- **Note**: One normalization discrepancy between the support-normalized Top-$K$
  convention (`main_arxiv.tex:1178-1179`) and the unnormalized softmax-then-mask parenthetical
  remark (`main_arxiv.tex:424-461`, `1180-1181`) is documented in `## Formalization Notes` with a verified
  counterexample (`counterexample_unnormalized_postTopK_cv_bound`) and proved in both
  support-normalized (`inter_controls_cv`) and denominator-repaired (`inter_controls_cv_ratio`)
  forms.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_08292/Defs.lean` | `Convexity.StdSimplex` concentration bounds, `softmax`, `emaLogits`, `biasCorrectedRouter`, `ExpertGroupPartition` (`toFinpartition`, `maxGroupSize`), and deterministic `groupTopKSet` / `topKSet` |
| `Papers/arxiv_2605_08292/Routing.lean` | `sparseMoE`, `groupedMoE`, `residualMoEUpdate`, `gshardLoadLoss`, `postTopKWeights`, `interGroupReg`, `intraGroupReg`, `hiMoEObjective`, `inducedGroupMass`, `inducedGroupDist`, `batchGroupLoad`, and hierarchical `ℓ₂` decomposition (`hierarchical_l2_sq_eq`, `conditionalGroupProb_spec`) |
| `Papers/arxiv_2605_08292/GroupBalance.lean` | `loadMean`, `loadVar`, `loadStd`, `loadCV`, `normalizedLoad`, `CV`--`ℓ₂` equivalence (`loadCV_sq_eq`, `loadCV_le_loadCV_iff`), group-sum Cauchy--Schwarz (`groupSum_norm_sq_le`), group `CV` bounds (`inter_controls_cv`, `inter_controls_cv_ratio`, `inv_maxGroupSize_le_sum_postTopKWeights`), and `counterexample_unnormalized_postTopK_cv_bound` |
| `Papers/arxiv_2605_08292/GradientCoupling.lean` | Co-activation overlap (`coactivationOverlap_eq_one_sub_norm_sq`), i.i.d. expert collision/non-collision probability (`probReal_ne_eq_one_sub_norm_sq`), and cross-expert gradient coupling bounds (`crossExpertCoupling_le_mul_overlap`, `crossExpertCoupling_le_one_sub_norm_sq`, `crossExpertCoupling_gradient_le_one_sub_norm_sq`) |
| `Papers/arxiv_2605_08292/RoutingInformation.lean` | `collisionEntropy` (bridged to `InformationTheory.pmfRenyiEntropy 2`), `condCollisionEntropy`, `collisionMutualInfo`, balanced-marginal formula and strict monotonicity (`collisionMutualInfo_eq_log_card_mul`, `collisionMutualInfo_lt_iff_of_balanced`), uniform-routing baseline (`collisionMutualInfo_uniformRouter`, `collisionMutualInfo_eq_zero_iff_ae_uniform_of_balanced`), Lagrangian relaxation (`lagrangianRelaxation_eq_expectedHiMoEObjective_add`, `isMinOn_constrained_of_isMinOn_expectedHiMoEObjective`), and `exists_joint_nonvacuous_hiMoE_router` |
| `Papers/arxiv_2605_08292.lean` | Umbrella module re-exporting all five modules |

## Main Source-to-Lean Correspondence

| Source item (`main_arxiv.tex`) | Lean declaration(s) (`namespace Papers.arxiv_2605_08292`) |
|:--- |:--- |
| Eq. `\eqref{eq:standard_moe}`, grouped MoE, residual update | `sparseMoE`, `groupedMoE`, `groupedMoE_eq_sum_postTopKWeights`, `residualMoEUpdate` |
| Eq. `\eqref{eq:loss}` (GShard load loss) | `batchDispatchFraction`, `batchMeanProb`, `gshardLoadLoss`, `gshardLoadLoss_nonneg` |
| Eqs. `\eqref{eq:hier_prod}`--`\eqref{eq:l2_decomp}` & uniform group minimum | `inducedGroupMass`, `inducedGroupDist`, `hierarchical_group_mass_eq`, `hierarchical_l2_sq_eq`, `conditionalGroupProb_spec`, `inv_card_le_norm_sq_of_stdSimplex`, `norm_sq_eq_inv_card_iff` |
| Eqs. `\eqref{eq:topk_pi}`--`\eqref{eq:full_objective}` & bias-corrected router | `postTopKWeights`, `interGroupReg`, `intraGroupReg`, `emaLogits`, `biasCorrectedRouter`, `hiMoEObjective` |
| Proposition `\ref{thm:cv-l2}` (`CV`--`ℓ₂` equivalence) | `loadCV_sq_eq`, `loadCV_sq_eq_of_normalizedLoad`, `loadCV_le_loadCV_iff`, `loadCV_lt_loadCV_iff`, `loadCV_eq_zero_iff` |
| Lemma `\ref{lem:group-sum-bound}` (group-sum `ℓ₂` bound) | `groupSum_norm_sq_le` |
| Theorem `\ref{thm:main:inter-controls-cv}` / `\ref{thm:inter-controls-cv}` | `norm_sq_meanGroupLoadVec_le`, `inter_controls_cv`, `norm_sq_normalizedGroupAssignment_le`, `inter_controls_cv_ratio`, `inv_maxGroupSize_le_sum_postTopKWeights`, `counterexample_unnormalized_postTopK_cv_bound` |
| Eq. `\eqref{lem:overlap}` (anti-overlap & i.i.d. draw probability) | `coactivationOverlap_eq_one_sub_norm_sq`, `probReal_ne_eq_coactivationOverlap`, `probReal_ne_eq_one_sub_norm_sq` |
| Theorem `\ref{thm:main:grad-coupling}` / `\ref{thm:grad-coupling}` | `crossExpertCoupling_le_mul_overlap`, `crossExpertCoupling_le_one_sub_norm_sq`, `crossExpertCoupling_gradient_le_one_sub_norm_sq`, `crossExpertCoupling_tight_of_unit` |
| Theorem `\ref{thm:main:renyi-mi}` / `\ref{thm:renyi-mi}` | `ofReal_collisionEntropy_eq_pmfRenyiEntropy_two`, `collisionMutualInfo_eq_log_div`, `collisionMutualInfo_eq_log_card_mul`, `strictMonoOn_log_card_mul`, `collisionMutualInfo_lt_iff_of_balanced` |
| Corollary `\ref{cor:balance-only-mi}` | `marginalExpertProb_uniformRouter`, `expectedRouterNormSq_uniformRouter`, `collisionMutualInfo_uniformRouter`, `collisionMutualInfo_eq_zero_iff_ae_uniform_of_balanced`, `collisionMutualInfo_pos_iff_inv_card_lt_of_balanced` |
| Section `\ref{sec:main:theory-lagrangian}` (`\eqref{eq:main:constrained}`) | `systemImbalanceCost`, `routingOverlapCost`, `IsConstrainedFeasible`, `constrainedLagrangian`, `expectedHiMoEObjective_eq_hiMoEObjective`, `lagrangianRelaxation_eq_expectedHiMoEObjective_add`, `lagrangianRelaxation_postTopKWeights_eq`, `isMinOn_lagrangian_iff_expectedHiMoEObjective`, `isMinOn_constrained_of_isMinOn_expectedHiMoEObjective` |
