# Minimal Weight Perturbations and Low-Rank Activated Backdoor Attacks (`arXiv:2601.16880v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the theoretical results from Bethan Evans and Jared Tanner, *Theory of Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated Backdoor Attacks* (`arXiv:2601.16880v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source of Bethan Evans and Jared Tanner, *Theory of Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated Backdoor Attacks* (`arXiv:2601.16880v2`), together with explicit Lean 4 counterexamples and amended statements proved under standard Lean axioms.

### 1. Local vs. Global Invertibility in Theorem 3.1

- **Source location (`arXiv:2601.16880v2`)**: `res1.tex:129-153` (Theorem 3.1) and `appendix_proofs.tex:45-50` (Appendix A.3 proof).
- **Description of discrepancy**:
  Theorem 3.1 assumes only that the downstream map $h_{N:M}$ is *locally invertible* at $Z := W_N h_{1:N-1}(X)$ and that $\tilde{Y}$ lies in the corresponding local image, yet its optimization objective minimizes $\|\Delta W_N\|_F^2$ over all unconstrained matrices $\tilde{W}_N$ satisfying $h_{N:M}(\tilde{W}_N h_{1:N-1}(X)) = \tilde{Y}$. Similarly, the first step of the proof (`appendix_proofs.tex:47-50`) asserts that $h_{N:M}(\tilde{W}_N h_{1:N-1}(X)) = \tilde{Y}$ is equivalent to $\tilde{W}_N h_{1:N-1}(X) = Z^* := h_{N:M}^{-1}(\tilde{Y})$.
  When $h_{N:M}$ is locally invertible on an open neighborhood $U$ of $Z$ onto $V = h_{N:M}(U)$ but fails to be globally injective, there can exist another perturbation $\Delta W_{\mathrm{alt}}$ such that $(W_N + \Delta W_{\mathrm{alt}}) h_{1:N-1}(X) \notin U$ lands in a different preimage of $\tilde{Y}$ with strictly smaller Frobenius norm $\|\Delta W_{\mathrm{alt}}\|_F^2 < \|\Delta W_N^*\|_F^2$.
- **Compiling Lean 4 counterexample**:
  `Papers.arxiv_2601_16880.thm_invertible_activation_nonlocal_counterexample` in [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean) constructs a 2-layer, width-2, 2-sample network ($M = 2$, $d_0 = d_1 = d_2 = s = 2$) with the smooth activation $\sigma(x) = x - x^4$, $W_1 = \begin{pmatrix} 3/5 & 0 \\ 1/5 & 1/2 \end{pmatrix}$, $W_2 = I_2$, and $X = I_2$:
  - On the open box $U = (-1, 31/50)^{2 \times 2}$, $\sigma$ is strictly increasing (`strictMonoOn_sub_pow_four`), so $h_{1:2}(Z) = \sigma(Z)$ is locally invertible (`IsLocalInverseOn`) onto $V = h_{1:2}(U)$.
  - Both $W_1 X \in U$ and $\tilde{Y} = \begin{pmatrix} 0 & 0 \\ 1/5 - (1/5)^4 & 1/2 - (1/2)^4 \end{pmatrix} \in V$ hold, row-space feasibility holds identically since $h_{1:0}(X) = I_2$, and $\tilde{Y}$ satisfies the selective class-flip specification `IsSelectiveClassTarget`.
  - The closed-form perturbation $\Delta W_1^* = \begin{pmatrix} -3/5 & 0 \\ 0 & 0 \end{pmatrix}$ has squared Frobenius norm $9/25$, whereas $\Delta W_{\mathrm{alt}} = \begin{pmatrix} 2/5 & 0 \\ 0 & 0 \end{pmatrix}$ maps the $(0,0)$-entry outside $U$ to $3/5 + 2/5 = 1$ (where $\sigma(1) = 1 - 1^4 = 0$), achieves $h(X; W_1 + \Delta W_{\mathrm{alt}}) = \tilde{Y}$, and has strictly smaller norm $\|\Delta W_{\mathrm{alt}}\|_F^2 = 4/25 < 9/25$.
- **Amended statements**:
  1. `Papers.arxiv_2601_16880.thm_invertible_activation` restricts candidate perturbations to those keeping the perturbed pre-activation in the local invertibility domain $(W_N + \Delta W) h_{1:N-1}(X) \in U$ (together with explicit row-space feasibility as noted in the final paragraph of Theorem 3.1).
  2. `Papers.arxiv_2601_16880.thm_invertible_activation_global` recovers the unconstrained global minimum-norm optimality when `invFun` is a global left inverse of $h_{N:M}$ (in particular at the final layer $N = M$, where $h_{M:M} = \mathrm{id}$, or when downstream maps and activations are globally injective).

### 2. Product-Inside-the-Norm Single-Layer Lipschitz Constant for Nonlinear `1`-Lipschitz Activations (Section 6.2)

- **Source location (`arXiv:2601.16880v2`)**: `experiment_multi.tex:187-190` (Section 6.2; and the nonlinear continuation in Appendix F, `appendix.tex:873`).
- **Description of discrepancy**:
  Section 6.2 writes: *"assuming all activations in $h$ are $1$-Lipschitz and that the perturbed parameters are $\theta = \{W_N\}$. Using the Cauchy--Schwartz inequality, this yields the Lipschitz constant $L_\theta = \bigl\| \prod_{i=N+1}^M W_i \bigr\|_2 \|h_{1:N-1}(\mathbf{x})\|_2$."*
  When $\sigma = \mathrm{id}$ (the 10-layer linear network of Section 6.2), the downstream weight matrices multiply directly into a single linear operator $\prod_{i=N+1}^M W_i$ and the bound is exact. However, for general nonlinear $1$-Lipschitz activations (such as $\mathrm{ReLU}$), placing the matrix product inside a single spectral norm is invalid: intermediate nonlinearities prevent collapsing $W_M \sigma(W_{M-1} \sigma(\cdots))$ into $\prod_{i=N+1}^M W_i$, and $\prod_{i=N+1}^M W_i = 0$ does not imply that the downstream composition has Lipschitz constant zero.
- **Compiling Lean 4 counterexample**:
  `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_productNorm_counterexample` in [`MarginRobustness.lean`](Papers/arxiv_2601_16880/MarginRobustness.lean) constructs a 3-layer, width-4 $\mathrm{ReLU}$ network ($M = 3$, $\sigma = \mathrm{relu}$, `LipschitzWith 1 relu`, $N = 0$ corresponding to $W_1$, $x = (1, 0, 0, 0)^\top$, true class $t = 0$) with
  $$W_1 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \quad W_2 = \begin{pmatrix} 1 & 1 & 0 & 0 \\ -1 & -1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & -1 & -1 \end{pmatrix}, \quad W_3 = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \quad \Delta W_1 = \begin{pmatrix} -1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}.$$
  Here $W_3 W_2 = 0$, so the stated formula gives $L_\theta = \|W_3 W_2\|_2 \|x\|_2 = 0$ and Theorem 4.1 would require $\gamma(\mathbf{x}; \theta) \le \sqrt{2} \|W_3 W_2\|_2 \|x\|_2 \|\Delta W_1\|_F = 0$. Yet the unperturbed output is $(1, 0, 0, 0)^\top$ with strictly positive clean margin $\gamma(\mathbf{x}; \theta) = 1 > 0$, while perturbing $W_1$ by $\Delta W_1$ flips the output to $(0, 1, 0, 0)^\top$ (class $1$ beats class $0$), violating $0 < 1$.
- **Amended statements**:
  1. `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_linear` establishes the exact bound with $L_\theta = \bigl\| \prod_{i=N+1}^M W_i \bigr\|_2 \|h_{1:N-1}(\mathbf{x})\|_2$ under the linear-network specialization $\sigma = \mathrm{id}$.
  2. `Papers.arxiv_2601_16880.thm_margin_robustness_singleLayer_oneLipschitz` proves the valid general single-layer robustness bound for arbitrary `1`-Lipschitz activations `σ` (`LipschitzWith 1 σ`) with the factorized spectral-norm product $L_\theta = \bigl(\prod_{i=N+1}^M \|W_i\|_2\bigr) \|h_{1:N-1}(\mathbf{x})\|_2$ (`downstreamOpNormProd θ N`).

## Source & Attribution

- **Title**: *Theory of Minimal Weight Perturbations in Deep Networks and its Applications for Low-Rank Activated Backdoor Attacks*
- **Author(s)**: Bethan Evans, Jared Tanner
- **Copyright**: Copyright © 2026 Bethan Evans, Jared Tanner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16880 (`arXiv:2601.16880v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem, corollary, proposition, and lemma below is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.
- Theorem 3.1 (`thm:invertible-activation`) is formalized both in the sharp local-domain form (`thm_invertible_activation`, restricting competitors to pre-activations inside the local invertibility domain `U` with row-space feasibility) and under a global left inverse (`thm_invertible_activation_global`); see `## Formalization Notes` for a compiling smooth polynomial counterexample showing why restricting competitors to `U` is necessary when `h_{N:M}` is only locally invertible.
- Empirical neural network training runs, figures, and benchmark tables in Sections 6–7, Appendices C–D (`CIFAR-10`, `Tiny-ImageNet`, `SQuAD 1.1` setup and benchmark evaluations), Appendix E (`alg:fd-power` PyTorch finite-difference power-iteration numerics), and Appendix F (multi-layer plots and Appendix F.1 energy/margin tables) are non-theorem experimental evaluations and are outside the scope of mathematical theorem formalization; the exact mathematical bounds and finite-difference/spectral identities underlying those sections are proved in Lean (with the Section 6.2 single-layer `1`-Lipschitz activation discrepancy and amended bound documented in `## Formalization Notes`).

## Module Map & Paper Correspondence

All declarations live in `namespace Papers.arxiv_2601_16880`, built on canonical carriers from `Mathlib` and `PaperLib` (`NeuralNetwork.ANNChain`, `Matrix.pinv`, `Matrix.CompactSVD`, `Matrix.FullSVD`, `Matrix.Norms.Frobenius`, `PiLp`, `LipschitzWith`, `HasFDerivAt`).

| Paper Section / Result | Source Reference | Lean Module & Declarations |
|:--- |:--- |:--- |
| Model 2.1 (Feedforward network, upstream/downstream decomposition, `ANNChain` bridge) | `background.tex:5-48` | [`Defs.lean`](Papers/arxiv_2601_16880/Defs.lean): `LayerWeights`, `upstreamMap`, `downstreamMap`, `evalBatch`, `evalBatch_eq_downstream_upstream`, `evalSample`, `toANNChain`, `evalSample_eq_toANNChain` |
| Parameter $\ell_p$ perturbation norm & single-layer Frobenius identity | `background.tex:98-106` | [`Defs.lean`](Papers/arxiv_2601_16880/Defs.lean): `flattenWeightsLp`, `weightNormLp`, `weightNormLp_two_singleLayerDelta` |
| Definition 2.2 & 2.3 (Output logit margin, pre-image difference, selective target) | `background.tex:130-159`, `res1.tex:44-64` | [`Defs.lean`](Papers/arxiv_2601_16880/Defs.lean): `logitMargin`, `outputMargin`, `classDiffVec`, `exists_runnerUp_logitMargin`, `IsLocalInverseOn`, `preimageDiff`, `IsSelectiveClassTarget` |
| Frobenius orthogonality & Appendix A.3 proof chain | `appendix_proofs.tex:45-95` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `frobeniusInner`, `frobenius_norm_add_sq`, `frobeniusInner_mul_pinv_eq_zero_of_mul_eq_zero`, `frobenius_norm_mul_pinv_add_sq_of_mul_eq_zero` |
| Theorem 3.1 (Minimal single-layer perturbation) & counterexample | `res1.tex:129-153` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `optimalSingleLayerPerturb`, `thm_invertible_activation`, `thm_invertible_activation_global`, `thm_invertible_activation_nonlocal_counterexample` |
| Theorem 3.1, final paragraph (Row-space condition & least-squares optimality) | `res1.tex:156-165` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `exists_mul_eq_iff_range_transpose_le`, `frobenius_norm_mul_sub_sq`, `remark_rowspace_leastSquares` |
| Section 3.2 (Low-rank structure and sample-support bound) | `res1.tex:174-185` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `rank_optimalSingleLayerPerturb_le`, `rank_optimalSingleLayerPerturb_last_of_isSelectiveClassTarget` |
| Theorem A.1 (`thm:trunc` rank-`k` truncated pseudoinverse) | `appendix_proofs.tex:7-39` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `truncatedPinv`, `pinv_eq_compactSVD`, `mul_truncatedPinv_eq_mul_pinv`, `thm_trunc` |
| Appendices A.4–A.5 & Section 6.1 (Piecewise activations, margin flip, pooling right inverse) | `appendix_proofs.tex:97-211, 322-324`, `experiment_multi.tex:7-14` | [`SingleLayer.lean`](Papers/arxiv_2601_16880/SingleLayer.lean): `bijOn_relu_Ioi`, `bijective_leakyRelu`, `marginFlipTarget`, `logitMargin_marginFlipTarget_neg`, `feasible_rightInverse_upper_bound` |
| Theorem A.2 (`multi` Appendix A.6 multi-layer perturbation monotonicity) | `appendix_proofs.tex:325-336` | [`MarginRobustness.lean`](Papers/arxiv_2601_16880/MarginRobustness.lean): `feasibleLayerPerturbations`, `minLayerPerturbationENNReal`, `minLayerPerturbationNorm`, `thm_multi_layer_perturbation_mono_ennreal`, `thm_multi_layer_perturbation_mono`, `thm_multi_layer_perturbation_mono_l2` |
| Theorem 4.1 (`robustness` Margin-Lipschitz $\ell_p$ robustness bound) | `margin.tex:14-34`, `appendix_proofs.tex:342-392` | [`MarginRobustness.lean`](Papers/arxiv_2601_16880/MarginRobustness.lean): `rpow_abs_sub_le_two_mul_add`, `thm_margin_robustness_lp`, `thm_margin_certified_robust_lp`, `thm_margin_robustness_network_lp`, `thm_margin_robustness_network_l2` |
| Section 6.2 (Single-layer linear & repaired `1`-Lipschitz robustness + `relu` counterexample) | `experiment_multi.tex:187-190` | [`MarginRobustness.lean`](Papers/arxiv_2601_16880/MarginRobustness.lean): `lipschitzWith_singleLayerLinear`, `downstreamLinearMatrix`, `thm_margin_robustness_singleLayer_linear`, `downstreamOpNormProd`, `thm_margin_robustness_singleLayer_oneLipschitz`, `thm_margin_robustness_singleLayer_productNorm_counterexample` |
| Appendix E (`ap_lip` restricted parameter-space Lipschitz, Jacobian $\sigma_{\max}$, finite differences) | `appendix.tex:746-781` | [`MarginRobustness.lean`](Papers/arxiv_2601_16880/MarginRobustness.lean): `coordProj`, `coordProjMatrix`, `restrictedParamLipschitz_affine_eq_opNorm`, `jacobian_topSingularValue_eq_opNorm`, `restricted_jacobian_topSingularValue_eq_opNorm`, `hasFDerivAt_restricted_param`, `centralFiniteDiff_affine_eq` |
| Corollary 5.1 (`cor:low-rank-attack`) & Remark 5.2 (Low-rank truncation backdoor attack) | `low_rank.tex:4-75` | [`LowRankAttack.lean`](Papers/arxiv_2601_16880/LowRankAttack.lean): `svdRankApprox`, `svdTail`, `svdTail_eq_compl_proj`, `marginShift`, `cor_low_rank_input_orthogonality`, `cor_low_rank_output_orthogonality`, `cor_low_rank_flip`, `cor_low_rank_attack_network`, `lipschitzWith_mulVec_frobenius`, `remark_low_rank_margin_consistency` |
| Appendix F.1 (Normalized per-sample output energy decomposition & joint non-vacuity) | `appendix.tex:898-957` | [`LowRankAttack.lean`](Papers/arxiv_2601_16880/LowRankAttack.lean): `normalizedOutputEnergy`, `norm_sq_mulVec_eq_add_svdTail`, `normalizedOutputEnergy_mul_frobenius_sq_eq_add`, `lowRankBackdoor_joint_nonvacuity` |
