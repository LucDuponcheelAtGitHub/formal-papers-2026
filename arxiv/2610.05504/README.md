# The Functional Structure of Post-Compression Recovery in Low-Rank LLMs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, identities, and stopping-criterion properties of *The Functional Structure of Post-Compression Recovery in Low-Rank LLMs* (`arXiv:2610.05504v1`), proved inside `namespace Papers.arxiv_2610_05504` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Authors**: Zishan Shao, Liang Tian, Georgiy Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen, Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen
- **Source**: https://arxiv.org/abs/2610.05504 (`arXiv:2610.05504v1`)

None.

## Source & Attribution

- **Title**: *The Functional Structure of Post-Compression Recovery in Low-Rank LLMs*
- **Author(s)**: Zishan Shao, Liang Tian, Georgiy Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen, Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen
- **Copyright**: Copyright © 2026 Zishan Shao, Liang Tian, Georgiy Zemlevskiy, Kangning Cui, Lixun Zhang, Yixiao Wang, Ting Jiang, Jinhee Kim, Yixuan Chen, Rui-Feng Wang, Fan Yang, Hai Li, Yiran Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05504 (`arXiv:2610.05504v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical content**: All mathematical definitions, propositions, algebraic and calculus identities, rank-correlation invariances, module-share reorganization properties, and stopping-criterion properties in the compiled source (`arXiv:2610.05504v1`) are formalized and proved. Empirical LLM experiments, benchmark evaluations, and numerical plots and tables (such as `Llama-3.1-8B` and `Qwen3-8B-Base` runs across `ASVD`, `SVD-LLM`, `Basis Sharing`, `MoDeGPT`, `GFWSVD`, `Swift-SVD`, `BASIS`, `U-LoRA`, `V-LoRA`, `UV-LoRA`, and `JFT`) report experimental measurements rather than mathematical theorems and are not formalized as Lean declarations.

## Module Overview

- **`Papers/arxiv-2610.05504/FixedCoordinate.lean`** (Section 3.2, Definition 3.3, Proposition 3.4):
  - Fixed-coordinate operator class $\mathcal{F} = \{W_2 C W_1 \mid C \in \mathbb{R}^{k \times k}\}$ (`coordinateClass`, `coordinateSubmodule`), middle map $C = I_k + A B$ (`fixedCoordinateMiddle`), and recovered operator $\widetilde{W} = W_2 (I_k + A B) W_1$ (`fixedCoordinateOp`), with `NeuralNetwork.AffineLayer` factorization (`affineLayer_fixedCoordinateOp`).
  - Column and row spaces (`colSpace`, `rowSpace`), unconditional subspace inclusions, and exact column/row-space and rank preservation when $I_k + A B$ is nonsingular and $W_2, W_1$ have full column and row rank (`coordinate_preservation`, `rank_fixedCoordinateOp_eq`), together with rectangular ($3 \times 2 \times 4$) non-vacuity and singular-middle sharpness witnesses.
- **`Papers/arxiv-2610.05504/RecoveryPressure.lean`** (Section 3.3, Definition 3.5, Proposition 3.6, and Appendix, Recovery-Pressure Measurement):
  - Channel-wise multiplicative gate perturbation $\widetilde{z}_{m,\tau,j} = g_{m,j} z_{m,\tau,j}$ (`channelGateCLM`) on `EuclideanSpace ℝ`, unperturbed evaluation at $g = \mathbf{1}$ (`gateOne`), and chain-rule partial derivative and coordinatewise gradient identities (`channelGate_partial_deriv`, `gradient_channelGate_apply`).
  - Empirical probe loss (`probeLoss`), compressed–dense loss contrast $\Delta_t(g)$ (`lossContrast`), backward recovery pressure $p_t = \nabla_g \Delta_t(\mathbf{1})$ (`backwardPressure`), probe-mean gradient decomposition (`backwardPressure_eq_probeGateGrad_sub`), dense-reference cancellation, overall Euclidean magnitude $P_t = \|p_t\|_2$ (`pressureMagnitude`), and normalized module-wise shares $q_{m,t} = \|p_{m,t}\|_2^2 / \|p_t\|_2^2$ (`modulePressureShare`, `sum_modulePressureShare_eq_one`).
  - First-order directional derivative identity $D\Delta_t(\mathbf{1})[v] = \langle p_t, v \rangle$ and attainment of the unit-ball maximum $P_t = \max_{\|v\|_2 \le 1} |D\Delta_t(\mathbf{1})[v]|$ (`local_sensitivity`, `local_sensitivity_contrast`).
- **`Papers/arxiv-2610.05504/RecoveryDynamics.lean`** (Sections 3.1 & 5, and Appendix, Rank Correlation & Forward–Backward Alignment):
  - Finite-budget recoverability (`remainingLossGap`, `recoveryResponse`, `recoveryTrajectory`), reference-loss cancellation, conservation $H_t + D_t = D_0$, comparative margin shift, and endpoint order-reversal characterization (`endpoint_order_reversal_iff`).
  - Empirical 1-based midranks (`empiricalRank`) and finite-sample Spearman rank correlation (`spearmanRankCorr`) via `ProbabilityTheory.pearsonCorr` and `MeasureTheory.Measure.uniformOfFinset`, proving invariance under strictly monotone transformations and fixed dense-reference subtraction (`spearmanRankCorr_remainingLossGap_eq`).
  - Proportional module-energy scaling invariance (`normalizedShare_eq_of_proportional_of_pos`, `modulePressureShare_eq_of_proportional`), relative share increase under global absolute attenuation (`share_gt_of_attenuation_ratio`, `exists_share_increase_under_global_attenuation`), normalized forward-only module profiles (`forwardShare`, `sum_forwardShare_eq_one`), and nonlocal downstream pressure redistribution under a single-module `fixedCoordinateOp` update in a two-layer gated residual network (`twoLayerGatedResidual`, `exists_nonlocal_pressure_change_under_local_fixedCoordinateOp`).
- **`Papers/arxiv-2610.05504/StoppingCriteria.lean`** (Section 6 and Appendix, Pressure-Informed Stopping Protocol):
  - Module-profile total variation distance $\mathrm{TV}(q, q') = \frac{1}{2} \sum_m |q_m - q'_m|$ (`profileTV`), bridged to half the canonical `PiLp 1` $\ell^1$ distance (`profileTV_eq_half_l1_norm`), metric properties, simplex upper bound `profileTV q q' ≤ 1`, and single-module shift bound `|q m - q' m| ≤ profileTV q q'`.
  - Consecutive-interval `Loss` and `Loss+P` checkpoint triggers (`lossTrigger`, `lossPressureTrigger`, `trajectoryLossPressureTrigger`) and horizon-bounded stopping time (`stoppingStep`), proving shared-threshold monotonicity (`stoppingStep_loss_le_lossPressure`), calibrated advance and delay witnesses (`exists_calibrated_advance_and_delay`), and separation on trajectories with identical validation-loss sequences (`lossTrigger_invariant_of_same_loss`, `exists_same_loss_distinct_lossPressure_stopping`).
- **`Papers/arxiv-2610.05504.lean`**: Umbrella module re-exporting all four leaf modules.
