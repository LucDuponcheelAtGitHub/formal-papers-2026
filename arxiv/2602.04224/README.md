# RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning (`arXiv:2602.04224v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical and algorithmic framework of Zeming Wei, Qiaosheng Zhang, Xia Hu, and Xingcheng Xu, *RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning* (`arXiv:2602.04224v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning
- **Author(s)**: Zeming Wei, Qiaosheng Zhang, Xia Hu, Xingcheng Xu
- **Copyright**: Copyright © 2026 Zeming Wei, Qiaosheng Zhang, Xia Hu, Xingcheng Xu (retained by the authors under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2602.04224> (`arXiv:2602.04224v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical license URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2602_04224.lean` and `Papers/arxiv_2602_04224/*.lean`) and companion documentation (`README.md`) constitute an AI-generated Lean 4 formalization adapted from `arXiv:2602.04224v1`, translating the paper's definitions, theoretical claims, and algorithmic components into verified Lean 4 declarations. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

All mathematical definitions, propositions, theorems, and algorithmic components in `arXiv:2602.04224v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **In-Context Learning as Implicit Gradient Descent (`Papers.arxiv_2602_04224.InContextOptimization`)**:
   - Formalizes Proposition 1 (`\label{prop:icl_gd}`, Appendix A.2, restated from von Oswald et al., 2023) for both scalar-output squared-error linear regression `L(w) = (1 / 2) * ∑ i, (⟪w, x i⟫ - y i) ^ 2` on `EuclideanSpace ℝ (Fin d)` and multi-output matrix regression `L(W) = (1 / 2) * ∑ i, ‖W x_i - y_i‖ ^ 2` on `Matrix (Fin m) (Fin d) ℝ`.
   - Proves the exact Fréchet gradient `hasGradientAt_linearRegressionLoss` and matrix Fréchet derivative `hasFDerivAt_matrixLinearRegressionLoss`, one-step gradient descent updates `gdStep` / `matrixGdStep` (`Eq. (45)`), zero-initialized predictions `gdPrediction_zero` / `matrixGdStep_zero_mulVec` (`Eq. (53)`), block-matrix linear self-attention projections `queryProjMatrix`, `keyProjMatrix`, `valueProjMatrix`, `blockQueryMatrix`, `blockKeyMatrix`, `blockValueMatrix` (`Eqs. (58)–(60)`), general matrix-parameterized self-attention updates `scalarMatrixSelfAttentionUpdate` / `matrixLinearSelfAttentionUpdate` (`Eq. (64)`), exact scalar and multi-output existential Proposition 1 (`linearSelfAttentionReadout_eq_gdPrediction_zero`, `exists_scalarLinearSelfAttention_eq_gdPrediction_zero`, `proposition_1_icl_gd`, `Eqs. (69)–(71)`), residual self-attention equivalence `residualSelfAttention_eq_gdPrediction` (`Eq. (83)`), and concrete non-vacuity witness `exists_icl_gd_witness`.

2. **Safe Reasoning Scaling Law (`Papers.arxiv_2602_04224.SafeReasoningScaling`)**:
   - Formalizes Section 3.2 (`\label{thm}` / Theorem 3.1) and Appendix A.1, A.3, and A.4.
   - Defines the prompt concept mixture `mixturePrompt` (`Eq. (15)`) over orthonormal concept vectors `c : Fin (k + 1) → EuclideanSpace ℝ (Fin d)` and base safety alignment `IsBaseSafetyAligned` (`Eqs. (22)–(24)`).
   - Proves safety signal dilution `dilutedSafetyScore_eq` (`y(x₀) = δ / (k + 1)`, `Eq. (29)`), strict sub-threshold decay `dilutedSafetyScore_lt_threshold` for `0 < k`, post-reasoning weight update `safeReasoningUpdatedWeight_eq` (`Eq. (88)`), invariance under benign non-safety task reasoning steps `fullTraceGdStep_eq_safeReasoningUpdatedWeight` (`Eq. (78)`), residual self-attention connections (`residualSelfAttention_safeReasoning_eq`, `residualSelfAttention_fullTrace_eq`), unrestricted full-trace upper bound `fullTraceGdStep_safetyScore_le` and lower bound `fullTrace_safe_reasoning_steps_lower_bound`, exact refusal threshold `refusal_iff_min_safe_steps` (`t ≥ (δ / (η * (1 - δ))) * k`, `Eq. (124)`), the asymptotic scaling law `t = Ω(k)` via `Asymptotics.IsBigO` (Theorem 3.1 / `Eq. (129)`) in both reduced (`safe_reasoning_steps_isBigO`) and unrestricted full-trace (`fullTrace_safe_reasoning_steps_isBigO`) forms, sufficiency `ceil_safe_reasoning_steps_suffices`, and joint non-vacuity constructions `exists_baseSafetyAligned_system` and `exists_theorem_3_1_witness`.

3. **Risk-Aware Preference Optimization & Safe Reasoning Extraction (`Papers.arxiv_2602_04224.RiskAwareOptimization`)**:
   - Formalizes Section 4 (`Algorithm 1` / `\label{alg:rapo}`, `Table 2` / `\label{tab:level}`, `Table 3` / `\label{tab:safety_relevance}`) and Appendix B together with the Risk-Aware Reward Judge criteria in Appendix C.
   - Defines the complexity taxonomy `ComplexityLevel` (`level1`, `level2`, `level3Plus`), adequacy judgment `judgeAdequacy` (`2..4`, `5..8`, and `> 8` safe-reasoning sentences), risk-aware reward `riskAwareReward ∈ {-1, 0, 1}`, binary general reward `generalReward ∈ {-1, 1}`, composite reward `compositeReward = R + G ∈ {-2, -1, 0, 1, 2}`, strict dominance of `adequate` safe reasoning (`compositeReward_adequate_gt_*`, `grpoAdvantage_compositeReward_adequate_gt`), GRPO group-relative advantage normalization (`groupStd_pos_iff`, `groupStd_pos_of_ne`, `sum_grpoAdvantage_eq_zero`, `mean_sq_grpoAdvantage_eq_one`, `grpoAdvantage_lt_iff`), concrete `n = 2` non-vacuity witness `exists_rapo_grpo_witness`, SFT warm-up dataset generation `sftWarmupDataset` and batch advantages `rapoBatchAdvantages`, full-stop sentence segmentation `segmentSentences`, and the 23-keyword safe-reasoning sentence filter `extractSafeReasoning`, end-to-end pipeline `extractSafeReasoningFromThinking`, density ratio `safeReasoningRatio` / `safeReasoningRatioFromThinking`, and verified examples.

*(Note: Empirical LLM benchmark evaluations and system prompt text in Section 3.3, Section 5, and Appendix C are experimental/system artifacts outside the mathematical theorem scope.)*

## Formalization Notes

None.
