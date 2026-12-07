# Dr. OPD: Learning What to Follow for Optimal On-Policy Distillation of Large Language Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, algorithm, and appendix derivations in *Dr. OPD: Learning What to Follow for Optimal On-Policy Distillation of Large Language Models* (`arXiv:2609.38025v1`).

## Source & Attribution

- **Title**: *Dr. OPD: Learning What to Follow for Optimal On-Policy Distillation of Large Language Models*
- **Author(s)**: Zhenyu Wang, Tianze Wang, Linjun Zhang, Yifan Hu
- **Copyright**: Copyright © 2026 Zhenyu Wang, Tianze Wang, Linjun Zhang, Yifan Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38025 (`arXiv:2609.38025v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Paper-to-Lean Theorem Mapping

The source preprint uses a shared LaTeX counter across definitions, propositions, theorems, and assumptions (`Definition 1`, `Definition 2`, `Theorem 3`, `Proposition 4`, `Theorem 5`, `Assumption 6`).

| Paper Result | Description | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Definition 1, Equation (3) | Weighted KL divergence | `weightedKLDiv` | `Papers/arxiv_2609_38025/WeightedOPD.lean` |
| Definition 2, Equation (4) | Weighted OPD objective | `weightedOPDObjective` | `Papers/arxiv_2609_38025/WeightedOPD.lean` |
| **Theorem 3** | Validity of weighted OPD (nonnegativity, zero-loss characterization, reduction to vanilla OPD at `w ≡ 1`) | `weightedOPDObjective_nonneg`, `weightedOPDObjective_eq_zero_iff`, `weightedOPDObjective_one_eq_vanilla` | `Papers/arxiv_2609_38025/WeightedOPD.lean` |
| **Proposition 4**, Equation (9) | Quadratic lower-bound surrogate on the one-step reward `R(θ⁺(w))` | `reward_oneStepUpdate_ge_surrogate` | `Papers/arxiv_2609_38025/BilevelAndReward.lean` |
| **Theorem 5**, Equation (11) | Reward improvement of the closed-form clipped update `w⁺` over vanilla OPD | `surrogate_le_at_optimalWeight`, `reward_improvement_over_vanilla`, `reward_improvement_bound_pos_iff` | `Papers/arxiv_2609_38025/BilevelAndReward.lean` |
| Assumption 6 (Appendix C.1) | Local regularity and integrability conditions | `LocalRegularity` | `Papers/arxiv_2609_38025/BilevelAndReward.lean` |
| Algorithm 1 | Practical iterative solver for Dr. OPD | `drOpdRound`, `drOpdRound_eq_vanilla_of_zero_advantage` | `Papers/arxiv_2609_38025/PracticalAlgorithm.lean` |

## Module Structure

All declarations live in `namespace Papers.arxiv_2609_38025` and are re-exported by `Papers/arxiv_2609_38025.lean`.

- **`Papers/arxiv_2609_38025.lean`**: Root umbrella module importing all formalization leaves.
- **`Papers/arxiv_2609_38025/WeightedOPD.lean`**:
  - Token-weighted generalized KL divergence (`weightedKLDiv`, Definition 1, Equation (3)) built on `Optimization.klDivergenceScalar` from `PaperLib.Optimization.FirstOrder.EntropicMirror`, together with standard reverse KL (`vanillaKLDiv`, Equation (2)).
  - Weighted OPD objective (`weightedOPDObjective`, Definition 2, Equation (4)), nonnegativity, zero-loss characterization, and reduction to vanilla OPD when `w ≡ 1` (`weightedOPDObjective_nonneg`, `weightedOPDObjective_eq_zero_iff`, `weightedOPDObjective_one_eq_vanilla`, Theorem 3).
  - Two-token counterexample (`uncorrectedWeightedKL_counterexample`, Appendix C.2.1) proving that dropping the linear correction term `-p + p*` violates nonnegativity under token-dependent weights.
  - Sampled-token gradient identity (`neg_grad_weightedOPDObjective_eq`, Equation (6)), log-probability chain rule (`gradient_log_comp_eq`), unbiased importance-weighted per-trajectory surrogate and gradient (`unbiasedSampledLoss_cond_expectation`, `hasFDerivAt_unbiasedSampledLoss`, `neg_grad_unbiasedSampledLoss_eq`), and local log-probability ascent along the teacher correction (`hasDerivAt_log_prob_along_teacherCorrection`, Appendix C.2.2).
- **`Papers/arxiv_2609_38025/BilevelAndReward.lean`**:
  - Bilevel formulation of Dr. OPD (`IsFeasibleWeight`, `innerMinimizers`, `optimisticBilevelValue`, Equation (5) and Appendix C.3) and invariance of inner minimizers when exact teacher matching is attainable (`innerMinimizers_eq_of_exact_matching`, Appendix C.3).
  - Unnormalized token-occupancy measure `μ` (`tokenOccupancyMeasure`, `lintegral_tokenOccupancyMeasure`, `integral_tokenOccupancyMeasure`, `tokenOccupancyMeasure_univ`, Appendix C.1), local regularity assumptions (`LocalRegularity`, Assumption 6, Appendix C.1), and one-step descent of the lower-level loss (`lowerLevel_oneStepUpdate_le_half`, Appendix C.2.3).
  - Token credit `c_t = g_tᵀ ∇R(θ_vani^+)` (`tokenCredit`, Equation (8)), functional Gâteaux derivative of `w ↦ R(θ^+(w))` at `w = 1` (`hasDerivAt_reward_oneStepUpdate`, Appendix C.4), and atomic coordinate sensitivity (`hasDerivAt_reward_oneStepUpdate_atom`, Appendix C.4).
  - Second-moment control of the response shift (`norm_oneStepUpdate_sub_vanilla_sq_le`) and quadratic lower-bound surrogate on `R(θ^+(w))` (`reward_oneStepUpdate_ge_surrogate`, Proposition 4, Equation (9), Appendix C.5).
  - Closed-form clipped weight update `w_t^+ = clip(1 + λ c_t, w_min, w_max)` (`optimalWeight`, Equation (10)), pointwise optimality (`surrogate_le_at_optimalWeight`), reward-improvement guarantee over vanilla OPD (`reward_improvement_over_vanilla`, Theorem 5, Equation (11), Appendix C.6), strict improvement characterization (`reward_improvement_bound_pos_iff`), and a concrete non-vacuity witness (`nonvacuity_reward_improvement_witness`).
- **`Papers/arxiv_2609_38025/PracticalAlgorithm.lean`**:
  - Teacher log-ratio discrepancy `d_t` (`tokenDiscrepancy`, Equation (12)) and forward-mode Jacobian--vector product (JVP) directional-derivative identity (`practicalCredit_eq_tokenDiscrepancy_mul_deriv`, Equation (13)).
  - GRPO group-relative advantages (`groupMeanReward`, `groupStdReward`, `groupRelativeAdvantage`) and length-normalized reward direction (`lengthNormalizedRewardDirection`, Appendix B.1).
  - Separate reward first-moment recurrence and AdamW second-moment preconditioned credit direction (`rewardMomentumSeq`, `adamwCreditDirection`, Appendix B.2) built on `Optimization.AdamParams` and `Optimization.AdamState` from `PaperLib.Optimization.FirstOrder.Adam`.
  - Per-prompt RMS credit normalization and positive weight clipping (`rmsCreditScale`, `practicalClippedWeight`, Equation (14), Appendix B.3), single-round iterative solver (`drOpdRound`, Algorithm 1), reduction to vanilla OPD under uniform group rewards (`drOpdRound_eq_vanilla_of_zero_advantage`), and a concrete two-token softmax witness (`practicalAlgorithm_nontrivial_witness`).

## Formalization Notes

- **Theorem and assumption numbering**: The source preprint declares `theorem`, `proposition`, `definition`, and `assumption` on a single shared LaTeX counter, yielding Definition 1, Definition 2, Theorem 3, Proposition 4, Theorem 5, and Assumption 6. All references in this README follow the compiled preprint numbering.
- **Concrete witnesses**: In addition to the general theorems, the formalization includes concrete nontrivial witnesses (`uncorrectedWeightedKL_counterexample`, `nonvacuity_reward_improvement_witness`, and `practicalAlgorithm_nontrivial_witness`) demonstrating satisfiability of the hypotheses and necessity of the generalized KL linear correction.

## Scope

- Every theorem, lemma, and witness in this formalization compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.
- The formalization covers all mathematical definitions, theorems, propositions, algorithms, and derivations in Sections 2–4 and Appendices B–C of `arXiv:2609.38025v1`. Empirical benchmark evaluations, training curves, and hyperparameter tables on Qwen3 models (Section 5, Appendix A, and Appendix D) are experimental studies outside the mathematical theorem scope.
