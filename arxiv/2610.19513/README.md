# High-Probability Regret Bounds for Feel-Good Thompson Sampling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xuheng Li, Qingyue Zhao, and Quanquan Gu, *High-Probability Regret Bounds for Feel-Good Thompson Sampling* (`arXiv:2610.19513v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *High-Probability Regret Bounds for Feel-Good Thompson Sampling*
- **Author(s)**: Xuheng Li, Qingyue Zhao, Quanquan Gu
- **Copyright**: Copyright © 2026 Xuheng Li, Qingyue Zhao, Quanquan Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.19513 (`arXiv:2610.19513v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, auxiliary lemmas, main regret theorems, and linear contextual bandit specializations in `arXiv:2610.19513v1` under standard Lean axioms:

- **General contextual bandit model (`Defs.lean`)**: Formalizes the sequential contextual bandit setting over horizon $T \ge 1$ (`ContextualBandit`), the conditional sub-Gaussian noise assumption (`IsCondSubgaussianNoise`), cumulative pseudo-regret (`regret`), squared prediction error (`ls`), feel-good exploration term (`fg`), cumulative (Type-A) and current-step (Type-B) FGTS posteriors (`posteriorA`, `posteriorB`, including equivalence with the uncentered raw-reward posteriors), prior ball coverage (`priorBall`, `priorBallMass`, `condPrior`), and the Type-A and Type-B decoupling coefficients (`decouplingCoeffA`, `decouplingCoeffB`).
- **Cumulative (Type-A) FGTS (`TypeAFGTS.lean`)**: Proves the conditional normalizer supermartingale inequality (`normConstA_condExp_succ_le`), the telescoping product expectation bound and Markov quantile bound (`sum_condPosteriorLossA_high_prob`), the Donsker–Varadhan log-normalizer lower bound (`neg_log_normConstA_high_prob`), the conditional decoupling regret decomposition (`regret_typeA_decoupling_high_prob`), and the high-probability regret theorem (`regret_high_prob_typeA` and deterministic-upper-bound form `regret_high_prob_typeA_of_bounds`).
- **Current-step (Type-B) FGTS (`TypeBFGTS.lean`)**: Proves the pathwise conditional-prior normalizer bound (`inv_normConstB_le`), the centered exponential supermartingale bound (`integral_exp_typeB_martingale_le`), the single-round posterior loss concentration (`typeB_round_loss_high_prob`), and the high-probability regret theorem (`regret_high_prob_typeB` and deterministic-upper-bound form `regret_high_prob_typeB_of_bounds`).
- **Linear contextual bandits & non-vacuity (`LinearBandit.lean`, `Examples.lean`)**: Specializes to $d$-dimensional linear rewards on `EuclideanSpace ℝ (Fin d)` with uniform unit-ball prior (`uniformBallPrior`), proving $\mathrm{dc} \le d$ (`decouplingCoeffA_linear_le`), $\mathrm{dc}_T \le 64 d \log(2T)$ (`decouplingCoeffB_linear_le`), prior coverage $\log p_0^{-1}(\mathcal{F}_{1/T}) \le d \log(2T)$ (`log_inv_uniformBallPrior_le`), the $\tilde{O}(d\sqrt{T})$ high-probability regret bounds (`linear_contextual_bandit_regret_typeA`, `linear_contextual_bandit_regret_typeB`), and concrete sequential linear bandit instantiations (`exists_nondegenerate_typeA_linear_bandit`, `exists_nondegenerate_typeB_linear_bandit`).

## Source-to-Module Mapping

| Paper Section / Label | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3.1, `\label{ass:subgaussian}` | `Papers/arxiv_2610_19513/Defs.lean` | `ContextualBandit`, `IsCondSubgaussianNoise`, `regret` |
| Section 3.2, `\eqref{eq:def_PtA}`–`\eqref{eq:def_ZtB}` | `Papers/arxiv_2610_19513/Defs.lean` | `ls`, `fg`, `normConstA`, `posteriorA`, `normConstB`, `posteriorB`, `IsTypeAPosterior`, `IsTypeBPosterior` |
| Section 4.1, `\label{def:dc_B}` | `Papers/arxiv_2610_19513/Defs.lean` | `priorBall`, `priorBallMass`, `condPrior`, `decouplingCoeffA`, `decouplingCoeffB` |
| Section 4.1 (Linear decoupling & prior coverage) | `Papers/arxiv_2610_19513/LinearBandit.lean` | `linearEval`, `uniformBallPrior`, `decouplingCoeffA_linear_le`, `decouplingCoeffB_linear_le`, `log_inv_uniformBallPrior_le` |
| Section 4.2, `\label{thm:A}` | `Papers/arxiv_2610_19513/TypeAFGTS.lean` | `regret_high_prob_typeA_of_bounds`, `regret_high_prob_typeA` |
| Section 4.2 (Linear Type-A specialization) | `Papers/arxiv_2610_19513/Examples.lean` | `linear_contextual_bandit_regret_typeA` |
| Section 4.3, `\label{thm:B}` | `Papers/arxiv_2610_19513/TypeBFGTS.lean` | `regret_high_prob_typeB_of_bounds`, `regret_high_prob_typeB` |
| Section 4.3 (Linear Type-B specialization) | `Papers/arxiv_2610_19513/Examples.lean` | `linear_contextual_bandit_regret_typeB` |
| Section 5.1, Appendix A.1, `\eqref{eq:overview_A_regret}` | `Papers/arxiv_2610_19513/TypeAFGTS.lean` | `regret_typeA_decoupling_high_prob`, `sum_condPosteriorLossA_high_prob` |
| Section 5.2, Appendix A.2, `\eqref{eq:B_0}`, `\eqref{eq:B_1}` | `Papers/arxiv_2610_19513/TypeBFGTS.lean` | `integral_exp_typeB_round_loss_le`, `typeB_round_loss_high_prob` |
| Appendix B.1, `\label{lemma:telescope}` | `Papers/arxiv_2610_19513/TypeAFGTS.lean` | `normConstA_condExp_succ_le` |
| Appendix B.2, `\label{lemma:ZTA}` | `Papers/arxiv_2610_19513/TypeAFGTS.lean` | `neg_log_normConstA_high_prob` |
| Appendix B.3, `\label{lemma:B_Zt}` | `Papers/arxiv_2610_19513/TypeBFGTS.lean` | `inv_normConstB_le` |
| Appendix B.4, `\label{lemma:B_supermartingle}` | `Papers/arxiv_2610_19513/TypeBFGTS.lean` | `integral_exp_typeB_martingale_le` |
| Appendix C, `\label{lemma:subgaussian}` | `Papers/arxiv_2610_19513/Auxiliary.lean` | `donsker_varadhan_le`, `donsker_varadhan_eq_tilted`, `subgaussian_sum_tail`, `subgaussian_sum_high_prob` |

## Formalization Notes

None. All compiled mathematical definitions, lemmas, and theorems in `arXiv:2610.19513v1` were formalized faithfully without discrepancy.
