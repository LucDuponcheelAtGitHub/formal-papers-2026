# All Substitution Is Local

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nidhish Shah, Shaurjya Mandal, and Asfandyar Azhar, *"All Substitution Is Local"* (`arXiv:2604.01443v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *All Substitution Is Local*
- **Author(s)**: Nidhish Shah, Shaurjya Mandal, Asfandyar Azhar
- **Copyright**: Copyright © 2026 Nidhish Shah, Shaurjya Mandal, Asfandyar Azhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01443 (`arXiv:2604.01443v1`); arXiv econ.TH (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

This formalization covers all definitions, propositions, corollaries, theorems, remarks, appendices, tables, and numerical phase-transition ray calculations from `arXiv:2604.01443v1`:

1. **Finite-Action Bayesian Decision Problems & Value of Information (`PaperLib.Probability.Bayesian.ValueOfInformation`)**:
   - Finite-state observation channels (`ProbabilityTheory.ObsChannel`), deterministic and uninformative channels, conditionally independent products (`ObsChannel.prod`, `ObsChannel.IsCondIndep`), coordinate projections (`ObsChannel.fst`, `ObsChannel.snd`), and Markov kernel realizations (`ObsChannel.toKernel`).
   - Marginal observation probabilities (`ProbabilityTheory.marginalProb`), Bayesian posteriors (`ProbabilityTheory.discretePosterior`, `ProbabilityTheory.totalPosterior`), and the Bayesian posterior martingale identity (`ProbabilityTheory.sum_marginalProb_smul_totalPosterior_eq`).
   - Subgradient Bregman divergences (`ProbabilityTheory.bregmanDiv`, `ProbabilityTheory.expectedBregmanDiv`) bridged to `TauCeti.subdifferential`, Jensen gaps (`ProbabilityTheory.jensenGap`), and the Bregman–martingale identity (`ProbabilityTheory.expectedBregmanDiv_eq_jensenGap`).
   - Expected rewards (`ProbabilityTheory.expectedReward`), piecewise-linear convex optimal value functions (`ProbabilityTheory.optimalValue`), convex polyhedral and compact decision regions (`ProbabilityTheory.decisionRegion`, `ProbabilityTheory.interiorDecisionRegion`), expected regret (`ProbabilityTheory.regret`), and Value of Information (`ProbabilityTheory.valueOfInfo`).

2. **Second-Order Interaction & Localization Principle (`Papers.arxiv_2604_01443.Interaction`)**:
   - **Definition 1**: Second-order pointwise interaction $\Delta\mathrm{VoI}(j \mid i, b)$ (`Papers.arxiv_2604_01443.deltaVoI`).
   - **Auxiliary functions & constructive subgradients (Equations (1)–(3))**: `postValue` ($g$), `postValuePWLC`, `priorValue` ($h$), convexity theorems, and explicit subgradient selectors `postValueSubgrad` and `priorValueSubgrad` in `TauCeti.subdifferential`.
   - **Proposition 2**: Decomposition $\Delta\mathrm{VoI}(j \mid i, b) = \mathbb{E}[D_g(\hat{b}, b)] - \mathbb{E}[D_h(\hat{b}, b)]$ (`bregman_decomposition` and `bregman_decomposition_of_mem_subdifferential`) into non-negative `complementForce` and `substituteForce`.
   - **Conditional independence & joint channels**: `jointInteraction`, `deltaVoI_eq_jointInteraction_prod`, and `deltaVoI_eq_jointInteraction_of_isCondIndep`.
   - **Corollary 3**: Invariance under separate per-use channel costs (`netVoI`, `netDeltaVoI`, `netDeltaVoI_eq_deltaVoI`) and constant reward shifts (`deltaVoI_reward_add_const`).
   - **Theorem 4 & Remark 5**: Whenever all positive-probability posteriors of channel $i$ stay in a closed decision region $\mathcal{D}_a$, channel $i$ is decision-irrelevant (`voi_eq_zero_of_forall_posterior_mem`), `substituteForce` vanishes (`substituteForce_eq_zero_of_forall_posterior_mem`), and $\Delta\mathrm{VoI}(j \mid i, b) \ge 0$ (`interior_complementarity`), together with the correlated joint-channel extension `jointInteraction_nonneg_of_forall_posterior_mem`.
   - **Theorem 6**: Whenever $\Delta\mathrm{VoI}(j \mid i, b) < 0$, `substituteForce` is strictly positive (`substituteForce_pos_of_deltaVoI_lt_zero`) and at least one positive-probability posterior of channel $i$ crosses into a different decision region (`substitution_requires_boundary_crossing`, `exists_posterior_disjoint_decisionRegions_of_mem_interior_of_deltaVoI_lt_zero`), together with the correlated joint-channel converse `exists_posterior_notMem_decisionRegion_of_jointInteraction_lt_zero`.

3. **Piecewise-Linear Structure & Regret Interpretation (`Papers.arxiv_2604_01443.PolyhedralAndRegret`)**:
   - **Theorem A**: Unnormalized posterior-value cancellation (`unnorm_posterior_value`), alternating-sum PWLC extension `deltaVoIPWLC` agreeing with `deltaVoI` on the nonnegative orthant (`deltaVoI_eq_pwlc_alternating_sum`), piecewise-affinity (`isPiecewiseAffineOn_deltaVoI` via `TauCeti.IsPiecewiseAffineOn`), piecewise-linearity (`isPLOn_deltaVoI` via `TauCeti.IsPLOn`), and continuity (`continuousOn_deltaVoI`) on the probability simplex.
   - **Appendix B**: Identification of the prior-value Bregman divergence with expected regret on $\mathcal{D}_a$ (`bregmanDiv_priorValue_eq_regret`) and identification of `substituteForce` with expected posterior regret (`substituteForce_eq_expectedPost_regret`).

4. **Worked Example & Ray Phase Transition (`Papers.arxiv_2604_01443.WorkedExample`)**:
   - **Table 1 & Table 2**: Exact three-state, three-action reward matrix `exampleReward` and binary observation channels `exampleChannelI`, `exampleChannelJ`, `exampleJointChannel`, together with exact rational proofs at `beliefOne` ($b_1$, interior complementarity, $\Delta\mathrm{VoI} = 3/176$), `beliefTwo` ($b_2$, boundary complementarity, $\Delta\mathrm{VoI} = 5/64$), and `beliefThree` ($b_3$, substitution on the $a_0 / a_1$ boundary, $\Delta\mathrm{VoI} = -77/32$).
   - **Remark 7**: Strict positivity of the squared-norm Jensen gap under channel $i$ at $b_1$ (`jensenGap_sqNorm_exampleChannelI_beliefOne_pos`), contrasting with the vanishing substitute force on the affine patch $\mathcal{D}_2$.
   - **Figure 2 ray**: Exact piecewise-linear analysis along `rayBelief` $b(t) = (1/4 + t, 1/6, 7/12 - t)$ for $t \in [0, 7/60]$, locating the kink in channel $j$'s post-observation value at $t = 17/180$, the exact interaction boundary $\Delta\mathrm{VoI} = 0$ at $t = 73/708$ (`deltaVoI_rayBelief_interactionBoundary`), and the strict ordering $73/708 < 7/60$ (`interactionBoundary_lt_decisionBoundary`) preceding the $\mathcal{D}_0 / \mathcal{D}_2$ decision boundary.

## Source-to-Module Correspondence

| Source Reference | Description | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2 | Finite decision problem, channels, VoI | `PaperLib.Probability.Bayesian.ValueOfInformation` (`ObsChannel`, `marginalProb`, `discretePosterior`, `expectedReward`, `optimalValue`, `decisionRegion`, `valueOfInfo`) |
| Definition 1 | Second-order interaction $\Delta\mathrm{VoI}$ | `Papers/arxiv_2604_01443/Interaction.lean` (`deltaVoI`, `deltaVoI_def`) |
| Equations (1)–(3) | Auxiliary functions $g, h$ & Bregman–martingale identity | `Papers/arxiv_2604_01443/Interaction.lean` (`postValue`, `postValuePWLC`, `priorValue`, `postValueSubgrad`, `priorValueSubgrad`), `PaperLib.Probability.Bayesian.ValueOfInformation` (`expectedBregmanDiv_eq_jensenGap`) |
| Proposition 2 | Bregman decomposition into complement & substitute forces | `Papers/arxiv_2604_01443/Interaction.lean` (`complementForce`, `substituteForce`, `bregman_decomposition`, `bregman_decomposition_of_mem_subdifferential`) |
| Sections 2–3 | Conditional independence & joint-channel reduction | `Papers/arxiv_2604_01443/Interaction.lean` (`jointInteraction`, `deltaVoI_eq_jointInteraction_prod`, `deltaVoI_eq_jointInteraction_of_isCondIndep`) |
| Corollary 3 | Independence from channel costs & constant shifts | `Papers/arxiv_2604_01443/Interaction.lean` (`netVoI`, `netDeltaVoI`, `netDeltaVoI_eq_deltaVoI`, `deltaVoI_reward_add_const`) |
| Theorem 4 & Remark 5 | Interior complementarity & decision-irrelevance | `Papers/arxiv_2604_01443/Interaction.lean` (`voi_eq_zero_of_forall_posterior_mem`, `interior_complementarity`, `jointInteraction_nonneg_of_forall_posterior_mem`) |
| Theorem 6 | Converse: substitution requires boundary crossing | `Papers/arxiv_2604_01443/Interaction.lean` (`substituteForce_pos_of_deltaVoI_lt_zero`, `substitution_requires_boundary_crossing`, `exists_posterior_disjoint_decisionRegions_of_mem_interior_of_deltaVoI_lt_zero`) |
| Appendix A / Theorem A | Piecewise-linear structure of $\Delta\mathrm{VoI}$ | `Papers/arxiv_2604_01443/PolyhedralAndRegret.lean` (`unnorm_posterior_value`, `deltaVoIPWLC`, `deltaVoI_eq_pwlc_alternating_sum`, `isPiecewiseAffineOn_deltaVoI`, `isPLOn_deltaVoI`, `continuousOn_deltaVoI`) |
| Appendix B | Regret interpretation of $D_h$ and substitute force | `Papers/arxiv_2604_01443/PolyhedralAndRegret.lean` (`bregmanDiv_priorValue_eq_regret`, `substituteForce_eq_expectedPost_regret`) |
| Section 4 (Tables 1 & 2) | Three-state, three-action example at $b_1, b_2, b_3$ | `Papers/arxiv_2604_01443/WorkedExample.lean` (`exampleReward`, `exampleChannelI`, `exampleChannelJ`, `deltaVoI_beliefOne`, `deltaVoI_beliefTwo`, `deltaVoI_beliefThree`) |
| Remark 7 | PWLC specificity vs. strictly convex divergence | `Papers/arxiv_2604_01443/WorkedExample.lean` (`totalPosterior_exampleChannelI_beliefOne_ne`, `jensenGap_sqNorm_exampleChannelI_beliefOne_pos`) |
| Figure 2 | Ray phase transition $b(t)$ ($t = 73/708 < 7/60$) | `Papers/arxiv_2604_01443/WorkedExample.lean` (`rayBelief`, `complementForce_rayBelief_eq_of_le`, `complementForce_rayBelief_eq`, `substituteForce_rayBelief_eq`, `deltaVoI_rayBelief_interactionBoundary`, `interactionBoundary_lt_decisionBoundary`) |

## Build Verification

```bash
lake build PaperLib.Probability.Bayesian.ValueOfInformation
```

## Related formalizations

- **nidhishs/all-substitution-is-local (Lean 4 formalization by Nidhish Shah, Shaurjya Mandal, and Asfandyar Azhar)** ([https://github.com/nidhishs/residual-expertise-is-not-decision-value/tree/archive/all-substitution-is-local](https://github.com/nidhishs/residual-expertise-is-not-decision-value/tree/archive/all-substitution-is-local)) — Authors' original Lean 4 formalization accompanying arXiv:2604.01443 (2026), preserved on the archive/all-substitution-is-local branch of the renamed repository (https://github.com/nidhishs/all-substitution-is-local); this Lean 4 package is an independent AI-generated formalization from the paper.
