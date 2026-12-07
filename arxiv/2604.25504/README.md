# The Equivalence of Causal and Noncausal State Information on Bipartite Networks With State-Cognizant Receivers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Amos Lapidoth, Baohua Ni, and Ligong Wang**, *The Equivalence of Causal and Noncausal State Information on Bipartite Networks With State-Cognizant Receivers* (`arXiv:2604.25504v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Paper**: *The Equivalence of Causal and Noncausal State Information on Bipartite Networks With State-Cognizant Receivers*
**Authors**: Amos Lapidoth, Baohua Ni, and Ligong Wang
**Version**: `arXiv:2604.25504v1`

None.

## Source & Attribution

- **Title**: *The Equivalence of Causal and Noncausal State Information on Bipartite Networks With State-Cognizant Receivers*
- **Author(s)**: Amos Lapidoth, Baohua Ni, Ligong Wang
- **Copyright**: Copyright © 2026 Amos Lapidoth, Baohua Ni, Ligong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25504 (`arXiv:2604.25504v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the full mathematical setup, constructions, intermediate lemmas, and main theorem of Sections 2–3 of `arXiv:2604.25504v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Motivational introduction remarks mentioning Shannon strategies, relay channels, and two-way channels are informal context in the source text and have no theorem statements in the paper.

- **Bipartite state-dependent multiterminal networks (`BipartiteStateNetwork`)**:
  Models a network with $k$ transmitters, $\ell$ state-cognizant receivers, $\Sigma$ independent uniformly distributed messages $\{M_\sigma\}_{\sigma \in [1:\Sigma]}$, encoder message routing sets $\mathcal{I}_a \subseteq [1:\Sigma]$, decoder message demand sets $\mathcal{J}_b \subseteq [1:\Sigma]$, single-letter transition law $W(y_1,\dots,y_\ell \mid x_1,\dots,x_k,s)$ using `InformationTheory.DiscreteChannel` (and linked to `InformationTheory.dmcExtend` on constant state sequences), and autonomous blocklength-$n$ state sequence distributions.
- **Weak law of large numbers and conditional memorylessness (`SatisfiesStateWLLN`, `memorylessChannelLaw`)**:
  Formalizes Equation (1), proving that `SatisfiesStateWLLN` holds both for any full-support IID state process `iidStateLaw P_S` (`satisfiesStateWLLN_iidStateLaw`) and for any irreducible finite-state Markov chain (`satisfiesStateWLLN_markovStateLaw_of_isIrreducible`, `satisfiesStateWLLN_matrixMarkov_of_isIrreducible`, matching the ergodic Markov chain remark in Section 2 citing Durrett). Formalizes Equation (2) and proves marginalization of the conditionally memoryless $n$-fold product channel law onto any injective time subsequence (`map_subsequence_memorylessChannelLaw`).
- **Causal and noncausal coding schemes and capacity regions (`CausalCodeFor`, `NoncausalCodeFor`, `causalCapacityRegion`, `noncausalCapacityRegion`)**:
  Formalizes state-cognizant decoders (Equation (3)), causal encoders depending on $\{M_\sigma\}_{\sigma \in \mathcal{I}_a}$ and the state prefix $s^i$ (Equation (4)), noncausal encoders depending on $\{M_\sigma\}_{\sigma \in \mathcal{I}_a}$ and the full state sequence $s^n$ (Equations (5)–(6)), the joint decoding error event $\mathcal{E} = \{\exists b, \sigma : \hat{M}_{b,\sigma} \neq M_\sigma\}$ (Equation (7)), the total error decomposition across state sequences (Equation (10)), nonnegative achievable rate vectors (`IsAchievableCausalRate`, `IsAchievableNoncausalRate`), cyclic-shift message-cardinality reduction (`exists_noncausalCodeFor_le_of_le`, `exists_causalCodeFor_le_of_le`), and the inclusion $\mathcal{C}_{\mathrm{c}} \subseteq \mathcal{C}_{\mathrm{nc}}$.
- **Equivalence of causal and noncausal capacity regions (`causalCapacityRegion_eq_noncausalCapacityRegion`, Theorem 1)**:
  Formalizes the strongly typical state set `InformationTheory.stronglyTypicalSet` ($\mathcal{T}^{(n)}_\delta(P_S)$) and its WLLN probability concentration $\Pr\{S^n \in \mathcal{T}^{(n)}_\delta(P_S)\} > 1/2$ (Equation (9)), selection of a reference typical sequence $\tilde{s}^n \in \mathcal{T}^{(n)}_\delta(P_S)$ with $\mathrm{Pr}_{\mathrm{nc}}\{\mathcal{E} \mid S^n = \tilde{s}^n\} < 2p$ (Equations (11a)–(11b)), the state-occurrence grouping bijection $\tilde{g}$ (Equation (15), `stateTimeEquiv`), causal matching `causalMatchIndex` ($\kappa$) and reverse embedding `causalMatchInv` ($\kappa^{-1}$) on the no-fail event `noFailEvent` ($\mathcal{A}$, Equations (13) and (20)), the constructed blocklength-$\bar{n}$ causal scheme `constructedCausalCodeFor` (Equations (19) and (21)–(22)), conditional error equivalence on $\mathcal{A}$ (Equation (23), `causalCondErrorProbOnEvent_noFailEvent`), the $3p$ causal error bound (Equations (24)–(27), `causalErrorProb_constructedCausalCodeFor_lt_three_mul`), causal achievability of $(R_\sigma / (1 + 2\delta))_{\sigma \in [1:\Sigma]}$, Theorem 1 (Equation (8): $\mathcal{C}_{\mathrm{c}} = \mathcal{C}_{\mathrm{nc}}$), and joint intended-domain non-vacuity witnesses on the Figure 1 network for both IID and non-IID irreducible Markov state processes.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Network model, Fig. 1, Eq. (2), Eqs. (3)–(6) | `Papers.arxiv_2604_25504.Defs` | `BipartiteStateNetwork`, `IsValidMessageRouting`, `fig1EncoderMsgs`, `fig1DecoderMsgs`, `isValidMessageRouting_fig1`, `memorylessChannelLaw`, `memorylessChannelLaw_const_state`, `msgCard`, `rateMsgCard`, `CausalCodeFor`, `NoncausalCodeFor`, `CausalCodeFor.toNoncausalCodeFor` |
| Section 2: Error event Eq. (7), Eq. (10), achievable rates, capacity regions, $\mathcal{C}_{\mathrm{c}} \subseteq \mathcal{C}_{\mathrm{nc}}$ | `Papers.arxiv_2604_25504.Capacity` | `isErrorOutcome`, `uniformMsgPMF`, `condErrorProbGivenMsgState`, `noncausalCondErrorProb`, `causalCondErrorProb`, `noncausalErrorProb`, `causalErrorProb`, `IsAchievableCausalRate`, `IsAchievableNoncausalRate`, `causalCapacityRegion`, `noncausalCapacityRegion`, `causalCapacityRegion_subset_noncausalCapacityRegion` |
| Section 2 Eq. (1), Section 3 Eqs. (14)–(15) ($\tilde{P}_S$ and $\tilde{g}$ bijection), IID & Markov WLLN verification | `Papers.arxiv_2604_25504.StateProcess` | `prefixRank`, `prefixStateCount`, `occCount_statePrefix`, `StateOccurrenceIdx`, `stateTimeEquiv`, `SatisfiesStateWLLN`, `iidStateLaw`, `satisfiesStateWLLN_iidStateLaw`, `markovStateLaw`, `satisfiesStateWLLN_markovStateLaw_of_isIrreducible`, `satisfiesStateWLLN_matrixMarkov_of_isIrreducible` |
| Section 2–3: Memoryless subsequence marginalization, cyclic-shift cardinality reduction, interior achievability | `Papers.arxiv_2604_25504.ChannelReduction` | `map_subsequence_memorylessChannelLaw`, `exists_noncausalCodeFor_le_of_le`, `exists_causalCodeFor_le_of_le`, `IsAchievableNoncausalRate.mono`, `IsAchievableCausalRate.mono`, `isAchievableNoncausalRate_of_mem_interior_noncausalCapacityRegion` |
| Section 3 Eqs. (12)–(27): reindexed codes, $\kappa$, $\kappa^{-1}$, constructed scheme, $3p$ bound | `Papers.arxiv_2604_25504.CausalScheme` | `reindexedNoncausalEnc`, `reindexedDecoder`, `causalMatchIndex`, `IsNoFailStateSeq`, `noFailEvent`, `causalMatchInv`, `constructedCausalCodeFor`, `causalCondErrorProb_constructedCausalCodeFor`, `causalCondErrorProbOnEvent_noFailEvent`, `causalErrorProb_constructedCausalCodeFor_lt_three_mul` |
| Section 3: Eqs. (9), (11a)–(11b), Theorem 1 (Eq. (8)), Fig. 1 IID & Markov non-vacuity witnesses | `Papers.arxiv_2604_25504.MainResult` | `exists_typical_state_seq_condErrorProb_lt`, `baseBlocklength`, `stronglyTypicalSet_subset_noFailEvent`, `isAchievableCausalRate_div_of_isAchievableNoncausalRate`, `noncausalCapacityRegion_subset_causalCapacityRegion`, `causalCapacityRegion_eq_noncausalCapacityRegion`, `fig1IIDNetwork_joint_nonvacuity`, `fig1MarkovNetwork_joint_nonvacuity` |
| General empirical typicality & product marginalization library | `PaperLib.InformationTheory.Entropy.Typicality` | `PMF.map_pi_comp_injective`, `InformationTheory.empiricalFreq`, `InformationTheory.stronglyTypicalSet`, `InformationTheory.SatisfiesEmpiricalWLLN`, `InformationTheory.eventually_toOuterMeasure_stronglyTypicalSet_gt_half`, `InformationTheory.satisfiesEmpiricalWLLN_pi_const` |
| Root export module | `Papers.arxiv_2604_25504` | Re-exports `Papers.arxiv_2604_25504.MainResult` (and transitively all paper modules) |
