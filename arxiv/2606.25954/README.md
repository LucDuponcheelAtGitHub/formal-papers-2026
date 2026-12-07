# Measurable Majorities Are Not Finitely Axiomatizable (`arXiv:2606.25954v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Measurable Majorities Are Not Finitely Axiomatizable* by Lawrence S. Moss and Arthur Paul Pedersen (`arXiv:2606.25954v1`).

## Source & Attribution

- **Title**: *Measurable Majorities Are Not Finitely Axiomatizable*
- **Author(s)**: Lawrence S. Moss, Arthur Paul Pedersen
- **Copyright**: Copyright © 2026 Lawrence S. Moss, Arthur Paul Pedersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25954 (`arXiv:2606.25954v1`); arXiv econ.TH (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, constructions, intermediate lemmas, Theorem 7.1 (`exists_maximalFrame_incoherenceIndex_eq`), Corollary 7.2 (`not_exists_uniform_bound_incoherenceIndex` and `middleLayerFamily_b25_properties`), the frame-theoretic bounded-coherence non-measurability theorem (`exists_maximal_coherentUpTo_not_measurable`), the coherence-to-measurability implication (`SocialDecisionFrame.isMeasurable_of_isCoherent`), semantic bounded-coherence reflection (`validOnMeasurable_bounded_coherence`), and Corollary 7.3 (`not_finitely_axiomatizable_measurable_nonempty` and `not_finitely_axiomatizable_measurable`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and without external megatheorem declarations or conditional proof-system hypotheses.

Specifically, rather than taking completeness and bounded-coherence soundness of the proof system from Moss and Pedersen (*The Measurable Majority*, Proceedings of LOFT 16, 2026) as an external assumption, `Papers/arxiv_2606_25954/BoundedCoherence.lean` proves semantic bounded-coherence reflection (`validOnMeasurable_bounded_coherence`) directly in Lean from rational Fourier–Motzkin feasibility (`SocialDecisionFrame.isMeasurable_of_isCoherent`), Boolean minterm quotienting, and pigeonhole compactness.

## Module Overview & Source Correspondence

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (Definition 2.1) | `Papers/arxiv_2606_25954/SocialDecisionFrames.lean` | `SocialDecisionFrame`, `SocialDecisionFrame.ties`, `SocialDecisionFrame.IsStandard`, `SocialDecisionFrame.IsMaximal`, `SocialDecisionFrame.IsMaximal.ties_eq_empty` |
| Section 2 (Definitions 2.2–2.3) | `Papers/arxiv_2606_25954/SocialDecisionFrames.lean` | `IsPerfectlyBalanced`, `SocialDecisionFrame.ViolatesCoherence`, `SocialDecisionFrame.IsCoherent`, `SocialDecisionFrame.IsIncoherenceIndex`, `SocialDecisionFrame.IsMaximal.violatesCoherence_iff_balanced`, `SocialDecisionFrame.IsMeasurable`, `SocialDecisionFrame.IsMeasurable.not_exists_balanced_in_majority` |
| Section 3 (Equation (1)) | `Papers/arxiv_2606_25954/SocialDecisionFrames.lean` | `bipolarVec`, `bipolarVec_eq_two_mul_sub_one`, `bipolarVec_compl`, `isPerfectlyBalanced_iff_sum_bipolarVec_eq_zero`, `middleLayerBipolar`, `middleLayerEquivBipolar` |
| Section 4 (Definitions 4.1–4.2) | `Papers/arxiv_2606_25954/CoreConstruction.lean` | `Voter`, `card_voter`, `voterCompl`, `halfCardVoter`, `dictatorBloc`, `card_dictatorBloc`, `dictatorBloc_isPerfectlyBalanced`, `coreVec`, `coreSet`, `sum_coreVec_eq_zero`, `coreVec_ne_neg_coreVec` |
| Section 5 (Lemmas 5.1–5.3) | `Papers/arxiv_2606_25954/CoreConstruction.lean` | `core_balanced_length_dvd`, `core_balanced_length_ge`, `coreSpan_inter_middleLayerBipolar` |
| Section 6 (Lemmas 6.1–6.2) | `Papers/arxiv_2606_25954/HyperplaneAvoidance.lean` | `exists_notMem_biUnion_of_lt_top`, `dotProd`, `zeroSumSubspace`, `coreSpan`, `orthComplementInZeroSum`, `two_le_finrank_orthComplementInZeroSum`, `exists_generic_hyperplane_avoiding_vec` |
| Section 7 (Corollary 7.3) | `Papers/arxiv_2606_25954/BoundedCoherence.lean` | `SocialDecisionFrame.IsCoherentUpTo`, `MajorityTerm`, `MajoritySentence`, `evalTerm`, `ModelsAt`, `ValidInFrame`, `ValidOnMeasurable`, `SocialDecisionFrame.isMeasurable_of_isCoherent`, `validOnMeasurable_bounded_coherence`, `nonvacuity_measurable_fin_four` |
| Section 7 (Theorem 7.1, Corollaries 7.2–7.3) | `Papers/arxiv_2606_25954/MainTheorems.lean` | `tieBreakingBipolar`, `tieBreakingSubsets`, `dictatorBloc_injective`, `maximalFrame`, `maximalFrame_isMaximal`, `maximalFrame_isIncoherenceIndex`, `exists_maximalFrame_incoherenceIndex_eq`, `not_exists_uniform_bound_incoherenceIndex`, `middleLayerFamily_b25_properties`, `exists_maximal_coherentUpTo_not_measurable`, `not_finitely_axiomatizable_measurable_nonempty`, `not_finitely_axiomatizable_measurable`, `nonvacuity_k_one` |
| Umbrella entry point | `Papers/arxiv_2606_25954.lean` | Re-exports all five modules above under `namespace Papers.arxiv_2606_25954` |

## Formalization Notes

- **Lemma 5.2 (`core_balanced_length_ge`)**: In the source preprint, Lemma 5.2 is stated as an alternative reformulation of Lemma 5.1 with minor notational typos: the balancedness hypothesis writes $S_1, \ldots, S_k$ in place of $S_1, \ldots, S_r$, the dictator blocs are written $M_{n(i)}$ in place of $M_{k,n(i)}$, and the conclusion writes $r \ge m$ with $m$ unbound in place of $r \ge 2k + 2$ (and correspondingly, the proof writes $m/2$ in place of $r/2$ and a strict inequality $r = \sum_{a \in [m]} c_a > |[m]| = m$ in place of $\ge$). In `Papers/arxiv_2606_25954/CoreConstruction.lean`, `core_balanced_length_ge` formalizes the intended statement ($2k + 2 \le r$ for any non-empty perfectly balanced sequence $S_1, \ldots, S_r$ of dictator blocs $M_{k,n(i)}$), matching Lemma 5.1.
- **Rational vs. real probability measures (`SocialDecisionFrame.IsMeasurable`)**: In `Papers/arxiv_2606_25954/SocialDecisionFrames.lean`, measurability of a finite social decision frame $F = (W, \mathcal{M})$ is formalized using a rational-valued probability measure $\mu : W \to \mathbb{Q}$ satisfying $\mu(v) \ge 0$, $\sum_{v \in W} \mu(v) = 1$, and $A \in \mathcal{M} \iff \sum_{v \in A} \mu(v) > 1/2$. On a finite electorate $W$, representability by a rational-valued probability measure is equivalent to representability by a real-valued probability measure: any real-valued probability measure representing $F$ solves a finite system of linear inequalities with rational coefficients (with strict inequalities on $\mathcal{M}$ and non-strict equalities on ties), which therefore also admits a rational probability solution (and conversely every rational probability measure embeds into $\mathbb{R}$).
