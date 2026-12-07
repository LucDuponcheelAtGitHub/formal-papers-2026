# Counterfactual Spaces (`arXiv:2601.00507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junhyung Park, Fanny Yang, and Thomas Icard, *Counterfactual Spaces*,
`arXiv:2601.00507v1` (2026). Every definition, example, remark, proposition, and theorem in the
compiled manuscript (Sections 1–6 and Appendices A–C) is formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero
unproved hypotheses.

## Source & Attribution

- **Title**: *Counterfactual Spaces*
- **Author(s)**: Junhyung Park, Fanny Yang, Thomas Icard
- **Copyright**: Copyright © 2026 Junhyung Park, Fanny Yang, Thomas Icard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00507 (`arXiv:2601.00507v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations specific to `arXiv:2601.00507v1` live inside `namespace Papers.arxiv_2601_00507`
and interoperate directly with `Mathlib`'s measure, kernel, and conditional-expectation libraries,
`ProbabilityTheory.SubsigmaCondIndep` (`PaperLib.Probability.GraphicalModel.Graphoid`),
`ProbabilityTheory.realizedOutcome` / `ProbabilityTheory.avgTreatmentEffect`
(`PaperLib.Statistics.Causal.PotentialOutcome`), and `ProbabilityTheory.CausalSpace`
(`PaperLib.Statistics.Causal.CausalSpace`). All proofs depend solely on standard Lean axioms.

## Formalization Notes

None.

## Section-to-Module Mapping

| Manuscript Section | Lean Module(s) | Key Formalized Content |
| :--- | :--- | :--- |
| Section 1 (Figure 1) | `CounterfactualCausal.lean`, `CounterfactualProbability.lean` | Orthogonal square relating probability spaces (`CounterfactualProbSpace.prod`, `CounterfactualProbSpace.prod_worldsIndep`), causal spaces (`CausalSpace.ofObs`), counterfactual probability spaces (`toCounterfactualProbSpace`), and counterfactual causal spaces (`CounterfactualCausalSpace.ofObs`, `toCounterfactualCausalSpace`, `toCounterfactualCausalSpace_of_obs_map`). |
| Section 2.1 | `Basic.lean` | Conditional probability $\mathbb{P}_G(A)$ (`ProbabilityTheory.cond`) and $\mathbb{P}_{\mathscr{G}}(\cdot, A)$ (`condProbSigma`), conditional independence given events and sub-$\sigma$-algebras, almost-sure equality (`AlmostSureEq`, `CondAlmostSureEq`), redundancy of $\mathscr{G}$-conditional almost-sure equality (`condProbSigma_symmDiff_ae_eq_zero_iff`), and sub-$\sigma$-algebra determination and synchronisation (`SigmaDeterminedBy`, `SigmaSynchronised`). |
| Section 2.2 | `PaperLib/Statistics/Causal/CausalSpace.lean`, `DormantEffect.lean` | Measure-theoretic causal spaces (`ProbabilityTheory.CausalSpace`), stochastic and Dirac interventions, marginalisation, active/dormant/zero unconditional and conditional causal effects, marginalisation invariance of active effects (`hasActiveCausalEffect_marginalize_iff`, `hasActiveCausalEffect_of_measurableSet_cylinderEvents`), and the $\{0,1\}^3$ dormant-effect space (`dormantCausalSpace`). |
| Section 3 | `CounterfactualProbability.lean` | Two-world `CounterfactualProbSpace`, factual/counterfactual/cross-world event and sub-$\sigma$-algebra classification (`factualSigma_inf_counterfactualSigma_eq_bot`), world independence (`WorldsIndep`), world synchronisation (`WorldsSynchronised`, `WorldsCondSynchronised`), symmetry (`IsSymmetric`), and concrete models (`coinIndepSpace`, `coinSyncSpace`, `diseaseSpace`, `diseaseAsymSpace`, `examObsSpace`, `starSpace`, `starLatentMeasure`). |
| Section 4.1 & Prop. 4.8 | `CounterfactualCausal.lean`, `ExamCausalExample.lean` | `CounterfactualCausalSpace`, equivalence of the cross-world kernel axiom with `HasNoCausalEffectSigma`, stochastic interventions (`intervene`, `thm_intervention`), world swap, coordinate marginalisation (`marginalize`, `hasNoCausalEffect_marginalize`), symmetry (`IsSymmetric`), absence of cross-world conditional causal effects when intervening in one world and conditioning in the other (`no_cross_world_condCausalEffect_factual_to_counterfactual`), and the 16-kernel symmetric `examCausalSpace` with queries (a)–(d), single-world asymmetry (`examCausalSpace_intervene_cfClass_not_isSymmetric`), and cross-world conditional causal effect (`examCausalSpace_cross_world_condCausalEffect`). |
| Section 4.2 & Props. 4.11–4.12 | `CausalSynchronisation.lean` | Causal equality (`CausallyEqual`) and causal synchronisation (`CausallySynchronised`), two-world intervention asymmetry (`causallyIndepSet_of_intervened_coords`, `not_worldsCausallySynchronised_of_nontrivial_factual`), and preservation of conditional/unconditional independence (`prop_independence_preserved_event`, `prop_independence_preserved_subsigma`, `prop_independence_preserved_condIndep`, `prop_independence_preserved_worlds`) and synchronisation (`prop_synchronisation_preserved_event`, `prop_synchronisation_preserved_subsigma`, `prop_synchronisation_preserved_worlds`) after intervention. |
| Section 5 & Thm. 5.4 | `MultipleWorlds.lean`, `CounterfactualCausal.lean` | $N$-way counterfactual probability spaces (`NWayCounterfactualProbSpace`) and causal spaces (`NWayCounterfactualCausalSpace`), $1$-way and $2$-way (`Bool` and `Fin 2`) bridges, stochastic interventions, and the $N$-way intervention closure theorem (`thm_nway_interventions`). |
| Section 6.1 | `StructuralCausalModel.lean`, `SCMToCounterfactual.lean` | Measure-theoretic `StructuralCausalModel` (with `ProbabilityTheory.RecursiveSCM` bridge `ofRecursiveSCM` / `toUniquelySolvableOfRecursiveSCM`), `UniquelySolvableSCM`, canonical well-founded recursive solvability (`toUniquelySolvableOfWellFounded`), twin-submodel counterfactual laws, abduction–action–prediction, `BacktrackingSCM` (with uniqueness `BacktrackingSCM.eq_toCounterfactualProbSpace_of_prod`), canonical embedding `UniquelySolvableSCM.toCounterfactualCausalSpace` with rectangle uniqueness (`eq_toCounterfactualCausalSpace_of_rect`), and strict generalisation (`not_exists_scm_toCounterfactualCausalSpace_eq_examCausalSpace`). |
| Section 6.2 | `PotentialOutcomes.lean` | General Rubin `PotentialOutcomesModel` (plus `ofRegimeSubscripts`), canonical $(N + 1)$-way counterfactual probability space (`toNWayCounterfactualProbSpace`), coordinate-rectangle integral identity and rectangle-extension uniqueness (`toNWayCounterfactualProbSpace_obs_coordRect`, `eq_toNWayCounterfactualProbSpace_of_coordRect`), and $3$-way binary-treatment specialization (`ofBinaryTreatment`). |
| Appendix A | `ActualCausality.lean`, `ExamCausalExample.lean` | AC1–AC3 actual causality under Original, Updated, and Modified Halpern–Pearl and Beckers' Definition 2 (`IsActualCauseOriginalHP`, `IsActualCauseUpdatedHP`, `IsActualCauseModifiedHP`, `IsActualCauseBeckers`), implication hierarchy, simultaneous witness on `concreteBinarySCM`, cyclic exam kernel (`examDoPassGrid`), observational underdetermination (`examCausalSpace_obs_underdetermines_cfExam_effect`), and SCM realisability obstructions (`not_exists_scm_pos_obs_zero_intervene`, `not_exists_scm_realising_examCausalSpace`, `not_exists_acyclic_scm_realising_examCausalSpace_marginals`). |
| Appendix B | `PaperLib/Statistics/Causal/CausalSpace.lean`, `CausalSynchronisation.lean` | Local and global sources (`IsLocalSource`, `IsSourceOn`, `IsGlobalSource`, `isLocalSource_iff_condProbSigma`) and the fundamental theorem of causal spaces (`thm_fundamental`, `CounterfactualCausalSpace.thm_fundamental`, `intervene_kernel_self`, `isGlobalSource_intervene`). |
| Appendix C | `MultipleWorlds.lean`, `CounterfactualCausal.lean`, `CausalSynchronisation.lean` | Complete proofs of Proposition 4.8, Proposition 4.11, Proposition 4.12, and Theorem 5.4. |

## Verification

Build and check the complete formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2601_00507'
```
