# Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Julian Niederer, Christoph Hansknecht, Andreas Potschka, and Ekaterina Kostina,
*Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
([`arXiv:2609.20368`](https://arxiv.org/abs/2609.20368)).

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
without custom axioms or `sorry`.

## Source & Attribution

- **Title**: *Constraint Qualifications and Gradient Flows for Block Vanishing Constraint Problems*
- **Author(s)**: Julian Niederer, Christoph Hansknecht, Andreas Potschka, Ekaterina Kostina
- **Copyright**: Copyright © 2026 Julian Niederer, Christoph Hansknecht, Andreas Potschka, Ekaterina Kostina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20368 (`arXiv:2609.20368v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Numbering Notes

- **Scope**: Every mathematical definition, constraint qualification, equivalence, stationarity theorem, gradient-flow formulation, and characterization in Sections 1–3 and Appendix A of `doc_bvc.tex` is formalized in Lean 4 on canonical optimization and variational-analysis carriers (`Optimization.NonlinearProgram`, `Optimization.metricProj`, `Optimization.normalCone`, `Optimization.polarCone`, `BoxProjection.extendedBox`). Section 4 presents numerical truss-topology experiments in Python/CasADi/Ipopt and Section 5 is a prose conclusion, neither of which states formal mathematical theorems; for Algorithm 1, the underlying reduced branch-decomposition sets, stationarity residual (`alg:distance`), switching rule, and piecewise projected gradient-flow operators are formalized alongside Theorem 14.
- **Compiled numbering**: In `newcommands.tex`, `theorem`, `lemma`, and `corollary` share a single counter (producing Lemma 1, Theorem 2, Theorem 3, Lemmas 4–7, Theorem 8, Lemma 9, Theorem 10, Lemma 11, Theorem 12, Corollary 13, Theorem 14, and Appendix Lemma 15), while `definition` uses its own counter (Definitions 1–8) and `algorithm` uses Algorithm 1.

## Module Map

- `Papers/arxiv_2609_20368.lean`: Public umbrella re-exporting all five modules in `Papers.arxiv_2609_20368`.
- `Papers/arxiv_2609_20368/Defs.lean`: `(MPBVC)` (`BlockVanishingProgram`), feasibility, standard NLP reformulation `toNonlinearProgram`, active index sets (`indexSetPosPos`, `indexSetPos0`, `indexSet0Pos`, `indexSet00`, `indexSet0Neg`, `indexSet0`) and block projections (`indexSet*H`), bi-active partitions (`IsBiActivePartition`, `biActiveVC`), Lemma 1 (`mpbvcLinearizedCone`), Definition 1 (`HasACQ`, `HasGCQ`), BVC Lagrangian (`bvcLagrangian`), and Definition 2 (`HasStrongStationarySigns`, `IsStronglyStationary`).
- `Papers/arxiv_2609_20368/StrongStationarity.lean`: Appendix Lemma 15 (`farkas_lemma_matrix`), Theorem 2 (`exists_isStronglyStationary_of_isLocalMinOn_hasGCQ`), and Theorem 3 (`exists_isKKTPoint_iff_exists_isStronglyStationary`, `exists_isKKTPoint_and_isStronglyStationary_of_isLocalMinOn_hasGCQ`).
- `Papers/arxiv_2609_20368/ConstraintQualifications.lean`: Partitioned NLP subproblems (`subNLP`), `superLinearizedCone`, `subNLPLinearizedCone`, Definition 3 (`bvcLinearizedCone`), Lemma 4, Definition 4 (`HasBVCACQ`, `HasBVCGCQ`), Lemmas 5–6, Definition 5 (`HasBVCMFCQ`), Lemma 7 (feasible curves), Theorem 8 (`HasBVCMFCQ.hasBVCACQ`), Definition 6 (`HasBVCLICQ`), Lemma 9, and Theorem 10 (implications and multiplier uniqueness).
- `Papers/arxiv_2609_20368/GuignardDerivation.lean`: Definition 7 (`IsNonsingularIneq`, `IsSingularIneq`, matrix equivalents), nonsingular/singular bi-active partition (`nonsingularBiActiveH`, `singularBiActiveH`) and `singularLinearizedCone`, Definition 8 (`HasPartialBVCLICQ` and three-block split equivalence), Lemma 11 (`HasBVCLICQ.hasPartialBVCLICQ`), Theorem 12 (`HasBVCGCQ.hasGCQ`), Corollary 13 (`HasBVCLICQ.hasGCQ`, `exists_isStronglyStationary_of_isLocalMinOn_hasBVCLICQ`, `existsUnique_isStronglyStationary_and_isKKTPoint_of_isLocalMinOn_hasBVCLICQ`), and bi-active witness `exists_biactive_hasBVCLICQ_hasGCQ_and_isStronglyStationary_fin2`.
- `Papers/arxiv_2609_20368/GradientFlow.lean`: Vertical form `(MPBVCS)` (`VerticalMPBVC`), normal/augmented Lagrangians and exact gradients at equality-feasible points, `(MPBVCS)` strong stationarity and Moreau residual characterization (`stationarityResidual`), convex branch decomposition (`BranchSignature`, `upperBlockIndices`, `branchSlackSet`), projected flow (`primalFlow`, `slackFlow`, `dualFlow`), switching rule (`switchSignature`), reduced multipliers (`HasReducedMultipliers`), Theorem 14 (`isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible`, `isStronglyStationaryMPBVCS_iff_exists_isZeroFlowPoint`), and bi-active witness `exists_biactive_stronglyStationary_and_zeroFlow_witness`.
- `## Formalization Notes`: Formalization notes (`None.`).

## Paper-to-Lean Correspondence

| Compiled Source Item | `doc_bvc.tex` | Lean Declaration(s) |
|:--- |:--- |:--- |
| `(MPBVC)` & index sets | `45–190` | `BlockVanishingProgram`, `IsFeasible`, `toNonlinearProgram`, `indexSet*`, `indexSet*H`, `IsBiActivePartition`, `biActiveVC` |
| Lemma 1 (`sec:linearized_cone_def`) | `228–268` | `mpbvcLinearizedCone`, `toNonlinearProgram_linearizedFeasibleCone_eq` |
| Definition 1 (`vanishing: def: ACQ`) | `270–279` | `HasACQ`, `HasGCQ`, `HasACQ.hasGCQ`, `hasGCQ_iff_toNonlinearProgram_hasGCQ` |
| Theorem 2 (`vanishing: thm: kkt`) | `287–303, 1611–1653` | `exists_isStronglyStationary_of_isLocalMinOn_hasGCQ` |
| Definition 2 (`vanishing: def: kkt`) | `304–314` | `bvcLagrangian`, `HasStrongStationarySigns`, `IsStronglyStationary`, `isStronglyStationary_iff_gradient_bvcLagrangian` |
| Theorem 3 (`vanishing: thm: equivalence of KKT points`) | `315–323, 1654–1706` | `exists_isKKTPoint_iff_exists_isStronglyStationary`, `exists_isKKTPoint_and_isStronglyStationary_of_isLocalMinOn_hasGCQ` |
| `NLP(B_+, B_0, x^*)`, `L^{super}`, `L^{NLP}` | `326–375` | `subNLP`, `superLinearizedCone`, `subNLPLinearizedCone`, `subNLP_linearizedFeasibleCone_eq` |
| Definition 3 (`vanishing: def: BVC-linearized cone`) | `376–385` | `bvcLinearizedCone`, `bvcLinearizedCone_subset_mpbvcLinearizedCone` |
| Lemma 4 (`vanishing: lem. T(x) and L(x) beta`) | `386–446` | `tangentConeAt_feasibleSet_eq_iUnion_subNLP`, `bvcLinearizedCone_eq_iUnion_subNLP`, `tangentConeAt_feasibleSet_subset_bvcLinearizedCone` |
| Definition 4 (`vanishing: def: BVC-ACQ`) | `448–460` | `HasBVCACQ`, `HasBVCGCQ`, `hasBVCACQ_of_forall_subNLP_hasACQ`, `hasBVCGCQ_of_forall_subNLP_hasGCQ` |
| Lemma 5 (`vanishing: lem: BVC-ACQ implies BVC-GCQ`) | `461–470` | `HasBVCACQ.hasBVCGCQ` |
| Lemma 6 (`vanishing: cor: BVC-ACQ = ACQ`) | `471–479` | `hasBVCACQ_iff_hasACQ_of_indexSet00_eq_empty`, `hasBVCGCQ_iff_hasGCQ_of_indexSet00_eq_empty` |
| Definition 5 (`vanishing: def: BVC-MFCQ`) | `491–506` | `HasBVCMFCQ`, `hasBVCMFCQ_iff_forall_subNLP_hasMFCQ` |
| Lemma 7 (`vanishing: lem: BVC-MFCQ`) | `514–589` | `exists_feasible_curve_of_bvcMFCQ_dir`, `exists_feasible_curve_of_hasBVCMFCQ`, `exists_contDiff_feasible_curve_of_hasBVCMFCQ` |
| Theorem 8 (`vanishing: thm: BVC-MFCQ implies BVC-ACQ`) | `591–633` | `HasBVCMFCQ.hasBVCACQ` |
| Definition 6 (`vanishing: def: BVC-LICQ`) | `637–644` | `HasBVCLICQ`, `HasBVCLICQ.subNLP_hasLICQ` |
| Lemma 9 (`vanishing: lem: BVC-LICQ implies BVC-MFCQ`) | `646–654` | `HasBVCLICQ.hasBVCMFCQ` |
| Theorem 10 (`vanishing: thm: BVC-LICQ implies ACQ`) | `656–662` | `IsStronglyStationary.unique_multipliers_of_hasBVCLICQ`, `HasBVCLICQ.hasBVCACQ_hasBVCGCQ_and_unique_multipliers` |
| Definition 7 (`vanishing: def: nonsingular ineq`) | `667–677` | `IsNonsingularIneq`, `IsSingularIneq`, `IsNonsingularMatrixIneq`, `IsSingularMatrixIneq`, `isSingularIneq_iff_forall_eq` |
| `ℬ_nsg^H`, `ℬ_sg^H`, `ℒ^{sg}` | `678–715` | `nonsingularBiActiveH`, `singularBiActiveH`, `singularLinearizedCone`, `singularLinearizedCone_eq_mpbvcLinearizedCone` |
| Definition 8 (`vanishing: partial LICQ`) | `716–732` | `HasPartialBVCLICQ`, `hasPartialBVCLICQ_iff_split_sums` |
| Lemma 11 (`vanishing: lem: BVC-LICQ implies P-LICQ`) | `733–737` | `HasBVCLICQ.hasPartialBVCLICQ` |
| Theorem 12 (`vanishing: thm: BVC-GCQ+partialLICQ`) | `740–809` | `HasBVCGCQ.hasGCQ` |
| Corollary 13 (`vanishing: cor: BVC-LICQ implies strong stat`) | `811–817` | `HasBVCLICQ.hasGCQ`, `exists_isStronglyStationary_of_isLocalMinOn_hasBVCLICQ`, `existsUnique_isStronglyStationary_and_isKKTPoint_of_isLocalMinOn_hasBVCLICQ` |
| `(MPBVCS)`, branch decomposition, flow & Alg. 1 | `819–1162` | `VerticalMPBVC`, `normalLagrangian`, `augmentedLagrangian`, `stationarityResidual`, `BranchSignature`, `branchSlackSet`, `primalFlow`, `slackFlow`, `dualFlow`, `switchSignature`, `HasReducedMultipliers`, `IsZeroFlowPoint` |
| Theorem 14 (`vanishing: alg thm`) | `1132–1138` | `isStronglyStationaryMPBVCS_iff_isZeroFlowPoint_of_compatible`, `isStronglyStationaryMPBVCS_iff_exists_isZeroFlowPoint` |
| Appendix Lemma 15 (`vanishing: lem: Farkas`) | `1604–1609` | `farkas_lemma_matrix` |
| Bi-active non-vacuity witnesses | — | `exists_biactive_hasBVCLICQ_hasGCQ_and_isStronglyStationary_fin2`, `exists_biactive_stronglyStationary_and_zeroFlow_witness` |
