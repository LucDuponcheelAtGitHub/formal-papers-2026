# Formalization of `arXiv:2608.06073`: Improved Bounds for Unavoidable Claws in Tournaments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every definition, lemma, proposition, theorem, corollary, and
remark in Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`). All declarations live
inside `namespace Papers.arxiv_2608_06073` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Formalization Notes

Source: Jiangdong Ai and Yongxin Lan, *Improved Bounds for Unavoidable Claws in Tournaments*
(`final3__2_.tex`, `arXiv:2608.06073`).

None.

## Source & Attribution

- **Title**: *Improved Bounds for Unavoidable Claws in Tournaments*
- **Author(s)**: Jiangdong Ai, Yongxin Lan
- **Copyright**: Copyright © 2026 Jiangdong Ai, Yongxin Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.06073 (`arXiv:2608.06073v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Reuses `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`),
  `Digraph.IsTournament` / `Digraph.Copy` / `Digraph.ContainsCopy` / `Digraph.arcCountBetween`
  (`PaperLib.Combinatorics.Digraph.*`), `Nat.Partition` and dominance / box moves
  (`Mathlib` and `TauCeti.Combinatorics.Enumerative.Partition.*`), and `Finset.hallDeficiency`
  (`TauCeti.Combinatorics.Hall.Deficiency`).
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

| Module | Contents | Source section |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2608_06073/Defs.lean) | `partitionExcess`, `twoThreePartition`, `hookTwoPartition`, `clawOfList`, `clawDigraph`, copy helpers | ,  |
| [Unavoidability.lean](Papers/arxiv_2608_06073/Unavoidability.lean) | `IsUnavoidable`, `clawThreshold` $u(n)$, `clawConstant` $c_{\mathrm{claw}}$ |  |
| [HallMatching.lean](Papers/arxiv_2608_06073/HallMatching.lean) | `bipartiteMatchingNum`, Ore's deficiency identity, alternating reachability chains |  |
| [HallCapacity.lean](Papers/arxiv_2608_06073/HallCapacity.lean) | `exists_capacityTwo_map_of_hall` |  |
| [RootBipartite.lean](Papers/arxiv_2608_06073/RootBipartite.lean) | `rootOutFinset`, `rootInFinset`, `rootParents`, `rootDeficiency`, capacity-two root maps | ,  |
| [PartitionDominance.lean](Papers/arxiv_2608_06073/PartitionDominance.lean) | `balancedPartition`, `dominates_balancedPartition`, shallow dominance bridges | ,  |
| [ClawDominance.lean](Papers/arxiv_2608_06073/ClawDominance.lean) | `exists_copy_clawDigraph_of_isBoxMove`, `containsCopy_clawDigraph_of_dominates` |  |
| [WeightedTemplate.lean](Papers/arxiv_2608_06073/WeightedTemplate.lean) | `rootDeficiency_le_excess_of_copy`, `blowup`, `WeightedHallCertificate`, `le_rootDeficiency_blowup` | ,  |
| [MaxRootClaw.lean](Papers/arxiv_2608_06073/MaxRootClaw.lean) | `clawOfBranchTails`, `exists_spanning_shallow_claw_at_maxOutDegree` |  |
| [ShallowClaw.lean](Papers/arxiv_2608_06073/ShallowClaw.lean) | `exists_spanning_shallow_claw_two_fifths` |  |
| [LowerBound.lean](Papers/arxiv_2608_06073/LowerBound.lean) | `isUnavoidable_clawDigraph_two_fifths`, `clawThreshold_ge_two_fifths`, `two_fifths_le_liminf_clawThreshold`, `two_fifths_le_clawConstant` | ,  |
| [UpperBound.lean](Papers/arxiv_2608_06073/UpperBound.lean) | `templateCertificate`, `exists_isTournament_not_containsCopy_twoThree_of_ge_441`, `clawThreshold_le_of_ge_441`, `clawThreshold_twentyOne_mul_le`, `clawConstant_le_ten_div_twentyone` | Table 1, , , Remark |
| [Bottleneck.lean](Papers/arxiv_2608_06073/Bottleneck.lean) | `minLengthThreeBranches` ($\tau(T)$), `thetaParam` ($\theta$), `sigmaParam` ($\sigma$), , , , `clawConstant_interval`, `tendsto_clawThreshold_div_of_sigmaParam_eq_thetaParam` | ,  |

## Key Formalized Theorems

- **Theorem 1**: `Papers.arxiv_2608_06073.isUnavoidable_clawDigraph_two_fifths`,
  `Papers.arxiv_2608_06073.clawThreshold_ge_two_fifths`, and
  `Papers.arxiv_2608_06073.two_fifths_le_liminf_clawThreshold`.
- **Theorem 2**: `Papers.arxiv_2608_06073.exists_isTournament_not_containsCopy_twoThree_of_ge_441`,
  `Papers.arxiv_2608_06073.card_parts_twoThreePartition_of_ge_441`,
  `Papers.arxiv_2608_06073.clawThreshold_le_of_ge_441`, and
  `Papers.arxiv_2608_06073.limsup_clawThreshold_le_ten_div_twentyone` (plus the $n = 21m$ remark in
  `clawThreshold_twentyOne_mul_le`).
- **Corollary 3**: `Papers.arxiv_2608_06073.clawConstant_interval`.
- **Theorem 4**: `Papers.arxiv_2608_06073.exists_spanning_shallow_claw_two_fifths`.
- **Lemmas 5–11**: `containsCopy_clawDigraph_of_dominates`,
  `dominates_balancedPartition`, `exists_capacityTwo_map_of_hall`, `exists_spanning_shallow_claw_at_maxOutDegree`,
  `rootDeficiency_le_excess_of_copy`,
  `WeightedHallCertificate.le_rootDeficiency_blowup`, and
  `templateCertificate` / `templateCertificate_totalWeight` / `templateCertificate_surplus`.
- **Propositions 12–14**: `one_div_two_sub_thetaParam_div_two_le_liminf`, `clawConstant_le_of_weightedHallCertificate`,
  `le_minLengthThreeBranches_blowup_of_weightedHallCertificate` and `sigmaParam_le_thetaParam`, `bottleneck_interval`, `clawConstant_bottleneck_chain`, and
  `tendsto_clawThreshold_div_of_sigmaParam_eq_thetaParam`.
