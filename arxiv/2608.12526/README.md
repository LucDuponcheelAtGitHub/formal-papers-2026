# Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification (`arxiv-2608.12526`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification*
- **Author(s)**: Benjamin Marsh
- **Copyright**: Copyright © 2026 Benjamin Marsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12526v1 (`arXiv:2608.12526v1`); arXiv math.CO, math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This formalization covers **every** compiled definition, construction, lemma, proposition, theorem, and corollary in Benjamin Marsh, *Cyclic Shuffle Groups: Universal Two-Transitivity and Complete Classification* (`arXiv:2608.12526v1`, compiled `main.tex`) inside `namespace Papers.arxiv_2608_12526` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Axioms

All declarations in `Papers.arxiv_2608_12526` compile with zero `sorry`s and depend only on the standard Lean 4 foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with three published finite-permutation-group background theorems declared as `PaperLib` `@[megatheorem]`s (matching the external theorems cited in Sections 7–8 of the source paper):

- `PaperLib.MulAction.classification_doublyTransitive`: Cameron–Praeger / Hering classification of finite $2$-transitive permutation groups (Cameron 1981).
- `PaperLib.MulAction.burnessGuralnick_primitive_primeOrder_fpr`: Burness–Guralnick (2022) fixed-point-ratio bounds for primitive permutation groups containing an element of prime order.
- `PaperLib.MulAction.liebeckSaxl_unitary_suzuki_ree_fpr`: Liebeck–Saxl (1991) fixed-point-ratio upper bound $4 / (3 q)$ for almost simple $2$-transitive actions of $\mathrm{PSU}_3(q)$, $\mathrm{Sz}(q)$, and ${}^2 G_2(q)$.

## Module Map

### Paper Modules (`Papers/arxiv_2608_12526/`)

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Defs.lean` | §1, §4, §9 core defs & residual parameters | `shufflePerm`, `pilePerm`, `pileCyclePerm`, `cyclicShuffleGroup`, `pileShuffleGroup`, `residualExp`, `residualPart`, `residualCycleLength` |
| `DigitDigraph.lean` | §4 Def 4.1 (`D_{k,t}`), Lemma 4.2 | `DigitVertex`, `digitDigraph`, `digitDigraph_stronglyConnected`, `digitDigraph_adj_top_self`, `digitDigraph_diam_le`, `exists_common_length_seq_from_one` |
| `PowerDecks.lean` | §2 Prop 2.1, §9 Thm 9.1(i) | `cyclicShuffleGroup_power_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_power`, `pileShuffleGroup_power_permSubgroupWreath_mulEquiv`, `isPermActionEquiv_pileShuffleGroup_power` |
| `FourPileAffine.lean` | §2 Prop 2.2, §9 Thm 9.1(ii) | `fourPileBinaryEquiv`, `cyclicShuffleGroup_four_affine_mulEquiv`, `isPermActionEquiv_cyclicShuffleGroup_four_affine`, `pileShuffleGroup_four_eq_cyclicShuffleGroup`, `isPermActionEquiv_pileShuffleGroup_four_affine` |
| `Parity.lean` | §2 Prop 2.3, §9 parity dichotomy | `sign_shufflePerm`, `sign_pilePerm`, `sign_pileCyclePerm`, `cyclicShuffleGroup_dichotomy_of_alternatingGroup_le`, `pileShuffleGroup_dichotomy_of_alternatingGroup_le` |
| `ResidualCommutator.lean` | §3 Lemma 3.1, Prop 3.2; §7 Lemma 7.1 | `digitResidualEquiv`, `wordResidualEquiv`, `digitConj`, `controlledCommutator`, `edgeCommutator`, `orderOf_controlledCommutatorSub`, `fixedPointRatio_controlledCommutator` |
| `BlockPropagation.lean` | §4 Lemma 4.3, Prop 4.4; §5 Thm 1.3 | `HasResidualUnitGate`, `two_pretransitive_of_orbit_nonzero_piles`, `two_pretransitive_of_hasResidualUnitGate`, `two_pretransitive_of_three_le_residualCycleLength` |
| `Antipodal.lean` | §6 Prop 6.1, §1/§6 Thm 1.2 | `antipodalTheta`, `two_pretransitive_of_antipodal`, `cyclicShuffleGroup_two_pretransitive` |
| `AlternatingLargePiles.lean` | §7 Thm 7.2–7.3, Cor 7.4, Lemma 7.5, Prop 7.6, Prop 7.7 | `alternatingGroup_le_of_five_le`, `alternatingGroup_le_of_five_le_of_not_pow`, `alternatingGroup_le_four_piles`, `alternatingGroup_le_four_piles_of_not_pow` |
| `ThreePileLarge.lean` | §8 Prop 8.1, Lemma 8.2, Prop 8.3, Cor 8.4 | `alternatingGroup_le_three_piles_of_not_pow_two`, `IsLieTypeTwoTransitiveOver`, `liebeckSaxl_lieType_gt_276`, `alternatingGroup_le_of_large_degree_fpr`, `alternatingGroup_le_three_piles_of_gt_92` |
| `ThreePileBoundary.lean` | §8 Prop 8.5, Lemma 8.6, Prop 8.7, Cor 8.8 | `three_piles_power_two_finite_reduction`, `isCycle_pow_factorial_sub_of_orbit`, `alternatingGroup_le_three_piles_boundary`, `alternatingGroup_le_three_piles` |
| `Classification.lean` | §1 Thm 1.1, §9 Thm 9.1, Cor 9.2 | `cyclicShuffleGroup_classification`, `pileShuffleGroup_classification`, `pileShuffleGroup_alternatingGroup_odd_classification` |

### Supporting `PaperLib/` Modules Used

- `PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/Defs.lean`: transfer APIs for `MulAction.IsPermActionEquiv`, `ProjectiveGammaLinearGroup`/`PSL` action bridges, `SymplecticGroup.symplecticStandardQuad` and `symplecticOrthogonalSubgroup`, `IsAltProductAction`, `IsAltSubsetAction`, and `IsAlmostSimpleTwoTransitiveAction`.
- `PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/Projective.lean`: fixed-point dichotomies, $1/3$-ratio exclusions for $\mathrm{P\Gamma L}_d(K)$, and $\mathrm{PSL}_2(K)$ socle theorem.
- `PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/SymplecticTwo.lean`: quadratic-form zero counts over $\mathbb{F}_2$, affine cocycle isomorphism on $\mathrm{Sp}_{2m}(2) / \mathrm{O}^\varepsilon(2m, 2)$, and $1/3$ fixed-point-ratio exclusion for $m \ge 3$ and degree $> 276$.
- `PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/BurnessGuralnick.lean`: Burness–Guralnick (2022) Corollaries 2–3, primitive order-$3$ specialization (`orderThree_almostSimple_primitive_of_oneThird_lt_fpr`), $2$-pretransitive collapse corollaries, and unmarked witnesses (under standard Lean axioms).
- `PaperLib/GroupTheory/FiniteSimpleGroup/FixedPointRatio/AlmostSimpleActions.lean`: projective $4/(3q)$ bound for $d \ge 3, q > 4$, Cameron–Praeger Table 7.4 action classification, Liebeck–Saxl bound for $\mathrm{PSU}_3(q)$, $\mathrm{Sz}(q)$, and ${}^2 G_2(q)$, degree-$> 276$ corollaries, and unmarked witnesses (under standard Lean axioms).
