# Pair-Defensive Silver Colourings of Hypercubes (`arXiv:2609.38993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record boundary-case statement discrepancies identified while formalizing Saman Farhat and Mehrak Shirkhani, *Pair-Defensive Silver Colourings of Hypercubes* (`arXiv:2609.38993v1`, compiled source `main.tex`).

### 1. Empty-block exponent lower bound in Proposition 4.3 at `q = 2, d = 1`

- **Source location**: `main.tex`, Proposition 4.3 (statement lines 1277–1294, specifically line 1286; proof lines 1342–1343), `arXiv:2609.38993v1`.
- **Source statement**: For every colour $i$ in an extremal pair-defensive $q$-colouring of $Q_{2q-3}$, $|A_i| = 2^{d-1} - (q - 1)|B_i|$; *"If some defender block is empty, then $q = 2^u + 1$ for some $u \ge 1$."* In the proof (lines 1342–1343), the authors deduce that $q - 1$ divides $2^{d-1}$, so $q - 1$ is a power of two, and conclude $q = 2^u + 1$ with $u \ge 1$.
- **Boundary discrepancy**: Under the paper's standing hypotheses ($d \ge 1$ and $q = 2^h \ge 2$ in Theorem 3.8), the parameters $q = 2$ ($h = 1$) and $d = 2q - 3 = 1$ belong to the odd critical dimension ($Q_1$), where $\sigma_2(Q_1) = 2$ by both Proposition 3.1 and Theorem 3.8. Taking the attacked parity class $I = \{0\}$ (`evenParity 1`) and defender parity class $D = \{1\}$ (`oddParity 1`), the proper surjective $2$-colouring $c(0) = 0$, $c(1) = 1$ is an extremal pair-defensive $2$-colouring of $Q_1$ whose colour-$0$ defender block $B_0 = C_0 \cap D$ is empty. Here $q - 1 = 1 = 2^0$ divides $2^{1-1} = 1$, giving $q = 2^u + 1$ with $u = 0$, whereas no $u \ge 1$ satisfies $2 = 2^u + 1$.
- **Compiling Lean counterexample** (in [`OddEquality.lean`](Papers/arxiv_2609_38993/OddEquality.lean)):
  - `Papers.arxiv_2609_38993.cubeOneEmptyBlockColoring` defines the explicit $2$-colouring on `Fin 1 → Bool`.
  - `Papers.arxiv_2609_38993.cubeOne_empty_defenderBlock_u_eq_zero` proves:
    1. `IsDefensiveSilver (hypercubeGraph (2 * 2 - 3)) (evenParity (2 * 2 - 3)) 2 cubeOneEmptyBlockColoring`,
    2. `Fintype.card (Fin 2) = 2` and `defensiveSilverCube (2 * 2 - 3) 2 = 2`,
    3. `defenderBlock cubeOneEmptyBlockColoring 0 = ∅`, and
    4. `(2 : ℕ) = 2 ^ 0 + 1 ∧ ¬ ∃ u : ℕ, 1 ≤ u ∧ (2 : ℕ) = 2 ^ u + 1`.
- **Formalized repairs** (in [`OddEquality.lean`](Papers/arxiv_2609_38993/OddEquality.lean)):
  - `Papers.arxiv_2609_38993.exists_pow_two_add_one_of_defenderBlock_eq_empty`: for all `2 ≤ q`, an empty defender block implies `∃ u : ℕ, q = 2 ^ u + 1`.
  - `Papers.arxiv_2609_38993.exists_pos_pow_two_add_one_of_defenderBlock_eq_empty`: under the sharp extra hypothesis `3 ≤ q`, an empty defender block implies `∃ u : ℕ, 1 ≤ u ∧ q = 2 ^ u + 1`.
  - `Papers.arxiv_2609_38993.odd_sizes_empty_defenderBlock_summary` bundles both statements alongside uniqueness of the empty defender block and the sizes of the remaining blocks.

## Source & Attribution

- **Title**: *Pair-Defensive Silver Colourings of Hypercubes*
- **Author(s)**: Saman Farhat, Mehrak Shirkhani
- **Copyright**: Copyright © 2026 Saman Farhat, Mehrak Shirkhani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38993 (`arXiv:2609.38993`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This folder formalizes `arXiv:2609.38993v1` (2026-09-30, compiled source at `main.tex`) in Lean 4 inside `namespace Papers.arxiv_2609_38993`, built on canonical shared graph carriers from `Mathlib` and `PaperLib` (`SimpleGraph.hypercubeGraph`, `SimpleGraph.halvedCube`, `SimpleGraph.halvedGraph`, `SimpleGraph.IsIndepSet`, `SimpleGraph.IsProperColoring`, `SimpleGraph.Subgraph.IsPerfectMatching`, and `Finset.all_card_le_biUnion_card_iff_exists_injective`).

All 22 formalizable compiled definitions, lemmas, propositions, theorems, corollaries, and explicit witness constructions across Sections 2–5 are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no external axiomatized theorems, and no unproved conjecture assumptions.

One boundary-case statement discrepancy in the source preprint (Proposition 4.3 at `q = 2, d = 1`, where an empty defender block gives $q = 2^0 + 1$ with $u = 0$ rather than $u \ge 1$) is documented with a compiling Lean counterexample and adjusted formulation statements in `## Formalization Notes`.

## Module Map

| File | Scope |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2609_38993/Basic.lean) | Section 2 definitions, Hall and connected-square criteria, silver endpoint, collapse at $r + 1$ colours, hypercube parity and halved-cube bridges |
| [`CollapseCounterexamples.lean`](Papers/arxiv_2609_38993/CollapseCounterexamples.lean) | $C_6$ and general $C_n$ ($n \ge 6$) counterexamples showing maximality of $I$ is necessary for collapse |
| [`PairBound.lean`](Papers/arxiv_2609_38993/PairBound.lean) | Elementary bounds, regular/bipartite pair bounds, cube bound $\sigma_k(Q_d) \le \lfloor (d + 3)/2 \rfloor$, and odd-critical counting equalities |
| [`Constructions.lean`](Papers/arxiv_2609_38993/Constructions.lean) | Binary-linear criterion, $Q_5$ and $Q_7$ constructions, dimension lift $\sigma_k(Q_d) \le \sigma_k(Q_{d+1})$, and the four dyadic families |
| [`EqualityProfile.lean`](Papers/arxiv_2609_38993/EqualityProfile.lean) | Odd-critical open/closed profiles, singleton-defender matching, two-fold packing, and halved-cube degree identity |
| [`OddPartition.lean`](Papers/arxiv_2609_38993/OddPartition.lean) | Bijection between extremal $q$-colourings of $Q_{2q-3}$ and triangle-free $(q - 2)$-regular near-partitions, plus $Q_3$ $(2, 2, 0)$ example |
| [`LocalDefect.lean`](Papers/arxiv_2609_38993/LocalDefect.lean) | Coordinate-pair link graph $L_b$, near-perfect matchings, defect coordinate $\delta(b)$, neighbour formula, and defect congruences |
| [`OddEquality.lean`](Papers/arxiv_2609_38993/OddEquality.lean) | Colour-class size identity, empty-block obstruction, $Q_1$ ($u = 0$) counterexample, $Q_7$ $(8,8,16,16,16)$ witness, and conflict-graph equivalence |
| [`Coherence.lean`](Papers/arxiv_2609_38993/Coherence.lean) | Global defect bijection $\psi : D \simeq I$, attacked links $\Lambda_x$, enlarged matching $\Pi_v^+$, edge coherence, and flip invariance |
| [`LocalNormalForm.lean`](Papers/arxiv_2609_38993/LocalNormalForm.lean) | Defender-side local normal form bijection, local matching field / homogeneity, and constant-defect coordinate deletion |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_38993.*`) |
|:--- |:--- |
| Definition 2.1 (L244–265) | `SetDefendsAttack`, `SetDefends`, `IsDefensiveSilver`, `defensiveSilverNumber`, `evenParity`, `oddParity`, `defensiveSilverCube` |
| Lemma 2.2 (L294–302) | `setDefendsAttack_iff_hall`, `setDefends_iff_hall` |
| Lemma 2.3 (L332–337) | `setDefends_iff_hall_connected_square` |
| Proposition 2.4 (L374–379) | `isDefensiveSilver_one_iff_isSilverColoring` |
| Theorem 2.5 (L392–397) | `exists_isDefensiveSilver_two_imp_connectedComponent_iso_completeGraph` |
| Theorem 2.5 collapse counterexamples remark (L439–450) | `cycleSix_counterexample`, `cycleGraph_counterexample` |
| Proposition 3.1 (L467–481) | `two_le_defensiveSilverCube`, `defensiveSilverCube_le_add_one`, `defensiveSilverCube_le_two_pow_div_min`, `defensiveSilverCube_elementary_bounds` |
| Theorem 3.2 (L514–529) | `card_le_of_isDefensiveSilver_two_of_isRegularOfDegree`, `card_le_of_isDefensiveSilver_two_of_isBipartiteWith` |
| Corollary 3.3 (L599–606) | `card_le_of_isDefensiveSilver_hypercubeGraph`, `defensiveSilverCube_le_pair_bound` |
| Odd-critical equality & even non-equality remarks (L621–652) | `sum_singletonIncidenceCount_eq_odd_critical`, `closedProfileCount_eq_one_or_two_odd_critical`, `singletonIncidenceDefenderEquiv`, `exists_even_critical_strict_singletonIncidence_sum` |
| Theorem 3.4 (L657–682) | `binaryLinearColoring`, `isDefensiveSilver_binaryLinearColoring_evenParity_iff`, `isDefensiveSilver_binaryLinearColoring_oddParity_iff`, `isDefensiveSilver_binaryLinearColoring_both_iff`, `two_mul_two_pow_sub_three_le_of_binaryLinearColoring`, `exists_binaryLinearLabels_two_mul_two_pow_sub_three` |
| Example 3.5 (L762–789) | `q5LinearLabels`, `isDefensiveSilver_q5LinearLabels_evenParity`, `isDefensiveSilver_q5LinearLabels_oddParity`, `defensiveSilverCube_five_two` |
| Example 3.6 (L794–825) | `oneParityLinearColoring`, `q7Labels`, `q7Coloring`, `isDefensiveSilver_q7Coloring`, `defensiveSilverCube_seven_two` |
| Proposition 3.7 (L839–845) | `foldCube`, `IsDefensiveSilver.comp_foldCube_evenParity`, `IsDefensiveSilver.comp_foldCube_oddParity`, `defensiveSilverCube_le_succ` |
| Theorem 3.8 (L942–951) | `defensiveSilverCube_two_mul_two_pow_sub_three`, `defensiveSilverCube_two_mul_two_pow_sub_two`, `defensiveSilverCube_two_mul_two_pow_sub_one`, `defensiveSilverCube_two_mul_two_pow`, `defensiveSilverCube_dyadic` |
| Lemma 4.1 (L1025–1040) | `closedProfile_multiset_odd_critical`, `openProfile_multiset_odd_critical`, `singletonDefenderEquiv`, `isPerfectMatching_singletonDefenderSubgraph` |
| Theorem 4.2 (L1078–1093) | `IsOddExtremalPartition`, `isOddExtremalPartition_defenderBlock`, `extendOddPartition`, `isDefensiveSilver_extendOddPartition`, `oddExtremalColoringEquiv` |
| Empty-block $Q_3$ $(2, 2, 0)$ example (L1213–1232) | `cubeThreeEmptyBlockPartition`, `isOddExtremalPartition_cubeThreeEmptyBlockPartition`, `cubeThreeEmptyBlockColoring`, `isDefensiveSilver_cubeThreeEmptyBlockColoring`, `isDefensiveSilver_cubeThreeEvenDefenderColoring` |
| Proposition 4.3, Eq. (1) (L1277–1294) | `ncard_attackedBlock_add_mul_defenderBlock`, `ncard_attackedBlock_eq`, `existsUnique_defenderBlock_eq_empty_of_exists`, `exists_pow_two_add_one_of_defenderBlock_eq_empty`, `exists_pos_pow_two_add_one_of_defenderBlock_eq_empty`, `odd_sizes_empty_defenderBlock_summary` (plus boundary witness `cubeOne_empty_defenderBlock_u_eq_zero`) |
| Non-converse $Q_7$ $(8, 8, 16, 16, 16)$ witness (L1349–1354) | `cubeSevenNonemptyBlocksPartition`, `isOddExtremalPartition_cubeSevenNonemptyBlocksPartition`, `cubeSevenNonemptyBlocksColoring`, `isDefensiveSilver_cubeSevenNonemptyBlocksColoring` |
| Corollary 4.4 & packing bound (L1361–1426) | `ncard_openBlockCount_eq_zero_add_mul_ncard`, `ncard_le_two_pow_div_add_one_of_cliqueFree_of_isRegularOfDegree`, `conflictGraph`, `IsOddComponentPartition`, `sub_one_le_ncard_of_isOddComponentPartition`, `defensiveSilverCube_odd_eq_iff_exists_isOddComponentPartition` |
| Lemma 5.1, Eq. (2)–(3) (L1434–1470) | `flipPairOdd`, `linkGraph`, `IsNearPerfectMatching`, `isNearPerfectMatching_linkGraph`, `defectCoord`, `ncard_adj_flipCoord_eq_one_add_degree_linkGraph`, `adj_flipCoord_eq_singleton_iff_eq_defectCoord` |
| Proposition 5.2, Eq. (4) & invariance remark (L1523–1658) | `defenderLinkGraph`, `defenderDefectCoord`, `defectMap`, `defectEquiv`, `defectMatchingSubgraph`, `isPerfectMatching_defectMatchingSubgraph`, `attackedDefectCoord`, `attackedLinkGraph`, `isNearPerfectMatching_attackedLinkGraph`, `isPerfectMatching_attackedLinkGraph_induce`, `vertexDefectCoord`, `vertexLinkGraph`, `enlargedMatchingGraph`, `isPerfectMatching_enlargedMatchingGraph`, `enlargedMate`, `enlargedMate_flipCoord_self`, `enlargedMatchingGraph_adj_flipCoord_left`, `enlargedMatchingGraph_adj_flipCoord_right`, `preimage_flipCoord_enlargedMatchingGraph_adj_left`, `preimage_flipCoord_enlargedMatchingGraph_adj_right` |
| Lemma 5.3 (L1660–1688) | `blockFiber`, `fiberDefectCount`, `totalDefectCount`, `totalDefectCount_modEq_two`, `totalDefectCount_modEq_four_of_even`, `fiberDefectCount_modEq_two_of_even`, `even_fiberDefectCount_of_odd` |
| Corollary 5.4 & homogeneity (L1775–1834) | `defenderColoringLink`, `IsLocalNormalForm`, `localNormalFormEquiv`, `localNormalFormDefectEquiv`, `localMatchingField`, `IsHomogeneousExtremal`, `HasConstantDefect`, `exists_hasConstantDefect_of_isHomogeneousExtremal`, `isHomogeneousExtremal_binaryLinearColoring`, `isHomogeneousExtremal_q5LinearLabels`, `exists_isHomogeneousExtremal_two_pow` |
| Proposition 5.5 (L1836–1866) | `eq_coord_of_reachable_of_hasConstantDefect`, `deleteOddCoord`, `reducedLinkGraph`, `IsConstantDefectReduced`, `constantDefectEquiv` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_38993'
lake exe axioms --module 'Papers.arxiv_2609_38993'
```
