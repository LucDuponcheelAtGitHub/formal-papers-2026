# Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Mikihiro Fujiwara,
> *Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge*,
> `arXiv:2609.01270` (staged LaTeX source in `main.tex`).

## Formalization Notes

### Seed-Selection Equivalence in Remark 5.2 (`main.tex:460-463`, `arXiv:2609.01270v2`)

In `main.tex` (`arXiv:2609.01270v2`, Section 5, Remark 5.2, lines 460–463), the manuscript writes:

> Requiring the pair to be Farey-adjacent---equivalently $m_1'+m_2'=m$---selects the canonical value $m_i'=m_i\in\{0,1\}$; this is the convention used in Corollary 5.3 below.

Under the manuscript's standing assumptions ($t \ge 2$ and reduced parameters $0 < m/k < 1$ with $k \ge 2$), the parenthetical equivalence between Farey adjacency ($m_2' k_1' - m_1' k_2' = 1$) and the numerator-sum condition $m_1' + m_2' = m$ holds whenever $k \ge 3$ (where $k_1 + k_2 = k \ge 3$ ensures at most one block has $k_i' = 1$), but does not hold at $(m, k) = (1, 2)$, where both canonical denominators equal $1$ ($k_1 = k_2 = 1$, canonical pair $(m_1, k_1) = (0, 1)$ and $(m_2, k_2) = (1, 1)$).

Specifically, for $(m, k) = (1, 2)$ and every $t \ge 2$ (witnessed concretely at $t = 2$ by `Papers.arxiv_2609_01270.rem_seeds_counterexample_two`, for all $t \ge 2$ by `Papers.arxiv_2609_01270.rem_seeds_counterexample_two_of_two_le`, and as negated universal theorems across all $k \ge 2$ by `Papers.arxiv_2609_01270.not_rem_seeds_sum_equiv` and `Papers.arxiv_2609_01270.not_rem_seeds_sum_selects_canonical`), the swapped seed pair $(m_1', k_1') = (1, 1)$ and $(m_2', k_2') = (0, 1)$ satisfies all standing and local assumptions:
- both $(1, 1)$ and $(0, 1)$ are admissible reduced seed parameters (`IsReducedParam 1 1` and `IsReducedParam 0 1`) with $1 \le k_1' \le k - 1$ and $k_2' = k - k_1'$;
- their fan-twist splice reproduces the lower boundary path of $(1, 2)$ (`fanTwistSplicePath t 1 1 0 1 = lowerPath t 1 2`);
- their numerators satisfy $m_1' + m_2' = 1 + 0 = 1 = m$.

However, $(1, 1)$ and $(0, 1)$ are not Farey-adjacent ($m_2' k_1' - m_1' k_2' = 0 \cdot 1 - 1 \cdot 1 = -1 \ne 1$), and $m_1' + m_2' = m$ does not select the canonical value $m_1' = m_1 = 0$ (since $1 \ne 0$).

**Sharp formalization:**
1. **All $k \ge 2$ (`Papers.arxiv_2609_01270.rem_seeds_farey_selects`)**: Requiring Farey adjacency (`AreFareyAdjacent m₁' k₁' m₂' k₂'`, i.e., $m_2' k_1' - m_1' k_2' = 1$) uniquely selects $(m_1', k_1', m_2', k_2') = (m_1, k_1, m_2, k_2)$ for every reduced $(m, k)$ with $k \ge 2$, including $(m, k) = (1, 2)$.
2. **Range $k \ge 3$ (`Papers.arxiv_2609_01270.rem_seeds_sum_selects_of_three_le`)**: For every reduced $(m, k)$ with $k \ge 3$, given reduced parameters $(m_1', k_1')$ and $(m_2', k_2')$ whose fan-twist splice reproduces `lowerPath t m k`, the condition $m_1' + m_2' = m$ is equivalent to `AreFareyAdjacent m₁' k₁' m₂' k₂'` and uniquely selects the canonical pair.

## Source & Attribution

- **Title**: *Farey Structure in Modulo Krinkle Tilings: Mediant Splicing and Generation of Prototiles from a Single Edge*
- **Author(s)**: Mikihiro Fujiwara
- **Copyright**: Copyright © 2026 Mikihiro Fujiwara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01270 (`arXiv:2609.01270v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, boundary-template
constructions, and mathematical remarks in the compiled manuscript
(`main.tex`, `arXiv:2609.01270v2`, Sections 2–7) are formalized in
Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional
axioms or imported megatheorems. For Remark 5.2 (lines 460–463), the
parenthetical equivalence between Farey adjacency and $m_1' + m_2' = m$ holds for $k \ge 3$ and
fails at $(m, k) = (1, 2)$; both the counterexample (`rem_seeds_counterexample_two`,
`not_rem_seeds_sum_equiv`) and the sharp repairs (`rem_seeds_farey_selects`,
`rem_seeds_sum_selects_of_three_le`) are proved under standard Lean axioms and documented in
`## Formalization Notes` above. Sections 8 and 9 of the source manuscript discuss Node.js
computational experiments (`anc/verify-beta.mjs`,
`anc/verify-mediant-variants.mjs`) and open problems
rather than proved theorems (the analytically proved $t = 2$ degeneracy case referenced in
Section 8 is formalized in `signedArea_constantAreaTemplate_two` and
`not_isSimple_constantAreaTemplate_two`).

Reusable mathematical foundations shared across the formalization live in `Mathlib`, `TauCeti`, and
`PaperLib`:

- `PaperLib.Combinatorics.Words.Christoffel` and
  `PaperLib.Combinatorics.Words.StandardFactorization`: binary lower Christoffel words
  `List.lowerChristoffel`, unimodular concatenation, converse characterization, and the
  Borel–Laubie unique standard factorization theorem.
- `PaperLib.NumberTheory.Farey.Mediant`, `PaperLib.NumberTheory.Farey.DyadicSubdivision`, and
  `PaperLib.NumberTheory.Sieve.Kloosterman`: Farey neighbor relations `Rat.AreFareyNeighbors`,
  `Rat.mediant`, modular inverses `Nat.modInvNat`, and dyadic-tree Farey subdivision intervals
  `Int.fareyIntervalAt` and `Int.unitFareyInterval`.
- `TauCeti.Geometry.Polygon.Simple`, `PaperLib.Geometry.Polygon.Basic`,
  `PaperLib.Geometry.Polygon.SignedArea`, and
  `Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation`: planar Euclidean geometry in
  `EuclideanSpace ℝ (Fin 2)`, oriented rotations `Orientation.rotation`, polygonal signed area
  `Polygon.signedArea`, and simple polygons `Polygon.IsSimple`.

## Module Overview

Entry point: `Papers.arxiv_2609_01270` (`Papers/arxiv_2609_01270.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_01270/Defs.lean` | Section 2 & Section 4 | Admissible reduced parameters `IsReducedParam`, Farey adjacency `AreFareyAdjacent`, circular direction system `dirVec`, planar rotation `planeRot`, direction indices `dirIndex`, boundary words `lowerWord`/`upperWord`, polygonal paths `lowerPath`/`upperPath` sharing endpoint $Q$, carry word `carryWord` and its identification with `List.lowerChristoffel (k - m) m`, and fan-twist splice definitions. |
| `Papers/arxiv_2609_01270/MediantSplicing.lean` | Section 2, Section 3, Section 4 | Running example $(2, 5)$ and $(1, 3) \oplus (2, 5) = (3, 8)$, Index Correspondence Lemma (Lemma 3.1, equations $(\ast 1)$, $(\ast 2)$, $(\star)$), Mediant Splicing Theorem (Theorem 4.1), carry-word concatenation (Corollary 4.2), and offset / general affine conventions $n = \alpha k + \beta m$ (Remark 4.3). |
| `Papers/arxiv_2609_01270/BoundaryTemplates.lean` | Section 6 (Table 1, Remark 6.2) | Decoration tokens $\mathsf{Z}, \mathsf{K}, \mathsf{W}, \mathsf{X}$, general `BoundaryTemplate` and `IsClosedTemplatePair`, all seven Table 1 variant templates (`Table1Variant`), closed boundary polygons and chord-area shoelace decomposition, $t$-letter alphabet characterization, $t = 3$ non-permutation closed witness, infinitude of closed template pairs, and signed area formulas and comparisons (Remark 6.2). |
| `Papers/arxiv_2609_01270/UniqueDecomposition.lean` | Section 4 (Corollary 4.2), Section 5 (Theorem 5.1, Remark 5.2), Section 7 (Corollary 7.1) | Borel–Laubie unique standard factorization on `lowerChristoffel` and `carryWord`, canonical Farey-parent pair $(m_1, k_1), (m_2, k_2)$ with $k_1 = m^{-1} \bmod k$, Unique Decomposition Theorem (Theorem 5.1, Parts 1 & 2), degenerate seed analysis and $k = 2$ counterexamples (Remark 5.2), and spiral arm counts $t k_1, t k_2$ (Corollary 7.1). |
| `Papers/arxiv_2609_01270/TemplateSplicing.lean` | Section 2, Section 6 (Theorem 6.1 Part 2, Table 1, Remark 6.2) | Tail compatibility of fan-twist core splicing, lifting of mediant splicing to arbitrary closed boundary template pairs (`separation_decoration_attachment`) and all seven Table 1 variant rows (`Table1Variant.separation_decoration_attachment`), unit edge lengths and equilaterality, and central symmetry, area positivity, and simplicity/non-simplicity of the constant-area hexagon. |
| `Papers/arxiv_2609_01270/PrototileGeometry.lean` | Section 2, Section 4 (Theorem 4.1), Section 6 (Remark 6.2) | Simplicity `Polygon.IsSimple` of all interior prototile $(2k + 2)$-gons (`isSimple_prototilePolygon`) and mediant-spliced children (`mediant_splicing_isSimple`), boundary curve decomposition $L \cup U$ (`prototilePolygon_boundary_eq`), and separation lifting on non-multiset-equal zero-sum templates (`threeZeroSumTemplate_separation`). |
| `Papers/arxiv_2609_01270/TreeGeneration.lean` | Section 5 (Corollary 5.3) & Section 6 (Theorem 6.1) | Terminating Stern–Brocot decomposition tree `decompTree`, seed unit rhombus (`(0, 1)` and `(1, 1)`) simplicity for $t \ge 3$ and degeneracy at $t = 2$, Farey–Stern–Brocot subdivision interval ancestor bridge (`canonicalParents_eq_fareyIntervalAt`), upward single-edge core, lower, and upper path generation (`generation_from_single_edge`), left-to-right leaf carry-word readout (`carryWord_eq_map_treeLeaves`), verification on `(3, 8)`, and full Separation of Generation and Decoration Theorem (`separation_of_generation_and_decoration`). |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Section 2, Preliminaries (lines 166–194) | `IsReducedParam`, `AreFareyAdjacent`, `dirCount`, `unitVec`, `dirVec`, `planeRot`, `dirIndex`, `coreWord`, `coreWord_perm_range`, `lowerWord`, `upperWord`, `edgePathVertices`, `lowerPath`, `upperPath`, `lowerPath_getLast_eq_upperPath_getLast`, `prototilePolygon_length`, `prototilePolygon_edgeLength`, `prototilePolygon_isEquilateral`, `prototilePolygon_boundary_eq`, `isSimple_prototilePolygon` |
| Section 2, Running example (lines 196–204) | `runningExample_dirCount`, `runningExample_isReducedParam`, `runningExample_coreWord`, `runningExample_lowerWord`, `runningExample_upperWord`, `runningExample_carryWord`, `runningExample_areFareyAdjacent`, `runningExample_isReducedParam_mediant`, `runningExample_prototile_vertex_count`, `runningExample_mediant_prototile_vertex_count` |
| Section 2, Carry words (lines 206–219) | `carryLetter`, `carryWord`, `carryLetter_mem_zero_one`, `dirIndex_succ_sub_eq`, `carryWord_eq_map_lowerChristoffel`, `AreFareyAdjacent.mediant_isReducedParam`, `dirCount_add` |
| Section 3, Lemma 3.1 (equations $(\ast 1)$, $(\ast 2)$, $(\star)$, lines 223–277) | `index_correspondence`, `AreFareyAdjacent.dirIndex_left`, `AreFareyAdjacent.dirIndex_right`, `AreFareyAdjacent.floor_rat_left`, `AreFareyAdjacent.floor_rat_right`, `AreFareyAdjacent.dvd_left_num`, `AreFareyAdjacent.dvd_right_num`, `AreFareyAdjacent.star_det` |
| Section 4, Theorem 4.1 (lines 281–314) | `mediant_splicing`, `mediant_splicing_take_lowerEdges`, `mediant_splicing_isSimple`, `lowerPath_mediant_eq_fanTwistSplicePath`, `lowerEdges_mediant_eq_fanTwistSpliceEdges`, `coreEdges_mediant_eq_fanTwistCoreEdges`, `mediant_terminal_dirVec`, `norm_mem_fanTwistSpliceEdges` |
| Section 4, Corollary 4.2 (lines 316–329) | `carryWord_mediant_eq_append`, `lowerChristoffel_mediant_eq_append`, `existsUnique_lowerChristoffel_factorization_of_mediant`, `existsUnique_carryWord_factorization_of_mediant` |
| Section 4, Remark 4.3 (lines 331–364) | `affineDirCount`, `offsetDirCount`, `affineDirCount_add`, `offsetDirCount_add`, `affineDirCount_left_residue`, `affineDirCount_right_residue`, `affineDirCount_left_rot`, `affineDirCount_right_rot`, `affineDirCount_terminal_rot`, `affineDirCount_terminal_rot_eq_zero_iff`, `offsetDirCount_left_rot`, `offsetDirCount_right_rot`, `offsetDirCount_terminal_rot` |
| Section 5, Theorem 5.1 (lines 383–455) | `canonicalLeftDen`, `canonicalLeftNum`, `canonicalRightNum`, `canonicalRightDen`, `canonical_areFareyAdjacent`, `unique_decomposition_farey_parents`, `unique_decomposition_rigidity`, `unique_decomposition`, `canonical_upper_splicePath`, `areFareyAdjacent_of_fanTwistSplicePath_eq_of_two_le`, `areFareyAdjacent_of_fanTwistSplicePath_eq_of_three_le` |
| Section 5, Remark 5.2 (lines 457–464) | `seed_coreWord_eq`, `seed_coreEdges_eq`, `seed_lowerWord_eq`, `seed_upperWord_eq`, `fanTwistSplicePath_seed_left`, `fanTwistSplicePath_seed_right`, `rem_seeds_farey_selects`, `rem_seeds_sum_selects_of_three_le`, `rem_seeds_counterexample_two`, `rem_seeds_counterexample_two_of_two_le`, `not_rem_seeds_sum_equiv`, `not_rem_seeds_sum_selects_canonical` |
| Section 5, Corollary 5.3 (lines 466–482) | `decompTree`, `treeLeaves`, `mem_treeLeaves_decompTree`, `seed_prototilePolygon_vertex`, `seed_prototilePolygon_signedArea`, `seed_prototilePolygon_signedArea_two`, `seed_prototilePolygon_signedArea_pos`, `not_isSimple_seed_prototilePolygon_two`, `isSimple_seed_prototilePolygon`, `canonicalParents_eq_fareyIntervalAt`, `canonicalLeft_fareyIntervalAt_ancestor`, `canonicalRight_fareyIntervalAt_ancestor`, `reconstructCoreEdges_decompTree`, `reconstructLowerPath_decompTree`, `reconstructUpperPath_decompTree`, `carryWord_eq_map_treeLeaves`, `generation_from_single_edge`, `decompTree_three_eight_leaves` |
| Section 6, Table 1 (lines 493–525) | `decZ`, `decK`, `BoundaryTemplate`, `Table1Variant`, `Table1Variant.lowerTemplate`, `Table1Variant.upperTemplate`, `Table1Variant.effectiveDecs_perm`, `Table1Variant.isClosedTemplatePair` |
| Section 6, Theorem 6.1 (lines 528–585) | `separation_core_generation`, `BoundaryTemplate.attachDecorations`, `BoundaryTemplate.splicePath_eq_evalPath`, `separation_decoration_attachment`, `Table1Variant.separation_decoration_attachment`, `separation_of_generation_and_decoration` |
| Section 6, Remark 6.2 (lines 595–621) | `decW`, `decX`, `dirVec_eq_decVec_iff_dvd`, `systemInvariant_dirVec_iff_dvd`, `dirVec_eq_decVec_iff_dvd_nat`, `systemInvariant_dirVec_iff_dvd_nat`, `card_image_decVec`, `decVec_three_sum_zero`, `exists_closedTemplatePair_three_not_perm`, `threeZeroSumTemplate_separation`, `infinite_closedTemplatePairs`, `signedArea_constantAreaTemplate`, `signedArea_constantAreaTemplate_two`, `signedArea_constantAreaTemplate_pos`, `signedArea_prototilePolygon`, `signedArea_constantAreaTemplate_lt_prototilePolygon`, `not_isSimple_constantAreaTemplate_two`, `not_isSimple_constantAreaTemplate_three_one_two`, `constantAreaTemplate_one_two_centrallySymmetric`, `isSimple_constantAreaTemplate_one_two` |
| Section 7, Corollary 7.1 (lines 623–642) | `ccwSpiralArms`, `cwSpiralArms`, `cwSpiralArms_eq_mul_canonicalRightDen`, `ccwSpiralArms_add_cwSpiralArms`, `spiral_arms_farey_parents`, `runningExample_spiralArms` |
