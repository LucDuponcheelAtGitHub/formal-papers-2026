# Formalization of *Counting Strict Gridlock on Graphs* (`arXiv:2603.18289v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthew I. Jones and Zachary Winkeler, *Counting Strict Gridlock on Graphs* (`arXiv:2603.18289v1`), proving every compiled definition, structural lemma, polynomiality theorem, local recurrence, algorithmic reduction, and group-structure example in `namespace Papers.arxiv_2603_18289` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Counting Strict Gridlock on Graphs*
- **Author(s)**: Matthew I. Jones, Zachary Winkeler
- **Copyright**: Copyright © 2026 Matthew I. Jones, Zachary Winkeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18289 (`arXiv:2603.18289v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Tacit non-degeneracy hypotheses**: Standard tacit hypotheses are stated explicitly in the Lean signatures: `[Nonempty V]` in `loPoly_coeff_zero`, `[Nonempty V]` and `∀ v, 0 < G.degree v` in `sgCount_add_eq_loCount` / `sgPoly_eval_natCast`, `2 ≤ n` in `loCount_completeGraph` / `loPoly_completeGraph` / `sgPoly_completeGraph`, and `1 ≤ d` in `minimalGraph_connected` / `loPoly_minimalGraph_natDegree`.
- **Source presentation notes**:
  - In `thm:properties`(a) (`main.tex:143, 496`), the paper informally refers to a "gridlocked coloring" when counting locally-optimal colorings (`loSet G (Fintype.card V)`); `loPoly_natDegree_eq_max_colors` formalizes the exact statement.
  - In `thm:recurrence` (`main.tex:340`) and `ex:degree-four-step-two` (`main.tex:391-400`), the sharp leaf count is `ℓ = n - 2b + 1` (the proof prose at `main.tex:350` prints `n - 2b + 2` as a benign typo); `loCountNV_recurrence` and `loCount_recurrence` formalize the sharp formula.
  - Section 5 concludes with an illustrative non-strict gridlock diagram (`fig:nonstrict_gridlock` / `nonstrict_gridlock.png`) carrying no formal theorem or mathematical claim.
- **Formalization notes**: None (see `## Formalization Notes`).

## Module Map

| Module | Contents & Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| [../arxiv-2603.18289.lean](Papers/arxiv_2603_18289/) | Root export umbrella importing all 7 submodules | `arXiv:2603.18289v1` |
| [Defs.lean](Papers/arxiv_2603_18289/Defs.lean) | `colorCount`, `IsLocallyOptimal`, `IsStrictGridlock`, `IsConsensusColoring`, `loSet`, `loCount`, `sgSet`, `sgCount`, `IsLocallyOptimalPartition`, `loPartitions`, `loPoly`, `NVGraph`, `IsLocallyOptimalNV`, `loCountNV`, `sgCountNV`, `loPolyNV`, `twin_color_eq` | Sec. 2 (`main.tex:106-126`), Sec. 3.2 (`main.tex:337`), Sec. 3.3 (`main.tex:471-488`), App. A (`main.tex:571`) |
| [PartitionsAndProperties.lean](Papers/arxiv_2603_18289/PartitionsAndProperties.lean) | `loCountNV_eq_sum_descFactorial`, `loCount_eq_sum_descFactorial`, `loPoly_eval_natCast`, `lo_is_polynomial`, `sgPoly`, `sgCount_add_eq_loCount`, `sgPoly_eval_natCast`, `loCount_completeGraph`, `loPoly_completeGraph`, `sgPoly_completeGraph`, `loPoly_coeff_zero`, `loPoly_natDegree_eq_max_colors`, `loPoly_leadingCoeff_eq_card`, `card_colorClass_ge_three`, `loPoly_natDegree_le_div_three`, `minimalGraph`, `loPoly_minimalGraph_natDegree` | Sec. 2 (`main.tex:117-170`, `minimal_new.png`), Sec. 3.3 (`main.tex:471-500`) |
| [LowDegree.lean](Papers/arxiv_2603_18289/LowDegree.lean) | `leaf_color_eq`, `leaf_color_eq_nv`, `bivalent_color_eq`, `bivalent_adj_color_eq`, `loSet_subdivideEdge_equiv`, `loCount_subdivideEdge`, `loCount_subdivideEdge_of_degree_eq_one`, `NVGraph.subdivideEdge`, `loCountNV_subdivideEdge_of_degree_eq_one`, `bivalentNeighborCount`, `IsBivalentDense`, `bivalentSubgraph`, `bivalentDense_loCount_eq_pow`, `bivalentDense_loCountNV_eq_pow`, `subdivideTwo`, `subdivideThree`, `loCount_trivalent` | Sec. 3.1.1 (`main.tex:180-190`), Sec. 3.1.2 (`main.tex:194-232`), Sec. 3.1.3 (`main.tex:236-260`) |
| [Recurrence.lean](Papers/arxiv_2603_18289/Recurrence.lean) | `NVGraph.modify`, `SimpleGraph.subdivideAt`, `loCountNV_modify_eq_loCount_subdivideAt`, `IsLocallyOptimalWithLeaves`, `loBaseSetNV`, `isLocallyOptimalNV_modify_iff`, `loCountNV_any_degree`, `loCount_any_degree`, `loPolyNV_any_degree`, `loPoly_any_degree`, `loCountNV_ex_degree_four`, `loCount_ex_degree_four`, `loPoly_ex_degree_four` | Sec. 3.2 (`main.tex:271-334`, `degree_four_recursion_1.png`) |
| [BivalentRecurrence.lean](Papers/arxiv_2603_18289/BivalentRecurrence.lean) | `loCountNV_recurrence`, `loPolyNV_recurrence`, `loCount_recurrence`, `loPoly_recurrence`, `loCountNV_ex_degree_four_step_two_expanded`, `loCountNV_ex_degree_four_step_two`, `loCountNV_ex_degree_four_step_two_of_recurrence`, `loCountNV_ex_degree_four_full_expanded`, `loCountNV_ex_degree_four_full`, `loCount_ex_degree_four_full`, `loPoly_ex_degree_four_full` | Sec. 3.2 (`main.tex:339-449`, `degree_four_recursion_2.png`, `degree_four_full_recursion.png`) |
| [Algorithm.lean](Papers/arxiv_2603_18289/Algorithm.lean) | `loCountNV_eq_sum_powers`, `loPolyNV_eq_sum_monomials`, `loPoly_eq_sum_monomials`, `lo_is_polynomial_algorithmic`, `loPoly_trivalent`, `degThreeRecurGraph`, `loCount_degThreeRecurGraph`, `loPoly_degThreeRecurGraph` | Sec. 3.1.3 (`main.tex:264-269`, `degree_three_recursion.png`), Sec. 3.2 (`main.tex:451-466`) |
| [GroupStructureExamples.lean](Papers/arxiv_2603_18289/GroupStructureExamples.lean) | `CliqueVertex`, `G7Graph`, `G9Graph`, `G7Graph_clique_monochromatic`, `G9Graph_clique_monochromatic`, `sgSet_G7Graph_equiv_cycleColoring`, `card_cycleGraph5_coloring`, `sgCount_G7Graph`, `sgPoly_G7Graph`, `loCount_G9Graph`, `sgCount_G9Graph`, `sgPoly_G9Graph`, `sgCount_G7Graph_le_G9Graph`, `sgCount_G7Graph_lt_G9Graph`, `sgCount_G7Graph_two`, `sgCount_G9Graph_two`, explicit non-vacuity witnesses | Sec. 4 (`main.tex:506-532`), App. A (`main.tex:561-615`), `graphG7.png`, `graphG9.png`, `G9_colors_adjacent.png`, `G9_colors_not_adjacent_2.png` |

## Canonical Carriers Reused

- `SimpleGraph`, `neighborFinset`, `degree`, `SimpleGraph.Connected`, `ConnectedComponent`, `SimpleGraph.completeGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.Coloring` (`Mathlib.Combinatorics.SimpleGraph.*`)
- `SimpleGraph.subdivideEdge` (`PaperLib.Combinatorics.GraphMinor.Subdivision.Basic`)
- `Finpartition`, `Finpartition.ofSetoid` (`Mathlib.Order.Partition.Finpartition`)
- `Polynomial ℤ`, `descPochhammer`, `Nat.descFactorial` (`Mathlib.RingTheory.Polynomial.Pochhammer`, `Mathlib.Algebra.Polynomial.*`)
- `Finset.inclusion_exclusion_card_biUnion` (`Mathlib.Combinatorics.Enumerative.InclusionExclusion`)

## Verification

Verified on a frozen `HEAD` commit with zero `sorry`s:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_18289'
lake exe axioms --module 'Papers.arxiv_2603_18289'
```
