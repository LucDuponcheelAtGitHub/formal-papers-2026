# Formalization of `arXiv:2608.04659v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Andrea Munaro's *"Subdivided expanders and counterexamples to the Tree Product Conjecture"* (`arXiv:2608.04659v1`, source file `arxiv_v1.tex`).

Every definition, construction, intermediate lemma, theorem, and prerequisite (including Bollobás's cubic `(3 / 20)`-edge-expander existence theorem, Dvořák's balanced-separation lower bound for subdivided cubic expanders, and greedy component binning) is formally proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Subdivided expanders and counterexamples to the Tree Product Conjecture*
- **Author(s)**: Andrea Munaro
- **Copyright**: Copyright © 2026 Andrea Munaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04659 (`arXiv:2608.04659v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv-2608.04659.lean`](Papers/arxiv_2608_04659/): top-level re-export of all paper modules inside `namespace Papers.arxiv_2608_04659`.
- [`Defs.lean`](Papers/arxiv_2608_04659/Defs.lean): paper-specific definitions (`IsSubcubic`, `periodicLevelSet`, `subdivLength`, `subdivOrder`) and basic order/degree bridges (`isSubcubic_of_isRegularOfDegree_three`, `card_uniformSubdivision_eq_subdivOrder`, `subdivOrder_cast_eq`).
- [`ProductSeparator.lean`](Papers/arxiv_2608_04659/ProductSeparator.lean): §2 periodic-level component bounds (`periodic_level_components`) and small `(2 / 3)`-balanced separations for finite subgraphs of strong products of linear-growth trees and cliques (`product_of_trees_separator`).
- [`SubdivisionGrowth.lean`](Papers/arxiv_2608_04659/SubdivisionGrowth.lean): §3 ball growth bounds for subdivisions (`small_ball`, `ball_estimate`), convexity comparison (`expo_poly_comp`), degree-`d` polynomial growth (`poly_growth`), subdivision order equivalence (`expander_subdiv_order`), and families of polynomial-growth graphs requiring `Ω(n^(1 - 1/d) log_2 n)` balanced separators (`large_sep_poly_growth`).
- [`Main.lean`](Papers/arxiv_2608_04659/Main.lean): §4 disproof of the fixed-dimension Tree Product Conjecture for all integers `d ≥ 2` (`not_treeProductConjectureAt_of_two_le`) and disproof of the full conjecture (`not_treeProductConjecture`).

### Supporting General Library Modules

- [`PaperLib/Combinatorics/SimpleGraph/PolynomialGrowth.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/PolynomialGrowth.lean): `SimpleGraph.IsBalancedSeparation`, greedy component binning (`SimpleGraph.exists_isBalancedSeparation_of_components_le`), `SimpleGraph.HasGrowthBound`, `SimpleGraph.HasPolynomialGrowth`, `SimpleGraph.HasLinearGrowthGraph`, `SimpleGraph.TreeProductConjectureAt`, and `SimpleGraph.TreeProductConjecture`.
- [`PaperLib/Combinatorics/ExpanderRouting/CubicExpanders.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExpanderRouting/CubicExpanders.lean): unconditional proof of Bollobás's existence theorem for cubic `(3 / 20)`-edge-expanders (`SimpleGraph.exists_cubic_three_twentieths_edgeExpander`, `SimpleGraph.exists_cubic_three_twentieths_edgeExpander_card`).
- [`PaperLib/Combinatorics/ExpanderRouting/SubdivisionSeparator.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/ExpanderRouting/SubdivisionSeparator.lean): uniform and non-uniform finite edge-finset subdivisions (`SimpleGraph.subdivideEdgeFinsetGraph`, `SimpleGraph.uniformSubdivision`), metric scaling (`SimpleGraph.edist_uniformSubdivision_inl_inl`), and Dvořák's balanced-separation lower bound (`SimpleGraph.IsEdgeExpander.balancedSeparation_subdivision_le`, `SimpleGraph.IsEdgeExpander.balancedSeparation_uniformSubdivision_le`).

## Claim Correspondence (`arxiv_v1.tex`)

| Source Label (`arxiv_v1.tex`) | Lean Declaration | Summary |
|:--- |:--- |:--- |
| `conj:tree-product` (L190) | `SimpleGraph.TreeProductConjecture` / `SimpleGraph.TreeProductConjectureAt` | Tree Product Conjecture statement (`Prop`) |
| `cubic-expanders` (L225) | `SimpleGraph.exists_cubic_three_twentieths_edgeExpander` | Existence of cubic `(3 / 20)`-edge-expanders |
| `dvorak-separators` (L233) | `SimpleGraph.IsEdgeExpander.balancedSeparation_subdivision_le` | Balanced-separation lower bound for subdivided cubic expanders |
| `periodic-level-components` (L265) | `Papers.arxiv_2608_04659.periodic_level_components` | Component diameter `< 2p` and size `≤ 2ap` after removing a periodic level |
| `product-of-trees-separator` (L285) | `Papers.arxiv_2608_04659.product_of_trees_separator` | `4 a d (3 s)^(1 / d) n^(1 - 1 / d)` balanced separator in `T₁ ⊠ ⋯ ⊠ T_d ⊠ K_s` |
| `small-ball` (L336) | `Papers.arxiv_2608_04659.small_ball` | `\|B_{G'}(x, r)\| ≤ 7r` for `1 ≤ r < k / 2` |
| `ball-estimate` (L350) | `Papers.arxiv_2608_04659.ball_estimate` | `\|B_{G'}(x, r)\| ≤ 18 k min{n, 2^(⌈r / k⌉ + 1)}` (proved for all `r : ℕ`) |
| `expo-poly-comp` (L386) | `Papers.arxiv_2608_04659.expo_poly_comp` | `min{n, 2^q} ≤ q^d (n / (log_2 n)^d)` for `d > 1`, `n ≥ N₁(d)`, `q ≥ 1` |
| `poly-growth` (L413) | `Papers.arxiv_2608_04659.poly_growth` | Degree-`d` polynomial growth for `subdivLength d n`-subdivisions of cubic graphs |
| `expander-subdiv-order` (L435) | `Papers.arxiv_2608_04659.expander_subdiv_order` | `n = Θ(n_s^(1 - 1 / d) log_2 n_s)` |
| `large-sep-poly-growth` (L491) | `Papers.arxiv_2608_04659.large_sep_poly_growth` | Degree-`d` polynomial-growth family requiring `Ω(n^(1 - 1 / d) log_2 n)` separators |
| §4 Theorem (L532) | `Papers.arxiv_2608_04659.not_treeProductConjectureAt_of_two_le`, `not_treeProductConjecture` | Failure of the Tree Product Conjecture for every integer `d ≥ 2` |
