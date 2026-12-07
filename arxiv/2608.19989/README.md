# On Facet Gaps of Order and Chain Polytopes (`arXiv:2608.19989v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghislain Fourier, *"On facet gaps of order and chain polytopes"*,
`arXiv:2608.19989v1`.

## Source & Attribution

- **Title**: *On facet gaps of order and chain polytopes*
- **Author(s)**: Ghislain Fourier
- **Copyright**: Copyright © 2026 Ghislain Fourier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19989 (`arXiv:2608.19989v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Mathematical Scope

All definitions, theorems, propositions, corollaries, remarks, examples, and figure realizations
in `arXiv:2608.19989v1` are formalized inside `namespace Papers.arxiv_2608_19989`, exported via
`Papers/arxiv_2608_19989.lean`, and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or conditional conjecture
hypotheses:

- **Sections 1–2 (`Papers/arxiv_2608_19989/FacetGap.lean`)**: The facet gap
  $\mathrm{gap}(P) = f_{|P|-1}(\mathcal{C}(P)) - f_{|P|-1}(\mathcal{O}(P))$ (`posetFacetGap`),
  bounded-extension local counts $d(q)$ (`downMaxChainCount`) and $r(q)$ (`upCoverCount`) on
  `WithBotTop P`, star elements $\mathrm{St}(P)$ (`IsStarElement`, `starElements`) and local
  weights $w(q) = (d(q)-1)(r(q)-1)$ (`starWeight`), the cover and double-counting identities
  (`sum_upCoverCount`, `downMaxChainCount_eq_sum_covBy_of_not_isMin`,
  `sum_downMaxChainCount_mul_upCoverCount`), and Theorem 2.1 (`posetFacetGap_eq_sum`,
  `posetFacetGap_eq_sum_starElements`, `posetFacetGap_nonneg`,
  `faceCount_orderPolytope_add_sum_starElements_eq`).
- **Remark 2.2 (`Papers/arxiv_2608_19989/DualFacetGap.lean`)**: Order-duality invariance
  $\mathrm{gap}(P^{\mathrm{op}}) = \mathrm{gap}(P)$ (`posetFacetGap_orderDual`), upward
  maximal-chain count $u(q)$ (`upMaxChainCount`), lower cover count $\ell(q)$ (`downCoverCount`),
  dual star elements and weights (`IsDualStarElement`, `dualStarElements`, `dualStarWeight`), the
  dual gap formula (`posetFacetGap_eq_sum_dual`, `posetFacetGap_eq_sum_dualStarElements`),
  evaluations on `Order.PosetX` (`posetFacetGap_posetX`, `starElements_posetX`,
  `dualStarElements_posetX`), and gap-one endpoint localization (`orchid_endpoint_localization`).
- **Example 2.3 & Figure 1 (`Papers/arxiv_2608_19989/ProductGrid.lean`)**: Closed formulas for
  $d(p) = \binom{p_1 + p_2}{p_1}$, $r(p)$, maximal chains, and cover edges on
  `Fin (m + 1) × Fin (n + 1)` (`downMaxChainCount_fin_prod`, `upCoverCount_fin_prod`,
  `card_maxChain_fin_prod`, `card_covBy_fin_prod`), specialized to the $4 \times 4$ diamond grid
  `Fin 4 × Fin 4` ($f_{15}(\mathcal{O}) = 26$, $f_{15}(\mathcal{C}) = 36$, $\mathrm{gap} = 10$,
  four star elements with types $(2,2), (3,2), (3,2), (6,2)$ and weights $1, 2, 2, 5$).
- **Section 3 (`Papers/arxiv_2608_19989/SmallGaps.lean`)**: Corollary 3.1 classifying
  $\mathrm{gap}(P) \in \{0, 1, 2\}$ via local star data (`posetFacetGap_eq_zero_iff`,
  `posetFacetGap_eq_one_iff`, `posetFacetGap_eq_one_iff_existsUnique`,
  `posetFacetGap_eq_two_iff`, `posetFacetGap_eq_two_iff_xor`,
  `posetFacetGap_eq_two_iff_exists_pair`), equivalence between star-freeness and $X$-avoidance
  (`exists_isStarElement_iff_containsPosetX`, `posetFacetGap_eq_zero_iff_not_containsPosetX`), and
  intrinsic linear stalk localization between the unique dual star and unique star when
  $\mathrm{gap}(P) = 1$ (`gap_one_stalk_of_singleton`, `gap_one_stalk_structure`).
- **Section 3, Figure 2 (`Papers/arxiv_2608_19989/GapTwoRealizations.lean`)**: Additivity of
  `posetFacetGap` on disjoint poset sums `P ⊕ Q` (`posetFacetGap_sum`), compact minimal
  realizations (`Gap2IncomparablePoset`, `Gap2ComparablePoset`, `Gap2WeightTwo32Poset` and its
  dual), and exact Hasse-diagram realizations of all three diagrams in Figure 2
  (`Gap2TikzIncomparablePoset`, `Gap2TikzComparablePoset`, `Gap2TikzWeightTwo32Poset` with
  $d(q) = 3$ and $\ell(q) = 1$, plus its order dual of type $(2, 3)$).
- **Section 4 (`Papers/arxiv_2608_19989/MarkedChainOrderGap.lean`)**: Proposition 4.1
  (`faceCount_markedChainOrderPolytope_eq_add_sum`) and pairwise facet-difference formula
  (`faceCount_markedChainOrderPolytope_sub_eq`) for marked chain–order polytopes
  $\mathcal{CO}_{U_1, U_2}(\lambda)$ of regular marked posets $(P, A, \lambda)$ across admissible
  vertex decompositions $P \setminus A = U_1 \sqcup U_2$, step-by-step non-star unimodular/affine
  invariance and star weight increments, specialization to `(WithBotTop P, {⊥, ⊤}, (0, 1))` and
  ordinary chain–order polytopes `Order.chainOrderPolytope I` recovering Theorem 2.1, and the
  interpolating facet-increment behavior in the gap-one stalk and gap-two configurations. As noted
  in Section 4 of `arXiv:2608.19989v1`, Proposition 4.1 applies to the vertex-decomposed marked
  chain–order polytopes of Fang–Fourier, whereas the paper makes no claim for the edge-decomposed
  order–chain polytopes of Hibi–Li–Li–Mu–Tsuchiya.

## Supporting `PaperLib` Modules

General background on marked chain–order polytopes of Fang–Fourier (2016) is developed under
standard Lean axioms in `PaperLib/Combinatorics/OrderPolytope/`:

- `PaperLib/Combinatorics/OrderPolytope/Marked.lean`: marked posets, admissible decompositions,
  marked order/chain/chain–order polytopes, partial Stanley transfer bijections, polytopality,
  full affine dimension under strict markings, regular marked posets and their combinatorial
  characterization, and the `WithBotTop` specialization.
- `PaperLib/Combinatorics/OrderPolytope/MarkedSatChain.lean`: marked saturated chains,
  lower-cover recursion, marked star elements, and marked star weights.
- `PaperLib/Combinatorics/OrderPolytope/MarkedFacets.lean`: minimal defining inequality system
  and exact facet classification (`Order.markedChainOrderPolytopeFacetEquiv`) for regular marked
  posets.
- `PaperLib/Combinatorics/OrderPolytope/MarkedFacetCount.lean`: facet count of marked order
  polytopes, single-element step formula, and closed-form facet enumeration via marked star
  weights.
- `PaperLib/Combinatorics/OrderPolytope/MarkedUnimodular.lean`: integer-linear affine and
  unimodular equivalences across non-star single-element transfers between admissible
  decompositions.
