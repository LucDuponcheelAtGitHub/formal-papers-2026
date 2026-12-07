# The Cayley Graph of a Quandle (`arXiv:2604.17011v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of David Dolžan and Bogdana Oliynyk,
*The Cayley graph of a quandle* (`arXiv:2604.17011v1`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib`
carriers (`Shelf`, `Rack`, `Quandle`, `Quandle.Conj`, `Quandle.Core`, `Quandle.AddCore`,
`Quandle.AddAlexander`, `Quandle.GenAlexander`, `Quandle.Dihedral`, `DihedralGroup`,
`Equiv.Perm`, `Digraph`, `Digraph.IsRegularOfDegree`, `Digraph.SCC`, `Digraph.WCC`, `Digraph.dist`,
and `Digraph.diam`).

All declarations live strictly inside `namespace Papers.arxiv_2604_17011` and are re-exported
from [`Papers/arxiv_2604_17011.lean`](Papers/arxiv_2604_17011/).

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2604.17011v1`: David Dolžan and Bogdana
Oliynyk, *The Cayley graph of a quandle*), together with compiling Lean 4 witnesses and repaired
proofs under standard Lean axioms.

### 1. Swapped involutivity justification in Example 3.7

- **Source location**: `main.tex` (`arXiv:2604.17011v1`), Section 3,
  Example 3.7, line 446.
- **Source text**: For $G = \mathbb{Z}_4 \times \mathbb{Z}_4$ with automorphisms
  $t_1(x, y) = (y, 3x + 2y)$ and $t_2(x, y) = (x + 2y, 2x + y)$, the final sentence states:
  > "Note also that the two Alexander quandles themselves are also nonisomorphic, since
  > $t_1^2 = \mathrm{id}$ and $t_2^2 \neq \mathrm{id}$."
- **Note**: The roles of $t_1$ and $t_2$ in the squared-automorphism check are reversed.
  Direct computation in $\mathbb{Z}_4 \times \mathbb{Z}_4$ gives
  $t_1^2(1, 0) = t_1(0, 3) = (3, 2) \neq (1, 0)$ (and in fact $t_1^4 = \mathrm{id}$, so $t_1$ has
  order $4$), while $t_2^2(x, y) = (5x + 4y, 4x + 5y) = (x, y)$ for all
  $(x, y) \in \mathbb{Z}_4 \times \mathbb{Z}_4$, so $t_2^2 = \mathrm{id}$.
- **Lean witness**: In [`Alexander.lean`](Papers/arxiv_2604_17011/Alexander.lean),
  - `Papers.arxiv_2604_17011.ex37_aut1_sq_ne_one` proves
    `Multiplicative.ofAdd ex37Aut₁ * Multiplicative.ofAdd ex37Aut₁ ≠ 1` (with
    `ex37_aut1_pow_four_eq_one` proving order dividing `4`), and
  - `Papers.arxiv_2604_17011.ex37_aut2_sq_eq_one` proves
    `Multiplicative.ofAdd ex37Aut₂ * Multiplicative.ofAdd ex37Aut₂ = 1`.
- **Amended justification and conclusion**: By `isInvolutory_addAlexander_iff`, an additive
  Alexander quandle `Quandle.AddAlexander G t` is involutory if and only if $t^2 = \mathrm{id}$.
  Hence $A_{t_2}(G)$ is involutory (`ex37_addAlexander_aut2_isInvolutory`) whereas $A_{t_1}(G)$ is
  not (`ex37_addAlexander_aut1_not_isInvolutory`), which confirms the stated conclusion that
  $A_{t_1}(G)$ and $A_{t_2}(G)$ are nonisomorphic quandles (`ex37_isEmpty_shelfEquiv`).

### 2. Right cosets vs. left cosets for the fibers in the proof of Theorem 4.2

- **Source location**: `main.tex` (`arXiv:2604.17011v1`), Section 4,
  proof of Theorem 4.2, line 490.
- **Source text**: Setting $H = \{g \in G : \varphi(g) = g\}$ and $f_x(y) = x \rhd y = \varphi(xy^{-1})y$,
  after showing $f_x(y) = f_x(z) \iff yz^{-1} \in H$, the proof states:
  > "Thus the fibers of $f_x$ are exactly the left cosets of $H$."
- **Note**: The relation $yz^{-1} \in H$ holds if and only if $y \in Hz$, so the fibers of
  $f_x$ are the **right** cosets $Hz$ of $H$ rather than the left cosets $zH$. When $H$ is not a
  normal subgroup of $G$, a fiber of $f_x$ need not coincide with any left coset of $H$. Because
  right cosets and left cosets of $H$ have the same cardinality $[G : H]$ (via inversion
  $Hz \mapsto z^{-1}H$), the conclusion of Theorem 4.2 ($d^+(x) = d^-(z) = [G : H]$) remains true.
- **Lean witness**: In [`GenAlexanderRegular.lean`](Papers/arxiv_2604_17011/GenAlexanderRegular.lean),
  `Papers.arxiv_2604_17011.thm42_fiber_ne_leftCoset_witness` takes $G = S_3$
  (`Equiv.Perm (Fin 3)`), $\varphi(g) = (1\,2)g(1\,2)^{-1}$, $x = 1$, $z = (1\,3)$, and
  $y = (1\,2)(1\,3)$, proving that $x \rhd y = x \rhd z$, $y \notin zH$, and the fiber
  $\{w \in S_3 : x \rhd w = x \rhd z\}$ is not equal to $gH$ for any $g \in S_3$.
- **Amended statement and proof**: In [`GenAlexanderRegular.lean`](Papers/arxiv_2604_17011/GenAlexanderRegular.lean),
  `fiber_rightAct_eq_rightCoset` proves that the fiber $\{y : x \rhd y = x \rhd z\}$ equals the
  right coset $Hz$, and `outNeighborEquivQuotient`, `inNeighborEquivQuotient`,
  `mk_outNeighborSet_genAlexander`, `mk_inNeighborSet_genAlexander`,
  `ncard_outNeighborSet_genAlexander`, `ncard_inNeighborSet_genAlexander`, and
  `isRegularOfDegree_cayleyDigraph_genAlexander` prove Theorem 4.2 via `QuotientGroup.rightRel H`
  and the canonical bijection `QuotientGroup.quotientRightRelEquivQuotientLeftRel H`.

## Source & Attribution

- **Title**: *The Cayley graph of a quandle*
- **Author(s)**: David Dolžan, Bogdana Oliynyk
- **Copyright**: Copyright © 2026 David Dolžan, Bogdana Oliynyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17011 (`arXiv:2604.17011v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2604.17011v1` (`main.tex`).
- **Coverage**: Every definition, example, lemma, proposition, theorem, corollary, and figure
  (Figures 1–4) in Sections 1–4 of the paper is formalized with zero `sorry`.
- **Formalization notes**: Two minor discrepancies in `arXiv:2604.17011v1` (the swapped involutivity
  reason in Example 3.7 and the left-vs-right coset wording in the proof of Theorem 4.2) are
  documented with compiling Lean counterexamples and repaired proofs in
  `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section / item | Lean module | Main declarations (`Papers.arxiv_2604_17011.*`) |
|:--- |:--- |:--- |
| Sec. 1–2: Defs. 1.1–1.2, Exs. 2.1–2.6, Lem. 2.7, graph notions | [`Defs.lean`](Papers/arxiv_2604_17011/Defs.lean) | `rightAct`, `cayleyDigraph`, `cayleyDigraph_adj_self`, `IsCompleteDirected`, `IsEdgeless`, `sccEquivWCCOfIsSymmetric`, `conjClassesUnionSubquandle`, `addAlexanderNegEquivAddCore`, `genAlexanderEquivAddAlexander` |
| Sec. 3, Lemma 3.1 | [`Defs.lean`](Papers/arxiv_2604_17011/Defs.lean) | `isEdgeless_cayleyDigraph_iff_isTrivial`, `cayleyDigraph_eq_diagDigraph_iff_isTrivial` |
| Sec. 3, Proposition 3.2 | [`Conjugation.lean`](Papers/arxiv_2604_17011/Conjugation.lean) | `isSymmetric_cayleyDigraph_conj`, `isSymmetric_cayleyDigraph_conjOpposite`, `sccEquivConjClasses`, `sccEquivConjClassesOpposite`, `isCompleteDirected_induce_scc_cayleyDigraph_conj`, `isCompleteDirected_induce_scc_cayleyDigraph_conjOpposite`, `conj_perm_fin3_witness` |
| Sec. 3, Proposition 3.3 | [`Takasaki.lean`](Papers/arxiv_2604_17011/Takasaki.lean) | `isSymmetric_cayleyDigraph_addCore_int`, `cayleyDigraph_addCore_int_adj_iff_modEq`, `existsUnique_rightAct_addCore_int_of_even`, `card_scc_cayleyDigraph_addCore_int`, `countable_infinite_scc_cayleyDigraph_addCore_int`, `nonempty_iso_top_induce_scc_cayleyDigraph_addCore_int` |
| Sec. 3, Proposition 3.4 & Fig. 1 (`R_4`) | [`Dihedral.lean`](Papers/arxiv_2604_17011/Dihedral.lean) | `isSymmetric_cayleyDigraph_dihedral`, `dihedral_odd`, `dihedral_even`, `dihedral_four_adj_iff`, `dihedral_four_cayleyDigraph`, `dihedral_three_cayleyDigraph` |
| Sec. 3, Theorem 3.5, Cor. 3.6, Ex. 3.7 | [`Alexander.lean`](Papers/arxiv_2604_17011/Alexander.lean) | `idSubAutRange`, `carrier_toSCC_cayleyDigraph_addAlexander`, `isCompleteDirected_induce_scc_cayleyDigraph_addAlexander`, `card_scc_cayleyDigraph_addAlexander`, `nonempty_iso_disjointUnion_cayleyDigraph_addAlexander`, `nonempty_iso_cayleyDigraph_addAlexander_iff`, `ex37_isEmpty_addEquiv_idSubAutRange`, `ex37_nonempty_cayleyDigraph_iso`, `ex37_isEmpty_shelfEquiv` |
| Sec. 4, Lemma 4.1, Thm. 4.2, Ex. 4.3 & Fig. 2 | [`GenAlexanderRegular.lean`](Papers/arxiv_2604_17011/GenAlexanderRegular.lean) | `fixedPointsSubgroup`, `genAlexander_rightAct_eq_iff`, `fiber_rightAct_eq_rightCoset`, `outNeighborEquivQuotient`, `inNeighborEquivQuotient`, `mk_outNeighborSet_genAlexander`, `mk_inNeighborSet_genAlexander`, `isRegularOfDegree_cayleyDigraph_genAlexander`, `thm42_fiber_ne_leftCoset_witness`, `s4_fixedPointsSubgroup_card`, `s4_cayleyDigraph_isRegular`, `s4_carrier_toSCC_one_eq_alternatingGroup`, `s4_fig2_adj_iff`, `s4_fig2_not_isCompleteDirected` |
| Sec. 4, Example 4.4 & Figs. 3–4 | [`GenAlexanderDihedral.lean`](Papers/arxiv_2604_17011/GenAlexanderDihedral.lean) | `dihedralConjAut`, `loopedCycleDigraph`, `loopedCycleDigraph_diam`, `outDegree_cayleyDigraph_dihedralGenAlex`, `inDegree_cayleyDigraph_dihedralGenAlex`, `card_scc_cayleyDigraph_dihedralGenAlex_even`, `isoLoopedCycle_induce_scc_even`, `diam_induce_scc_cayleyDigraph_dihedralGenAlex_even`, `card_scc_cayleyDigraph_dihedralGenAlex_odd`, `isoLoopedCycle_induce_scc_odd`, `diam_induce_scc_cayleyDigraph_dihedralGenAlex_odd`, `isSymmetric_cayleyDigraph_dihedralGenAlex_iff`, `exists_finite_quandle_not_isSymmetric_cayleyDigraph`, `exists_finite_quandle_component_diam_eq` |
| Sec. 4, Lemma 4.5 | [`Defs.lean`](Papers/arxiv_2604_17011/Defs.lean) | `rightTranslation`, `rightTranslation_bijective`, `rightTranslation_map_rightAct` |
| Sec. 4, Def. 4.6, Lemma 4.7, Thm. 4.8, Lem. 4.9, Cor. 4.10 | [`Orbits.lean`](Papers/arxiv_2604_17011/Orbits.lean) | `forwardOrbit`, `forwardOrbit_eq_orbit_innerAutSubgroup`, `commutatorGenSubgroup`, `commutatorGenSubgroup_normal`, `forwardOrbit_genAlexander_conj`, `carrier_toSCC_genAlexander_conj`, `card_scc_genAlexander_conj`, `card_carrier_scc_genAlexander_conj`, `cosetIsoGenAlexanderConj`, `induce_scc_iso_genAlexander_conj`, `perm_fin3_genAlexander_scc_witness` |

## Conventions

- **Left vs. right quandle notation**: `Mathlib` / `PaperLib` define racks and quandles with a
  left-distributive operation `y ◃ x`, whereas the paper uses right-distributive notation
  `x ▷ y`. In [`Defs.lean`](Papers/arxiv_2604_17011/Defs.lean), `rightAct x y := y ◃ x` (`x ▷ y`) translates faithfully
  between the two conventions. For conjugation quandles, [`Conjugation.lean`](Papers/arxiv_2604_17011/Conjugation.lean)
  establishes Proposition 3.2 for both `(Quandle.Conj G)ᵐᵒᵖ` (where `op x ▷ op y = op (y⁻¹ * x * y)`
  literally) and `Quandle.Conj G` (`x ▷ y = y * x * y⁻¹`), together with the canonical digraph
  isomorphism `cayleyDigraphConjIsoOpposite`.
- **Directed connectivity**: Section 2 of the paper defines a directed graph to be connected when
  every ordered pair `(u, v)` is joined by a directed path (strong connectivity, `Digraph.SCC`).
  Because every symmetric digraph (`Defs.lean`) and every finite rack Cayley digraph (`Orbits.lean`)
  has identical strongly connected components (`Digraph.SCC`) and weakly connected components
  (`Digraph.WCC`), both `SCC` and `WCC` formulations are proved throughout.
