# Regular Graphs Without Isomorphic Bisections (`arXiv:2610.35274`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elie Feinsilber, *Regular Graphs Without Isomorphic Bisections*
(`arXiv:2610.35274`). Every definition, construction, lemma, and theorem in the preprint is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorems or unproved hypotheses.

## Formalization Notes

None.

All definitions, lemmas, and theorems in Elie Feinsilber's *Regular Graphs Without Isomorphic
Bisections* (`arXiv:2610.35274`, `main.tex`) hold as stated.
(In Lemma 1 (`lem:gadget`, formalized as `not_isBisectable_of_gadget`), the `d`-regularity and
even-order hypotheses on `G` are not needed for the proof and are omitted so the formalized lemma
applies more generally.)

## Source & Attribution

- **Title**: *Regular Graphs Without Isomorphic Bisections*
- **Author(s)**: Elie Feinsilber
- **Copyright**: Copyright © 2026 Elie Feinsilber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.35274 (`arXiv:2610.35274v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

All declarations live inside `namespace Papers.arxiv_2610_35274` and are exported by
`Papers/arxiv_2610_35274.lean`:

- **`Papers/arxiv-2610.35274/Defs.lean`** — Isomorphic bisections (`IsomorphicBisection`),
  bisectable graphs (`IsBisectable`), parity and isomorphism invariance (`IsBisectable.even_card`,
  `Iso.isBisectable_iff`), the triangle-participating vertex subset $\tau(S)$ (`triangleVertices`)
  with restriction and bisection invariance (`triangleVertices_inter_eq_of_triangles_subset`,
  `IsomorphicBisection.ncard_triangleVertices_eq`,
  `IsomorphicBisection.exists_cycleGraph_four_embedding_snd`), and sanity checks on $K_2$, $K_3$,
  and $C_4$.
- **`Papers/arxiv-2610.35274/Gadget.lean`** — The odd-order dense gadget $W_d = K_{|W_d|} - F$
  (`gadgetOrder`, `gadgetForbiddenGraph`, `gadgetGraph`), degree and connectivity lemmas
  (`degree_gadgetGraph_distinguished`, `degree_gadgetGraph_second_of_even`,
  `degree_gadgetGraph_eq_of_even`, `degree_gadgetGraph_eq_of_odd`, `gadgetGraph_connected`), and
  Lemma 1 (`lem:gadget`: `not_isBisectable_of_gadget`), covering even $d \ge 6$, odd $d \ge 9$,
  $(d, k) = (7, 5)$ (Figure 1 / `fig:d7`), $(d, k) = (5, 5)$ via Mantel's theorem, and
  $(d, k) = (5, 4)$ via pendant-triangle and induced-$C_4$ exclusion.
- **`Papers/arxiv-2610.35274/Circulant.lean`** — Middle-third residue interval $I_m \subseteq
  \mathbb{Z}_m$ (`circulantMiddleInterval`), Lemma 2 (`lem:circulant`:
  `circulantGraph_cliqueFree_three`, `circulantGraph_connected_of_consecutive`,
  `circulantGraph_isRegularOfDegree`), explicit jump sets for even $d \ge 6$ (`evenCirculantFinset`)
  and odd $d \ge 7$ (`oddCirculantFinset`), and the greedy induced-matching existence bound of size
  $s = (d - 1)/2$ (`exists_inducedMatching_of_isRegularOfDegree`,
  `oddCirculant_exists_inducedMatching`).
- **`Papers/arxiv-2610.35274/TwoLayer.lean`** — The two-layer graph $B_m$ on
  $\mathbb{Z}_m \times \{0, 1\}$ (`twoLayerGraph`), Lemma 3 (`lem:girth5` for $m \ge 100$:
  `card_twoLayerVertex`, `twoLayerGraph_connected`, `twoLayerGraph_isRegularOfDegree`,
  `twoLayerGraph_five_le_length_isCycle`, `twoLayerGraph_five_le_egirth`,
  `twoLayerGraph_five_le_girth`), distance-at-least-$3$ separation between $e_1$ and $e_2$
  (`twoLayerGraph_three_le_length_walk_between_edges`), and the subdivided graph $H$
  (`twoLayerSubdiv`, `twoLayerSubdiv_connected`, `twoLayerSubdiv_degree_inl`,
  `twoLayerSubdiv_degree_inr`, `twoLayerSubdiv_five_le_girth`, `twoLayerSubdiv_cliqueFree_three`,
  `twoLayerSubdiv_isEmpty_cycleGraph_four`).
- **`Papers/arxiv-2610.35274/CirculantGluing.lean`** — Gluing $W_d$ to the even circulant for even
  $d \ge 6$ and $n \ge 4d + 8$ (`evenGluedGraph`, `exists_connected_regular_not_isBisectable_of_even`)
  and to the odd circulant with an induced matching deleted for odd $d \ge 7$ and even
  $n \ge 2d^2 - d + 3$ (`oddGluedGraph`, `exists_connected_regular_not_isBisectable_of_odd`).
- **`Papers/arxiv-2610.35274/MainTheorem.lean`** — Bridge gluing of $W_5$ and $H$ for $d = 5$ and
  even $n \ge 208$ (`fiveGluedGraph`, `fiveGluedGraph_isBridge`,
  `exists_connected_regular_not_isBisectable_of_five`), the unified quantitative order bound
  $n \ge 2d^2 + 200$ (`exists_connected_regular_not_isBisectable_of_two_mul_sq_add_two_hundred_le`),
  and Theorem 4 (`thm:main`: `exists_even_order_connected_regular_not_isBisectable` and
  `exists_fintype_connected_regular_not_isBisectable`).
