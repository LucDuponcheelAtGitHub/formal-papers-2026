# Associated Primes and v-Numbers of Integral Closures of Powers of Edge Ideals (`arXiv:2610.31901`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Trung Chau, Tài Huy Hà, and Thanh Vu, *Associated primes and v-numbers of integral closures of powers of edge ideals* (`arXiv:2610.31901`). Every compiled mathematical definition, lemma, theorem, remark, and figure in `VnumberIntegralClosures.tex` (up to `\end{document}` at line 886) is formalized inside `namespace Papers.arxiv_2610_31901` **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. (Lines 888–949 of `VnumberIntegralClosures.tex` appear after `\end{document}` and are not compiled.)

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Associated primes and v-numbers of integral closures of powers of edge ideals*
- **Author(s)**: Trung Chau, Tai Huy Ha, Thanh Vu
- **Copyright**: Copyright © 2026 Trung Chau, Tai Huy Ha, Thanh Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.31901 (`arXiv:2610.31901v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

- `Papers/arxiv_2610_31901.lean`: top-level umbrella re-exporting all 13 modules below.
- `Papers/arxiv_2610_31901/Defs.lean`: local/global `v`-numbers (`localVNumber`, `vNumber`), monomial colon realization, graph parallelization `parallelGraph`, ordinary power membership via `matchingNumber`, fractional matching number `fracMatchingNum`, covering polyhedron `coveringPolyhedron`, strong LP duality, and Hà–Trung's criterion `lem_criterion_int`.
- `Papers/arxiv_2610_31901/ThirdPower.lean`: Gallai–Edmonds proof of the exceptional-pair description of `\overline{I(G)^3}` (`mem_integralClosure_edgeIdeal_cube_iff`) and proof of `thm_third_power_colon`, `thm_third_power_ass`, and `thm_third_power_vNumber`.
- `Papers/arxiv_2610_31901/CapacityHall.lean`: subset exponent sum `subsetDegree` (paired with `SimpleGraph.setNeighborSet`), covering-polyhedron half-integrality `exists_halfIntegral_covering_optimal`, degree rigidity `lem_deg_maximal_colon`, weighted Hall criterion `lem_capacity`, and strict Hall criterion `lem_stricthall`.
- `Papers/arxiv_2610_31901/EarDecomposition.lean`: first-appearance indices `ordinaryMaximalIndex` and `integralMaximalIndex`, strong non-bipartiteness `IsStronglyNonBipartite`, leaf cycle-exclusion (`SimpleGraph.IsLeaf`), generalized ear decompositions `GeneralizedEarDecomposition`, and bridge lemma `lem_bridge_edge`.
- `Papers/arxiv_2610_31901/EarInvariants.lean`: generalized ear invariants `phiStar` and `muStar`, graph family `GLVert L` / `graphGL L` (`G_L`), connectedness `graphGL_connected`, and `lem_phi_GL` (`\varphi^*(G_L) = L` for `L ≥ 3`).
- `Papers/arxiv_2610_31901/Noncontainment.lean`: associated-prime noncontainment `thm_noncontainment` (`t ≥ 4`), disjoint triangle family `disjointTriangles` (`q K_3`), exact index formulas `lem_triangles_indices`, reverse index gap `thm_reverse_counterexample`, and reverse noncontainment `thm_reverse_noncontainment`.
- `Papers/arxiv_2610_31901/GLHall.lean`: isomorphism transport for `ordinaryMaximalIndex`/`integralMaximalIndex` and strict Hall properties `lem_GLhall` on `graphGL L`.
- `Papers/arxiv_2610_31901/GLOrdinaryUpper.lean`: explicit colon witness proving `lem_sGL_upper` (`ordinaryMaximalIndex (graphGL L) ≤ L` for `L ≥ 3`).
- `Papers/arxiv_2610_31901/GLOrdinaryLower.lean`: structural induced-subgraph analysis and Gallai–Edmonds/capacity lower bound proving `lem_sGL_lower` and `lem_sGL` (`ordinaryMaximalIndex (graphGL L) = L` for `L ≥ 3`).
- `Papers/arxiv_2610_31901/MaximalIdealIndices.lean`: exact integral-closure index `lem_int_GL` (`integralMaximalIndex (graphGL L) = (L + 7) / 2` for `L ≥ 3`) and arbitrary positive difference `thm_counterexample`.
- `Papers/arxiv_2610_31901/LocalVNumber.lean`: minimal-prime bound `lem_squarefree_minimal_prime_vNumber_le` for squarefree monomial ideals, bipartite normality `integralClosureIdeal_pow_eq_of_isBipartite`, vertex-cover boundary lemma `lem_int_t`, and local `v`-number equality `thm_local_v`.
- `Papers/arxiv_2610_31901/IntegralGap.lean`: graph isomorphism invariance `vNumber_edgeIdeal_pow_eq_of_iso` and construction `thm_integral_larger_arbitrarily` (`t ≥ 3`, `r ≥ 1`).
- `Papers/arxiv_2610_31901/OrdinaryGap.lean`: core-with-attached-paths family `GmGraph` and construction `thm_ordinary_larger_arbitrarily` (`t ≥ 4`, `r ≥ 1`).

## Source Correspondence

| Source Reference (`VnumberIntegralClosures.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2610_31901`) |
|:--- |:--- |
| Section 1 (`95–102`): `v_P(I)`, `v(I)` | `localVNumber`, `vNumber`, `exists_isAssociatedPrime_vNumber_eq` |
| Section 2 (`181–210`): graph definitions, `N_G(U)`, `deg_X(f)` | Mathlib `SimpleGraph`, `SimpleGraph.setNeighborSet`, `subsetDegree`, `IsStronglyNonBipartite`, `SimpleGraph.IsLeaf` |
| Section 2 (`213–216`): parallelization `G_a` | `parallelGraph`, `isBipartite_parallelGraph`, `mem_edgeIdeal_pow_iff_le_matchingNumber` |
| Section 2 (`219–224, 232–239`): `ν_G*(a)`, `Q`, LP duality | `IsFracMatching`, `fracMatchingNum`, `coveringPolyhedron`, `fracMatchingNum_eq_sInf_coveringPolyhedron` |
| `\label{lem_criterion_int}` (`228–230`) | `lem_criterion_int` |
| `\label{thm:third_power}` (`245–268`) | `mem_integralClosure_edgeIdeal_cube_iff`, `thm_third_power_colon`, `thm_third_power_ass`, `thm_third_power_vNumber` |
| `\label{lem_deg_maximal_colon}` (`272–305`) | `lem_deg_maximal_colon`, `lem_deg_maximal_colon_eq` |
| `\label{lem_capacity}` / `\label{lem:weighted_hall}` (`309–342`) | `exists_halfIntegral_covering_optimal`, `lem_capacity` |
| `\label{lem:stricthall}` (`346–359`) | `lem_stricthall_colon`, `lem_stricthall` |
| Section 3 (`363–373`): generalized ear decompositions, `φ*(G)`, `μ*(G)` | `GeneralizedEarDecomposition`, `IsOddBeginning`, `evenWalkCount`, `phiStar`, `muStar` |
| `\label{lem_bridge_edge}` (`377–383`) | `lem_bridge_edge` |
| `\label{thm:noncontainment}` (`387–418`) | `thm_noncontainment` |
| Section 3 (`420–425`): `ι_ord(G)`, `ι_int(G)` | `ordinaryMaximalIndex`, `integralMaximalIndex` |
| Section 3 & `\label{fig:GL}` (`426–461`): `G_L` | `GLVert`, `graphGL`, `card_glVert`, `natCard_glVert`, `graphGL_connected` |
| `\label{lem:GLhall}` (`465–487`) | `lem_GLhall` |
| `\label{lem_phi_GL}` (`489–495`) | `lem_phi_GL` |
| `\label{lem:sGL}` (`497–522`) | `lem_sGL_upper`, `lem_sGL_lower`, `lem_sGL` |
| `\label{lem:int_GL}` (`526–561`) | `lem_int_GL` |
| `\label{thm:counterexample}` (`563–576`) & Remark (`578–580`) | `thm_counterexample` |
| `\label{lem:triangles_indices}` (`584–611`) | `disjointTriangles`, `lem_triangles_indices` |
| `\label{thm:reverse_counterexample}` (`613–628`) & reverse noncontainment (`630`) | `thm_reverse_counterexample`, `thm_reverse_noncontainment` |
| Section 4 (`637–659`): squarefree minimal-prime `v`-number bound | `lem_squarefree_minimal_prime_vNumber_le` |
| `\label{thm_local_v}` (`663–672, 685–703`) | `thm_local_v` |
| `\label{lem_int_t}` (`676–683`) | `integralClosureIdeal_pow_eq_of_isBipartite`, `lem_int_t` |
| Section 4 (`707–737`): arbitrarily larger `v(\overline{I^t}) - v(I^t)` | `thm_integral_larger_arbitrarily` |
| `\label{thm:ordinary-larger-arbitrarily}` (`739–801`) | `thm_ordinary_larger_arbitrarily` |
