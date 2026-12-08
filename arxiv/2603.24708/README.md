# Hamilton Decompositions of the Directed 3-Torus (`arXiv:2603.24708`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of SangHyun Park, *"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"* (`arXiv:2603.24708`).

## Formalization Notes

- **Paper**: SangHyun Park, *"Hamilton decompositions of the directed 3-torus: a return-map and odometer view"*, `arXiv:2603.24708` (https://arxiv.org/abs/2603.24708).

None.

## Source & Attribution

- **Title**: *Hamilton decompositions of the directed 3-torus: a return-map and odometer view*
- **Author(s)**: SangHyun Park
- **Copyright**: Copyright © 2026 SangHyun Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24708 (`arXiv:2603.24708v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every mathematical definition, construction, lemma, proposition, theorem, corollary, and worked example in the compiled manuscript (`d3torus_complete_m_ge_3_odometer_revision_v8_rewrite.tex`, Sections 1–6 and Appendices A–D) is proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses. Appendix E describes supplementary external Python regression scripts that are not part of the paper's mathematical proofs.

The headline theorem (`Papers.arxiv_2603_24708.main_all`, together with its Cayley and Cartesian-product transports `main_all_cayley`, `main_all_piCartesianSum`, and `main_all_cartesianSum`) proves that for every integer $m \ge 3$, the arc set of the directed $3$-torus $D_3(m) \cong \vec C_m \square \vec C_m \square \vec C_m$ decomposes into three arc-disjoint directed Hamilton cycles:

1. **Kempe sign-product invariant and Poincaré return-section reduction** (`Defs.lean`, `Prelims.lean`): every legal step increments the layer sum $S(i, j, k) = i + j + k \pmod m$ by $1$, reducing cycle structure and validity on $V = (\mathbb{Z}_m)^3$ to the $m$-step return maps on $P_0 = \{S = 0\}$, while the product of permutation signs across the three colors is preserved by arbitrary Kempe swaps and blocks any Kempe-from-canonical Hamilton decomposition for even $m$.
2. **Odd $m \ge 3$ affine odometer witness and even-$m$ shattering** (`OddCase.lean`): five explicit plane/line Kempe swaps from the canonical coloring produce closed-form return maps on $P_0$ that are affine-conjugate to the standard two-dimensional odometer $O(u, v) = (u + 1, v + \mathbf{1}_{u = 0})$ for odd $m$, whereas for even $m \ge 4$ color $2$ splits into $m + 2$ directed cycles.
3. **Boundary case $m = 4$** (`M4Witness.lean`): explicit $4 \times 4 \times 4$ direction assignment verified to decompose $D_3(4)$ into three directed $64$-cycles.
4. **Even $m \ge 6$ Route E repair** (`ReturnTools.lean`, `RouteEDefs.lean`, `RouteEMaps.lean`, `RouteEBulkNormalForm.lean`, `RouteEFormulas.lean`, `RouteEColor2.lean`, `RouteEColor1.lean`, `RouteEColor0CaseI.lean`, `RouteEColor0CaseII.lean`, `RouteESplice.lean`, `RouteEObstruction.lean`, `Main.lean`): low-layer transducer reduction, closed-form return maps $R_0, R_1, R_2$, adapted bulk-coordinate finite-defect odometer normal forms, primary-geometry residue-$3$ obstruction and boundary no-go noninjectivity when $m \equiv 4 \pmod 6$, lane transversal first-return formulas and return-time sums, arithmetic family-block splice permutations, and single-cycle lift to $D_3(m)$.

## Module Map

- `Papers/arxiv_2603_24708.lean` — Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2603_24708`.
- `Papers/arxiv_2603_24708/Defs.lean` — Torus vertices `Vertex m`, coordinate bumps, `d3Torus m`, Cayley and Cartesian-product digraph isomorphisms, `IsSingleCycle`, `HasDirectedHamiltonDecomp`, `DirectionAssignment`, `Coloring`, `canonicalColoring`, `kempeMap`, `kempeSwapFun`, `layerS`, `p0Param`, `returnMap`, and `odometer`.
- `Papers/arxiv_2603_24708/Prelims.lean` — Section 2 preliminaries: canonical orbit counts and signs, Kempe swap validity, sign-product invariance (`kempeSwap_sign_prod`), even-$m$ parity barrier (`not_kempeReachable_hamiltonDecomp_of_even`), plane swaps, return-map cycle/validity reductions, and single-cyclicity of `odometer`.
- `Papers/arxiv_2603_24708/ReturnTools.lean` — General dynamical reductions: clock-and-carry skew-product criterion (`skewProduct_isSingleCycle_iff`), first-return counting (`isSingleCycle_of_firstReturn`), defect-itinerary factorization (`IsDefectItinerary`), and the splice-graph criterion (`spliceGraph_isSingleCycle_iff`).
- `Papers/arxiv_2603_24708/M4Witness.lean` — Section 5 and Appendix D finite witness `m4Dir`, `m4Coloring`, and `m4_main` for $D_3(4)$.
- `Papers/arxiv_2603_24708/OddCase.lean` — Section 3 five-swap witness `fiveSwapColoring`, closed-form permutation law, affine odometer conjugacies, odd-$m$ Hamilton decomposition (`odd_hasDirectedHamiltonDecomp`), and even-$m$ color-$2$ cycle count $m + 2$ (`even_shatter`).
- `Papers/arxiv_2603_24708/RouteEDefs.lean` — Section 4.1 Route E layer-$0$ defect families, `routeEDir`, `routeEPrimaryDir`, `routeEBoundaryNoGoDir`, layer-$0$ partitions, stall predicate `IsStall`, three-step transducer reduction (`routeE_transducer`), and generic bulk moves (`routeE_generic`).
- `Papers/arxiv_2603_24708/RouteEMaps.lean` — Appendix A piecewise return-map formulas (`routeER0CaseI`, `routeER1CaseI`, `routeER0CaseII`, `routeER1CaseII`, `routeER2Formula`) and bulk-coordinate linear equivalences (`routeEPhi0`, `routeEPhi1`, `routeEPhi2`).
- `Papers/arxiv_2603_24708/RouteEBulkNormalForm.lean` — Finite-defect odometer normal forms (`routeE_finite_defect_caseI`, `routeE_finite_defect_caseII`) and affine-line plus bounded-finset defect bounds.
- `Papers/arxiv_2603_24708/RouteEFormulas.lean` — Appendix B transducer evaluation proving `routeE_return_formulas` for `routeEDir`, `routeEPrimaryDir`, and `routeEBoundaryNoGoDir`.
- `Papers/arxiv_2603_24708/RouteEColor2.lean` — Section 4.3 uniform color-$2$ working-coordinate map `routeER2XY`, first-return data (`routeET2`, `routeERho2`), two-block splice cycle proof (`routeER2Formula_isSingleCycle`), and worked $m = 6$ example (`routeE_m6_color2_example`).
- `Papers/arxiv_2603_24708/RouteEColor1.lean` — Appendix C.3 color-$1$ first-return lane maps and return-time sums in Case I (`routeER1CaseI_firstReturn`, `sum_routeERho1CaseI`) and Case II (`routeER1CaseII_firstReturn`, `sum_routeERho1CaseII`).
- `Papers/arxiv_2603_24708/RouteEColor0CaseI.lean` — Appendix C.4.1 color-$0$ Case I bulk-coordinate conjugation (`routeER0CaseIXY_conj`), first-return data (`routeER0CaseIXY_firstReturn`), and return-time sum (`sum_routeERho0CaseI`).
- `Papers/arxiv_2603_24708/RouteEColor0CaseII.lean` — Appendix C.4.2 color-$0$ Case II bulk-coordinate conjugation (`routeER0CaseIIXY_conj`), first-return data (`routeER0CaseIIXY_firstReturn`), and return-time sum (`sum_routeERho0CaseII`).
- `Papers/arxiv_2603_24708/RouteESplice.lean` — Appendix C.5 arithmetic family-block `SpliceDecomposition`s and single-cycle corollaries for colors $1$ and $0$, together with the residue-$3$ primary-geometry color-$1$ cycle split for $m \equiv 4 \pmod 6$.
- `Papers/arxiv_2603_24708/RouteEObstruction.lean` — Section 4.2 canonical induced lane map `routeEInducedLaneMap`, primary-geometry obstruction (`routeEPrimary_obstruction`), Case II repair-deletion noninjectivity (`routeEBoundaryNoGo_obstruction`), and $m = 10$ color-$1$ example (`routeE_m10_color1_example`).
- `Papers/arxiv_2603_24708/Main.lean` — Unified splice normal form (`routeE_splice_normal_form`), Route E return-map single-cycle corollaries, even-$m$ Route E decomposition (`routeE_even_main`), and completion for all $m \ge 3$ (`main_all`, `main_all_cayley`, `main_all_piCartesianSum`, `main_all_cartesianSum`).

## Related formalizations

- **aria1th/Torus-Hamilton-Decomposition (Lean 4 formalization by SangHyun Park)** ([https://github.com/aria1th/Torus-Hamilton-Decomposition](https://github.com/aria1th/Torus-Hamilton-Decomposition)) — Author's original Lean 4 formalization (formal/TorusD3Odd, formal/TorusD3Even, formal/TorusD3Odometer) accompanying arXiv:2603.24708 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
