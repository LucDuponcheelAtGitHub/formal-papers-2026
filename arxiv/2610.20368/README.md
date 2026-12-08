# Degeneracy graph determinants and higher-dimensional Young diagrams (`arXiv:2610.20368v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanjaye Ramgoolam and Michał Studziński, *Degeneracy graph determinants and higher-dimensional Young diagrams* (`arXiv:2610.20368v1`).

## Source & Attribution

- **Title**: *Degeneracy graph determinants and higher-dimensional Young diagrams*
- **Author(s)**: Sanjaye Ramgoolam, Michał Studziński
- **Copyright**: Copyright © 2026 Sanjaye Ramgoolam, Michał Studziński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.20368 (`arXiv:2610.20368v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Status

All formalizable definitions, constructions, propositions, lemmas, theorems, corollaries, structural remarks, and worked/appendix examples in Sections 2–4 and Appendix A of `arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`) are formalized and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Non-formalized background/prose context explicitly outside the proved main claims:
- Introductory background equation `(1.1)` (`eq:cycle-class-moments`, Section 1): the density-operator symmetric-group cycle-class trace remark motivating the study of commutative semisimple subalgebras.
- The unworked numerical check $D = (2, 5)$ with $p_1 = [2, 3]$ mentioned in passing in Section 4.3 (lines 2392–2393).
- The comparison with lexicographic Gröbner bases of the vanishing ideal $I(X)$ explicitly left for future work in Section 5 (lines 2453–2456).

## Module Map

All Lean declarations reside inside `namespace Papers.arxiv_2610_20368` and build on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`MvPolynomial`, `Polynomial`, `Matrix`, `YoungDiagram`, `Module.Basis`, `CompleteOrthogonalIdempotents`, `Ideal.Quotient`, `Lagrange.dividedDiff`, `MultidimYoungDiagram`, and `PlanePartition`).

- [`Papers/arxiv_2610_20368.lean`](Papers/arxiv_2610_20368/): Root umbrella re-exporting all 11 modules.
- [`Defs.lean`](Papers/arxiv_2610_20368/Defs.lean): Layered degeneracy graphs `DegeneracyGraph`, block-monotone parent maps, children, `Siblings`, `ancestor`, path order (`lt_iff_pathOrder`), `survivingSet`, `admissibleChildren`, and `ofChildCounts`.
- [`RankBijection.lean`](Papers/arxiv_2610_20368/RankBijection.lean): `RankData`, admissibility predicates, left-to-right `nodeOfRankData`, right-to-left `rankDataOfNode`, bijection `finalNodeEquivAdmissibleRankData` and `finalNodeEquivGraphMonomials` (`prop:bijection`), and `graphMonomialFinset`.
- [`GraphNewton.lean`](Papers/arxiv_2610_20368/GraphNewton.lean): `graphNewtonPoly`, leading terms and unitriangular change of basis `newtonChangeMatrix`, `monomialEvalMatrix` ($\mathcal{M}$) and `newtonEvalMatrix` ($\mathcal{N}$) with $\mathcal{N} = \mathcal{M} U$ and $\det \mathcal{M} = \det \mathcal{N}$, $L = 1$ Vandermonde specialization, and `IsInitialSegment` (`rem:nontri`).
- [`ExcisedGraph.lean`](Papers/arxiv_2610_20368/ExcisedGraph.lean): Final-layer-excised graphs `excisedGraph` ($\Gamma_{[d]}$), survival/admissible restriction identities (`lem:restrict`), block decomposition `finalNodeEquivExcisedSigma`, and graph Newton factorization (`cor:factor`).
- [`SiblingNewton.lean`](Papers/arxiv_2610_20368/SiblingNewton.lean): Univariate Newton basis `newtonBasisPoly`, `newtonVandermondeMatrix` ($W_q$), `newtonCoeffVec`, degree property (`lem:degree`), divided-difference inverse `dividedDiffMatrix` ($Q_q = W_q^{-1}$), `Lagrange.dividedDiff` identification (`rem:divdiff`), and sibling specializations (`siblingNewtonMatrix`).
- [`YoungDiagrams.lean`](Papers/arxiv_2610_20368/YoungDiagrams.lean): Sibling-pair-truncated graphs `siblingTruncGraph`, `siblingExp`, higher-dimensional Young diagrams `nodeYoungDiagram` (`def:Y`) and unit-cube body `cubeBody`, overlap volume theorem `siblingExp_eq_card_inter_nodeYoungDiagram` (`prop:overlap`), `stackingHeight` (`sec:stacking`), depths $k = 1, 2, 3$ (`nodeYoungDiagram2D`, `nodePlanePartition`, `sec:lowdepths`), and nesting equivalence `all_admissible_initialSegment_iff_nodeYoungDiagram_nested` (`rem:nested`).
- [`DeterminantFormula.lean`](Papers/arxiv_2610_20368/DeterminantFormula.lean): Block factorization `newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul` ($\mathcal{N} = W \mathcal{N}'$) and block-triangular induction `det_newtonEvalMatrix_eq_prod_excised`, general `det_newtonEvalMatrix` (`thm:newtondet`), Kemp–Ramgoolam formula `det_monomialEvalMatrix` and `det_monomialEvalMatrix_eq_prod_overlap` (`thm:KR`) over arbitrary commutative rings, `det_monomialEvalMatrix_eq_prod_siblingVdm` (`cor:vdm`), and two-fold tensor-product Kronecker specialization (`rem:vdm`).
- [`CASSAlgebra.lean`](Papers/arxiv_2610_20368/CASSAlgebra.lean): CASS algebra model via `CompleteOrthogonalIdempotents` (`sec:algebra`), `cassGen`, `layerProjector`, `graphMonomialBasis` (`sec:monomial-basis`), projector expansions `projector_eq_sum_inv_monomial` / `projector_eq_sum_inv_newton`, and the vanishing-ideal quotient isomorphism `algebraQuotientEquivCASS` ($K[t_1,\dots,t_L]/I(X) \simeq_K A$) with induced `graphMonomial_quotientBasis`.
- [`RecursiveInverse.lean`](Papers/arxiv_2610_20368/RecursiveInverse.lean): Matrix inversion formulas $\mathcal{M}^{-1} = U \mathcal{N}^{-1}$, nilpotent geometric-series inversion for $U^{-1}$ and initial-segment $\mathcal{N}^{-1}$ (with monotone-chain expansion), three-step recursive algorithm `recursiveNewtonInv` (`sec:inverse-evaluation`), and adjugate denominator formula `inv_monomialEvalMatrix_eq_inv_prod_overlap_smul_adjugate`.
- [`WorkedExamples.lean`](Papers/arxiv_2610_20368/WorkedExamples.lean): Worked examples $D = (2, 4)$ (`fig:D24`), $D = (2, 3)$ (`fig:L2`, non-triangularizability under all permutations), $D = (2, 3, 4)$ (`rem:L3`, `fig:L3`, `fig:L3ferrers`, non-nestedness and non-triangularizability), and $D = (2, 4, 7, 12)$ (`fig:k3stack`, `fig:k3overlap`, 3D plane-partition volumes and all Table 1 exponents `tab:D24712`).
- [`AppendixExamples.lean`](Papers/arxiv_2610_20368/AppendixExamples.lean): Section 4.3 projector expansions for $D = (2, 3)$ (`graphD23_projector_T1`, `graphD23_projector_T2`, `graphD23_projector_T3`, `graphD23_projector_T3_alt`), running example $D = (2, 4, 7)$ (`fig:k2`, Appendix A.1 `app:D247`), and Appendix A.2 $D = (4, 10)$ (`app:D410`, `eq:R1D410`, `eq:detD410`).

## Theorem & Section Correspondence

| Source label | Summary | Lean declaration(s) |
|:--- |:--- |:--- |
| `prop:bijection` (§2.2) | Bijection $V_L \simeq \mathcal{S}$ and $\lvert \mathcal{S} \rvert = D_L$ | `finalNodeEquivGraphMonomials`, `card_graphMonomialFinset` (`RankBijection.lean`) |
| `sec:graphNewton` (§2.3) | Graph Newton polynomials and unitriangular $U$ | `graphNewtonPoly`, `newtonChangeMatrix`, `det_monomialEvalMatrix_eq_det_newtonEvalMatrix` (`GraphNewton.lean`) |
| `rem:nontri` (§2.4.3) | Initial-segment triangularity criterion | `blockTriangular_newtonEvalMatrix_of_initialSegment` (`GraphNewton.lean`) |
| `thm:newtondet` (§2.4.2) | $\det \mathcal{N}$ equals product of diagonal entries | `det_newtonEvalMatrix` (`DeterminantFormula.lean`) |
| `def:final-layer-excised` (§2.4.3) | Final-layer-excised graph $\Gamma_{[d]}$ | `excisedGraph` (`ExcisedGraph.lean`) |
| `lem:restrict` (§2.4.3) | Survival and admissible child restrictions | `survivingSet_excisedGraph_map`, `admissibleChildren_excisedGraph_map` (`ExcisedGraph.lean`) |
| `cor:factor` (§2.4.3) | Factorization of $N_T$ via $\Gamma_{[d]}$ | `graphNewtonPoly_eq_excised_mul`, `evalAtNode_graphNewtonPoly_eq_eval_sibling` (`ExcisedGraph.lean`) |
| `lem:newton` (§2.4.3) | Unique sibling Newton expansion | `existsUnique_newtonCoeffVec`, `sum_Iic_siblingNewtonMatrix_mul_siblingNewtonCoeff` (`SiblingNewton.lean`) |
| `lem:degree` (§2.4.3) | Vanishing of higher sibling Newton coefficients | `newtonCoeffVec_eq_zero_of_lt` (`SiblingNewton.lean`) |
| `rem:divdiff` (§2.4.3) | Divided-difference inverse $Q_q = W_q^{-1}$ | `inv_newtonVandermondeMatrix`, `newtonCoeffVec_eq_dividedDiff` (`SiblingNewton.lean`) |
| `thm:KR` (§2.5) | Kemp–Ramgoolam determinant formula | `det_monomialEvalMatrix`, `det_monomialEvalMatrix_eq_prod_overlap` (`DeterminantFormula.lean`) |
| `def:Y`, `prop:overlap` (§3.1–3.2) | Higher-dim Young diagrams and overlap volume | `nodeYoungDiagram`, `siblingExp_eq_card_inter_nodeYoungDiagram` (`YoungDiagrams.lean`) |
| `cor:vdm`, `rem:vdm` (§3.2) | Product of Vandermonde factors and Kronecker case | `det_monomialEvalMatrix_eq_prod_siblingVdm`, `det_monomialEvalMatrix_uniformTwoLayerGraph` (`DeterminantFormula.lean`) |
| `sec:stacking`–`sec:lowdepths` (§3.3–3.4) | Stacking heights; depths $k = 1, 2, 3$ | `stackingHeight`, `nodeYoungDiagram2D`, `nodePlanePartition` (`YoungDiagrams.lean`) |
| `rem:nested` (§3.5) | Nesting equivalence for triangularity | `all_admissible_initialSegment_iff_nodeYoungDiagram_nested` (`YoungDiagrams.lean`) |
| `sec:algebra`–`sec:monomial-basis` (§4.1–4.2) | CASS basis, projector formulas, quotient iso | `graphMonomialBasis`, `projector_eq_sum_inv_monomial`, `algebraQuotientEquivCASS` (`CASSAlgebra.lean`) |
| `sec:inverse-evaluation` (§4.3) | Nilpotent and recursive inversion $\mathcal{N}^{-1}$ | `inv_newtonChangeMatrix_eq_geom_sum`, `recursiveNewtonInv_eq_inv` (`RecursiveInverse.lean`) |
| `rem:L3`, `tab:D24712`, `app:examples` | Worked graphs `(2,4)`, `(2,3)`, `(2,3,4)`, `(2,4,7)`, `(2,4,7,12)`, `(4,10)` | `WorkedExamples.lean`, `AppendixExamples.lean` |

## Build & Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2610_20368'
```

## Related formalizations

- **Companion Lean formalization (Sanjaye Ramgoolam, Michał Studziński)** ([https://github.com/the-omega-institute/degeneracy-graph-lean](https://github.com/the-omega-institute/degeneracy-graph-lean)) — Original Lean formalization referenced in arXiv:2610.20368; this Lean 4 package is an independent AI-generated formalization from the paper.
