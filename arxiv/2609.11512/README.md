# Quadratic Gröbner Bases for Cut Ideals of Cycles and Ring Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Hidefumi Ohsugi
- **Source:** `arXiv:2609.11512v1` (CC BY 4.0)
- **Axioms:** Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Source & Attribution

- **Title**: *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*
- **Author(s)**: Hidefumi Ohsugi
- **Copyright**: Copyright © 2026 Hidefumi Ohsugi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.11512 (`arXiv:2609.11512v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
remarks in `arXiv:2609.11512v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Section-to-Module Mapping

| Source Reference | Description | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 1 (`eq:cutmap`) | Cycle cut ideal $I_{C_n}$ and even-subset parametrization | [`EvenSorting.lean`](Papers/arxiv_2609_11512/EvenSorting.lean) | `cycleCutIdeal`, `cutMap`, `cycleCutExponent` |
| Sec. 1 (`eq:cij`, `eq:H`) | Triangular weights $c_{ij}$ and subset weight $H(A)$ | [`WeightOrder.lean`](Papers/arxiv_2609_11512/WeightOrder.lean) | `pairCoeff`, `subsetWeightH` |
| Sec. 1 (`thm:main`) | Quadratic Gröbner basis of $I_{C_n}$ for all $n \ge 3$ | [`GroebnerBasis.lean`](Papers/arxiv_2609_11512/GroebnerBasis.lean) | `hasQuadraticGroebnerBasis_cycleCutIdeal` |
| Sec. 1 (`cor:ringgraph`) | Quadratic Gröbner basis of $I_G$ for connected ring graphs | [`RingGraphCutIdeal.lean`](Papers/arxiv_2609_11512/RingGraphCutIdeal.lean) | `hasQuadraticGroebnerBasis_cutIdeal_of_isRingGraph_connected` |
| Sec. 1 (`cor:triangulation`) | Regular unimodular flag triangulation of $P_n^{\mathrm{even}}$ | [`ParityPolytope.lean`](Papers/arxiv_2609_11512/ParityPolytope.lean), [`RegularTriangulation.lean`](Papers/arxiv_2609_11512/RegularTriangulation.lean), [`FlagTriangulation.lean`](Papers/arxiv_2609_11512/FlagTriangulation.lean), [`UnimodularTriangulation.lean`](Papers/arxiv_2609_11512/UnimodularTriangulation.lean) | `evenParityPolytope`, `evenSortRegularTriangulation`, `isFlag_evenSortRegularTriangulation`, `zspan_facet_eq_evenParityHomogenizedLattice`, `saturated_of_mem_evenSortRegularTriangulation`, `parityPolytope_has_regular_unimodular_flag_triangulation` |
| Sec. 2 (`def:evensort`) | Parity-adjusted sorting $\operatorname{esort}(A, B)$ | [`EvenSorting.lean`](Papers/arxiv_2609_11512/EvenSorting.lean) | `evenSortPair`, `evenSort`, `IsEvenSorted` |
| Sec. 2 (`lem:sortingfiber`) | Fiber invariance and membership of $q_A q_B - q_{A^\sharp} q_{B^\sharp}$ in $I_{C_n}$ | [`EvenSorting.lean`](Papers/arxiv_2609_11512/EvenSorting.lean) | `evenSortRaw_even_cards`, `charVec_evenSortPair_add`, `sorting_binomial_mem_cycleCutIdeal` |
| Sec. 2 (`lem:pairshape`) | Prefix-count paths $F_k$, weak dominance, and gap dichotomy | [`EvenSorting.lean`](Papers/arxiv_2609_11512/EvenSorting.lean) | `prefixCount`, `exists_prefixCount_ge_of_isEvenSorted` |
| Sec. 3 (`lem:quadraticminimum`) | Unique minimization of $\Omega(U) + \Omega(V)$ on quadratic fibers | [`WeightOrder.lean`](Papers/arxiv_2609_11512/WeightOrder.lean) | `evenSort_unique_minimizer_omega` |
| Sec. 3 (`prop:Hcomparison`) | Strict comparison equivalence between $\Omega$ and $H$ | [`WeightOrder.lean`](Papers/arxiv_2609_11512/WeightOrder.lean) | `omega_diff_eq_two_mul_H_diff`, `omega_lt_iff_subsetWeightH_lt`, `evenSort_unique_minimizer_H`, `subsetWeightH_evenSortPair_le_and_eq_iff` |
| Sec. 3 (`def:order`, `mono_order`, `eq:gAB`, `eq:LM`) | Weight-refined monomial order $\prec$ and leading monomial of $g_{A,B}$ | [`WeightOrder.lean`](Papers/arxiv_2609_11512/WeightOrder.lean) | `cycleMonomialOrder`, `sortingBinomial`, `degree_sortingBinomial`, `leadingTerm_sortingBinomial` |
| Sec. 4 (`thm:cubicunique`) | Uniqueness of pairwise even-sorted normal form in cubic fibers | [`CubicNormalForm.lean`](Papers/arxiv_2609_11512/CubicNormalForm.lean) | `unique_isPairwiseEvenSorted_of_fiber`, `existsUnique_pairwiseEvenSorted_cubic_monomial` |
| Sec. 5 (`lem:Ggenerates`, `thm:GB`) | Generation and quadratic Gröbner basis property of $G_n$ | [`GroebnerBasis.lean`](Papers/arxiv_2609_11512/GroebnerBasis.lean) | `cycleCutIdeal_eq_span_cycleSortingBasis`, `isGroebnerBasis_cycleSortingBasis` |
| Sec. 5 (`rem:disconnected`) | Linear binomials in cut ideals of disconnected graphs | [`RingGraphCutIdeal.lean`](Papers/arxiv_2609_11512/RingGraphCutIdeal.lean) | `exists_cutExponent_eq_of_not_connected`, `exists_linear_binomial_mem_cutIdeal_of_not_connected`, `not_hasQuadraticGroebnerBasis_cutIdeal_of_not_connected` |
| Sec. 5 (`cor:koszul`) | Koszulness of $K[q_A : A \in \mathcal{E}_n] / I_{C_n}$ | [`GroebnerBasis.lean`](Papers/arxiv_2609_11512/GroebnerBasis.lean) | `isKoszulQuotient_cycleCutIdeal` |
