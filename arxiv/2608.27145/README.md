# Counting Successor-Closed Subsets of Functional Digraphs (`arXiv:2608.27145`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Mathias Marty, *Counting Successor-Closed Subsets of Functional Digraphs*
(`arXiv:2608.27145`, 2026), in Lean 4 with standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

1. **Section 5, remark in Lemma 5.6**:
   The lemma inequality $A_{P_a} \cdot A_{P_b} \succeq A_{P_{a+b}}$ holds (`path_sum_le_path_mul`),
   whereas the accompanying remark states that merging $P_a \sqcup P_b$ into $P_{a+b}$ preserves
   both the number of vertices and the number of edges. In fact, $|V(P_a \sqcup P_b)| = a + b + 2$
   while $|V(P_{a+b})| = a + b + 1$ (`merging_path_card_ne`). Preserving both vertex and arc counts
   retains an isolated vertex $S_0$ ($P_{a+b} \sqcup S_0$, verified in `card_star_zero_sum_path_eq`),
   which yields the sharpened vertex-preserving inequality
   $A_{P_{a+b} \sqcup S_0} = (1 + x) A_{P_{a+b}} \preceq A_{P_a \sqcup P_b}$
   (`star_zero_mul_path_sum_le_path_mul`).

2. **Section 5, lower-bound proof of Theorem 5.1**:
   After merging all vertex-rooted paths into a single path $P_p$ via Lemma 5.6, the proof argues
   that when $k > 1$, either $p > 1$ (and Lemma 5.4 turns $P_p$ into $C_p \sqcup S_0$) or there is
   a cycle $C_c$ with $c > 1$, claiming that *"both cases result in a graph with only cycles and
   bare vertices"*. However, when $k > 1$ arises with $p = 1$ and a cycle $c \ge 2$ (e.g.,
   $G = P_1 \sqcup C_2$, which satisfies $k = 3 > 1$ and $3 < 4 = |V|$), the remaining path $P_1$
   is not a bare vertex $S_0 = P_0$, while Lemma 5.4 requires $p > 1$ and fails at $p = 1$ because
   $(1 + x)^2 = 1 + 2x + x^2 \npreceq 1 + x + x^2$ at the coefficient of $x$
   (`not_cycle_one_mul_star_zero_le_path_one`). Merging $P_p \sqcup C_c$ directly into
   $S_0 \sqcup C_{p+c}$ proves $(1 + x)(1 + x^{p+c}) \preceq A_{P_p} A_{C_c}$ for all $p \ge 0$
   and $c \ge 1$ (`star_zero_mul_cycle_add_le_path_mul_cycle`), so Theorem 5.1 itself holds
   unconditionally.

## Source & Attribution

- **Title**: *Counting Successor-Closed Subsets of Functional Digraphs*
- **Author(s)**: Mathias Marty
- **Copyright**: Copyright © 2026 Mathias Marty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.27145 (`arXiv:2608.27145v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying `README.md`
  documentation are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, lemmas, propositions, theorems, and
  corollaries from Sections 1–6 of `counting_successor_closed_subsets.tex`
  (`arXiv:2608.27145`, submitted 2026-08-30, updated 2026-09-01), including the characterization of
  functional digraphs, the successor-closed counting polynomial, leaf removal and cycle extension,
  sibling and move lifts, the cycle-length space, the extremal functional digraph bounds (both
  polynomial and binomial-coefficient forms), and the probabilistic Bollobás and skew Bollobás
  set-pair inequalities.

## Module & Section Mapping

- [Preliminaries.lean](Papers/arxiv_2608_27145/Preliminaries.lean) — **Section 2 (Preliminaries)**:
  - Polynomial coefficient-wise partial order (`Polynomial.CoeffLe`, scoped `≼`,
    `instIsPartialOrderCoeffLe`) and positive proportionality (`PosProportional`, `∝_+`),
    including `zero_coeffLe_prod`, `coeffLe_prod`, and `one_coeffLe_prod`.
  - Finite functional digraphs (`IsFunctional`), out-active vertices (`IsOutActive`,
    `outActiveFinset`), and the `2`-out-degree / functional spanning subgraph reduction
    (`exists_functional_le_of_le_card_outActiveFinset`).
  - Elementary functional digraphs (`cycleDigraph` via `(Digraph.directedCycle ℓ).loopless`,
    `vertexRootedStar`, `vertexRootedPath`, `cycleRootedOfTrees`, `cycleRootedStar`,
    `cycleRootedPath`, `concentratedCycleRootedStar`, `concentratedCycleRootedPath`), intrinsic
    predicates (`IsVertexRootedTree`, `IsCycleRootedTree`, `IsConcentratedCycleRootedTree` with
    `isConcentratedCycleRootedTree_iso_iff`,
    `isConcentratedCycleRootedTree_concentratedCycleRootedStar`,
    `isConcentratedCycleRootedTree_concentratedCycleRootedPath`,
    `isConcentratedCycleRootedTree_cycleDigraph`), `arcCount_sigma`, and Proposition 2.10
    (`exists_functional_digraph_decomposition`).
  - Successor-closed subsets (`IsSuccessorClosed`, `successorClosedFinset`), counting polynomial
    `countingPoly`, product rules (`countingPoly_sum`, `countingPoly_sigma`), and arc-deletion
    monotonicity (`countingPoly_anti`, `countingPoly_le_deleteArc`).
  - Bollobás and skew Bollobás combinatorial set-pair lemmas (`bollobas_combinatorial_lemma`,
    `skew_combinatorial_lemma`, `skew_combinatorial_lemma_fin`).
- [CountingPolynomial.lean](Papers/arxiv_2608_27145/CountingPolynomial.lean) — **Section 3 (Counting Polynomial)**:
  - Recursive subtree polynomial (`subtreeAt`, `countingPoly_subtreeAt`,
    `countingPoly_of_isVertexRootedTree`) and cycle-rooted tree polynomial
    (`countingPoly_cycleRootedOfTrees`, `countingPoly_of_isCycleRootedTree`).
  - Theorem 3.1 (`countingPoly_functional_decomposition`,
    `countingPoly_of_iso_functional_decomposition`, `exists_countingPoly_functional_decomposition`)
    and closed-form generating functions for cycles, paths, and stars (`countingPoly_cycleDigraph`,
    `countingPoly_vertexRootedPath`, `countingPoly_vertexRootedStar`, `countingPoly_cycleRootedStar`,
    `countingPoly_concentratedCycleRootedStar`).
  - Leaf removal (`leafRemove`, `one_coeffLe_countingPoly_sub_X_mul_leafRemove`).
- [CycleExtension.lean](Papers/arxiv_2608_27145/CycleExtension.lean) — **Section 3 (Lemma 3.9, Cycle Extension)**:
  - Constructive and intrinsic cycle extension (`cycleExtendOfTrees`, `cycleExtend`), cycle-length
    increment (`cycleLen_cycleExtend`), and polynomial inequality (`countingPoly_cycleExtend_coeffLe`).
- [StarReduction.lean](Papers/arxiv_2608_27145/StarReduction.lean) — **Section 4 (Stars and Concentrated Cycle-Rooted Stars)**:
  - Sibling lift (`siblingsLift`, `countingPoly_le_siblingsLift`) and move lift (`moveLift`,
    `moveLift_cycleRootedStar_iso`, `countingPoly_moveLift`), reducing vertex-rooted trees and
    cycle-rooted trees to stars, paths, and concentrated cycle-rooted stars.
  - Theorem 4.1 (`countingPoly_bounds_of_decomposition` and `countingPoly_bounds_of_isFunctional`)
    comparing `countingPoly G` with `graphFOfSizes` and `graphHOfSizes`.
  - Definition 4.2 and Proposition 4.3 (`CycleLengthSpace`, `graphI`, `countingPoly_graphI`,
    `countingPoly_graphI_antitone_coord`, `countingPoly_graphI_bounds`, `hammingWeight`,
    `arcCount_graphI`, `arcCount_graphI_top_sub`).
- [ExtremalDigraph.lean](Papers/arxiv_2608_27145/ExtremalDigraph.lean) — **Section 5 (Extremal Digraph) & Theorem 1.1**:
  - Exchange and merge lemmas (`coeffLe_vertexRootedStar_exchange`, `cycle_star_le_path`,
    `cycle_sum_le_cycle_mul`, `path_sum_le_path_mul`, `star_zero_mul_path_sum_le_path_mul`,
    `star_zero_mul_cycle_add_le_path_mul_cycle`).
  - Parameterized star-union objective (`parameterizedGraph`, `objective`, `edgeCount`,
    `edgeCount_eq_sub_card`, `objective_le_transfer`, `objective_le_extremal`).
  - Extremal digraphs `extremalUpperGraph` and `extremalLowerGraph`, Theorem 5.1
    (`countingPoly_le_extremalUpperGraph`, `extremalLowerGraph_le_countingPoly`,
    `extremal_digraph_bounds`), Remark 5.2 (`countingPoly_of_arcCount_eq_zero`,
    `countingPoly_of_arcCount_eq_one`), Theorem 1.1 (`successorClosed_card_bounds`), and Section 5
    witnesses (`merging_path_card_ne`, `card_star_zero_sum_path_eq`,
    `not_cycle_one_mul_star_zero_le_path_one`).
- [ProbabilisticBollobas.lean](Papers/arxiv_2608_27145/ProbabilisticBollobas.lean) — **Section 6 (Probabilistic Bollobás Inequality) & Theorem 1.2**:
  - Uniform `q`-subset probability measure (`uniformPowersetMeasure`,
    `isProbabilityMeasure_uniformPowersetMeasure`) and crossing-event lower bounds
    (`prod_falling_le_exp`, `probabilistic_bollobas`, `probabilistic_bollobas_exp`,
    `probabilistic_bollobas_uniformOn`, `skew_probabilistic_bollobas`,
    `skew_probabilistic_bollobas_exp`, `skew_probabilistic_bollobas_uniformOn`), plus
    non-degenerate witnesses (`extremal_witness_exists`, `probabilistic_bollobas_witness_exists`,
    `skew_probabilistic_bollobas_witness_exists`).
