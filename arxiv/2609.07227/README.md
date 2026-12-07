# New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks (`arXiv:2609.07227v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of every definition, theorem, and proof in Hanxin Liu and Yisheng
Song, *New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks* (`arXiv:2609.07227v1`),
verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 4, Theorem 4.1 (lines 390–430 of
   `New_Bounds_for_Limited_Zarankiewicz_Numbers_from_K__5t__Blocks.tex`)**:
   - **Claim in source**: Theorem 4.1 (line 392) and the concluding unnumbered display in its proof
     (line 427) assert that $z_L(10, 5) = 23$, deducing $|E_2| \le 3$ for every admissible limited
     augmented bipartite graph on $10 \times 5$ with $|E_1| = z(10, 5) = 20$.
   - **Reason**: In the proof (lines 409–428), the enumeration searches only for a fourth
     nondegenerate $2$-edge $e_i^4$ extending the fixed three-edge $K_5$-block family
     $\{e_i^1, e_i^2, e_i^3\}$ (and writes the Condition 3 check with transposed coordinates
     $(n, m), (n, k), (n, l), (ij, m), (xy, m)$ on line 420), rather than testing all
     admissible $2$-edge sets on $I(K_5) \subseteq K_{10, 5}$. Nondegenerate $2$-edge sets on
     $I(K_5)$ in fact attain cardinality $6$ without violating Simplicity `(S)` or Conditions 1–3
     of Definition 2.1.
   - **Formalized counterexample**: In
     [`Papers/arxiv_2609_07227/ExactTenFive.lean`](Papers/arxiv_2609_07227/ExactTenFive.lean), `k5CounterexampleEdges2`
     constructs six pairwise cell-disjoint nondegenerate $2$-edges on
     `CompleteEdge (Fin 5) × Fin 5` (under the standard lexicographic edge ordering
     $0=01, 1=02, 2=03, 3=04, 4=12, 5=13, 6=14, 7=23, 8=24, 9=34$, the six pairs are
     $((0,2),(1,3))$, $((0,4),(2,1))$, $((1,1),(8,3))$, $((3,2),(5,0))$, $((4,4),(6,3))$, and
     $((7,4),(9,0))$). `isAdmissibleLimited_k5CounterexampleAugGraph` proves that the resulting
     complete-incidence augmentation `k5CounterexampleAugGraph` (`#edges1 = 20`, `#edges2 = 6`)
     satisfies `IsAdmissibleLimited`, yielding `twentySix_le_limitedZarankiewicz_ten_five`
     (`26 ≤ limitedZarankiewicz 10 5`), `not_limitedZarankiewicz_ten_five_eq_twentyThree`
     (`limitedZarankiewicz 10 5 ≠ 23`), and `twentySix_le_maxBiquadraticSosRank_ten_five`
     (`26 ≤ maxBiquadraticSosRank 10 5`).
   - **Formalized adjusted formulation**: Replacing the inaccurate claim $|E_2| \le 3$ on $I(K_5)$,
     `twentySix_le_limitedZarankiewicz_ten_five` establishes the sharp lower bound
     $z_L(10, 5) \ge 26$, and
     `not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2` proves that the six-edge
     family `k5CounterexampleEdges2` is maximal among nondegenerate $2$-edge extensions on
     $I(K_5)$.

2. **Section 3, Theorem 3.1 and Remark 3.1 (minor typographical slips in the source preprint)**:
   - **Relative gap display in Theorem 3.1**: In the statement of Theorem 3.1, the third displayed
     equation writes $\frac{z_L - z}{z} \ge \frac{10t^2 - 12t}{25t^2 - 5t} = \frac{10t - 12}{25t - 5}$,
     whereas the proof correctly derives the sharper bound
     $\frac{10t^2 - 7t}{25t^2 - 5t} = \frac{10t - 7}{25t - 5}$. Both inequalities hold for all
     $t \ge 1$ and converge to $2/5$; `K5tBound.lean` formalizes both (`k5t_relative_gap_ge_sharp`,
     `k5t_relative_gap_ge_displayed`, and their limit theorems).
   - **Notation slips in the proof of Theorem 3.1**: Step 1 prints $\mathbb{Z}_5 = \{0, 1, 2, 3, 5\}$
     and $k \in \mathbb{Z}_4$ / $k = 0, 1, 2, 3, 5$ in place of $\mathbb{Z}_5 = \{0, 1, 2, 3, 4\}$,
     and parts of Step 2 print $e_i^2 = (1_i 3_i, 4_i; 1_i 4_i, 0_i)$ in place of the Step 1(ii)
     definition $e_i^2 = (1_i 3_i, 0_i; 2_i 3_i, 1_i)$. `K5tBound.lean` uses the exact
     $\mathbb{Z}_5$-indexed construction and Step 1(ii) within-block edges, proving full
     admissibility under `(S)`, `(C2)`, and `(C3)`.
   - **Row dimensions in Remark 3.1**: For $t = 3$ and $t = 4$, Remark 3.1 prints $z_L(210, 15)$
     and $z_L(380, 20)$ (using $2\binom{5t}{2}$ in place of $\binom{5t}{2}$), whereas the actual
     row dimensions are $\binom{15}{2} = 105$ and $\binom{20}{2} = 190$. `K5tBound.lean` formalizes
     the corrected bounds $z_L(105, 15) \ge 279$ and $z_L(190, 20) \ge 512$.

## Source & Attribution

- **Title**: *New Bounds for Limited Zarankiewicz Numbers from $K_{5t}$ Blocks*
- **Author(s)**: Hanxin Liu, Yisheng Song
- **Copyright**: Copyright © 2026 Hanxin Liu, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07227 (`arXiv:2609.07227v1`); arXiv math.OC (2026-09-07)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, constructions, intermediate lemmas, and main theorems of
`arXiv:2609.07227v1` (Sections 1–4, including Definition 2.1, Theorem 2.1's fundamental inequality
chain $\mathrm{BSR}(m, n) \ge z_L(m, n) \ge z(m, n)$, Theorem 2.2 for $K_{4t}$ and
$z_L(6, 4) = 14$, Theorem 3.1 for $K_{5t}$ with quadratic lower bound $35t^2 - 12t$ and
asymptotic relative gap $2/5$, Remark 3.1 for $t = 1, 2, 3, 4$, and Section 4's
Theorem 4.1 on $z_L(10, 5)$) are formalized in Lean 4 under standard Lean axioms. For
Theorem 4.1, we formalize the $t = 1$ lower bound $23 \le z_L(10, 5)$, an explicit
$6$-edge counterexample on $I(K_5)$ establishing $26 \le z_L(10, 5)$ and $z_L(10, 5) \ne 23$, and
maximality against any seventh nondegenerate $2$-edge on $I(K_5)$ (see
`## Formalization Notes`). All declarations in `Papers/arxiv_2609_07227/`
live inside `namespace Papers.arxiv_2609_07227`, built on shared library foundations in
`PaperLib/Combinatorics/ExtremalGraphTheory/CompleteIncidence.lean` and
`PaperLib/Optimization/SumOfSquares/BiquadraticRank.lean`.

## Module Map

- [`Papers/arxiv_2609_07227.lean`](Papers/arxiv_2609_07227/): Top-level public export of all modules
  in the formalization.
- [`Papers/arxiv_2609_07227/Defs.lean`](Papers/arxiv_2609_07227/Defs.lean): Two-edges (`TwoEdge`, nondegenerate,
  row-degenerate, and column-degenerate), augmented bipartite graphs (`AugmentedBipartiteGraph`),
  simplicity `(S)`, cell occupancy, generalized $C_4$-cycle conditions (`HasCond1`, `HasCond2`,
  `HasCond3`, `HasGenC4`, `HasWeakCond2`, `HasWeakGenC4`), limited admissibility (`IsLimited`,
  `IsAdmissibleLimited`), and equivalence invariance.
- [`Papers/arxiv_2609_07227/DoublySimple.lean`](Papers/arxiv_2609_07227/DoublySimple.lean): Doubly simple biquadratic
  forms `AugmentedBipartiteGraph.doublySimpleForm`, exact SOS rank identity
  `biquadraticSosRankOf_doublySimpleForm_eq_totalEdges`, limited augmented Zarankiewicz number
  `limitedZarankiewicz`, symmetry `limitedZarankiewicz_comm`, the inequality chain
  `zarankiewicz_le_limitedZarankiewicz_and_le_maxBiquadraticSosRank`, and complete-incidence
  extremal-uniqueness reductions (`exists_ofCompleteIncidence_of_isAdmissibleLimited`,
  `limitedZarankiewicz_choose_two_le_iff`).
- [`Papers/arxiv_2609_07227/K4tBound.lean`](Papers/arxiv_2609_07227/K4tBound.lean): $\mathbb{Z}_4$-block complete-incidence
  construction on $K_{4t}$ (`K4tVert`, `k4tEdges2`, `k4tAugGraph`), admissibility, quadratic lower
  bounds `20 * t ^ 2 - 6 * t` for $z_L(\binom{4t}{2}, 4t)$ and
  $\mathrm{BSR}(\binom{4t}{2}, 4t)$, and asymptotic relative gap limit $1/4$ (Theorem 2.2).
- [`Papers/arxiv_2609_07227/ExactSixFour.lean`](Papers/arxiv_2609_07227/ExactSixFour.lean): Exact small-parameter
  evaluation `limitedZarankiewicz_six_four : limitedZarankiewicz 6 4 = 14`, symmetric
  `limitedZarankiewicz_four_six`, and `fourteen_le_maxBiquadraticSosRank_six_four`.
- [`Papers/arxiv_2609_07227/K5tBound.lean`](Papers/arxiv_2609_07227/K5tBound.lean): $\mathbb{Z}_5$-block complete-incidence
  construction on $K_{5t}$ (`K5tVert`, `k5tWithinEdges`, `k5tCrossEdges`, `k5tEdges2`,
  `k5tAugGraph`), admissibility under `(S)`, `(C2)`, and `(C3)`, exact doubly simple SOS rank
  `35 * t ^ 2 - 12 * t`, quadratic lower bounds `35 * t ^ 2 - 12 * t` for
  $z_L(\binom{5t}{2}, 5t)$ and $\mathrm{BSR}(\binom{5t}{2}, 5t)$, asymptotic relative gap limit
  $2/5$ (both sharp and displayed forms), and concrete numerical lower bounds for $t = 1, 2, 3, 4$
  (Theorem 3.1 and Remark 3.1).
- [`Papers/arxiv_2609_07227/ExactTenFive.lean`](Papers/arxiv_2609_07227/ExactTenFive.lean): Section 4 analysis of
  $z_L(10, 5)$ (Theorem 4.1), including `le_limitedZarankiewicz_ten_five`, the $6$-edge
  counterexample `k5CounterexampleAugGraph` proving `26 ≤ limitedZarankiewicz 10 5`
  (`not_limitedZarankiewicz_ten_five_eq_twentyThree`), and maximality
  `not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2`.

## Key Formalized Statements

| Paper Reference | Lean Declaration (`Papers.arxiv_2609_07227`) | Statement Summary |
|:--- |:--- |:--- |
| Section 2, Theorem 2.1 (Eq. (2)) | `zarankiewicz_le_limitedZarankiewicz_and_le_maxBiquadraticSosRank` | $z(m, n) \le z_L(m, n) \le \mathrm{BSR}(m, n)$ for $m, n \ge 2$ |
| Section 2, $P_G$ | `biquadraticSosRankOf_doublySimpleForm_eq_totalEdges` | $\mathrm{sos}(P_G) = |E_1| + |E_2|$ for simple generalized-$C_4$-free $G$ |
| Definition 2.1 | `AugmentedBipartiteGraph.IsAdmissibleLimited`, `limitedZarankiewicz` | Generalized $C_4$-freeness and $z_L(m, n)$ |
| Theorem 2.2 | `twenty_mul_sq_sub_six_mul_le_limitedZarankiewicz_k4t`, `tendsto_k4t_relative_gap_lower_bound` | $z_L(\binom{4t}{2}, 4t) \ge 20t^2 - 6t$ and asymptotic gap $\to 1/4$ |
| Section 1 ($6 \times 4$) | `limitedZarankiewicz_six_four` | $z_L(6, 4) = 14$ |
| Theorem 3.1 | `thirtyFive_mul_sq_sub_twelve_mul_le_limitedZarankiewicz_k5t`, `tendsto_k5t_sharp_gap_lower_bound` | $z_L(\binom{5t}{2}, 5t) \ge 35t^2 - 12t$ and asymptotic gap $\to 2/5$ |
| Remark 3.1 | `twentyThree_le_limitedZarankiewicz_ten_five`, `oneHundredSixteen_le_limitedZarankiewicz_fortyFive_ten`, `twoHundredSeventyNine_le_limitedZarankiewicz_oneHundredFive_fifteen`, `fiveHundredTwelve_le_limitedZarankiewicz_oneHundredNinety_twenty` | Numerical lower bounds for $t = 1, 2, 3, 4$ |
| Theorem 4.1 (counterexample) | `twentySix_le_limitedZarankiewicz_ten_five`, `not_limitedZarankiewicz_ten_five_eq_twentyThree` | $z_L(10, 5) \ge 26 \ne 23$ via `k5CounterexampleAugGraph` |
| Theorem 4.1 (adjusted formulation) | `not_exists_seventh_nondegenerate_after_k5CounterexampleEdges2` | No seventh nondegenerate $2$-edge extends `k5CounterexampleEdges2` on $I(K_5)$ |
