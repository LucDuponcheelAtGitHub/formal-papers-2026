# Erdos-Hajnal Problem on Paths with Equal-Degree Endpoints (`arXiv:2605.03825`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A generalization of Erdős-Hajnal problem on paths with equal-degree endpoints*
- **Author(s)**: Xiamiao Zhao, Yichen Wang, Mei Lu
- **Copyright**: Copyright © 2026 Xiamiao Zhao, Yichen Wang, Mei Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03825 (`arXiv:2605.03825v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the main theorem and all supporting claims of Xiamiao Zhao, Yichen Wang,
and Mei Lu, *A generalization of Erdős-Hajnal problem on paths with equal-degree endpoints*
(`arXiv:2605.03825`, `main.tex`). Every theorem and claim in this
formalization is proved unconditionally **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

Specifically, for every `ℓ ≥ 3`, every finite simple graph `G` on `2 * n + 1` vertices with
`n ≥ (500 * ℓ) ^ 20` and `#G.edgeFinset ≥ n ^ 2 + n` that contains no path of length
`2 * ℓ + 1` joining two distinct vertices of the same degree satisfies `#G.edgeFinset = n ^ 2 + n`
and is isomorphic (`≃g`) to `completeBipartiteGraph (Fin n) (Fin (n + 1))`. This confirms the
Chen–Ma conjecture (2026) for all `ℓ ≥ 3` and sufficiently large `n`.

## Module Map

- `Papers/arxiv_2605_03825.lean` — Root entry point re-exporting all modules for the paper.
- `Papers/arxiv_2605_03825/Defs.lean` — Core predicates (`IsEqualDegreePathFree`, `thresholdPoly`),
  fractional-power threshold bounds, missing-edge and bipartite-edge Erdős–Gallai inequalities,
  `maxDupDegree`, `completeBipartiteGraph` isomorphism characterization, and the `K_{n,n+1}`
  extremal witness (`isEqualDegreePathFree_completeBipartite`).
- `Papers/arxiv_2605_03825/BetaGtNMissing.lean` — Section 3 (`β > n`) vertex partition API around
  `u₁, u₂` (`B12`, `B1`, `B2`, `B`, `D`, `Y12`, `Y1`, `Y2`, `Y`, `B'`, `D'`, `D1`, `D2`),
  cardinality identities (`eq_using_c`), cross-edge bounds, `eq_missing_B`, and `eq_missing_Y`.
- `Papers/arxiv_2605_03825/BetaGtNPathHelpers.lean` — Inductive alternating-path builder and
  endpoint extension helpers for Section 3.
- `Papers/arxiv_2605_03825/BetaGtNDegreeD.lean` — Claims 3.2 (`claim_lower_bound_D`) and 3.3
  (`claim_exists_eq_dD_B12`, `exists_two_eq_maxDupDegD`), `eq_missing_B12_D`, and the combined
  missing-edge estimate (`eq_original_extra_linear_term`).
- `Papers/arxiv_2605_03825/BetaGtNGammaYHelpers.lean` — First part of Claim 3.4: upper bound on
  `c`, lower bound on `y₁₂`, and the `Z₂` / `γ ≤ √n` dichotomy helpers.
- `Papers/arxiv_2605_03825/BetaGtNGammaY.lean` — Completion of Claim 3.4
  (`claim_lower_bound_gamma_y`) across the `2 * b₁₂ ≤ β` and `2 * b₁₂ > β` cases.
- `Papers/arxiv_2605_03825/BetaGtNClaims.lean` — Claims 3.5–3.7 (`claim_B_sdiff_B'`,
  `claim_D_sdiff_D'`, `claim_empty_sets`).
- `Papers/arxiv_2605_03825/BetaGtNConclusion.lean` — Section 3 conclusion
  (`beta_gt_n_structure_of_ge`, `beta_gt_n_conclusion`): degree-sum contraction accounting for the
  `α = 1, b₂ = 0` boundary, `α = 1` elimination, degree-sum bound `2n(n + 1)`, and
  `G ≃g completeBipartiteGraph (Fin n) (Fin (n + 1))`.
- `Papers/arxiv_2605_03825/BetaLeNClaims.lean` — Section 4 (`β ≤ n`) setup around a maximum-degree
  vertex `u` using the `2ℓ`-core (`SimpleGraph.kCoreVerts`): Claims 4.1–4.3 and peeling bounds.
- `Papers/arxiv_2605_03825/BetaLeN.lean` — Section 4 case analysis (`a < n` and `a ≥ n`) deriving
  the contradiction `beta_le_n_false` (retaining the exact `(a + 1)b` and `y₀(a + 1)` terms).
- `Papers/arxiv_2605_03825/Main.lean` — Main theorem (`main_theorem` /
  `equalDegreePathFree_odd_ext`), joint-hypothesis non-vacuity (`main_theorem_nonvacuous`),
  affirmative confirmation of `SimpleGraph.ChenMaEqualDegreePathConjectureAt` for all `ℓ ≥ 3`
  (`chenMaEqualDegreePathConjectureAt_of_three_le`), and the even-order extremal witness
  (`completeBipartite_even_witness`) for `SimpleGraph.EvenEqualDegreePathConjecture` proposed in
  Section 5.
- `Papers/arxiv_2605_03825/Sec3ErrataWitness.lean` — Explicit finite-graph counterexamples
  (`sec3ConclusionWitness_counterexample`, `sec3ConclusionMissingEdgeWitness_counterexample`)
  witnessing the local Section 3 conclusion algebraic discrepancy (`main.tex` L637–651).
- `Papers/arxiv_2605_03825/Sec4Case1ErrataWitness.lean` — Explicit `201`-vertex witness
  (`sec4Case1Witness_counterexample`) witnessing the reversed inequality deduction in Section 4
  Case 1 (`main.tex` L866).
- `Papers/arxiv_2605_03825/Sec4Case2ErrataWitness.lean` — Explicit `201`-vertex witness
  (`sec4Case2Witness_counterexample`) witnessing the local triangular-sum and `√(4ℓb)` bounds in
  Section 4 Case 2 (`main.tex` L907–908).

## Formalization Notes

Every numbered claim and the main theorem (`thm: main 2n+1`) of `arXiv:2605.03825` hold
unconditionally under standard Lean axioms. Four minor local or historical-statement adjustments
between `main.tex` and the formalization are documented here along
with explicit Lean witnesses:

1. **Section 1, Erdős–Hajnal Problem (`main.tex` L140–142)**:
   The quoted 1991 question asks whether every `(2n + 1)`-vertex graph with `n^2 + n + 1` edges
   contains two vertices of equal degree connected by a path of length `3`, without stating
   `n ≥ 2`. At `n = 1`, the triangle `K_3 = completeGraph (Fin 3)` has `3 = 2·1 + 1` vertices and
   `3 = 1^2 + 1 + 1` edges, is `2`-regular, and contains no simple path of length `3` (which
   requires `4` distinct vertices), as proved in
   `SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_at_one_witness`
   (`PaperLib/Combinatorics/ExtremalGraphTheory/EqualDegreePaths.lean`). Accordingly,
   `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem` includes the `2 ≤ n` guard matching
   Liu–Zeng's `n ≥ 2` bound cited at `main.tex` L153.

2. **Section 3 Conclusion, Degree Sum and `α = 1` Elimination (`main.tex` L637–651)**:
   In the Section 3 degree-sum estimate (`b = |B|`, `b' = |B'|`, `d = |D|`, `d' = |D'|`,
   `d_1 = |D_1|`, `d_2 = |D_2|`, `x_1 = d' + d_2`, `x_2 = d_1 + b`, `α = |E(u_1, u_2)| ∈ {0, 1}`),
   lines L637–651 replace `2β = 2(b - b_2 + α)` by `2(b - α)` and drop `- 2b_2` from
   `∑_{v ∈ B} d_{{u_1, u_2}}(v) = 2b - 2b_2`, flipping `+2α` to `-2α` and inferring
   `S ≤ 2n(n + 1)` and `S = 2n(n + 1) ⟹ α = 0` from L625–629, Claim 3.7, and L642 alone.
   `Papers.arxiv_2605_03825.sec3ConclusionWitness_counterexample` (`K_{n,n+1} + u_1 u_2`) and
   `Papers.arxiv_2605_03825.sec3ConclusionMissingEdgeWitness_counterexample`
   (`K_{n,n+1} + u_1 u_2 - vw`, in `Sec3ErrataWitness.lean`) satisfy all those local conditions
   for `ℓ ≥ 3`, `n ≥ 4ℓ + 6` while attaining `α = 1` with `S = 2n(n + 1) + 2` and
   `S = 2n(n + 1)`, respectively. `BetaGtNConclusion.lean` retains the exact `2(b - b_2 + α)` and
   `2b - 2b_2` sums (giving `+2α`) and eliminates `α = 1` directly using `IsEqualDegreePathFree`
   by constructing a path of length `2ℓ + 1` between equal-degree vertices in `B' = B_{12}`
   across `u_1 u_2` (`beta_gt_n_structure_of_ge`).

3. **Section 4 Case 1 (`a < n`): Omitted `+ b` Term and Reversed Inequality Deduction (`main.tex` L822, L866)**:
   Line L822 bounds `∑_{v ∈ B} (d(v) - d_{G_1}(v))` by `ab` rather than `(a + 1)b`, shifting the
   quadratic linear term in `a` to `4n - Δ - c - 2ℓ - 1`, the quadratic peak to
   `c_0 = 3Δ - 6ℓ - 4n - 2`, and the Subcase 1 comparison threshold `2n - Δ - 2ℓ - 1 ≤ c_0`
   to `(6n + 4ℓ + 1) / 4 ≤ Δ` (replacing the `c_0 ≥ 0` threshold `(6ℓ + 4n + 1) / 3` at L848).
   In addition, line L866 states *"If `3Δ - 6ℓ - 4n - 1 < 0`, i.e. `Δ > (6ℓ + 4n + 1)/3`, by
   `(4n - Δ - c - 2ℓ)/2 ≤ n`, we have `c ≥ (2/3)n - 4ℓ - 1`"*, reversing the inequality sign;
   under `Δ > (6ℓ + 4n + 1)/3` and `(4n - Δ - c - 2ℓ)/2 ≤ n`, `c = 0` is possible.
   `Papers.arxiv_2605_03825.sec4Case1Witness_counterexample` (`Sec4Case1ErrataWitness.lean`,
   `201` vertices, `n = 100`, `ℓ = 3`) realizes `Δ = 198 > (6ℓ + 4n + 1)/3` and
   `(4n - Δ - c - 2ℓ)/2 = 98 ≤ n` with `c = 0` and `3Δ - 6ℓ - 4n - 1 = 175 ≥ 0`.
   `BetaLeN.lean` retains the exact `(a + 1)b` bound in `sum_degree_betaB_le` and splits
   Subcase 1 on `(6n + 4ℓ + 1) / 4 ≤ Δ` (interior peak `4Δ ≥ 6n + 4ℓ + 1` vs boundary branch
   `4Δ < 6n + 4ℓ + 1`) in `beta_le_n_case1`.

4. **Section 4 Case 2 (`a ≥ n`): Triangular Degree Sum and `√(4ℓb)` Bound (`main.tex` L907–908)**:
   For `Y_0 = { v ∈ Y | d(v) ≥ a + 1 }` of size `y_0 = |Y_0|`, vertices in `Y_0` have pairwise
   distinct degrees and `d_{G_1}(v) ≥ d(v) - a - 1 ≥ 0`, giving `∑_{v ∈ Y_0} d_{G_1}(v) ≥
   y_0(y_0 - 1)/2` rather than `y_0(y_0 + 1)/2` (L907). Combining `2|E_B| ≥ ∑_{v ∈ Y_0}
   d_{G_1}(v)` with `|E_B| ≤ 2ℓb` gives `y_0(y_0 - 1) ≤ 8ℓb` rather than `|E_B| ≥ y_0(y_0 + 1)/2`
   or `y_0 ≤ √(4ℓb)` (L908). `Papers.arxiv_2605_03825.sec4Case2Witness_counterexample`
   (`Sec4Case2ErrataWitness.lean`, `201` vertices, `n = 100`, `ℓ = 3`) satisfies the local Case 2
   setup with `#Y_0 = 28`, `#E_B = 268 ≤ 2ℓb = 390`, `#E_B < 28·29/2 = 406`, and
   `√(4ℓb) = √780 < 28`. `BetaLeN.lean` proves `y_0(y_0 - 1) ≤ 8ℓn` and `y_0 ≤ 3ℓ n^{0.5} + 1`,
   which closes `beta_le_n_case2` unconditionally under `thresholdPoly ℓ ≤ n`.

## Upstream Prerequisites Reused

- `PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques` — `SimpleGraph.IsPathGraphFree`
  and the Erdős–Gallai path theorem (`SimpleGraph.IsPathGraphFree.two_mul_card_edgeFinset_le`).
- `PaperLib.Combinatorics.ExtremalGraphTheory.EqualDegreePaths` —
  `SimpleGraph.IsEqualDegreePathFree`, `SimpleGraph.isEqualDegreePathFree_completeBipartite`,
  `SimpleGraph.ChenMaEqualDegreePathConjectureAt`, `SimpleGraph.ChenMaEqualDegreePathConjecture`,
  `SimpleGraph.ErdosHajnalEqualDegreePathThreeProblem`, and the `n = 1` `K_3` sharpness witness
  (`SimpleGraph.erdosHajnalEqualDegreePathThreeProblem_at_one_witness`).
- `PaperLib.Combinatorics.ExtremalGraphTheory.EvenDegreePaths` —
  `SimpleGraph.isEqualDegreePathFree_completeBipartite_even`,
  `SimpleGraph.EvenEqualDegreePathConjectureAt`,
  `SimpleGraph.evenEqualDegreePathConjectureAt_iff_forall_finite`, and
  `SimpleGraph.EvenEqualDegreePathConjecture`.
- `PaperLib.Combinatorics.SimpleGraph.KCore` — `SimpleGraph.kCoreVerts`, peeling edge bound
  (`SimpleGraph.card_incidentEdgeFinset_compl_kCoreVerts_le`), and greedy path extension
  (`SimpleGraph.exists_isPath_in_kCoreVerts_avoiding`).
