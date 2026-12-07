# 2-Colouring Shift-Chains (`arXiv:2609.31549v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zak Smith's paper *"2-colouring shift-chains"* (`arXiv:2609.31549v1`,
`arXiv:2609.31549v1`), proving under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that every shift-chain of uniformity at least `4` is properly `2`-colorable
(has Property B), resolving Question 9.5 of Pálvölgyi (2010) affirmatively with optimal uniformity
threshold `r₀ = 4`.

## Source & Attribution

- **Title**: *2-colouring shift-chains*
- **Author(s)**: Zak Smith
- **Copyright**: Copyright © 2026 Zak Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.31549 (`arXiv:2609.31549v1`, version `arXiv:2609.31549v1`, submitted 2026-09-25); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All compiled definitions, algorithms, invariant lemmas, main theorems, figures, and sharpness
counterexamples in `main.tex` are formalized under standard Lean
axioms with zero custom axioms and zero unproved conjecture hypotheses:

- **Main Theorem & Question 9.5**:
  Every `r`-shift-chain with `r ≥ 4` over any linearly ordered vertex set `V` (finite or infinite,
  on both `Hypergraph V` and `TauCeti.UniformHypergraph r V`) is properly `2`-colorable
  (`SetChain.IsShiftChain.isTwoColorable`, `UniformChain.IsShiftChain.isTwoColorable`), answering
  Pálvölgyi's Question 9.5 affirmatively (`exists_shiftChain_twoColorable_threshold`) with sharp
  threshold characterization `4 ≤ r₀` (`forall_shiftChain_isTwoColorable_iff_four_le`).
- **Foundational Observations**:
  Vertex-partition characterization of `k`-colorability, vertex-sum strict monotonicity and
  injectivity on `[r(r + 1) / 2, r n - r(r - 1) / 2]` (specializing to `[10, 4n - 6]` for `r = 4`),
  the `r(n - r) + 1` edge-count upper bound, coordinate projections `coordProj` and uniformity
  monotonicity, proper `3`-colorability of all `r`-shift-chains (`r ≥ 2`) via the modulo-`3`
  greedy switch algorithm, Figure 1 shift-chain and non-comparable witnesses, and non-`2`-colorable
  sharpness counterexamples for `r = 2` (`K₃`) and `r = 3` (Smith's `9`-vertex, `11`-edge
  `3`-shift-chain).
- **Three-Stage Algorithm & Invariants**:
  Complete formalization of walls, blocks, switches, parity-reconstructed colorings `c_S`,
  `k`-well-spreadness, wall positions `(1, 2)`, `(2, 3)`, `(3, 4)`, Stage 1 greedy coloring
  (`\label{lem:inv_greedy}` `(X1)`–`(X3)`), Stage 2 right-to-left switch retreat for `(3, 4)`-edges
  (`\label{lem:inv_34_retreat}` `(Y1)`–`(Y6)` and `t₁^* < n`), Stage 3 left-to-right switch
  insertion for `(2, 3)`-edges (`\label{lem:inv_23_close}` `(Z1)`–`(Z4)`, `t₂^* < n`, and
  properness of `c_{Y ∪ Z}`), and the complete `10`-vertex, `5`-edge Figure 2 witness exercising
  all three stages (`figTwoShiftChain_three_stage_witness`).
- **Linear-Time Implementation Remarks**:
  The combinatorial invariants justifying linear-time execution — injectivity of `1`-indexed
  vertex sums in `[10, 4n - 6]`, the `O(n)` edge bound `r(n - r) + 1`, strict decrease of active
  edges and monotonicity of `i(t)` in Stage 2, and `< n` step bounds across all three stages — are
  proved; imperative RAM pointer-machine time complexity is prose commentary and is not modeled.

## Module Overview

All declarations reside inside `namespace Papers.arxiv_2609_31549` and are re-exported by
`Papers/arxiv_2609_31549.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_31549/Basic.lean` | `IsColorable`, partition equivalence, `UniformChain` edge orders (`EdgeLe`, `EdgeLt`), `IsShiftChain`, `minEdge`, `maxEdge`, order transport |
| `Papers/arxiv_2609_31549/Compactness.lean` | `SetChain` edge orders and `IsShiftChain` on `Hypergraph V`, `toHypergraph` bridges, finite-subset and Tychonoff compactness reductions |
| `Papers/arxiv_2609_31549/Observations.lean` | Vertex-sum bounds (`[10, 4n - 6]`), `r(n - r) + 1` edge-count bounds, `coordProj`, uniformity monotonicity |
| `Papers/arxiv_2609_31549/Sharpness.lean` | Figure 1 witnesses (`figOneShiftChain`, `figOneNonChain`), `r = 2` `triangleShiftChain`, `r = 3` `smithNineVertexShiftChain` (Figure 3) |
| `Papers/arxiv_2609_31549/Walls.lean` | `Wall n`, interior walls, `wallBefore`/`wallAfter`, wall intervals, `VertexLtWall`/`WallLtVertex`, unique joint total order on `VertexOrWall n` |
| `Papers/arxiv_2609_31549/Switches.lean` | Maximal monochromatic blocks `IsBlock`, `switchesOfColoring`, reconstructed coloring `coloringOfSwitches` (`c_S`), uniqueness, switch-parity equivalence |
| `Papers/arxiv_2609_31549/Positions.lean` | `EdgeContainsWall`, `WallLtEdge`, `EdgeLtWall`, `edgeSwitches`, `switchCount`, `IsWellSpread`, `IsMonochromatic`, `HasPosition`, `IsPosEdge` |
| `Papers/arxiv_2609_31549/Greedy.lean` | Stage 1 greedy recursion (`greedyWall`, `greedyStepCount ≤ n - 1`, `greedyEdge`, `greedySwitches`, `greedyColoring`) and switch-interval API |
| `Papers/arxiv_2609_31549/GreedyInvariants.lean` | Lemma `\label{lem:inv_greedy}` (`(X1)`–`(X3)`), `Fin 7` witness, `modThreeColoring`, and `3`-colorability of all `r`-shift-chains (`r ≥ 2`) |
| `Papers/arxiv_2609_31549/Retreat.lean` | Stage 2 switch-retreat recursion (`retreatWall`, `retreatColoring`, `retreatActiveEdge`, `retreatActiveIdx`), `(Y1)`–`(Y2)`, pre/post order chains |
| `Papers/arxiv_2609_31549/RetreatTermination.lean` | Stage 2 invariants `(Y3)`–`(Y6)`, active-edge decrease, `i(t)` antitonicity, termination `retreatStepCount < n`, terminal coloring `retreatFinalColoring` (`c_Y`) |
| `Papers/arxiv_2609_31549/Close.lean` | Stage 3 switch-insertion recursion (`closeSwitches`, `closeColoring`), Lemma `\label{lem:inv_23_close}` (`(Z1)`–`(Z4)`), termination `closeStepCount < n`, properness of `finalColoring` (`c_{Y ∪ Z}`) |
| `Papers/arxiv_2609_31549/Main.lean` | Main Theorem `\label{thm:shift_chain_2col}`, Question 9.5, sharp threshold `4 ≤ r₀`, Figure 2 3-stage witness |
