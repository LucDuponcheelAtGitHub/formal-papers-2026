# Shadoks Approach to Parallel Reconfiguration of Triangulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, theorems, corollaries, SAT
formulations, and crossing-string rewriting theory in Guilherme D. da Fonseca, Fabien Feschet, and
Yan Gerard, *Shadoks Approach to Parallel Reconfiguration of Triangulations* (`arXiv:2603.21293v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`, zero `admit`, and zero `native_decide`.

## Source & Attribution

- **Title**: *Shadoks Approach to Parallel Reconfiguration of Triangulations*
- **Author(s)**: Guilherme D. da Fonseca, Fabien Feschet, Yan Gerard
- **Copyright**: © Guilherme D. da Fonseca, Fabien Feschet, and Yan Gerard
- **Source**: https://arxiv.org/abs/2603.21293v1 (`arXiv:2603.21293v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  `Papers.arxiv_2603_21293.HappyEdgesConjecture` (Conjecture 1, Section 3.1,
  `main.tex:250-252`) is stated as an explicit `Prop` hypothesis and passed as a binder on the
  conditional Happy Edges SAT pruning theorems in `SatPruning.lean`.

## Formalization Notes

- **Corollary 2 (Section 3.2, `main.tex:360-362`, `arXiv:2603.21293v1`)**:
  The literal statement in `main.tex:360-362` states that for every string `s` of length at least
  `3`, there exists a shortest rewriting sequence from `s` in which *every* rewriting contains two
  extreme replacements. This statement has two boundary exceptions:
  1. For well-formed strings of length `3` (`◁▼▷` and `◁▲▷`), the two extreme symbols `◁` and `▷`
     are separated by only one interior symbol, so two disjoint extreme replacements cannot be
     applied simultaneously (proved under standard Lean axioms in
     `Papers.arxiv_2603_21293.not_hasTwoExtremeStep_len_three`, with concrete well-formed witness
     `Papers.arxiv_2603_21293.len_three_wellFormed_witness`).
  2. Every rewriting sequence from any nonempty well-formed string to `∅` must terminate via the
     single replacement `◁▷ → ∅`, which contains zero extreme replacements (proved in
     `Papers.arxiv_2603_21293.not_allTwoExtreme_of_ne_nil`).

  The sharp normal form matching the proof in `main.tex:363-379` is proved in
  `Papers.arxiv_2603_21293.exists_shortest_extreme_normalForm` and
  `Papers.arxiv_2603_21293.exists_shortest_first_twoExtreme` (witnessed on length `4` by
  `Papers.arxiv_2603_21293.crossingString_len_four_witness`): every well-formed string admits a
  shortest non-increasing rewriting sequence in which every step from length `≥ 4` contains two
  extreme replacements, any step from length `3` contains one extreme replacement, and the terminal
  step from length `2` applies `◁▷ → ∅`.

## Main Results Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2603_21293` | Module |
| :--- | :--- | :--- |
| Planar triangulations & crossings (`main.tex:116, 187`) | `PlanarTriangulation`, `SegmentsCross`, `EdgeCrosses`, `PlanarTriangulation.crossingCount` | `Defs.lean`, `Triangulation.lean` |
| Unit flips, parallel flips, flip paths, instances & solutions (`main.tex:118-126`) | `IsEmptyConvexQuad`, `PlanarTriangulation.unitFlip`, `IsUnitFlip`, `IsParallelFlip`, `FlipPath`, `flipDist`, `ReconfigInstance`, `ReconfigSolution`, `ReconfigSolution.objectiveValue` | `Triangulation.lean`, `Flips.lean` |
| Path SAT formulation (Section 2.1, `main.tex:151-180`) | `PathSATVar`, `pathSAT`, `pathSAT_satisfiable_iff` | `SatEncoding.lean` |
| Variable elimination (`main.tex:183-184`) | `eliminateVars`, `eval_eliminateVars`, `satisfiable_eliminateVars_iff`, `not_satisfiable_of_nil_mem` | `SatEncoding.lean` |
| Theorem 1 (Section 2.1, `main.tex:189-196`) | `parallelFlip_crossingCount_ge_half`, `flipPath_crossingCount_bound` | `CrossingBound.lean` |
| Theorem 1 SAT variable pruning (`main.tex:198-199`) | `flipPath_crossingCount_lt_two_pow_left`, `flipPath_crossingCount_lt_two_pow_right`, `prunedPathSAT`, `prunedPathSAT_satisfiable_iff` | `CrossingBound.lean`, `SatEncoding.lean` |
| Solution SAT formulation (Section 2.2, `main.tex:203-208`) | `SolutionSATVar`, `solutionSAT`, `solutionSAT_satisfiable_iff` | `SatEncoding.lean` |
| Theorem 2 (Section 2.3, `main.tex:210-222`) & exact optimality (`main.tex:235`) | `IsCyclePacking`, `IsStrictCyclePacking`, `cyclePackingLength`, `cyclePackingLength_le_two_mul_objectiveValue`, `cyclePackingLength_div_two_le_objectiveValue`, `objectiveValue_le_of_eq_ceil_half_cyclePacking` | `CyclePacking.lean` |
| Conjecture 1 (Section 3.1, `main.tex:250-252`) & Happy Edges SAT (`main.tex:259-261`) | `HappyEdgesConjecture`, `happyCommonPathSAT_satisfiable_iff_of_happyEdges`, `happyNoRemoveTargetSAT_satisfiable_iff_of_happyEdges`, `happyNoInsertStartSAT_satisfiable_iff_of_happyEdges`, `happyFullPathSAT_sound`, `happyFullPathSAT_satisfiable_iff_monotone`, `happySolutionSAT_sound` | `Flips.lean`, `SatPruning.lean` |
| Logarithmic edge-insertion bound (`main.tex:267-269`) | `edgeInsertionDist`, `edgeInsertionDist_ge_clog_two` | `Flips.lean`, `CrossingBound.lean` |
| Crossing strings & geometric lower bound `b(s(uv, T₀)) ≤ b(uv, T₀)` (`main.tex:278-307`) | `CrossingSym`, `IsWellFormed`, `ParallelRewrite`, `RewriteSeq`, `minRewriteLen`, `PlanarTriangulation.crossingString`, `parallelFlip_crossingString_rewrite`, `minRewriteLen_crossingString_le_edgeInsertionDist` | `CrossingString.lean`, `CrossingBridgeBase.lean`, `CrossingBridge.lean` |
| Theorem 3 (Section 3.2, `main.tex:312-351`) | `minRewriteLen_le_of_isSubword`, `minRewriteLen_le_of_isSubword_wellFormed` | `CrossingString.lean` |
| Corollary 1 (Section 3.2, `main.tex:353-358`) | `exists_shortest_noIncreasing` | `CrossingString.lean` |
| Corollary 2 (Section 3.2, `main.tex:360-379`) | `not_hasTwoExtremeStep_len_three`, `not_allTwoExtreme_of_ne_nil` (literal disproof); `exists_shortest_extreme_normalForm`, `exists_shortest_first_twoExtreme` (sharp repair) | `CrossingString.lean` |
| Theorem 4 (Section 3.4, `main.tex:406-410`) & `O(n²)` greedy termination | `exists_unitFlip_crossing_lt`, `totalCrossings`, `totalCrossings_le_mul`, `totalCrossings_lt_of_unitFlip`, `exists_flipPath_le_totalCrossings`, `exists_flipPath`, `flipDist_triangle_of_generalPosition` | `CrossingDecreaseBase.lean`, `CrossingDecreaseParity.lean`, `CrossingDecrease.lean` |
| Non-degenerate intended-domain witnesses | `unitSquareTri02`, `unitSquareTri13`, `unitSquare_isUnitFlip`, `unitSquare_flipDist_eq_one`, `unitSquare_cyclePacking_sharp`, `unitSquare_sat_witnesses`, `crossingString_len_four_witness` | `Witnesses.lean` |

## Upstream Libraries Used

- **`CslibFrontier.Logics.Propositional.CNF`**: `Cslib.Logic.PL.CNF`, `Clause`, `Literal`,
  `CNF.eval`, `CNF.Satisfiable`, `CNF.relabel`, `Clause.imp`, and evaluation/relabeling lemmas.
- **`Mathlib`**: `EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace.InAffineGeneralPosition`,
  `convexHull`, `segment`, `openSegment`, `Sym2`, `ZMod 2`, `Nat.clog`, and `Finset`/`List`
  combinatorics.

## Module Structure

- `Papers/arxiv_2603_21293.lean` — root re-export module
- `Papers/arxiv_2603_21293/Defs.lean` — orientation determinant, segment/edge crossings, planar
  triangulations, and ray entry lemmas
- `Papers/arxiv_2603_21293/Triangulation.lean` — edge non-crossing, triangulation extensionality,
  convex-hull boundary edges, empty convex quadrilaterals, and constructive unit flips
- `Papers/arxiv_2603_21293/Flips.lean` — unit/parallel flips, quad decomposition, simultaneous
  disjoint-quad parallel flips, flip paths, reconfiguration instances/solutions, and Conjecture 1
- `Papers/arxiv_2603_21293/CrossingBound.lean` — crossing parameters, ordered crossing sequences,
  Theorem 1, SAT pruning crossing bounds, and the logarithmic edge-insertion lower bound
- `Papers/arxiv_2603_21293/CrossingString.lean` — crossing-string rewriting system, Theorem 3,
  Corollary 1, and the literal counterexample and sharp normal-form repair of Corollary 2
- `Papers/arxiv_2603_21293/CrossingBridgeBase.lean` — geometric crossing-sleeve geometry and
  reflection/transition helpers
- `Papers/arxiv_2603_21293/CrossingBridge.lean` — simulation of geometric parallel flips by
  crossing-string rewritings and `b(s(uv, T₀)) ≤ b(uv, T₀)`
- `Papers/arxiv_2603_21293/CrossingDecreaseBase.lean` — empty-triangle ray crossing bound,
  flippability of max-crossing edges, and convex-quadrilateral max-crossing pairs
- `Papers/arxiv_2603_21293/CrossingDecreaseParity.lean` — strip-parity geometry in `ZMod 2`,
  finite-graph simple dual cycle extraction, and generic slope selection
- `Papers/arxiv_2603_21293/CrossingDecrease.lean` — Theorem 4 (Hanke–Ottmann–Schuierer), `O(n²)`
  greedy flip-path termination, and flip-graph connectedness
- `Papers/arxiv_2603_21293/CyclePacking.lean` — cycle packings, Theorem 2, and the exact-solver
  optimality certificate
- `Papers/arxiv_2603_21293/SatEncoding.lean` — Path SAT, variable elimination, Theorem 1 SAT
  pruning, and Solution SAT encodings over `Cslib.Logic.PL.CNF`
- `Papers/arxiv_2603_21293/SatPruning.lean` — Happy Edges SAT pruning reductions and exact
  soundness/completeness theorems
- `Papers/arxiv_2603_21293/Witnesses.lean` — concrete non-degenerate intended-domain witnesses in
  `ℝ²` and over `CrossingSym`
