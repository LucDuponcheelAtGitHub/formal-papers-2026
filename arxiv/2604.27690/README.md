# Online Coloring for Graphs of Large Odd Girth (`arXiv:2604.27690`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hirotaka Yoneda and Masataka Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690v1`), proving that for every
$\varepsilon > 0$ there is an odd integer $g' \ge 3$ such that graphs with odd girth at least
$g'$ admit a deterministic online coloring algorithm using $O(n^{\varepsilon})$ colors, and that
graphs with odd girth $\Omega(n^c)$ ($0 < c < 1$) admit a deterministic online coloring algorithm
using $O(\log n)$ colors.

Every definition, lemma, proposition, algorithm, remark, theorem, corollary, and the open
conjecture in the paper (`arXiv:2604.27690v1`) is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, together
with concrete non-degenerate joint non-vacuity witnesses on odd cycle graphs (`cycleGraph m`).

## Source & Attribution

- **Title**: *Online Coloring for Graphs of Large Odd Girth*
- **Author(s)**: Hirotaka Yoneda, Masataka Yoneda
- **Copyright**: Copyright © 2026 Hirotaka Yoneda, Masataka Yoneda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27690 (`arXiv:2604.27690v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Foundations Reused

- `Mathlib.Combinatorics.SimpleGraph.Basic`, `Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex`,
  `Mathlib.Combinatorics.SimpleGraph.Girth`, `Mathlib.Combinatorics.SimpleGraph.CycleGraph`:
  canonical simple graphs, `SimpleGraph.Coloring`, `SimpleGraph.egirth`, `SimpleGraph.cycleGraph`.
- `PaperLib.Combinatorics.SimpleGraph.OddGirth`: canonical extended odd girth
  `SimpleGraph.eoddGirth`, `SimpleGraph.le_eoddGirth`, `SimpleGraph.Walk.eoddGirth_le_length_of_odd`,
  `SimpleGraph.IsContained.eoddGirth_le`, and `SimpleGraph.eoddGirth_bot` / `eoddGirth_top`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2604_27690` and are exported via
`Papers/arxiv_2604_27690.lean`:

- `Papers/arxiv_2604_27690/Defs.lean`: online graph coloring (`OnlineColoringAlg`, Definition 3),
  odd girth (`eoddGirth_eq_iInf_closedWalk`, `oddGirthGeReal`, Definition 4), even-distance and
  even-diameter (`evenDist`, `evenDiam`, Definition 5), First-Fit (`firstFitAlg`), graph classes
  (`GraphClass`, `oddGirthClass`), and `OddGirthColoringConjecture` (Conjecture 25).
- `Papers/arxiv_2604_27690/Preliminaries.lean`: First-Fit bound for large girth (`prop_girth_ff`,
  Proposition 2), unknown-`n` doubling reduction (`lem_n_is_known`, Lemma 6), and Kierstead's
  `O(n^(1/2))`-color algorithm for odd girth at least `7` (`kiersteadAlgKnown`, `thm_kierstead`,
  Theorem 7).
- `Papers/arxiv_2604_27690/GroupColoring.lean`: online group coloring (`ValidGroupInstance`,
  `OnlineGroupColoringAlg`, Definition 8) and the deterministic `Δ^2 + 2`-color algorithm
  (`groupColorAlg`, `thm_group_coloring_1`, Theorem 9).
- `Papers/arxiv_2604_27690/Subroutine.lean`: the `(r*, d*)`-subroutine (`SubroutineEvent`,
  `ValidSubroutineInput`, `SubroutineAlg`, Definition 10), generalized Part C (`subroutineDirectAlg`,
  `lem_general_c`, Lemma 22), and generalized Part A / Algorithm 1 (`partAReduceAlg`,
  `lem_general_a`, Lemma 20).
- `Papers/arxiv_2604_27690/PartBMerge.lean`: group-adjacency graph `H⁺` (`HPlus`), distance
  layers `distZero`, `distOne`, `distTwo`, walk lifting (`exists_walk_along_HPlus`), and
  generalized even-diameter bounds (`evenDiam_merged_X_le`, `evenDiam_merged_Y_le`).
- `Papers/arxiv_2604_27690/PartB.lean`: generalized Algorithm 2 (`partBRun`, `partBAlg`),
  Remark 13 (`partB_remark_alg_future`), generalized Lemma 14 (`partB_bases_evenDiam_le`),
  Lemma 15 (`partB_centers_dist_ge_three`), Lemma 16 (`partB_baseCount_le`), Lemma 17
  (`partB_inputs_valid`), and Lemma 21 (`lem_general_b`).
- `Papers/arxiv_2604_27690/SpecialCase.lean`: Section 4 specializations for odd girth at least
  `29` (`algMain04`, `lem_special_base_case`, `lem_special_part_b`, `lem_x2_diameter`,
  `lem_x2_dist3`, `lem_x2_size`, `lem_special_valid`, `lem_special_part_a`, and `thm_main_1`).
- `Papers/arxiv_2604_27690/Main.lean`: recurrence `diamRec` and `oddGirthBound`, multi-layer
  algorithm (`kLayerSub`, `kLayerOnlineColoringKnown`), Theorem 23 (`thm_generalize_2`,
  `thm_generalize_2_pos`, `thm_generalize_2_zero_counterexample`), Theorem 1 (`thm_generalize_1`),
  Corollary 24 (`cor_generalize_3_known`, `cor_generalize_3`), and concrete non-vacuity witnesses
  (`witness_oddGirthBound`, `witness_cycleGraph_five_egirth`, `witness_validGroupInstance`,
  `witness_validSubroutineInput`).

## Paper-to-Lean Correspondence

| Source item | Lean declaration(s) in `Papers.arxiv_2604_27690` |
| :--- | :--- |
| Theorem 1 (Section 1.3) | `thm_generalize_1` (`Main.lean`) |
| Proposition 2 (Section 1.4) | `prop_girth_ff_exact`, `prop_girth_ff` (`Preliminaries.lean`) |
| Definition 3 (Section 2.1) | `OnlineColoringAlg`, `OnlineColoringAlg.ValidOn`, `OnlineColoringAlg.numColors`, `OnlineColoringAlg.run_eq_of_prefix_eq` (`Defs.lean`) |
| Definition 4 (Section 2.1) | `SimpleGraph.eoddGirth`, `eoddGirth_eq_iInf_closedWalk`, `oddGirthGeReal` (`Defs.lean`) |
| Definition 5 (Section 2.1) | `evenDist`, `evenDiam` (`Defs.lean`) |
| Lemma 6 (Section 2.2) | `lem_n_is_known` (`Preliminaries.lean`) |
| Theorem 7 (Section 2.2) | `kiersteadAlgKnown`, `thm_kierstead_known`, `thm_kierstead` (`Preliminaries.lean`) |
| Definition 8 (Section 3) | `groupNeighborsAt`, `ValidGroupInstance`, `OnlineGroupColoringAlg` (`GroupColoring.lean`) |
| Theorem 9 (Section 3) | `groupColorAlg`, `groupColorAlg_valid`, `groupColorAlg_numColors_le`, `thm_group_coloring_1` (`GroupColoring.lean`) |
| Definition 10 (Section 4.2) | `SubroutineEvent`, `ValidSubroutineInput`, `SubroutineAlg` (`Subroutine.lean`) |
| Lemma 11 (Section 4.3) | `lem_special_base_case` (`SpecialCase.lean`) |
| Algorithm 1 (Section 4.3) | `partAReduceAlg`, `partAReduceAlg_spec` (`Subroutine.lean`) |
| Lemma 12 (Section 4.3) | `lem_special_part_b` (`SpecialCase.lean`) |
| Algorithm 2 (Section 4.4) | `partBAlg` (`PartB.lean`), `algMain04` (`SpecialCase.lean`) |
| Remark 13 (Section 4.4) | `partB_remark_alg_future` (`PartB.lean`) |
| Lemma 14 (Section 4.5) | `evenDiam_merged_X_le`, `evenDiam_merged_Y_le` (`PartBMerge.lean`), `partB_bases_evenDiam_le` (`PartB.lean`), `lem_x2_diameter` (`SpecialCase.lean`) |
| Lemma 15 (Section 4.5) | `partB_centers_dist_ge_three` (`PartB.lean`), `lem_x2_dist3` (`SpecialCase.lean`) |
| Lemma 16 (Section 4.5) | `partB_baseCount_le` (`PartB.lean`), `lem_x2_size` (`SpecialCase.lean`) |
| Lemma 17 (Section 4.5) | `partB_inputs_valid` (`PartB.lean`), `lem_special_valid` (`SpecialCase.lean`) |
| Lemma 18 (Section 4.5) | `lem_special_part_a` (`SpecialCase.lean`) |
| Theorem 19 (Section 4.5) | `thm_main_1` (`SpecialCase.lean`) |
| Lemma 20 (Section 5.1) | `lem_general_a` (`Subroutine.lean`) |
| Lemma 21 (Section 5.1) | `lem_general_b` (`PartB.lean`) |
| Lemma 22 (Section 5.1) | `lem_general_c` (`Subroutine.lean`) |
| Theorem 23 (Section 5.2) | `kLayerOnlineColoringKnown_spec`, `thm_generalize_2`, `thm_generalize_2_pos`, `thm_generalize_2_zero_counterexample` (`Main.lean`) |
| Corollary 24 (Section 5.3) | `cor_generalize_3_known`, `cor_generalize_3` (`Main.lean`) |
| Conjecture 25 (Section 6) | `OddGirthColoringConjecture` (`Defs.lean`) |

## Formalization Notes

1. **Boundary case $k = 0$ in Theorem 23 (Section 5.2, `arXiv:2604.27690v1`):**
   Theorem 23 is stated for all integers $k \ge 0$ with an asymptotic color bound of
   $O(k \cdot n^{2/(k+4)})$. Taken literally at $k = 0$, the product $C \cdot 0 \cdot n^{1/2}$ is
   identically $0$, whereas any proper coloring of a nonempty graph uses at least $1$ color.
   The paper's own proof yields $(38k + 3) n^{2/(k+4)}$ colors when $n$ is known (and at most
   $152(k + 1) n^{2/(k+4)}$ colors via the unknown-$n$ reduction), which matches the paper's
   Table 1 entry $O(n^{0.500})$ at $k = 0$ and the literal $O(k \cdot n^{2/(k+4)})$ bound for
   every $k \ge 1$.
   - Compiling witness (under standard Lean axioms):
     `Papers.arxiv_2604_27690.thm_generalize_2_zero_counterexample` shows that
     `⊥ : SimpleGraph (Fin 1)` satisfies odd girth $\ge \frac{11}{2} \cdot 5^0 + \frac{3}{2} = 7$
     and cannot be colored with $\le C \cdot 0 \cdot 1^{2/4}$ colors for any real $C$.
   - Uniform and positive-$k$ theorems: `Papers.arxiv_2604_27690.thm_generalize_2` proves the
     bound $152(k + 1) n^{2/(k+4)}$ for all $k \ge 0$, and
     `Papers.arxiv_2604_27690.thm_generalize_2_pos` proves the literal bound
     $164 k \cdot n^{2/(k+4)}$ for all $k \ge 1$.

2. **Closure properties in Lemma 6 (Section 2.2) and unknown-$n$ Corollary 24 (Section 5.3):**
   The standard doubling reduction in Lemma 6 runs the known-$n$ algorithm on the induced subgraph
   of each phase, padded with isolated vertices to the phase capacity; our formalization makes the
   hereditary (`GraphClass.IsHereditary`) and isolated-padding (`GraphClass.ClosedUnderIsolatedPad`)
   closure hypotheses explicit and verifies both for `oddGirthClass g`. For Corollary 24, where
   the odd-girth lower bound $\alpha n^c$ grows with $n$, we formalize both the known-$n$ bound
   (`cor_generalize_3_known`) and a full unknown-$n$ deterministic online algorithm
   (`cor_generalize_3`) using squaring phases $M_j = 2^{2^j}$ so that every vertex arriving in
   phase $j \ge j_0$ guarantees $n > M_j^{1/2}$ and hence odd girth $\ge \alpha M_j^{c/2}$,
   achieving $O(\log n)$ colors for all $n \ge 2$.
