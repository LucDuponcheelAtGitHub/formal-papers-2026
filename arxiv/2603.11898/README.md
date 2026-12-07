# On Strictly Output Sensitive Color Frequency Reporting (`arXiv:2603.11898`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Erwin Glazenburg and Frank Staals,
*"On strictly output sensitive color frequency reporting"* (`arXiv:2603.11898`,
DOI `10.46298/dmtcs.17715`). Every compiled definition, lemma, proposition, remark, theorem, and
corollary of Sections 2–6—including Chazelle's uncolored arithmetic lower bound
(`lem:chazellesLemma`) and 3D shallow cuttings—is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *On strictly output sensitive color frequency reporting*
- **Author(s)**: Erwin Glazenburg, Frank Staals
- **Copyright**: \Copyright{Erwin Glazenburg and Frank Staals}
- **Source**: https://arxiv.org/abs/2603.11898 (`arXiv:2603.11898`); DOI: https://doi.org/10.46298/dmtcs.17715
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Mapping

All declarations live under `namespace Papers.arxiv_2603_11898` across the concrete leaf modules
under `Papers/arxiv_2603_11898/`. Weighted/general-order generalizations accompany the unweighted
`ℝ^d` statements where applicable.

| Paper claim (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2603_11898.*`) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:1d_dominance_fc`, `main.tex:341-346`) | `lemma_1d_dominance_fc`, `lemma_1d_dominance_fc_weighted` | `HiveGraph.lean` |
| Lemma 2 (`lem:2d_dominance`, `main.tex:367-373`) | `lemma_2d_dominance`, `lemma_2d_dominance_weighted` | `TwoDimDominance.lean` |
| Theorem 1 (`thm:tradeoff_dominance_data_structure`, `main.tex:457-465`) | `thm_tradeoff_dominance_data_structure`, `thm_tradeoff_dominance_data_structure_weighted` | `TradeoffStructure.lean` |
| Lemma 3 (`lem:data_structureIncreaseNumberOfSides`, `main.tex:515-518`) | `lemma_increase_number_of_sides` | `BoxLift.lean` |
| Remark 1 (inclusion/exclusion, `main.tex:550-552`) | `remark_inclusion_exclusion_not_output_sensitive_zero`, `remark_inclusion_exclusion_not_output_sensitive_one` | `BoxReduction.lean` |
| Theorem 2 (`col:tradeoff_datastructure_general_boxes`, `main.tex:557-563`) | `col_tradeoff_datastructure_general_boxes`, `col_tradeoff_datastructure_general_boxes_weighted` | `BoxReduction.lean` |
| Strictly output-sensitive `s = ⌈n^{ε/d}⌉` corollary (`main.tex:567-579`) | `corollary_strictly_output_sensitive_boxes` | `BoxReduction.lean` |
| Lemma 4 (`lem:chazellesLemma`, `main.tex:630-639`) | `lemma_chazellesLemma`, `lemma_chazellesLemma_universal` | `ChazelleLowerBound.lean` |
| Lemma 5 (monochromatic generators, `main.tex:653-658`) | `lemma_monochromatic_generators`, `generator_monochromatic_of_answer` | `ArithmeticLowerBound.lean` |
| Lemma 6 (`lem:probabilityHalfSuccesses`, `main.tex:679-685`) | `lemma_probabilityHalfSuccesses`, `lemma_probabilityHalfSuccesses_sum` | `ArithmeticLowerBound.lean` |
| Theorem 3 (`lem:lower_bound` & Jensen split, `main.tex:728-776`) | `lemma_lower_bound`, `lemma_lower_bound_universal`, `lemma_even_generator_split_optimal` | `ArithmeticLowerBound.lean` |
| Lemma 7 (`obs:shallow`, `main.tex:808-818`, repaired; see Formalization Notes) | `obs_shallow_counterexample_unrestricted`, `obs_shallow_counterexample_diagonal_closed`, `lemma_shallow_halfOpen` | `ShallowCuttings.lean` |
| Lemma 8 (`lem:prefix_queries`, `main.tex:849-858`) | `lemma_prefix_queries`, `lemma_prefix_queries_with_threshold` | `ShallowCuttings.lean` |
| Lemma 9 (`lem:shallow_data_structure`, `main.tex:883-892`) | `lemma_shallow_data_structure`, `lemma_shallow_tradeoff_eps` | `ShallowBootstrap.lean` |
| Corollary 1 (`col:shallow_datastruct_specific_case`, `main.tex:904-907`) | `col_shallow_datastruct_specific_case` | `ShallowBootstrap.lean` |
| Theorem 4 (`lem:dominanceOfflineSweep`, `main.tex:942-952`) | `lemma_dominanceOfflineSweep`, `lemma_dominanceOfflineSweep_weighted` | `OfflineSweep.lean` |
| Theorem 5 (2D 3-sided offline theorem, `main.tex:990-992`) | `thm_offline_three_sided_2d`, `thm_offline_three_sided_2d_weighted` | `OfflineThreeSided.lean` |

Concrete non-degenerate non-vacuity witnesses instantiating the headline theorems across
Sections 3–6 on multi-color datasets (`n = 8` and `n = 16`, `φ = 3`, `d ∈ {1, 2, 3}`, `s = 2`,
faithful semigroup `(ℕ, +)`, strictly positive output complexities) are provided in
`Papers/arxiv_2603_11898/Witnesses.lean`.

## Module Structure & Upstream Reuse

The formalization builds on `Mathlib` (orders, lists/arrays/finsets, real analysis, Lebesgue and
product measures, binomial distributions, convexity/Jensen) and `Cslib` / `CslibFrontier`
(`Cslib.DataStructure.AVLTree` and `CslibFrontier.DataStructure.AVLTree.Basic.fib_height_le_numNodes_add_one`,
used in `Defs.lean` to back `BalancedBST` with verified logarithmic height).

- **Section 2–3 (Online dominance & box data structures)**: `Defs.lean`, `Bozanis.lean`,
  `WallTree.lean`, `HiveGraphCore.lean`, `HiveGraph.lean`, `FractionalCascading.lean`,
  `StripPartition.lean`, `TwoDimDominance.lean`, `TradeoffStructure.lean`, `BoxLift.lean`,
  `BoxReduction.lean`.
- **Section 4 (Arithmetic lower bound)**: `ArithmeticModel.lean`, `ChazelleShells.lean`,
  `ChazelleLowerBound.lean`, `ArithmeticLowerBound.lean`.
- **Section 5 (Shallow cuttings & 2D bootstrapping)**: `ShallowCuttingCore.lean`,
  `ShallowCutting3D.lean`, `ShallowLocatorSweep.lean`, `ShallowLocator.lean`, `ShallowCuttings.lean`,
  `ShallowBootstrapTree.lean`, `ShallowBootstrap.lean`.
- **Section 6 (Offline linear-space sweeping)**: `OfflinePathFC.lean`, `SweepSkeleton.lean`,
  `OfflineSweep2D.lean`, `OfflineSweep.lean`, `OfflineTwinSweep.lean`, `OfflineThreeSided.lean`.
- **Witnesses**: `Witnesses.lean`.

## Formalization Notes

- **Boundary condition in Lemma 7 (`obs:shallow`, `main.tex:808-818`, `arXiv:2603.11898`)**:
  In Section 5, Lemma 7 (`obs:shallow`) states that for the 3D Bozanis lifting $\tilde{P}$ of $t$
  1D point sets $P_1, \dots, P_t$ with $\varphi$ colors, every closed 3D quadrant
  $(-\infty, x] \times [y, \infty) \times (-\infty, i]$ contains at most $i \cdot \varphi$ points.
  As written, this literal statement does not hold in two edge cases, both witnessed on the
  concrete 3-point monochromatic dataset $P_0 = \{1, 2, 3\}$ ($t = 1, \varphi = 1$, lifted to
  $\{(1, 2, 1), (2, 3, 1), (3, \infty, 1)\}$):
  1. For unrestricted $x > y$ (e.g., $x = 3, y = 1, i = 1$), the quadrant
     $(-\infty, 3] \times [1, \infty) \times (-\infty, 1]$ contains all $3 > 1 = i \cdot \varphi$
     lifted points (`Papers.arxiv_2603_11898.obs_shallow_counterexample_unrestricted`).
  2. Even on the diagonal $x = y$ (e.g., $x = y = 2, i = 1$), the closed lower boundary $[2, \infty)$
     captures both $(1, 2, 1)$ and $(2, 3, 1)$, giving $2 > 1 = i \cdot \varphi$ points and summing
     their prefix weights to $1 + 2 = 3 \neq 2$
     (`Papers.arxiv_2603_11898.obs_shallow_counterexample_diagonal_closed`).

  Restricting to $x \le y$ and using the half-open boundary
  $(-\infty, x] \times (y, \infty) \times (-\infty, i]$ restores exact $i \cdot \varphi$-shallowness
  for every $x \le y$ (`Papers.arxiv_2603_11898.lemma_shallow_halfOpen`) as well as exact weight
  recovery on the diagonal $x = y$ (`encodePoint3D_le_encodeQuery3D_iff` via lexicographic
  coordinates `LiftCoord`). All downstream Section 5 results (`lemma_prefix_queries`,
  `lemma_shallow_data_structure`, `lemma_shallow_tradeoff_eps`, and
  `col_shallow_datastruct_specific_case`) are proved unconditionally using this half-open encoding.

- **3D oracle domain and black-box bounds in Lemma 8 (`lem:prefix_queries`, `main.tex:849-858`) and Lemma 9 (`lem:shallow_data_structure`, `main.tex:883-892`)**:
  To represent both the $+\infty$ sentinel on the last point of each monochromatic chain and the
  half-open boundary $(y, \infty)$ required by the repaired Lemma 7 as a standard 3D dominance
  query (`≤`), the black-box 3D weighted dominance oracle (`WeightedDom3DOracle`) is typed over the
  linear order `LiftCoord := Lex (YKey ℝ × Bool)` (`ShallowCuttings.lean`). For the concrete
  bootstrapping bounds (`lemma_shallow_tradeoff_eps` and `col_shallow_datastruct_specific_case` in
  `ShallowBootstrap.lean`), `WeightedDom3DOracle LiftCoord` is instantiated directly from the
  polymorphic 3D `DominanceDS 1` structure (`TradeoffStructure.lean`) for every `ε > 0` (using
  branching factor `max 2 ⌈m^{min ε 1 / 4}⌉₊`), so the resulting 2D structures accept bare
  `PointSet 2 φ ℝ ℕ` datasets and `DominanceQuery 2 ℝ` queries. The abstract oracle theorems
  (`lemma_prefix_queries`, `lemma_shallow_data_structure`) retain explicit `S(4r)` and `Q(4r)`
  conflict-list scaling terms (avoiding unstated doubling hypotheses on arbitrary monotone `S, Q`)
  and the `O(n log_s n)` strip-tree skeleton space term in `lemma_shallow_data_structure` (since
  an arbitrary monotone oracle space bound `S(sφ)` is not assumed to satisfy `S(sφ) ≥ Ω(sφ)`).

- **Asymptotic thresholds in Lemma 4 (`lem:chazellesLemma`, `main.tex:630-639`) and Theorem 3 (`lem:lower_bound`, `main.tex:728-739`)**:
  Both `lemma_chazellesLemma` and `lemma_lower_bound` (as well as their universal-over-`Γ`
  counterparts `lemma_chazellesLemma_universal` and `lemma_lower_bound_universal`) hold for all
  `ε > 0` without any measurability hypothesis on the storage-scheme family `Γ` or the query-cost
  event `E`. They make explicit the asymptotic point-count threshold `n₀ ≤ n` (respectively
  `n₀ ≤ n_c = n / φ`) and the generator-size regime `n ≤ m` (matching `main.tex:775` and ensuring
  `log(2m / n) ≥ log 2 > 0`).

- **Closed upper $y$-boundary in Theorem 5 (`main.tex:990-992`)**:
  `ThreeSidedQuery` (`Defs.lean`) models 3-sided queries as `[x₁, x₂] × (-∞, y]`, matching the
  closed box conventions of Section 2 (`main.tex:293-302`) and the proof at `main.tex:994`
  (`Q = [x_1, x_2] × -∞, y]`) rather than the open-parenthesis typo `(-∞, y)` in the statement at
  `main.tex:991`.
