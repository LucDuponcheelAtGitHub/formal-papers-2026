# On Multi-label radio Labelings of Graphs (`arXiv:2610.25863v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Olivier Togni, *On Multi-label radio Labelings of Graphs*
(`arXiv:2610.25863v2`, compiled source `mlcol2.tex`), stated on
canonical `Mathlib` and `PaperLib` `SimpleGraph` carriers and verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

Formalization notes and statement observations recorded during the Lean 4 formalization of Olivier
Togni, *On Multi-label radio Labelings of Graphs* (`arXiv:2610.25863v2`, compiled source
`mlcol2.tex`), with machine-checked witnesses and adjusted formulations in
`namespace Papers.arxiv_2610_25863` under standard Lean axioms.

---

### 1. Figure 1 (`mlcol2.tex`, lines 51–71): Adjacent Vertices at Label Distance `1`

- **Compiled source (`arXiv:2610.25863v2`, `mlcol2.tex:51-71`)**: Figure 1 depicts the four-vertex paw
  graph with edges `v_0 v_1`, `v_1 v_2`, `v_2 v_3`, and `v_3 v_1` and label sets
  `v_0 ↦ {10, 14, 18}`, `v_1 ↦ {0, 3, 6}`, `v_2 ↦ {8, 12, 16}`, and `v_3 ↦ {1, 4, 7}`, captioned as
  *"A graph with `(3, 2)`-radio labeling of span 18."*
- **Observation**: For `k = 2`, adjacent vertices (`d(x, y) = 1`) must receive `(2 + 1 - 1) = 2`-separated
  label sets. Under the printed assignment, adjacent vertices `v_1` and `v_3` receive `0 ∈ {0, 3, 6}`
  and `1 ∈ {1, 4, 7}` (`|0 - 1| = 1 < 2`), and adjacent vertices `v_2` and `v_3` receive
  `8 ∈ {8, 12, 16}` and `7 ∈ {1, 4, 7}` (`|8 - 7| = 1 < 2`).
- **Lean formalization (`Papers/arxiv_2610_25863/GeneralBounds.lean`)**:
  - `not_isMultiRadioLabeling_figureOneLabeling`: proves `¬ pawGraph.IsMultiRadioLabeling 3 2 figureOneLabeling`.
  - `pawValidLabeling`, `isMultiRadioLabeling_pawValidLabeling`, `radioSpan_pawValidLabeling`, and
    `pawGraph_valid_three_two_labeling`: exhibit the repaired `(3, 2)`-radio labeling
    `0 ↦ {9, 13, 17}`, `1 ↦ {0, 3, 6}`, `2 ↦ {8, 12, 16}`, `3 ↦ {10, 14, 18}` of `pawGraph` with
    exact span `18` (and interleaved vertex label sets, illustrating the remark at `mlcol2.tex:47`).

---

### 2. Section 2 Corollary (`mlcol2.tex`, lines 106–108): Necessity of the Factor `m` on `λ_k(G)`

- **Compiled source (`arXiv:2610.25863v2`, `mlcol2.tex:106-108`)**: Immediately after Proposition
  `propGen` (`λ_k^m(G) ≤ λ_k^{m - p}(G) + λ_k^p(G) + k + 1`), the corollary in `v2` states that for
  any graph `G` and integers `k, m ≥ 1`,
  `λ_k^m(G) ≤ m λ_k(G) + (m - 1)(k + 1)` (incorporating the factor `m` on `λ_k(G)` that was omitted
  in the unmultiplied form `λ_k^m(G) ≤ λ_k(G) + (m - 1)(k + 1)`).
- **Observation**: Applying `λ_k^r(G) ≤ λ_k^{r - 1}(G) + λ_k^1(G) + k + 1` inductively `m - 1` times
  accumulates `m` copies of `λ_k^1(G) = λ_k(G)` rather than a single copy, giving
  `λ_k^m(G) ≤ m λ_k(G) + (m - 1)(k + 1)`. On `K_2` (`⊤ : SimpleGraph (Fin 2)`) with `k = 2` and
  `m = 2`, `λ_2(K_2) = 2` while Proposition 2.3 gives `λ_2^2(K_2) = 2(2 · 2 - 1) = 6`, exceeding
  `λ_2(K_2) + (2 - 1)(2 + 1) = 2 + 3 = 5`, confirming that the factor `m` is necessary.
- **Lean formalization (`Papers/arxiv_2610_25863/GeneralBounds.lean`)**:
  - `multiRadioNumber_le_mul_radioNumber_add`: proves the `v2` iterated bound
    `G.multiRadioNumber m k ≤ m * G.radioNumber k + (m - 1) * (k + 1)` for all `1 ≤ m`.
  - `not_multiRadioNumber_top_fin_two_le_radioNumber_add` and
    `not_forall_multiRadioNumber_le_radioNumber_add`: refute the unmultiplied inequality on
    `⊤ : SimpleGraph (Fin 2)` at `k = m = 2` (`6 > 5`).

---

### 3. Section 3 Corollary `c1` (`mlcol2.tex`, lines 211–213): Omitted Non-Emptiness (`B ≠ ⊥`) Hypothesis

- **Compiled source (`arXiv:2610.25863v2`, `mlcol2.tex:211-213`)**: Proposition `p1` (`mlcol2.tex:191-193`)
  explicitly assumes a "non-empty graph `G`" (standard graph-theoretic terminology for `E(G) ≠ ∅`,
  used at line 201 via `χ(G) ≥ 2`). Corollary `c1`, deduced from Proposition `p1` via `χ(B) = 2`
  (line 210), states *"For any bipartite graph $B$ and any $m \ge 1$, we have $\lambda_1^m(B) =
  2m - 1$"* without repeating the non-emptiness (`B ≠ ⊥`) hypothesis.
- **Observation**: An edgeless graph `B = ⊥` on at least one vertex is bipartite (`χ(B) = 1 ≤ 2`),
  yet distinct labels on the same vertex still require `2`-separation (`k + 1 = 2`), giving
  `λ_1^m(⊥) = 2(m - 1) = 2m - 2 ≠ 2m - 1`. On `Fin 2` at `m = 2`, `(⊥ : SimpleGraph (Fin 2))` is
  bipartite with `λ_1^2(⊥) = 2 ≠ 3`.
- **Lean formalization (`Papers/arxiv_2610_25863/KOne.lean`)**:
  - `bot_fin_two_bipartite_multiRadioNumber_one_ne`: proves `(⊥ : SimpleGraph (Fin 2)).IsBipartite`
    and `(⊥ : SimpleGraph (Fin 2)).multiRadioNumber 2 1 ≠ 2 * 2 - 1` (paired with
    `edgeless_multiRadioNumber_one_gt_mul_chromatic`).
  - `bipartite_multiRadioNumber_one`: proves `B.multiRadioNumber m 1 = 2 * m - 1` for every finite
    bipartite graph `B` with `B ≠ ⊥` and `1 ≤ m`.

---

### 4. Section 4 Proposition `pPinf` Proof (`mlcol2.tex`, lines 418–433): Endpoint Excess in `B_j`

- **Compiled source (`arXiv:2610.25863v2`, `mlcol2.tex:418-433`)**: In the proof by contradiction that
  `λ_2^m(P_n) ≥ 5m - 1` for sufficiently large `n` (assuming an `(m, 2)`-radio labeling `ℓ` of `P_n`
  with span `5m - 2`), each 5-color block `B_j = {5j - 1, 5j, 5j + 1, 5j + 2, 5j + 3}`
  (`1 ≤ j ≤ m - 1`) is analyzed via `n_t^j = |{v_i : |ℓ(v_i) ∩ B_j| = t}|`. Line 418 asserts that
  for every vertex receiving two colors from `B_j`, *"at least one neighboring vertex receives no
  color from $B_j$"*, concluding `n_2^j ≤ n_0^j` (line 420) and `∑_{i=0}^{n-1} |ℓ(v_i) ∩ B_j| ≤ n`
  (line 431).
- **Observation**: At an endpoint of `P_n`, a vertex has only one neighbor, and if it receives the
  pair `{5j - 1, 5j + 3}` while its sole neighbor receives `{5j + 1}`, that neighbor has `1` color
  from `B_j` rather than `0`. Even under the proof's span-`5m - 2` hypothesis, on `P_2` at `m = 2`
  (where `5m - 2 = 8` and `B_1 = {4, 5, 6, 7, 8}`), the valid `(2, 2)`-radio labeling
  `v_0 ↦ {0, 6}`, `v_1 ↦ {4, 8}` has exact span `8 = 5m - 2`, all labels in `{0, ..., 8}`,
  `n_2^1 = 1 > 0 = n_0^1`, and `∑_{i=0}^1 |ℓ(v_i) ∩ B_1| = 3 = n + 1`; similarly, on `P_4` at
  `m = 2`, `v_0 ↦ {4, 8}`, `v_1 ↦ {1, 6}`, `v_2 ↦ {9, 12}`, `v_3 ↦ {4, 7}` is a valid `(2, 2)`-radio
  labeling with `n_2^1 = 2 > 1 = n_0^1` and block sum `5 = n + 1`. For every interior vertex `i`
  with `i + 2 < n`, however, either `v_{i+1}` or `v_{i+2}` has `0` colors in `B_j`, so at most one
  right-boundary vertex (`i ≥ n - 2`) goes unmatched. Replacing `≤ n` by `≤ n + 1` adds only
  `m - 1` to the `O(1)` constant at line 454, leaving Proposition `pPinf` valid for all
  `n ≥ 7(m + 6)`.
- **Lean formalization (`Papers/arxiv_2610_25863/Paths.lean`)**:
  - `errata_path_two_span_eight_block_excess` and `errata_path_four_block_excess`: verify the `P_2`
    (exact span `8 = 5m - 2`) and `P_4` `(2, 2)`-radio labelings with `n_2^1 > n_0^1` and block sum
    `n + 1`.
  - `pathGraph_block_card_sum_le` and `pathGraph_block_j_card_sum_le`: prove the sharp repaired
    bound `∑ i : Fin n, (ℓ i ∩ B_j).card ≤ n + 1`.
  - `pathGraph_multiRadioNumber_two_ge` and `exists_pathGraph_multiRadioNumber_two_ge`: prove
    Proposition `pPinf` (`5 * m - 1 ≤ (pathGraph n).multiRadioNumber m 2` for `n ≥ 7 * (m + 6)`).

## Source & Attribution

- **Title**: *On Multi-label radio Labelings of Graphs*
- **Author(s)**: Olivier Togni
- **Copyright**: Copyright © 2026 Olivier Togni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.25863v2 (`arXiv:2610.25863v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

- **Axiom footprint**: Proved unconditionally under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`) across every definition, lemma, proposition, corollary, table,
  and remark in Sections 1–5 of `arXiv:2610.25863v2`.
- **Open conjectures**: The single-label path radio conjecture of Kchikech–Khennoufa–Togni (2007)
  and the two multi-label path and cycle conjectures proposed in Section 5 (`mlcol2.tex:575-587`)
  are defined as `Prop` predicates (`SimpleGraph.PathRadioConjecture`,
  `SimpleGraph.MultiLabelPathRadioConjecture`, and `SimpleGraph.MultiLabelCycleRadioConjecture` in
  `PaperLib.Combinatorics.SimpleGraph.RadioLabeling`), never as axioms; their unconditionally
  proved cases (`k ∈ {1, 2}` for paths, `1 ≤ k ≤ 5` upper bounds for paths, `k = 1` and `k = 2`
  with `2 ≤ m ≤ 4` for cycles, and `m = 1` specialization) are proved in
  `Papers/arxiv_2610_25863/Conjectures.lean`.
- **Canonical shared carriers**:
  - `SimpleGraph`, `SimpleGraph.edist`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`,
    `SimpleGraph.starGraph`, `SimpleGraph.cliqueNum`, `SimpleGraph.maxDegree`,
    `SimpleGraph.IsBipartite`, `SimpleGraph.Coloring`, `SimpleGraph.chromaticNumber` (`Mathlib`).
  - `SimpleGraph.fractionalChromaticNumber`, `SimpleGraph.kneserGraph`,
    `SimpleGraph.IsFoldColoring`, `SimpleGraph.foldChromaticNumber`
    (`PaperLib.Combinatorics.FractionalColoring.*`,
    `PaperLib.Combinatorics.SimpleGraph.{Kneser,FoldColoring}`).
  - `Nat.IsIntSeparated`, `Nat.IsFinsetSeparated`, `Nat.IsFinsetPairSeparated`,
    `SimpleGraph.IsMultiRadioLabeling`, `SimpleGraph.IsRadioLabeling`, `SimpleGraph.radioSpan`,
    `SimpleGraph.multiRadioNumber`, `SimpleGraph.radioNumber`
    (`PaperLib.Combinatorics.SimpleGraph.RadioLabeling`).

---

## Module Architecture & Source Correspondence

| Module | Source section (`mlcol2.tex`) | Main formalized results (`namespace Papers.arxiv_2610_25863`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2610_25863.lean` | Whole paper | Top-level re-export of all paper modules |
| `Papers/arxiv_2610_25863/GeneralBounds.lean` | Sec. 1 (Fig. 1) & Sec. 2 (`mlcol2.tex:51-186`) | `pawGraph`, `not_isMultiRadioLabeling_figureOneLabeling`, `pawGraph_valid_three_two_labeling`; `multiRadioNumber_le_add_of_lt` (Prop. `propGen`); `multiRadioNumber_le_mul_radioNumber_add` & `not_forall_multiRadioNumber_le_radioNumber_add` (Cor. 2.2 bound & necessity witness); `multiRadioNumber_top` (`K_n`) & `mul_cliqueNum_sub_one_le_multiRadioNumber` (`ω(G)`); `multiRadioNumber_starGraph` (Prop. `pK1n`) & `maxDegree_le_multiRadioNumber` (`Δ(G)`) |
| `Papers/arxiv_2610_25863/KOne.lean` | Sec. 3 (`mlcol2.tex:188-366`) | `multiRadioNumber_one_sandwich`, `foldChromaticNumber_sub_one_le_multiRadioNumber_one`, `multiRadioNumber_one_le_mul_chromaticNumber_sub_one` (Prop. `p1`); `petersen_fold_coloring_uses_all_two_subsets`, `petersen_multiRadioNumber_two_one`, `petersen_strict_gap` (Petersen remark); `bipartite_multiRadioNumber_one` (Cor. `c1`); `cycleGraph_multiRadioNumber_one`, `cycleGraph_multiRadioNumber_one_ceil` (Prop. `l1mcycle`); `tableT1m1_cycleGraph_eleven_three` & `tableT1m1_cycleGraph_seven_six` (Fig. `t1m1`) |
| `Papers/arxiv_2610_25863/Paths.lean` | Sec. 4 (`mlcol2.tex:370-476, 546-560`) | `pathGraph_edist_eq_natAbs`; `pathGraph_multiRadioNumber_two_le` (Prop. `pPn2`); `blockZero_seven_window_sum_le` (Table `tb2` 7-window bound `≤ 6`); `pathGraph_block_card_sum_le` (`≤ n + 1`), `errata_path_two_span_eight_block_excess`, `errata_path_four_block_excess`, `pathGraph_multiRadioNumber_two_ge`, `exists_pathGraph_multiRadioNumber_two_ge`, `pathGraph_multiRadioNumber_two_eq` (Prop. `pPinf`); `pathGraph_multiRadioNumber_three_le` (Prop. `pPn3`) |
| `Papers/arxiv_2610_25863/Cycles.lean` | Sec. 4 (`mlcol2.tex:479-542`) | `cycleGraph_block_card_sum_le`, `cycleGraph_blockZero_card_sum_le`, `cycleGraph_multiRadioNumber_two_ge` (`5m - 1 ≤ λ_2^m(C_n)` for `n ≥ 5`); `cycleGraph_mul_five_multiRadioNumber_two` (`λ_2^m(C_{5p}) = 5m - 1`); `isMultiRadioLabeling_tableTwoSeqFive`, `isMultiRadioLabeling_tableTwoSeqEight` (Table `tbm2`), `exists_eq_five_mul_add_eight_mul`, `cycleGraph_multiRadioNumber_two_le_five_mul` (`λ_2^m(C_n) ≤ 5m` for `2 ≤ m ≤ 4`, `n ≥ 28`) |
| `Papers/arxiv_2610_25863/Conjectures.lean` | Sec. 5 (`mlcol2.tex:566-588`) | `ceil_add_one_sq_div_two`, `multiLabelPathRadioConjecture_iff_ceil`, `multiLabelCycleRadioConjecture_iff_ceil`, `pathRadioConjecture_of_multiLabel`; `isMultiRadioLabeling_pathModularLabeling`, `pathGraph_multiRadioNumber_four_le` (`d = 5`), `isMultiRadioLabeling_pathModular_five_five` (`d = 5`), `isMultiRadioLabeling_pathModular_five_seven` (`d = 7`), `pathGraph_multiRadioNumber_five_le`; `pathGraph_multiRadioNumber_eventually_eq_of_le_two`, `pathGraph_multiRadioNumber_le_of_le_five`, `cycleGraph_multiRadioNumber_one_eventually_le`, `cycleGraph_multiRadioNumber_two_eventually_le` |

Companion reusable library modules added in `PaperLib/`:
- `PaperLib/Combinatorics/SimpleGraph/FoldColoring.lean`: `m`-fold graph colorings, `m`-fold
  chromatic number `χ_m(G)`, linear-programming lower bound `m χ_f(G) ≤ χ_m(G)`, and exact
  evaluations of `χ_f` and `χ_m` on complete, bipartite, cycle, and Petersen graphs.
- `PaperLib/Combinatorics/SimpleGraph/RadioLabeling.lean`: integer/finite-set separation
  predicates, `(m, k)`-radio labelings and `(m, k)`-radio numbers, single-label `k`-radio
  specialization, functoriality/monotonicity APIs, and canonical open conjecture `Prop` definitions.

---
