# Chip-Firing on the Lattice of Nonnegative Integer Points (`arXiv:2601.09125v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Chip-Firing on the Lattice of Nonnegative Integer Points"* by
Ryota Inagaki, Tanya Khovanova, and Austin Luo (`arXiv:2601.09125v2`).

## Source & Attribution

- **Title**: "Chip-Firing on the Lattice of Nonnegative Integer Points"
- **Authors**: Ryota Inagaki, Tanya Khovanova, and Austin Luo
- **Source**: [arXiv:2601.09125](https://arxiv.org/abs/2601.09125) (`arXiv:2601.09125v2`, `5_Unlabeled_Chip_Firing_on_Grid.tex`)
- **Copyright**: Copyright (c) 2026 Ryota Inagaki, Tanya Khovanova, and Austin Luo.
- **Source License**: Licensed under Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties of any kind
  (Section 5 of CC BY 4.0).
- **Adaptation & Modifications**: Adapted (AI-generated Lean 4 formalization) from
  `arXiv:2601.09125v2`; mathematical definitions, statements, concrete examples, and proofs have been
  translated and formalized in Lean 4 for Formal Papers, and no endorsement by the original authors is
  implied.

## Mathematical Overview

Starting with $2^n$ indistinguishable chips at the origin $(0, 0)$ of the Hasse diagram of the
lattice $\mathbb{Z}_{\ge 0}^2$ (where each vertex $(x, y)$ has directed edges to $(x + 1, y)$ and
$(x, y + 1)$), firing any vertex with at least two chips sends one chip up and one chip right. By
global confluence for unlabeled chip-firing on locally out-finite directed graphs (`Theorem 2.1`,
with finite specialization `theorem_2_1_confluence_fintype`), a leftmost-vertex parity halving
descent (`Lemma 2.2`), and direct row-by-row confluence (`Lemma 2.3`), terminal configurations,
total move counts, and vertex firing counts are independent of firing order.

Organizing firings row by row (`x + y = i`) yields the intermediate firing configuration
$F_n(x, y)$, satisfying $F_n(0, 0) = 2^n$ and $F_n(x, y) = \lfloor F_n(x - 1, y) / 2 \rfloor +
\lfloor F_n(x, y - 1) / 2 \rfloor$ for $x + y \ge 1$. This formalization establishes:

1. Connection between the second raw moment $\mu_2'(n)$ of the terminal distance distribution
   $D_n(i)$ (`y - x = i`) and total firings $T(n)$: $\mu_2'(n) = 2 T(n)$ (`Proposition 3.1`).
2. Parity characterization of the stable configuration via odd entries of $F_n(x, y)$
   (`Proposition 4.1`), agreement on the last nonzero row (`Proposition 4.2`), reflection symmetry
   $F_n(x, y) = F_n(y, x)$ (`Proposition 4.3`), evenness of central entries $F_n(x, x)$ for
   $n \ge 1$ (`Proposition 4.4`), and absence of stable chips on $y = x$ for $n \ge 1$
   (`Corollary 4.5`).
3. Scaled Pascal's triangle formula $F_n(x, i - x) = 2^{n - i} \binom{i}{x}$ for rows
   $0 \le i \le n$ (`Theorem 5.1`) and row $n$ as the closest row to the root in the stable
   configuration (`Corollary 5.2`).
4. Row-monotonicity and contiguous symmetric row supports (`Theorem 6.1`), stepwise $\pm 1$
   row-length transitions between consecutive nonzero rows (`Theorem 6.2`), `[1, a]` ($4 \le a \le 7$)
   period-2 row-length invariance (`Proposition 6.3`), strict central decrease
   $F_n(x + 1, x + 1) \le F_n(x, x) - 2$ for $n \ge 1$ (`Proposition 6.4`), central-binomial
   row-count upper bounds (`Proposition 6.5`), and evenness of the number of nonzero rows for
   $n \ge 1$ (`Proposition 6.6`).
5. Minimal symmetric rows $R(j)$ with chip sum $S(j) = \lfloor (j + 1)^2 / 2 \rfloor$, forward
   propagation for $j \ge 2$ and zero-row termination after $R(1)$ (`Lemma 7.1`), backward
   propagation (`Proposition 7.2`), bottom-triangle decomposition into minimal rows ending at
   $R(1) = [1, 1]$, and the statement and small-$n$ verification ($1 \le n \le 9$) of
   `Conjecture 7.3`.
6. Difference table $F'_n(x, y) = F_n(x - 1, y) - F_n(x, y - 1)$, antisymmetry
   $F'_n(x, y) = -F'_n(y, x)$ (`Proposition 9.1`), nonincreasing row maximums (`Proposition 9.2`),
   three-term monotonicity preservation for $x_0 + y_0 \ge 0$ (`Lemma 9.3`), and left-half
   unimodality of every row of $F'_n$ (`Theorem 9.4`), together with all concrete examples
   (`Examples 1–10`) and `Remark`.

## Module Structure

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2601_09125.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2601_09125/Defs.lean` | Preliminaries, `Theorem 2.1` (confluence), `quadrantDigraph`, row/left-of order (`Example 1`), row-by-row dynamics, and `intermedConfig` |
| `Papers/arxiv_2601_09125/Stabilization.lean` | `Lemma 2.2` (termination), `Lemma 2.3` (lattice confluence), `stableConfig`, `totalFirings`, and `Example 2` |
| `Papers/arxiv_2601_09125/TotalFirings.lean` | Sections 3–5: `Proposition 3.1`, `Propositions 4.1–4.4`, `Corollary 4.5`, `Theorem 5.1`, `Corollary 5.2`, and `Examples 3–5` |
| `Papers/arxiv_2601_09125/MiddleSection.lean` | Section 6: `Theorems 6.1–6.2`, `Propositions 6.3–6.6`, fast trimmed row evaluation, and `Examples 6–7` |
| `Papers/arxiv_2601_09125/BottomTriangle.lean` | Section 7: `minimalRow`, `minimalRowSum`, `Lemma 7.1`, `Proposition 7.2`, bottom-triangle structure, and `Conjecture 7.3` |
| `Papers/arxiv_2601_09125/DifferenceTables.lean` | Sections 8–9: `diffTable`, `Propositions 9.1–9.2`, `Lemma 9.3`, `Theorem 9.4`, `Examples 8–10`, and `Remark` |

## Source-to-Lean Correspondence

| Paper Item | Source Location (`5_Unlabeled_Chip_Firing_on_Grid.tex`) | Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 2.1 | Section 2.1 (L136–138) | `Papers.arxiv_2601_09125.theorem_2_1_confluence`, `Papers.arxiv_2601_09125.theorem_2_1_confluence_fintype` |
| Directed quadrant lattice & row / left-of order | Section 2.2 (L144–152) | `Papers.arxiv_2601_09125.quadrantDigraph`, `Papers.arxiv_2601_09125.quadrantDigraph_adj_iff_covBy`, `Papers.arxiv_2601_09125.vertexRow`, `Papers.arxiv_2601_09125.IsLeftOf` |
| Example 1 (`\ref{fig:quadrantgraph}`) | Section 2.2 (L146–148) | `Papers.arxiv_2601_09125.example_1_left_of_and_row` |
| Example 2 | Section 2.2 (L154–170) | `Papers.arxiv_2601_09125.example_2_four_chips` |
| Lemma 2.2 | Section 2.2 (L173–175) | `Papers.arxiv_2601_09125.lemma_2_2_terminate`, `Papers.arxiv_2601_09125.exists_zero_chipsEnteringRow` |
| Lemma 2.3 | Section 2.2 (L184–191) | `Papers.arxiv_2601_09125.lemma_2_3_lattice_confluence`, `Papers.arxiv_2601_09125.quadrant_chip_firing_stabilizes`, `Papers.arxiv_2601_09125.stableConfig`, `Papers.arxiv_2601_09125.totalFirings` |
| Distance distribution $D_n(i)$ & second moment $\mu_2'(n)$ | Section 3 (L205–214) | `Papers.arxiv_2601_09125.distDistrib`, `Papers.arxiv_2601_09125.secondRawMoment`, `Papers.arxiv_2601_09125.distDistrib_symm_and_zero` |
| Example 3 | Section 3 (L207–211) | `Papers.arxiv_2601_09125.example_3_dist_distrib_four` |
| Proposition 3.1 | Section 3 (L216–219) | `Papers.arxiv_2601_09125.proposition_3_1_second_moment` |
| Example 4 | Section 3 (L227–230) | `Papers.arxiv_2601_09125.example_4_total_firings_four` |
| Intermediate firing configuration $F_n(x, y)$ & recurrence | Section 4.1 (L296–297) | `Papers.arxiv_2601_09125.intermedConfig`, `Papers.arxiv_2601_09125.intermedConfig_recurrence` |
| Example 5 | Section 4.1 (L299–319) | `Papers.arxiv_2601_09125.example_5_intermed_four` |
| Proposition 4.1 | Section 4.1 (L323–326) | `Papers.arxiv_2601_09125.proposition_4_1_stable_is_odd` |
| Proposition 4.2 | Section 4.1 (L332–334) | `Papers.arxiv_2601_09125.proposition_4_2_last_row` |
| Proposition 4.3 | Section 4.2 (L346–349) | `Papers.arxiv_2601_09125.proposition_4_3_symmetry` |
| Proposition 4.4 | Section 4.2 (L353–356) | `Papers.arxiv_2601_09125.proposition_4_4_even_centre` |
| Corollary 4.5 | Section 4.2 (L365–367) | `Papers.arxiv_2601_09125.corollary_4_5_no_chip_on_diagonal` |
| Theorem 5.1 | Section 5 (L395–398, L415) | `Papers.arxiv_2601_09125.theorem_5_1_pascal_triangle`, `Papers.arxiv_2601_09125.intermedConfig_pascal_xy` |
| Corollary 5.2 | Section 5 (L418–420) | `Papers.arxiv_2601_09125.corollary_5_2_closest_row` |
| Theorem 6.1 | Section 6.1 (L436–442) | `Papers.arxiv_2601_09125.theorem_6_1_increase_until_middle` |
| Row length, longest row, & nonzero row count | Section 6.2–6.3 (L469, L503, L548) | `Papers.arxiv_2601_09125.rowLength`, `Papers.arxiv_2601_09125.maxRowLength`, `Papers.arxiv_2601_09125.nonzeroRowCount` |
| Example 6 | Section 6.2 (L471–475) | `Papers.arxiv_2601_09125.example_6_row_lengths_nine` |
| Theorem 6.2 | Section 6.2 (L479–481) | `Papers.arxiv_2601_09125.theorem_6_2_row_length_step` |
| Proposition 6.3 | Section 6.2 (L494–497) | `Papers.arxiv_2601_09125.proposition_6_3_row_starts_one_a`, `Papers.arxiv_2601_09125.nonvacuity_prop_6_3` |
| Example 7 | Section 6.2 (L507–509) | `Papers.arxiv_2601_09125.example_7_max_row_length_ap` |
| Proposition 6.4 | Section 6.3 (L518–520) | `Papers.arxiv_2601_09125.proposition_6_4_center_decreasing` |
| Proposition 6.5 | Section 6.3 (L532–534) | `Papers.arxiv_2601_09125.proposition_6_5_finite_bound_on_rows`, `Papers.arxiv_2601_09125.stableConfig_row_bound_of_pos` |
| Proposition 6.6 | Section 6.3 (L556–558) | `Papers.arxiv_2601_09125.proposition_6_6_even_nonzero_rows` |
| Minimal rows $R(j)$ & chip sums $S(j)$ | Section 7 (L570–582) | `Papers.arxiv_2601_09125.minimalRow`, `Papers.arxiv_2601_09125.minimalRowSum`, `Papers.arxiv_2601_09125.minimalRow_sum_properties`, `Papers.arxiv_2601_09125.minimalRow_le_nonzeroRowEntries` |
| Lemma 7.1 | Section 7 (L584–586) | `Papers.arxiv_2601_09125.lemma_7_1_next_row` |
| Proposition 7.2 | Section 7 (L593–595) | `Papers.arxiv_2601_09125.proposition_7_2_prev_row`, `Papers.arxiv_2601_09125.nonvacuity_section_7` |
| Bottom triangle decomposition & Conjecture 7.3 | Section 7 (L577, L607, L611–613) | `Papers.arxiv_2601_09125.bottomTriangleRows`, `Papers.arxiv_2601_09125.bottomTriangle_consists_of_minimalRows`, `Papers.arxiv_2601_09125.BottomTriangleConjecture`, `Papers.arxiv_2601_09125.bottomTriangleConjecture_verified_small` |
| Difference table $F'_n(x, y)$ | Section 9 (L740–741, L748) | `Papers.arxiv_2601_09125.diffTable`, `Papers.arxiv_2601_09125.diffTableRowList`, `Papers.arxiv_2601_09125.diffOfRow`, `Papers.arxiv_2601_09125.diffTableRowList_succ_eq_diffOfRow`, `Papers.arxiv_2601_09125.exists_diffTable_active_eq_diffOfRow` |
| Example 8 | Section 9 (L742–747) | `Papers.arxiv_2601_09125.example_8_diff_table_origin_neighbors` |
| Example 9 | Section 9 (L750–778) | `Papers.arxiv_2601_09125.example_9_beginning_of_table` |
| Proposition 9.1 | Section 9 (L793–795) | `Papers.arxiv_2601_09125.proposition_9_1_diff_table_sym` |
| Proposition 9.2 | Section 9 (L799–801) | `Papers.arxiv_2601_09125.proposition_9_2_nonincreasing_max`, `Papers.arxiv_2601_09125.diffTable_le_max_parents`, `Papers.arxiv_2601_09125.exists_eq_diffRowMax` |
| Example 10 | Sections 8–9 (L626–725, L816–904) | `Papers.arxiv_2601_09125.example_10_three_rows_diffs` |
| Remark | Section 9 (L785–790, L906–914) | `Papers.arxiv_2601_09125.remark_9_not_strictly_unimodal` |
| Lemma 9.3 | Section 9 (L918–920) | `Papers.arxiv_2601_09125.lemma_9_3_second_deriv_monotonicity` |
| Theorem 9.4 | Section 9 (L932–934) | `Papers.arxiv_2601_09125.theorem_9_4_left_half_unimodal` |

## Formalization Notes

### Canonical Carriers and Open Conjecture 7.3

- **Unlabeled chip-firing and confluence**: `Papers.arxiv_2601_09125.theorem_2_1_confluence`,
  `Papers.arxiv_2601_09125.theorem_2_1_confluence_fintype`, and
  `Papers.arxiv_2601_09125.quadrantDigraph` build directly on the reusable directed-graph
  chip-firing definitions and confluence theorem in
  `PaperLib.Combinatorics.ChipFiring.DirectedConfluence` (`Digraph.unlabeledFire`,
  `Digraph.unlabeledFireSeq`, `Digraph.IsLegalUnlabeledFiringSeq`, `Digraph.unlabeledChipFiring_confluent`),
  with `Papers.arxiv_2601_09125.quadrantDigraph_adj_iff_covBy` certifying that `quadrantDigraph`
  is the exact covering relation (`⋖`) of the product poset `ℕ × ℕ`.
- **Intermediate configuration on $\mathbb{Z}^2$**: Following Section 4.1 (L296–297) and Section 9
  (L740–748), `Papers.arxiv_2601_09125.intermedConfig` is defined directly from the row-by-row
  chip-firing stages `cfgAfterRows` on $\mathbb{N}^2$ and extended by `0` whenever $x < 0$ or
  $y < 0$, so `Papers.arxiv_2601_09125.intermedConfig_recurrence` holds uniformly for all
  $(x, y) \in \mathbb{Z}^2$ with $x + y \ge 1$.
- **Open `Conjecture 7.3`**: `Conjecture 7.3` (L611–613) is an open conjecture of the source paper
  and is formalized as the `Prop` definition `Papers.arxiv_2601_09125.BottomTriangleConjecture`
  together with the machine-checked verification theorem
  `Papers.arxiv_2601_09125.bottomTriangleConjecture_verified_small` for $1 \le n \le 9$.

### Source Divergences

None. All boundary conditions and statements revised in `arXiv:2601.09125v2` (including `Theorem 2.1`,
`Corollary 4.5`, `Theorem 6.1`, `Theorem 6.2`, `Proposition 6.4`, `Proposition 6.5`, `Lemma 7.1`,
`Proposition 7.2`, `Proposition 9.2`, and `Lemma 9.3`) are formalized faithfully as stated.
