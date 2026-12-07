# On minimal pattern-containing inversion sequences (`arXiv:2602.12130`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benjamin Testart, *On minimal pattern-containing inversion sequences* (`arXiv:2602.12130`, submitted 2026-02-27).

All theorems and definitions live inside `namespace Papers.arxiv_2602_12130` and are verified with zero `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Notes

- **Numbered results**: Every definition, claim, lemma, proposition, corollary, and theorem in Sections 1–6 (Kotsireas–Mansour–Yıldırım Claim 1 refutation, Propositions 3, 4, 8, 9, 10, Lemma 5, Corollary 6, Theorems 7, 11, 12) is formalized with faithful proofs on canonical Mathlib/PaperLib carriers (`List ℕ`, `Equiv.Perm.Subexceedant`, `Fin k ↪o Fin n`, `SimpleGraph (Fin n)` with `PaperLib.Combinatorics.LabeledTree.RootedForest`, `Polynomial ℚ`, `PowerSeries`, and real analytic power series for Poupard's EGF $\sqrt{2}\tan(x/\sqrt{2})$).
- **Worked examples, tables, and Section 7**:
  - Figures 1–3 (`Fig_mdd_reduction`, `Fig_coloured_prefix`, `Fig_inv_tree_bijection`), Table 1 (`table_coloured_inv` and OEIS A393524 sums), Table 3 (`table_polyBernoulli` and antidiagonal sums `card_invSeq_cayley_table`), and the explicit pattern examples (`10`, `021`, `0201`, `0312`, `1306524`, `01165342`, `013542` with exact cardinality 34) are all proved.
  - Table 2 (`table_ISBT`) catalogs the computer-generated inversion sequence basis types of all 633 patterns of length at most 5; this formalization proves the general infinite-family theorems covering all patterns with $\rho_1 = \mdd(\rho) \in \{0, 1, 2, 3, 4\}$ (`isbt_head_eq_mdd_zero` through `isbt_head_eq_mdd_four`) along with explicit computations for `10`, `021`, `0201`, and `0312` (the remaining computer-tabulated individual finite pattern rows of Table 2 are not individually enumerated).
  - Section 7's open-question remarks on restricted growth functions and ascent sequences are formalized in full, including the general $k^2 + 2k - 2$ decreasing-pattern ascent sequence construction for all $k \ge 3$ (`isMinimalAscentSeq_decAscentWitness`), the `3210` witness, and the `210`-minimal ascent sequences of lengths 11 and 13 (`minimalAscentSeq_210_len11`, `minimalAscentSeq_210_len13`); the unproved computational remark that no `210`-minimal ascent sequence has length 12 is not formalized.
- **Minor source discrepancies**: Three localized discrepancies in prose/remarks of `main.tex` (the length range written for `0312` on line 648, the universal length claim for minimal restricted growth functions on lines 845–850, and the missing $+1$ in the ascent sequence inequality on line 852) are formally disproved and repaired under standard Lean axioms; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2602_12130/Basic.lean) | Sections 1–2 (`main.tex` L64–191) | `IsInvSeq`, `invSeqEquivSubexceedant`, `IsCayleyPerm`, `ContainsPattern`, `claim1_counterexample`, `claim1_false`, `distCount`, `mdd`, `red`, `satPositions`, `fig_mdd_reduction_left_witness`, `fig_mdd_reduction_right_witness` |
| [`MinimalStructure.lean`](Papers/arxiv_2602_12130/MinimalStructure.lean) | Sections 2–3 (`main.tex` L193–303) | `IPSet`, `IsMinimalInvSeq`, `prop_minimal_characterization` (Prop. 3), `example_1306524_minimal`, `prop_sat_pattern` (Prop. 4), `lem_len_dist_mdd` (Lem. 5), `corol_length` (Cor. 6), `minimalInvSeq_10_iff`, `minimalInvSeq_0201_iff`, `card_minimalInvSeq_ge_factorial`, `exists_finite_invSeq_basis` (Thm. 7) |
| [`Optimality.lean`](Papers/arxiv_2602_12130/Optimality.lean) | Section 4 (`main.tex` L305–376) | `exists_minimalInvSeq_length_add_mdd`, `prop_tight_ub` (Prop. 8), `exists_minimalInvSeq_length_three_mul_sub_two`, `minimalInvSeq_021_iff`, `prop_min_max_length` (Prop. 9), `example_01165342_minimal`, `minimalInvSeq_013542_length_eq_8`, `card_minimalInvSeq_013542` |
| [`ColouredTree.lean`](Papers/arxiv_2602_12130/ColouredTree.lean) | Section 5.1 (`main.tex` L383–578, 622–628) | `ColouredInvSeq`, `IsIncreasingTree`, `IncreasingColouredTree`, `colouredInvSeqEquivTree`, `fig_inv_tree_bijection_witness`, `invSeqEquivIncreasingTree`, `colouredInvSeq_max_len_iff`, `increasingColouredTree_max_len_iff` |
| [`TreeGeneratingFunction.lean`](Papers/arxiv_2602_12130/TreeGeneratingFunction.lean) | Section 5.1 (`main.tex` L579–628) | `colouredTreeBivEGF`, `coloured_tree_egf_pde` (Thm. 11), `card_colouredInvSeq_eq_coeff_egf`, `table_coloured_inv`, `a393524_sums`, `poupardTreeEGF_ode`, `poupardTreeEGF_eq_maclaurin_sqrt_two_tan` |
| [`ColouredPrefix.lean`](Papers/arxiv_2602_12130/ColouredPrefix.lean) | Sections 5.1–5.2 (`main.tex` L392–490, 594, 630–759) | `minimalInvSeqEquivColouredInvSeq`, `prop_coloured_prefix` (Prop. 10), `card_minimalInvSeq_eq_coeff_egf`, `card_minimalInvSeq_total_eq_sum`, `fig_coloured_prefix_witness`, `isbt`, `isbt_eq_singleton_one_iff`, `isbt_head_eq_mdd_zero`–`_four`, `isbt_0312`, `isbt_0312_length_range_errata` |
| [`CayleyInvSeqEnum.lean`](Papers/arxiv_2602_12130/CayleyInvSeqEnum.lean) | Section 6 (`main.tex` L761–819) | `IPnk`, `Tnk`, `ipnkEquivTnk`, `card_invSeq_cayley_eq_sum_tnk`, `thm_poly_Bernoulli` (Thm. 12), `tnkDoublyEGF_eq_logOf_inv`, `card_tnk_eq_negPolyBernoulliC`, `card_tnk_symm`, `table_polyBernoulli`, `card_invSeq_cayley_table` |
| [`RgfMinimal.lean`](Papers/arxiv_2602_12130/RgfMinimal.lean) | Section 7 (`main.tex` L834–850) | `IsWilfEquiv`, `recValues`, `IsRGF`, `IsMinimalRGF`, `missingRecCount`, `isMinimalRGF_length_ge`, `isMinimalRGF_unique_occurrence`, `isMinimalRGF_iff_record_insertion_of_length_eq`, `isMinimalRGF_nonocc_record_of_length_eq`, `minimalRGF_00132_len7`, `minimalRGF_length_errata` |
| [`AscentMinimal.lean`](Papers/arxiv_2602_12130/AscentMinimal.lean) | Section 7 (`main.tex` L851–864) | `ascCount`, `IsLiteralPaperAscentSeq`, `literalPaperAscentSeq_errata`, `IsAscentSeq`, `IsMinimalAscentSeq`, `minimalAscentSeq_10_unique`, `card_ascentSeq_avoiding_10_eq_010`, `isMinimalAscentSeq_decAscentWitness`, `minimalAscentSeq_3210_witness`, `minimalAscentSeq_210_len11`, `minimalAscentSeq_210_len13` |

## Source & Attribution

- **Title**: *On minimal pattern-containing inversion sequences*
- **Author(s)**: Benjamin Testart
- **Copyright**: Copyright © 2026 Benjamin Testart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.12130 (`arXiv:2602.12130v2`, submitted 2026-02-27); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Recorded against `main.tex` (Benjamin Testart, *On minimal pattern-containing inversion sequences*, `arXiv:2602.12130`, submitted 2026-02-27).

All main numbered results in Sections 1–6 (Propositions 3, 4, 8, 9, 10; Lemma 5; Corollary 6; Theorems 7, 11, 12) hold as stated. Three localized discrepancies were identified in prose examples and Section 7 remarks; each is formally disproved and repaired under standard Lean axioms.

### 1. Length range in the `ISBT(0312)` example (`main.tex:648`, Section 5.2)

- **Source text**: "For instance, if $\rho = 0312$, we have $|\rho| = 4$ and $\mdd(\rho) = 2$, so the length of every $\rho$-minimal inversion sequence is between 4 and 6; there are 6 of length 4, 5 of length 5, and none of length 6, so $\ISBT(0312) = (6,5,0)$."
- **Discrepancy**: For $\rho = 0312$, $|\rho| = 4$ and $\mdd(\rho) = 2$, so Corollary 6 places the length of every $\rho$-minimal inversion sequence in $[|\rho| + \mdd(\rho), |\rho| + 2\,\mdd(\rho)] = [6, 8]$, not $[4, 6]$. No `0312`-minimal inversion sequence has length 4 or 5.
- **Formalization**:
  - Disproof and exact counts: `Papers.arxiv_2602_12130.isbt_0312_length_range_errata` in [`ColouredPrefix.lean`](Papers/arxiv_2602_12130/ColouredPrefix.lean) proves that every `[0, 3, 1, 2]`-minimal inversion sequence has length in `[6, 8]`, with 0 of length 4, 0 of length 5, 6 of length 6, 5 of length 7, and 0 of length 8.
  - The stated basis type itself is verified in `Papers.arxiv_2602_12130.isbt_0312` (`isbt [0, 3, 1, 2] = [6, 5, 0]`).

### 2. Universal length and record-insertion claim for minimal RGFs (`main.tex:845–850`, Section 7)

- **Source text**: "We claim that the $\rho$-minimal RGFs are precisely the sequences obtained by inserting one occurrence of each value of $[0,\max(\rho)] \backslash \REC(\rho)$ in $\rho$, in positions such that the resulting sequence is a RGF ... In particular, $\rho$-minimal RGFs always have length $|\rho| + m$, they contain a single occurrence of $\rho$, and they have a much simpler structure than $\rho$-minimal inversion sequences." (Here $m := |[0,\max(\rho)] \setminus \REC(\rho)|$.)
- **Discrepancy**: The lower bound $|\sigma| \ge |\rho| + m$ holds for every $\rho$-minimal RGF, and at minimum length $|\sigma| = |\rho| + m$ the sequence indeed arises by inserting one occurrence of each missing record value. However, $\rho$-minimal RGFs need not all have length $|\rho| + m$: for $\rho = 00132$ ($|\rho| = 5$, $\REC(\rho) = \{0, 1, 3\}$, $m = 1$), the sequence $\sigma = 0102132$ is a $\rho$-minimal RGF of length $7 > 6 = |\rho| + m$ (deleting any single entry and reducing either destroys the RGF property or removes all occurrences of $00132$).
- **Formalization**:
  - Counterexample and refutation: `Papers.arxiv_2602_12130.minimalRGF_00132_len7` and `Papers.arxiv_2602_12130.minimalRGF_length_errata` in [`RgfMinimal.lean`](Papers/arxiv_2602_12130/RgfMinimal.lean).
  - Valid parts proved under sharp hypotheses: `Papers.arxiv_2602_12130.isMinimalRGF_length_ge` ($|\sigma| \ge |\rho| + m$), `Papers.arxiv_2602_12130.isMinimalRGF_unique_occurrence`, `Papers.arxiv_2602_12130.isMinimalRGF_iff_record_insertion_of_length_eq`, and `Papers.arxiv_2602_12130.isMinimalRGF_nonocc_record_of_length_eq` (record-insertion characterization when $|\sigma| = |\rho| + m$).

### 3. Missing $+1$ in the ascent-sequence definition (`main.tex:852`, Section 7)

- **Source text**: "An *ascent sequence* [Bousquet-Mélou et al., 2010] is a nonnegative integer sequence $\sigma$ such that $\sigma_i \leq \asc((\sigma_j)_{j < i})$ for all $i$."
- **Discrepancy**: In the standard definition of Bousquet-Mélou, Claesson, Dukes, and Kitaev (2010), an ascent sequence satisfies $\sigma_1 = 0$ and $\sigma_i \le 1 + \asc((\sigma_j)_{j < i})$ for all $i \ge 2$. Omitting the $+1$ forces $\sigma_i = 0$ for every $i$ by strong induction (so even $01$, $010$, and the `3210` witness on line 861 fail to be ascent sequences, contradicting lines 852, 856, and 861).
- **Formalization**:
  - Refutation of the literal condition: `Papers.arxiv_2602_12130.isLiteralPaperAscentSeq_iff_all_zero` and `Papers.arxiv_2602_12130.literalPaperAscentSeq_errata` in [`AscentMinimal.lean`](Papers/arxiv_2602_12130/AscentMinimal.lean).
  - Repaired standard definition (`Papers.arxiv_2602_12130.IsAscentSeq`) and proofs of all Section 7 ascent-sequence claims (`IsRGF.isAscentSeq`, `IsAscentSeq.isInvSeq`, `minimalAscentSeq_10_unique`, `isMinimalAscentSeq_decAscentWitness`, `minimalAscentSeq_3210_witness`, `minimalAscentSeq_210_len11`, `minimalAscentSeq_210_len13`) live in [`AscentMinimal.lean`](Papers/arxiv_2602_12130/AscentMinimal.lean).
