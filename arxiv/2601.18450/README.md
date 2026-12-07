# Formalization of `arXiv:2601.18450v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Existence of Heavy Columns in Binary Matrices with Distinct Rows* by Jamolidin K. Abdurakhmanov (`arXiv:2601.18450v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope summary:** All nine definitions in Section 4, Algorithm $A_1$, Lemma 1 (Conjugate Rows Lemma), Theorem 1, the sequential-reduction Claim in Section 6, all valid base cases of Algorithm $A_2$, and the concrete observations in the Remark are formalized and proved under standard Lean axioms. **Theorem 2** (Section 6, `main.tex:330-332`) is **formally refuted** under all of its standing and local hypotheses (`Papers.arxiv_2601_18450.theorem_2_false`); see [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *On the existence of heavy columns in binary matrices with distinct rows*
- **Author(s)**: Jamolidin K. Abdurakhmanov
- **Copyright**: Copyright © 2026 Jamolidin K. Abdurakhmanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18450v1 (`arXiv:2601.18450v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Discrepancy in Theorem 2 (Section 6, `main.tex:330-332`, `arXiv:2601.18450v1`) and its proof (`main.tex:383-411`):**
   - The literal statement of Theorem 2 is formally disproved under standard Lean axioms by `Papers.arxiv_2601_18450.theorem_2_false`.
   - The base-case verifications in Section 6 (Base Case 1 for $n = 1$, Base Case 2 for $m = 1$ with no all-zero columns, Base Case 3 for $|M_k^0| = 1$ with $m \ge 2$), the top-level bound $|M_k^0| \ge 2$ when $M$ has no heavy column, and the sequential-reduction Claim (`main.tex:373-379`, showing that all entries of $S = M^{(n-1)}$ are $0$ and hence $A_2(S) = \mathrm{False}$) are all valid and proved in `Defs.lean` and `Algorithm2.lean`.
   - However, the propagation argument at `main.tex:383-411` does not account for Algorithm $A_2$'s early-return `True` branches firing inside recursive calls $A_2(M^{(i)})$ on intermediate submatrices $M^{(i)}$. Although the original matrix $M$ has no heavy column (so $|M_k^0| \ge 2$ at the top level), an intermediate submatrix $K \in S_k$ can—and indeed must, to pass lines 19--23—possess a heavy column, and can trigger either lines 0--1 ($|K| = 1$ with $> 1$ columns) or lines 13--15 ($|K_j^0| = 1$ for some column $j$). When either condition fires inside $A_2(K)$, the recursive call immediately returns `True` without exploring the remaining path toward $S$.
   - The minimal counterexample (`counterexampleMatrix`, $5 \times 4$, rows `1100`, `0110`, `0011`, `1001`, `0000`) satisfies $m = 5 \ge 1$, $n = 4 \ge 1$, distinct rows, distinct columns, and no all-zero columns, yet every column has $2$ ones and $3$ zeros (not heavy) while `algA2 counterexampleMatrix = true` (`Papers.arxiv_2601_18450.counterexample_theorem_2`, `Papers.arxiv_2601_18450.theorem_2_false`). This holds across all $24$ permutations of its $4$ columns (`Papers.arxiv_2601_18450.counterexample_theorem_2_all_col_perms`).
   - Additional diagnostics: `Papers.arxiv_2601_18450.counterexample_theorem_2_no_zero_row` shows that forbidding all-zero rows does not restore Theorem 2 (via the $5 \times 5$ cyclic matrix `11000`, `01100`, `00110`, `00011`, `10001`), and `theorem_2_no_line0_false` shows that omitting lines 0--2 (`m = 1 and n > 1`) while keeping the key condition in lines 13--15 (`|M_k^0| = 1`) still leaves Theorem 2 false (on the $5 \times 4$ matrix `0000`, `0101`, `0110`, `1001`, `1010`).
   - Joint satisfiability of Theorem 2's standing and local hypotheses on a non-degenerate matrix with a heavy column is verified in `Papers.arxiv_2601_18450.theorem_2_hypotheses_nonvacuity` (`positiveWitnessMatrix`, $4 \times 3$).
   - Downstream results not formalized (depend on Theorem 2): None — no subsequent theorem, lemma, proposition, or corollary environment in `main.tex` depends on Theorem 2. (The concrete observations in the Remark at `main.tex:416-423` are formalized independently in `Algorithm2.lean`.)

2. **Generalization in Theorem 1 (Section 5, `main.tex:225-227`):**
   - `Papers.arxiv_2601_18450.theorem_1` assumes `1 ≤ n`, distinct rows (`Function.Injective M`), and `algA1 M = true`, generalizing `m ≥ 1` to all `m : ℕ` because an empty `0 × n` matrix (`n ≥ 1`) trivially has `0` ones and `0` zeros in every column (so every column is heavy by Definition 1). All `m ≥ 1` instances follow immediately; joint non-vacuity for `m ≥ 2, n ≥ 2` is proved in `theorem_1_nonvacuity`.

## Module Structure and Source Correspondence

All declarations live in `namespace Papers.arxiv_2601_18450` using the canonical Mathlib matrix carrier `Matrix (Fin m) (Fin n) (Fin 2)` (with `0, 1 : Fin 2` for $\{0, 1\}$, `M t k` for row indexing, and `Function.Injective M` / `Function.Injective M.transpose` for distinct rows / columns).

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2601_18450.*`) | Module | Status |
| :--- | :--- | :--- | :--- |
| Definition 1 (`def:heavy`, L122--124) | `IsHeavyCol`, `HasHeavyCol`, `isHeavyCol_iff_ceil_div_two` | `Defs.lean` | Formalized |
| Definition 2 (`def:row`, L126--128) | Mathlib row indexing `M t k` | `Defs.lean` | Canonical carrier |
| Definition 3 (`def:rows`, L130--132) | Row dimension `m` / `colCount` / `SeqReductionState.rows` | `Defs.lean` | Formalized |
| Definition 4 (`def:Sk`, L134--141) | `filterRows`, `reduce`, `submatrixSetVal`, `submatrixSet` | `Defs.lean` | Formalized |
| Definition 5 (`def:conjugate`, L143--150) | `IsConjugateRow`, `isConjugateRow_iff_hammingDist` | `Defs.lean` | Formalized |
| Definition 6 (`def:unpaired`, L152--154) | `IsUnpairedRow` | `Defs.lean` | Formalized |
| Definition 7 (`def:reduction`, L156--163) | `reduce`, `reduce_injective` | `Defs.lean` | Formalized |
| Definition 8 (`def:seq_reduction`, L165--178) | `SeqReductionState`, `seqReductionStep`, `seqReductionResult`, `seqReductionResult_rows_pos` | `Defs.lean` | Formalized |
| Definition 9 (`def:consistent`, L180--186) | `consistentRows`, `seqReductionResult_spec` | `Defs.lean` | Formalized |
| Algorithm $A_1$ (L193--220) | `algA1`, `algA1_one_col_eq_true_iff`, `algA1_succ_succ_eq_true_iff` | `Algorithm1.lean` | Formalized |
| Lemma 1 (`lem:conjugate`, L244--259) | `conjugate_rows_lemma`, `isHeavyCol_of_forall_conjugate`, `exists_unpaired_row_of_not_hasHeavyCol` | `Algorithm1.lean` | Proved |
| Theorem 1 (`thm:main1`, L225--278) | `theorem_1`, `theorem_1_base_one_col`, `theorem_1_base_one_row`, `theorem_1_nonvacuity` | `Algorithm1.lean` | Proved (generalizes $m \ge 1$) |
| Algorithm $A_2$ (L285--327) | `algA2Loop`, `algA2` | `Algorithm2.lean` | Formalized |
| Section 6 Base Cases 1--3 & top-level bound (L337--351) | `algA2_one_col_eq_true_iff`, `hasHeavyCol_of_one_row_no_all_zero_col`, `isHeavyCol_of_colCount_zero_eq_one`, `two_le_colCount_zero_of_not_hasHeavyCol` | `Algorithm2.lean` | Proved |
| Claim (L373--379) & `A_2(S) = False` (L381) | `seqReductionResult_all_zero_of_unpaired`, `seqReductionResult_not_heavy_of_unpaired`, `algA2_seqReductionResult_eq_false_of_unpaired` | `Defs.lean`, `Algorithm2.lean` | Proved |
| Theorem 2 (`thm:main2`, L330--332) | `theorem_2_false`, `counterexample_theorem_2`, `counterexample_theorem_2_all_col_perms`, `counterexample_theorem_2_no_zero_row`, `theorem_2_no_line0_false`, `theorem_2_hypotheses_nonvacuity` | `Algorithm2.lean` | Formally refuted |
| Remark (L416--423) | `remark_one_row_all_zero_algA2_true`, `remark_conjugate_lemma_requires_distinct_rows` | `Algorithm2.lean` | Concrete observations proved |
