# On a Conjecture of D. B. Shapiro (`arXiv:2606.10391`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Zhu, *On a Conjecture of D. B. Shapiro* (`arXiv:2606.10391`), proving D. B. Shapiro's conjecture (2000) that no `[10, 10, 16]_ℤ` composition formula of quadratic forms arises as a restriction of any Hurwitz–Radon formula.

## Formalization Notes

The notes below record two minor typographical discrepancies observed in the compiled TeX source `On_a_Conjecture_of_Shapiro.tex` (`arXiv:2606.10391`), together with their Lean 4 verifications in `Papers/arxiv_2606_10391/Errata.lean`. Neither affects the hypotheses or conclusions of Lemma 1, Lemma 2, Theorem 1, Corollary 1, or Section 5.

### 1. Hurwitz–Radon Formula Exponent (`8a + 2b` vs `8a + 2^b`, Section 2, line 124)

- **Compiled source (`arXiv:2606.10391`, `On_a_Conjecture_of_Shapiro.tex`, lines 122–124)**:
  > *"A classical result of Hurwitz and Radon states that an $[r, n, n]_{\mathbb{R}}$ formula exists if and only if $r \leq \rho(n)$, where $\rho(n)$ is the Hurwitz$-$Radon function defined as follows: if $n = 2^{4a+b} n_0$ where $n_0$ is odd and $0 \leq b \leq 3$, then $\rho(n) = 8a + 2b$."*
- **Note**: The final term prints $2b$ instead of $2^b$. Writing $n = 2^{4a+b} n_0$ with $n_0$ odd and $0 \le b \le 3$:
  - At $n = 1$ ($a = 0$, $b = 0$, $n_0 = 1$), $8a + 2b = 0$, whereas $\rho(1) = 8 \cdot 0 + 2^0 = 1$ and the $1$-square identity $[1, 1, 1]_{\mathbb{R}}$ has $r = 1 > 0$.
  - At $n = 8$ ($a = 0$, $b = 3$, $n_0 = 1$), $8a + 2b = 6$, whereas $\rho(8) = 8 \cdot 0 + 2^3 = 8$ and Cayley–Dickson octonion multiplication gives an $[8, 8, 8]_{\mathbb{Z}}$ (hence $[8, 8, 8]_{\mathbb{R}}$) composition formula with $r = 8 > 6$.
- **Resolution & Lean declarations**:
  - Hurwitz–Radon dimensions are stated using the canonical upstream `TauCeti.radonHurwitz` function, and `Papers.arxiv_2606_10391.radonHurwitz_of_two_pow_mul_odd` (`Papers/arxiv_2606_10391/Defs.lean`) proves `TauCeti.radonHurwitz n = 8 * a + 2 ^ b` for every $n = 2^{4a+b} n_0$ with $n_0$ odd and $b \le 3$.
  - Compiling counterexamples to the unexponentiated expression at $n = 1$ and $n = 8$ are verified in `Papers.arxiv_2606_10391.radonHurwitz_literal_typo_ne_at_one`, `Papers.arxiv_2606_10391.existsRealComposition_one_exceeds_literal_typo`, `Papers.arxiv_2606_10391.radonHurwitz_literal_typo_ne_at_eight`, and `Papers.arxiv_2606_10391.existsRealComposition_eight_exceeds_literal_typo` (`Papers/arxiv_2606_10391/Errata.lean`).

### 2. Intermediate Signs in the Third Display Table (Section 4, Proof of Theorem 1, lines 313–320 & 326)

- **Compiled source (`arXiv:2606.10391`, `On_a_Conjecture_of_Shapiro.tex`, lines 301 & 309–326)**:
  After deducing in the second display table (line 301) that $z_4$ contains $-c x_{10} y_{11}$, lines 313–320 list the induced $y_{11}$-terms in $z_9, \dots, z_{16}$ as $+c x_3 y_{11}$, $-c x_4 y_{11}$, $-c x_1 y_{11}$, $+c x_2 y_{11}$, $-c x_7 y_{11}$, $-c x_8 y_{11}$, $+c x_5 y_{11}$, $+c x_6 y_{11}$, and line 326 compares $-c x_1 y_{11}$ in $z_{11}$ against $+c x_1 y_{11}$ from the first table.
- **Note**: Applying Lemma 2(2) (`c_{i,j} c_{i',j'} = -c_{i,j'} c_{i',j}`) to $-c x_{10} y_{11}$ in $z_4$ against the prefix terms of $z_4$ (`x_1 y_4 + x_2 y_3 - x_3 y_2 + x_4 y_1 + x_5 y_8 - x_6 y_7 + x_7 y_6 - x_8 y_5`) and the $x_{10}$-terms of $z_9, \dots, z_{16}$ (`+x_{10} y_2, +x_{10} y_1, +x_{10} y_4, -x_{10} y_3, +x_{10} y_6, -x_{10} y_5, -x_{10} y_8, +x_{10} y_7`) produces the negated tuple
  $$(-c x_3 y_{11},\; +c x_4 y_{11},\; +c x_1 y_{11},\; -c x_2 y_{11},\; +c x_7 y_{11},\; +c x_8 y_{11},\; -c x_5 y_{11},\; -c x_6 y_{11})$$
  (matching what lines 313–320 would give if $+c x_{10} y_{11}$ had been substituted in place of $-c x_{10} y_{11}$, as noted in line 309's prose *"Now, $z_4$ has a term $x_{10} y_{11}$"*). Under the exact signs from $-c x_{10} y_{11}$, $z_9, z_{10}, z_{11}, z_{12}$ agree in sign with the first table (lines 282–285), while $z_{13}, z_{14}, z_{15}, z_{16}$ have the opposite signs to the first table (lines 286–289): in particular, $z_{14}$ has $-c x_8 y_{11}$ from $z_3$ (line 287) and $+c x_8 y_{11}$ from $z_4$, immediately forcing $c = 0$.
- **Resolution & Lean declarations**:
  - The proof of `Papers.arxiv_2606_10391.yiuBilin_not_isRestriction_of_square` (`Papers/arxiv_2606_10391/Main.lean`) deduces $+c x_1 y_{j_{\mathrm{ext}}}$ in $z_{11}$ and $-c x_8 y_{j_{\mathrm{ext}}}$ in $z_{14}$ from $z_3$, then $-c x_{10} y_{j_{\mathrm{ext}}}$ in $z_4$ from $z_{11}$, and finally $+c x_8 y_{j_{\mathrm{ext}}}$ in $z_{14}$ from $z_4$, concluding $c = 0$; Theorem 1 (`not_isRestriction_of_isIntComposition_ten_sixteen`) holds with zero hypothesis changes.
  - All eight exact Lemma 2(2) sign factors from $-c x_{10} y_{11}$ in $z_4$ are verified in `Papers.arxiv_2606_10391.third_table_corrected_signs_from_z4` (`Papers/arxiv_2606_10391/Errata.lean`).

## Source & Attribution

- **Title**: *On a Conjecture of D. B. Shapiro*
- **Author(s)**: Jun Zhu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2606.10391 (`arXiv:2606.10391v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, and Section 5 extensions in `Papers/arxiv_2606_10391/` live inside `namespace Papers.arxiv_2606_10391`, covering Yiu's signing-uniqueness step (`Papers.arxiv_2606_10391.yiuSign_unique`, showing that every consistent `±1` signing of `Matrix.yiuIntercalateMatrix` differs from `Matrix.yiuIntercalateSign` by row, column, and color sign flips), the prefix orthonormal coordinate reduction (`exists_formulaEquiv_restricts_prefix`), Lemma 1, Lemma 2 (1)–(3), Theorem 1 (`yiuBilin_not_isRestriction_of_square` for Yiu's explicit `[10, 10, 16]_ℤ` bilinear map and `not_isRestriction_of_isIntComposition_ten_sixteen` for arbitrary `[10, 10, 16]_ℤ` formulas via `PaperLib.LinearAlgebra.QuadraticForm.YiuCompositionUniqueness`), Corollary 1 (`not_isRestriction_hurwitzRadonFormula` and `not_isRestriction_hurwitzRadonIntFormula`), and the Section 5 submatrix and `[12, 12, 26]_ℤ` obstruction theorems, built on `Mathlib`, `TauCeti`, and `PaperLib.LinearAlgebra.QuadraticForm.IntercalateMatrix`.

Two minor typographical discrepancies in the source preprint (the unexponentiated expression `8a + 2b` vs `8a + 2^b` in Section 2, line 124, and flipped intermediate signs in the third display table of Section 4, lines 313–320) are documented with compiling counterexamples and corrected sign evaluations in `## Formalization Notes` and `Papers/arxiv_2606_10391/Errata.lean`.

## Module Overview

- `Papers/arxiv_2606_10391/Defs.lean`:
  - Real `[r, s, n]_ℝ` normed bilinear maps (`IsNormedBilinearMap`, `ExistsRealComposition`, `realCompositionMin`), orthogonal equivalence (`FormulaEquiv`), and integer `[r, s, n]_ℤ` composition formulas (`IsIntComposition`, `ExistsIntComposition`, `intCompositionMin`, `realCompositionMin_le_intCompositionMin`).
  - **Lemma 1** (`coeff_pm_one_and_unique_of_isIntComposition`): every monomial `x_i y_j` in an `[r, s, n]_ℤ` formula has coefficient `±1` and appears in a unique coordinate `z_k`.
  - Bidirectional equivalence (`existsIntComposition_iff_exists_consistentlySigned`) between `[r, s, n]_ℤ` composition formulas and consistently signed `r × s` intercalate matrices with at most `n` colors (`Matrix.IsIntercalate`, `Matrix.IsConsistentlySigned`, `Matrix.colorCount`), explicit `[4, 4, 4]_ℤ` quaternion evaluation (`quaternionIntercalate_eval`), and the `8a + 2^b` characterization of `TauCeti.radonHurwitz` (`radonHurwitz_of_two_pow_mul_odd`).
- `Papers/arxiv_2606_10391/Restriction.lean`:
  - Subspace restriction (`IsRestriction`) of normed bilinear maps, invariance under `FormulaEquiv`, Gram–Schmidt orthonormal basis extension (`exists_formulaEquiv_restricts_prefix`) placing `X, Y, Z` onto the standard coordinate prefixes, monomial coefficient extraction (`bilinCoeff`, `Appears`), and **Lemma 2 (1)–(3)** (`lemma2_one`, `lemma2_two`, `lemma2_three`).
- `Papers/arxiv_2606_10391/YiuMatrix.lean`:
  - Yiu's `[10, 10, 16]_ℤ` matrix and bilinear map (`yiuMatrix`, `yiuIntBilin`, `yiuBilin`), verbatim coordinate formulas for all 16 forms `z_1, …, z_{16}` (`yiuIntBilin_eval`), permutation/sign-flip orthogonal equivalences (`formulaEquiv_intBilinOfFinMatrix`), and uniqueness of consistent signings on `Matrix.yiuIntercalateMatrix` (`yiuSign_unique`, `formulaEquiv_yiuBilin_of_isConsistentlySigned`).
- `Papers/arxiv_2606_10391/YiuUniqueness.lean`:
  - Classification of `[10, 10, 16]_ℤ` composition formulas up to orthogonal equivalence (`formulaEquiv_yiuBilin_of_isIntComposition`) and `intCompositionMin 10 10 = 16` (`intCompositionMin_ten_ten`).
- `Papers/arxiv_2606_10391/Main.lean`:
  - **Theorem 1** (`yiuBilin_not_isRestriction_of_square`, `not_isRestriction_of_isIntComposition_ten_sixteen`): no `[10, 10, 16]_ℤ` composition formula is a restriction of any `[h, m, m]_ℝ` normed bilinear map.
  - **Corollary 1 / Shapiro's Conjecture** (`IsHurwitzRadonFormula`, `IsHurwitzRadonIntFormula`, `not_isRestriction_hurwitzRadonFormula`, `not_isRestriction_hurwitzRadonIntFormula`), together with non-degenerate `[ρ(4), 4, 4]_ℤ` / `[ρ(4), 4, 4]_ℝ` and `[ρ(32), 32, 32]_ℤ` / `[ρ(32), 32, 32]_ℝ` (`ρ(32) = 10`) witnesses (`exists_hurwitzRadonFormula_four`, `exists_hurwitzRadonFormula_thirtyTwo`).
  - **Section 5 results**: transitivity of `IsRestriction` (`IsRestriction.trans`), submatrix restriction (`isRestriction_intBilinOfFinMatrix_submatrix`), absence of `10 × 10` `≤ 16`-color submatrices in square `[h, m, m]_ℤ` and Hurwitz–Radon formulas (`not_exists_ten_sixteen_submatrix_of_isIntComposition_square`, `not_exists_ten_sixteen_submatrix_of_hurwitzRadon`), and Smith–Yiu's `[12, 12, 26]_ℤ` formula (`smithYiuTwelveTwentySixMatrix`, `isIntComposition_smithYiuTwelveTwentySix`, `not_isRestriction_smithYiuTwelveTwentySix`).
- `Papers/arxiv_2606_10391/Errata.lean`:
  - Compiling counterexamples and corrected sign evaluations accompanying `## Formalization Notes`.
- `Papers/arxiv_2606_10391.lean`:
  - Top-level umbrella export module.
