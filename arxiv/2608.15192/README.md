# A Note on Frobenius Character Formula (`arXiv:2608.15192`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Appendix A (*First Few Power Symmetric Functions in terms of Schur basis*), Item 3 (`file.tex`, line 303)

- **Source location**: `arXiv:2608.15192`, Appendix A, *First Few Power Symmetric Functions in terms of Schur basis*, item 3 (`file.tex`, line 303).
- **Note**: Item 3 is printed as
  $$p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1)},$$
  omitting the third `1` in the subscript of $s_{(1,1,1)}$. In three variables $(x_1, x_2, x_3)$,
  $p_{(3)} = x_1^3 + x_2^3 + x_3^3$ is homogeneous of degree $3$ (and evaluates to $3$ at
  $(1, 1, 1)$), whereas $s_{(1,1)} = x_1 x_2 + x_1 x_3 + x_2 x_3$ has degree $2$ and evaluates
  to $3$ at $(1, 1, 1)$, yielding $s_{(3)}(1, 1, 1) - s_{(2,1)}(1, 1, 1) + s_{(1,1)}(1, 1, 1) =
  10 - 8 + 3 = 5 \neq 3$. Note that Appendix B, Table 7 (class $(3)$ in $S_3$, `file.tex`, line 382)
  states the correct expansion $s_{(3)} - s_{(2,1)} + s_{(1,1,1)}$.
- **Formalized counterexample**: `Papers.arxiv_2608_15192.psum3_three_line303_counterexample`
  in `Papers/arxiv_2608_15192/ExamplesAndTables.lean` proves
  `MvPolynomial.psum (Fin 3) ℤ 3 ≠ TauCeti.schurPoly (Fin 3) ℤ part3 - TauCeti.schurPoly (Fin 3) ℤ part21 + TauCeti.schurPoly (Fin 3) ℤ part11`.
- **Formalized statement**: `Papers.arxiv_2608_15192.psum3_three_schur_repaired` in
  `Papers/arxiv_2608_15192/ExamplesAndTables.lean` proves
  $$p_{(3)} = s_{(3)} - s_{(2,1)} + s_{(1,1,1)}.$$

### 2. Appendix B, Tables 5, 6, and 7 (classes $(1^3)$, $(1,2)$, and $(3)$ in $S_3$; `file.tex`, lines 346, 366–367, and 381)

- **Source location**: `arXiv:2608.15192`, Appendix B, Table 5 (class $(1^3)$,
  `file.tex`, line 346), Table 6 (class $(1,2)$, `file.tex`, lines 366–367), and Table 7
  (class $(3)$, `file.tex`, line 381).
- **Note**: In all three tables, the first summary line expands $p_{(l)} V(x_1, x_2, x_3)$
  with $+V(x_1, x_2, x_3)$ (lines 345, 365, and 380). The subsequent intermediate lines replace
  $V(x_1, x_2, x_3)$ by $D(x_1, x_2, x_3)$ without the $(-1)^{\binom{3}{2}} = -1$ sign from
  Eq. (14) ($D(x_1, x_2, x_3) = (x_1 - x_2)(x_1 - x_3)(x_2 - x_3) =
  -V(x_1, x_2, x_3)$), writing $p_{(1)} (s_{(2)} + s_{(1,1)}) D(x_1, x_2, x_3)$ in Table 5
  (line 346), $p_{(1)} p_{(2)} s_{\phi} D(x_1, x_2, x_3)$ and
  $p_{(1)} (s_{(2)} - s_{(1,1)}) D(x_1, x_2, x_3)$ in Table 6 (lines 366–367), and
  $p_{(3)} s_{\phi} D(x_1, x_2, x_3)$ in Table 7 (line 381). At $(x_1, x_2, x_3) = (0, 1, 2)$,
  $V(0, 1, 2) = 2$ while $D(0, 1, 2) = -2$, so the unsigned expressions evaluate to $-54$ vs $+54$
  in Table 5, $-30$ vs $+30$ in Table 6, and $-18$ vs $+18$ in Table 7.
- **Formalized counterexamples**: `Papers.arxiv_2608_15192.s3_table2_line346_counterexample`,
  `Papers.arxiv_2608_15192.s3_table3_line366_counterexample`, and
  `Papers.arxiv_2608_15192.s3_table4_line381_counterexample` in
  `Papers/arxiv_2608_15192/ExamplesAndTables.lean`.
- **Amended statements**: `Papers.arxiv_2608_15192.s3_table2_summary`,
  `Papers.arxiv_2608_15192.s3_table3_summary`, and
  `Papers.arxiv_2608_15192.s3_table4_summary` in `Papers/arxiv_2608_15192/ExamplesAndTables.lean`
  prove the exact identities $-p_{(1)} (s_{(2)} + s_{(1,1)}) D(x_1, x_2, x_3)$,
  $-p_{(1)} p_{(2)} s_{\emptyset} D(x_1, x_2, x_3) =
  -p_{(1)} (s_{(2)} - s_{(1,1)}) D(x_1, x_2, x_3)$, and $-p_{(3)} s_{\emptyset} D(x_1, x_2, x_3)$.

## Source & Attribution

- **Title**: *A Note on Frobenius Character Formula*
- **Author(s)**: Inayat R. Bhat
- **Copyright**: Copyright © 2026 Inayat R. Bhat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15192 (`arXiv:2608.15192v1`); arXiv math.RT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Inayat R. Bhat, *"A Note on Frobenius Character Formula"* (`arXiv:2608.15192`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` or custom axiom declarations.

All formalization declarations live in `namespace Papers.arxiv_2608_15192` and are exported through [`Papers/arxiv_2608_15192.lean`](Papers/arxiv_2608_15192/).

## Module Map

| Source Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (*Introduction*, Eqs. (1)–(18)) | [`Preliminaries.lean`](Papers/arxiv_2608_15192/Preliminaries.lean) | Cycle-frequency parameterization `CycleFreq`, bijection `cycleFreqEquivPartition` with `Nat.Partition n`, conjugate partition tail sums (`conjugate_rowLen_eq_sum_cycleFreq`), conjugacy class sizes (`card_perm_partition_mul_prod_cycleFreq`), hook-length dimension identity (`finrank_spechtModule_mul_prod_hookLength'`), multinomial power-sum expansion (`psum_pow_eq_sum_piAntidiag`), signed vs. standard Vandermonde sign identity (`signedVandermonde_eq_neg_one_pow_mul_vandermondePoly`), staircase alternant (`alternant_staircase_eq_neg_one_pow_mul_vandermondePoly`), Jacobi's bi-alternant formula (`schurPoly_mul_alternant_staircase`), and Frobenius's character formula with its inverse (`psumPart_eq_sum_spechtCharValue_smul_schurPoly'`, `factorial_smul_schurPoly_eq_sum_spechtCharValue`). |
| Section 2 (*Methedology*, Eqs. (19)–(31)) | [`WedgeFormula.lean`](Papers/arxiv_2608_15192/WedgeFormula.lean) | Single-row multinomial-derivative expansion (`psum_pow_sub_one_mul_monomial_eq_sum`), Jacobian determinant `n! V(x)` (`det_jacobianMatrix_eq`), two-block row ordering permutation (`blockRowPerm`), subgroup reduction formula (`prod_psum_pow_sub_one_mul_vandermondePoly_eq_sum_det`), main wedge-product Frobenius character formula (`prod_psum_pow_mul_vandermondePoly_eq_sum_det`, `psumPart_mul_vandermondePoly_eq_sum_det`), and rational-entry column scaling (`wedgeBlockMatrix_eval_eq_scaled_rational`). |
| Section 3 (*Computational Complexity*) | [`Complexity.lean`](Papers/arxiv_2608_15192/Complexity.lean) | Single-row weak-composition count `\binom{\nu_r + n - 1}{n - 1}` (`card_piAntidiag_univ_eq_choose`), nested-loop iteration count (`card_compFamily_eq_prod_choose`), and general `n^3` / Vandermonde `n^2` determinant operation counts (`generalDetStepCount_eq`, `vandermondeDetStepCount_eq`). |
| Section 2 ($S_2$ examples, Table 1) & Appendices A–B (Tables 2–7) | [`ExamplesAndTables.lean`](Papers/arxiv_2608_15192/ExamplesAndTables.lean) | Row-permutation sign example for `K = {2, 4, 6}` (`sign_blockRowPerm_even6`), all rows and totals of Table 1 (`s2_table1_row_2_0`–`s2_table1_total`), `S_2` Schur expansions and `S_1 ⊂ S_2` subgroup reductions (`s2_psum_one_sq_schur`, `s2_psum_two_schur`, `s2_subgroup_reduction_one_sq`, `s2_subgroup_reduction_two`), stability under `x_3 = 0` (`schur3_eval_zero_eq_schur2`), Appendix A 3-variable Schur polynomials (Table 2: `schur3_zero`–`schur3_one_one_one`), `S_2` and `S_3` irreducible character tables (Tables 3–4: `spechtCharValue_s2_table`, `spechtCharValue_s3_table`), Appendix B Tables 5–7 (`s3_table2_rows`–`s3_table4_summary`), and formalized counterexamples and repairs for the typographical discrepancies documented in `## Formalization Notes`. |
