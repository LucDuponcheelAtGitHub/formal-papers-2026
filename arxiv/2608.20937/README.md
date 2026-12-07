# A negative exponent range for Audenaert's complementary McCarthy trace inequality (`arXiv:2608.20937v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Xing Li, Bin Zhou
- **E-print**: [https://arxiv.org/abs/2608.20937](https://arxiv.org/abs/2608.20937) (`arXiv:2608.20937v1`)
- **Namespace**: `Papers.arxiv_2608_20937`

All declarations compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covering every numbered theorem across Sections 1–6 (Theorem 1.1, Lemmas 2.1–2.4, Theorems 3.1 and 3.3, Theorem 4.1, Proposition 5.1, Proposition 6.1, and Equations (1.2)–(6.2) in `ak_complementary_mccarthy_arxiv.tex`).

## Source & Attribution

- **Title**: A negative exponent range for Audenaert's complementary McCarthy trace inequality
- **Author(s)**: Xing Li, Bin Zhou
- **Copyright**: Copyright (c) 2026 Xing Li, Bin Zhou (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2608.20937 (`arXiv:2608.20937v1`)
- **Source Paper License**: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source e-print; mathematical statements and proofs were translated and formalized in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2608_20937/Preliminaries.lean` — Section 2:
  - Kubo–Ando weighted and symmetric harmonic–geometric–arithmetic mean chains (`weightedHarmonicMean` aliasing `Matrix.weightedHarmonicMean`, `harmonicMean`, `weightedMeanChain`, `symmetricMeanChain`, Equations (2.1)–(2.2), `ak_complementary_mccarthy_arxiv.tex:143-149`).
  - Ando–Hiai exact product log-majorization (prefix-product inequalities and exact determinant/full-product equality) and Schatten trace bounds (`andoHiai_weighted_matrix_logMajorization`, `andoHiai_weighted_logMajorization`, `trace_weightedGeometricMean_rpow_le`, `trace_geometricMean_rpow_le`, Lemma 2.1 and Equations (2.3)–(2.5), `ak_complementary_mccarthy_arxiv.tex:154-167`).
  - Loewner order trace monotonicity and equality characterization (`re_trace_rpow_le_of_le`, `trace_rpow_le_of_le`, `eq_of_le_of_re_trace_rpow_eq`, `eq_of_le_of_trace_rpow_eq`, Lemma 2.2, `ak_complementary_mccarthy_arxiv.tex:185-191`).
  - Finite-dimensional Schatten Hölder inequalities in the full range `p, q, r > 0` (`schattenNorm_mul_le`, `schattenNorm_rpow_mul_rpow_le`, `schattenNorm_sqrt_mul_sqrt_le`, Lemma 2.3 and Equations (2.6)–(2.7), `ak_complementary_mccarthy_arxiv.tex:211-230`).
  - Audenaert's norm-compression inequalities for positive semidefinite `2 × 2` block matrices in both regimes `p ≥ 2` and `1 ≤ p ≤ 2` (`audenaert_norm_compression_two_le`, `audenaert_norm_compression_le_two`, Lemma 2.4 and Equation (2.8), `ak_complementary_mccarthy_arxiv.tex:277-289`).
- `Papers/arxiv_2608_20937/ParallelSumAndNegative.lean` — Sections 3 and 4:
  - Asymmetric parallel-sum power-trace inequality (`asymWeight`, `parallelSum_asym_trace_rpow_le`, `parallelSum_asym_trace_rpow_le_scalar`, Theorem 3.1 and Equation (3.1), `ak_complementary_mccarthy_arxiv.tex:302-310`).
  - Symmetric parallel-sum power-trace inequality and coefficient optimality (`parallelSum_trace_rpow_le`, `parallelSum_trace_rpow_le_scalar`, `parallelSum_trace_rpow_coeff_optimal`, Theorem 3.3 and Equation (3.5), `ak_complementary_mccarthy_arxiv.tex:379-388`).
  - Complementary McCarthy trace inequality for all negative exponents `q < 0` (`complementary_mccarthy_negative`, `complementary_mccarthy_negative_scalar`, Theorem 4.1 and Theorem 1.1(i), Equation (1.2), `ak_complementary_mccarthy_arxiv.tex:90-97, 408-416`).
- `Papers/arxiv_2608_20937/PositiveRangeAndMain.lean` — Section 1 and Section 5:
  - Positive exponent complementary McCarthy trace inequality for positive semidefinite matrices and `q ≥ 2` (`complementary_mccarthy_positive`, `complementary_mccarthy_positive_scalar`, Proposition 5.1 and Theorem 1.1(ii), Equation (1.3), `ak_complementary_mccarthy_arxiv.tex:90-97, 463-471`).
  - Combined main theorem packaging both `q < 0` and `q ≥ 2` (`complementary_mccarthy_main`, `complementary_mccarthy_main_scalar`, Theorem 1.1, `ak_complementary_mccarthy_arxiv.tex:90-97`), plus a non-commuting `2 × 2` positive-definite witness (`exists_noncommuting_posDef_fin_two`).
- `Papers/arxiv_2608_20937/EqualityAndSharpness.lean` — Section 6:
  - Equality characterization (`A = B`) in the negative exponent range (`complementary_mccarthy_negative_eq_iff`, `complementary_mccarthy_negative_eq_iff_scalar`, Proposition 6.1, `ak_complementary_mccarthy_arxiv.tex:523-532`).
  - Diagonal normalization and coefficient sharpness on both negative and positive sides (`complementary_mccarthy_diag_eq`, `complementary_mccarthy_negative_coeff_sharp`, `complementary_mccarthy_positive_coeff_sharp`, `ak_complementary_mccarthy_arxiv.tex:568-581`).
  - Scalar normalization, homogeneity, and fourth-order hyperbolic Taylor expansion (`scalarNormalization`, `scalarNormalization_homog`, `scalarNormalization_exp_eq`, `scalarNormalization_exp_isBigO`, `scalarNormalization_quadCoeff_neg_of_neg`, `scalarNormalization_quadCoeff_eq_zero_at_two`, `scalarNormalization_quadCoeff_pos_of_gt_two`, `scalarNormalization_quadCoeff_nonneg_of_two_le`, Equations (6.1)–(6.2), `ak_complementary_mccarthy_arxiv.tex:583-600`).
- Supporting reusable `PaperLib` modules:
  - `PaperLib/Analysis/Matrix/Heinz.lean`: Canonical weighted harmonic mean `Matrix.weightedHarmonicMean` and harmonic–geometric–arithmetic inequalities.
  - `PaperLib/Analysis/Matrix/ProductLogMajorization.lean`: Ando–Hiai product log-majorization, Schatten–Hölder power-trace bounds, Cordes' norm inequality, and Araki–Lieb–Thirring log-majorization under standard Lean axioms.
  - `PaperLib/Analysis/Matrix/BlockNormCompression.lean`: Audenaert's `2 × 2` positive semidefinite block Schatten norm-compression inequalities (`1 ≤ p ≤ 2` and `p ≥ 2`), power-trace corollaries, `p = 1` / `p = 2` endpoint identities, and indefiniteness sharpness witnesses, all proved under standard Lean axioms.

## Mathematical Scope & External Pillars

Every numbered definition, lemma, proposition, and theorem in `arXiv:2608.20937v1` (`ak_complementary_mccarthy_arxiv.tex`, Sections 1–6; Section 7 is a prose conclusion restating the main results) is formalized over general finite-dimensional matrices `Matrix n n 𝕜` (`[RCLike 𝕜] [Fintype n] [DecidableEq n]`), using continuous functional calculus matrix powers `CFC.rpow` and Schatten quasinorms `Matrix.schattenNorm`, all proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- The sharpness and optimality witness theorems (`parallelSum_trace_rpow_coeff_optimal` for Theorem 3.3 at `ak_complementary_mccarthy_arxiv.tex:387`, and `complementary_mccarthy_negative_coeff_sharp` / `complementary_mccarthy_positive_coeff_sharp` for Section 6 at `ak_complementary_mccarthy_arxiv.tex:581`) include `[Nonempty n]` so that the identity matrix has positive trace and yields a strict witness; all trace inequalities themselves hold for arbitrary finite `n`.
