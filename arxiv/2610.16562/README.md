# The Davenport Constant of Low-Dimensional Boxes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Benjamin Girard, Alain Plagne
- **Source**: `arXiv:2610.16562v1` (*The Davenport constant of low-dimensional boxes*)
- **Umbrella module**: `Papers.arxiv_2610_16562` (`Papers/arxiv_2610_16562.lean`)

## Formalization Notes

### 1. Lemma 11 (`Davenport_low_dim_boxes.tex`, lines 752–788): Negative-Minor Branch on $\mathcal{C}'$

- **Compiled source location (`arXiv:2610.16562v1`)**: Section 3, `Davenport_low_dim_boxes.tex`,
  lines 489–496 (definition of $\mathcal{C}'$), lines 612–620 (selection of $M \in \mathcal{C}'$
  attaining $\max_{A \in \mathcal{C}'} \sum_{i=1}^3 |\det A_i|$), and lines 752–788 (Lemma 11).
- **Note**: Lines 489–496 define $\mathcal{C}'$ as the subset of $\mathcal{C}$
  ($2 \times 3$ matrices over $\llbracket -m, m \rrbracket$ with nonzero $2 \times 2$ minors and
  $\Delta(A) = \gcd(\det A_1, \det A_2, \det A_3) = 1$) having entry sign pattern
  $\binom{+ \ - \ +}{+ \ + \ -}$, and lines 612–620 fix an arbitrary matrix
  $M = \binom{x_1 \ y_1 \ z_1}{x_2 \ y_2 \ z_2} \in \mathcal{C}'$ attaining
  $\max_{A \in \mathcal{C}'} \sum_{i=1}^3 |\det A_i| = \mathsf{D}^{(3)}(\llbracket -m, m \rrbracket^2)$
  ($m \ge 3$). Lemma 11 states that $y_1 = z_2 = -m$. In the proof, lines 768–785 verify the case
  $\det A_1 = a_{2,3} a_{1,2} - a_{1,3} a_{2,2} \ge 0$, and line 787 remarks that the case
  $a_{2,3} a_{1,2} - a_{1,3} a_{2,2} \le 0$ proceeds in the same way. However, when
  $a_{2,3} a_{1,2} - a_{1,3} a_{2,2} < 0$, reversing the absolute value gives
  $m(a_{2,2} - a_{2,3} + a_{1,3} - a_{1,2}) + a_{1,3} a_{2,2} - a_{2,3} a_{1,2}$, which at
  $a_{1,3} = a_{2,2} = m$ equals $4m^2 - (m + a_{1,2})(m + a_{2,3})$. Consequently, for every
  integer $m \ge 3$, the matrix
  $$M_{\mathrm{cex}}(m) = \begin{pmatrix} m & -(m - 1) & m \\ m & m & -(m - q(m)) \end{pmatrix}$$
  belongs to $\mathcal{C}'$ (with minors $\det M_1 = -(q(m)(m - 1) + m)$,
  $\det M_2 = -(2m^2 - m q(m))$, $\det M_3 = 2m^2 - m$, and $\Delta(M_{\mathrm{cex}}(m)) = 1$) and
  attains the global maximum $\sum_{i=1}^3 |\det M_i| = 4m^2 - q(m)$, yet satisfies
  $y_1 = -(m - 1) \ne -m$ and $z_2 = -(m - q(m)) \ne -m$ (for $m = 3$,
  $M_{\mathrm{cex}}(3) = \binom{3 \ -2 \ 3}{3 \ \ 3 \ -1} \in \mathcal{C}'$ has minor sum $34$,
  with $y_1 = -2$ and $z_2 = -1$).
- **Counterexample in Lean**: `cexMatrix2x3`, `cexMatrix2x3_mem_and_minorAbsSum2x3`, and
  `cexMatrix2x3_three_counterexample` in `Papers/arxiv_2610_16562/PlanarMatrix.lean`.
- **Adjusted formulation and impact on main results**: Because any matrix $B \in \mathcal{C}'$ produced by
  Lemma 8 from a minimal zero-sum sequence has columns admitting a positive
  linear combination equal to $0$, its Cramer vector $(\det B_1, -\det B_2, \det B_3)$ has
  strictly uniform sign; since $\det B_3 > 0$ and $-\det B_2 > 0$ on $\mathcal{C}'$, this
  automatically forces $\det B_1 > 0$ (excluding $M_{\mathrm{cex}}(m)$, whose columns all satisfy
  $u_1 + u_2 > 0$). Under $0 < \det M_1$, the conclusion $y_1 = z_2 = -m$ holds sharply
  (`entries_eq_neg_of_maximizer_of_pos_det`), while over all of $\mathcal{C}'$ we establish the
  complete two-branch classification `maximizer_signPatternPrimMatrices2x3_dichotomy` and confirm
  $\max_{A \in \mathcal{C}'} \sum_{i=1}^3 |\det A_i| = 4m^2 - q(m)$
  (`sSup_minorAbsSum2x3_signPatternPrimMatrices2x3`). Theorem 1 — both the exact
  value $4m^2 - q(m)$ and the uniqueness of $S(m)$ up to square symmetries and reordering — holds
  unconditionally without modification (`supportDavenportConst_three_intSymmBox_two`,
  `isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff` in
  `Papers/arxiv_2610_16562/TwoDimBox.lean`).

## Source & Attribution

- **Title**: *The Davenport constant of low-dimensional boxes*
- **Author(s)**: Benjamin Girard, Alain Plagne
- **Copyright**: Copyright © 2026 Benjamin Girard, Alain Plagne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16562 (`arXiv:2610.16562`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Overview

This directory formalizes the definitions, lemmas, theorems, corollaries, and open conjecture of
`arXiv:2610.16562v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). No external axiomatized megatheorems are used: both the arithmetic bound
$q(m) \le 1 + 4 \log m$ (proved via elementary Chebyshev and primorial bounds) and the
three-dimensional discrete Euclidean ball upper bound for support-four minimal zero-sum sequences
(proved via $4 \times 4$ Hadamard determinant inequalities and Grinberg–Sevast'yanov / Steinitz
rank reduction) are established from first principles.

Conjecture 1 is formalized as the `Prop` predicates
`Box2DDavenportValueConjecture` and `Box2DDavenportConjecture`, paired with an unconditional proof
that `Box2DDavenportConjecture` holds if and only if every minimal zero-sum sequence of maximal
length over $\llbracket -m, m \rrbracket^2$ ($m \ge 2$) has support of size $3$. The exact
small-parameter evaluations $\mathsf{D}(\llbracket -1, 1 \rrbracket) = 2$,
$\mathsf{D}(\llbracket -m, m \rrbracket) = 2m - 1$ ($m \ge 2$),
$\mathsf{D}(\llbracket -1, 1 \rrbracket^2) = 4$, and
$\mathsf{D}^{(4)}(\llbracket -1, 1 \rrbracket^3) = 10$ are proved unconditionally; an auxiliary
prose remark noting computer-checked equality in Theorem 3 for $2 \le m \le 7$
(`Davenport_low_dim_boxes.tex`, line 233) is outside the numbered statements and is not formalized.

## Section-to-Module Mapping

| Paper section / item | Module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Zero-sum sequences, $\mathsf{D}(X)$, boxes, 1D intervals | `PaperLib.Combinatorics.ZeroSum.Basic`, `PaperLib.Combinatorics.ZeroSum.Steinitz` | `IsZeroSumSeq`, `IsMinimalZeroSumSeq`, `subsetDavenportConst`, `supportDavenportConst`, `Set.intSymmBox`, `Set.intAsymmBox`, `Set.intEuclideanBall`, `subsetDavenportConst_intSymmBox_one_one`, `subsetDavenportConst_intSymmBox_one` |
| Section 2 & Section 3: Smallest non-dividing prime $q(m)$, Lemma 6 | `Papers.arxiv_2610_16562.LeastNonDivPrime` | `leastNonDivPrime`, `leastNonDivPrime_le_one_add_four_mul_log`, `leastNonDivPrime_lt_self`, `leastNonDivPrime_isBigO_log`, `coprime_mul_two_mul_sub_one_leastNonDivPrime` |
| Section 3: Square symmetries, classes $\mathcal{C}$, $\mathcal{M}^{\ast}_{2,3}$, $\mathcal{C}'$, Lemmas 9–11 | `Papers.arxiv_2610_16562.PlanarMatrix` | `squareSymmetrySubgroup`, `IsSquareSymmetry`, `SeqEquivUpToSquareSymm`, `primMinorMatrices2x3`, `signPatternMatrices2x3`, `signPatternPrimMatrices2x3`, `AreAnalogous2x3`, `sSup_minorAbsSum2x3_signPatternPrimMatrices2x3`, `entry_zero_zero_eq_of_maximizer`, `entry_one_zero_eq_of_maximizer`, `cexMatrix2x3_mem_and_minorAbsSum2x3`, `entries_eq_neg_of_maximizer_of_pos_det`, `maximizer_signPatternPrimMatrices2x3_dichotomy` |
| Section 2 & Section 3: Sequence $S(m)$, Lemmas 7–8, Theorem 1, Corollary 2, Conjecture 1 | `Papers.arxiv_2610_16562.TwoDimBox` | `extremalSeq2D`, `isMinimalZeroSumSeq_extremalSeq2D`, `supportMatrix_mem_primMinorMatrices2x3_and_eq_minorAbsSum2x3`, `exists_analogous_mem_signPatternPrimMatrices2x3_of_maximal`, `supportDavenportConst_three_intSymmBox_two`, `isMinimalZeroSumSeq_intSymmBox_two_support_three_max_iff`, `four_mul_sq_sub_leastNonDivPrime_le_subsetDavenportConst`, `exists_isBigO_log_four_mul_sq_sub_le_subsetDavenportConst`, `Box2DDavenportConjecture`, `box2DDavenportConjecture_iff_forall_maximal_ncard_range_eq_three`, `subsetDavenportConst_intSymmBox_two_one` |
| Section 2 & Section 4: Sequences $T(m)$, Theorem 3, Corollary 4, Theorem 5, unit 3D box | `Papers.arxiv_2610_16562.ThreeDimBox` | `extremalSeq3D`, `isMinimalZeroSumSeq_extremalSeq3D`, `supportDavenportConst_four_intSymmBox_three_ge`, `subsetDavenportConst_intSymmBox_three_ge`, `eventually_one_sub_mul_sixteen_cube_le_subsetDavenportConst_three`, `supportDavenportConst_four_intEuclideanBall_three_le`, `supportDavenportConst_four_intSymmBox_three_le`, `supportDavenportConst_four_intSymmBox_three_isEquivalent`, `tendsto_supportDavenportConst_four_intSymmBox_three_div_cube`, `supportDavenportConst_four_intSymmBox_three_one` |
