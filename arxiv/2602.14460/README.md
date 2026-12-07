# Integral Numerical Radius and Operator Matrix Bounds (`arXiv:2602.14460`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Integral Numerical Radius and Operator Matrix Bounds* by Shiva Sheybani, Hamid Reza Moradi, and Mohammad Sababheh (`arXiv:2602.14460v1`, submitted 2026-02-16, updated 2026-02-17).

## Formalization Notes

Source evaluated: `w_Integral_Block.tex` (*Integral Numerical Radius and Operator Matrix Bounds* by Shiva Sheybani, Hamid Reza Moradi, and Mohammad Sababheh, `arXiv:2602.14460v1`, submitted `2026-02-16`, updated `2026-02-17`).

### 1. Sign Discrepancy in the Cartesian Lower Bound and Square-Zero Corollary

- **Location**: `w_Integral_Block.tex`, Section 1 (display at lines 121–125) and Section 2, Corollary 2.5 with its proof (lines 431–467), as well as Corollary 2.6 (lines 470–479).
- **Note**: In the proof of Corollary 2.5 (lines 441–452), Theorem 2.3 is applied to the pair $(S, iT)$ with $S = \Re A$ and $T = \Im A$. Taking the adjoint of the second term gives $(iT)^* = -i T^*$, so the lower-left entry of the associated $2 \times 2$ block operator is
  $$t S^* + (1 - t)(iT)^* = t S^* - i(1 - t) T^*,$$
  and not $t S^* + i(1 - t) T^*$ as printed in lines 123, 436, 445, 449, 457, 461, and 474.
- **Counterexample (`Papers/arxiv_2602_14460/Errata.lean`)**:
  - `Papers.arxiv_2602_14460.errata_block_adjoint_identity_false`: disproves the printed lower-left block identity $t S^* + i(1 - t) T^* = t S^* + (1 - t)(iT)^*$ at $t = 0$ on `EuclideanSpace ℂ (Fin 2)` for $S = \Re J$, $T = \Im J$, where $J = \mathrm{ContinuousLinearMap.jordanShiftFinTwo}$ ($J = e_0 \otimes e_1^*$).
  - `Papers.arxiv_2602_14460.jordanShiftFinTwo_printed_corollary11_counterexample`, `Papers.arxiv_2602_14460.errata_printed_corollary11_false`, and `Papers.arxiv_2602_14460.errata_printed_sq_zero_corollary_false`: on $J = \mathrm{ContinuousLinearMap.jordanShiftFinTwo}$, which satisfies all standing hypotheses (`EuclideanSpace ℂ (Fin 2)` is a complete complex Hilbert space, $J^2 = 0$, $\|J\| = 1$, and $\omega(J) = \frac{1}{2}$):
    - The printed upper-right norm satisfies $\|(1 - t)\Re J + it\Im J\| = \frac{1}{2}$ for all $t \in [0, 1]$, giving $\int_0^1 \|(1 - t)\Re J + it\Im J\|\,dt = \frac{1}{2}$.
    - The printed off-diagonal block operator has numerical radius $\frac{1 + |2t - 1|}{4}$ for all $t \in \mathbb{R}$, giving $\int_0^1 \omega(\cdot)\,dt = \frac{3}{8}$.
    - Hence the printed Corollary 2.5 left-hand side evaluates to $\frac{1}{2}\|J\| + \frac{1}{2}\left|\frac{3}{8} - \frac{1}{2}\right| = \frac{9}{16} > \frac{1}{2} = \omega(J)$, giving a counterexample to the printed inequality.
    - Likewise, $J^2 = 0$ yet $\frac{3}{8} \ne \frac{1}{2}$, giving a counterexample to the printed Corollary 2.6 equality.
- **Amended formalization (`Papers/arxiv_2602_14460/Errata.lean`)**:
  - `Papers.arxiv_2602_14460.norm_add_I_smul_integral_block_repaired`, `Papers.arxiv_2602_14460.norm_add_integral_block_realPart_imaginaryPart_repaired`, and `Papers.arxiv_2602_14460.lowerBound_numericalRadius_integral_block_repaired`: derive the repaired $(S, iT)$ chain directly from Theorem 2.3, specialize to $(\Re A, \Im A)$, and prove the lower bound
    $$\frac{1}{2}\|A\| + \frac{1}{2}\left|\int_0^1 \left(\omega\!\begin{bmatrix} 0 & (1 - t)\Re A + it\Im A \\ t\Re A - i(1 - t)\Im A & 0 \end{bmatrix} - \|(1 - t)\Re A + it\Im A\|\right)dt\right| \le \omega(A)$$
    for all bounded linear operators $A$ on any complete complex Hilbert space.
  - `Papers.arxiv_2602_14460.integral_block_eq_integral_norm_of_sq_eq_zero_repaired`: proves the amended Corollary 2.6 equality $\int_0^1 \omega(\cdot)\,dt = \int_0^1 \|(1 - t)\Re A + it\Im A\|\,dt$ whenever $A^2 = 0$.
  - `Papers.arxiv_2602_14460.diagOneIFinTwo_repaired_corollary11_strict_refinement` and `Papers.arxiv_2602_14460.jordanShiftFinTwo_repaired_sq_zero_witness`: verify on $A = e_0 \otimes e_0^* + i(e_1 \otimes e_1^*)$ over `EuclideanSpace ℂ (Fin 2)` that the repaired gap term equals $\frac{1}{4} > 0$ and strictly improves $\frac{1}{2}\|A\| = \frac{1}{2}$ to $\frac{5}{8} < 1 = \omega(A)$, and verify on $J = \mathrm{ContinuousLinearMap.jordanShiftFinTwo}$ ($J \ne 0$, $J^2 = 0$) that both integrals in the repaired square-zero equality equal $\frac{1}{2}$.

## Source & Attribution

- **Title**: *Integral Numerical Radius and Operator Matrix Bounds*
- **Author(s)**: Shiva Sheybani, Hamid Reza Moradi, Mohammad Sababheh
- **Copyright**: Copyright © 2026 Shiva Sheybani, Hamid Reza Moradi, Mohammad Sababheh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14460v1 (`arXiv:2602.14460v1`, submitted 2026-02-16, updated 2026-02-17); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theorems, propositions, lemmas, corollaries, and numbered display inequalities from `w_Integral_Block.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- No finite-dimensionality restriction is imposed: general operator statements hold on arbitrary complex inner product spaces `H` (`[NormedAddCommGroup H] [InnerProductSpace ℂ H]`), adding `[CompleteSpace H]` only where bounded operator adjoints (`A†`), real/imaginary parts (`ℜ A`, `ℑ A`), or `IsStarNormal` spectral identities are used.
- For Corollary 2.5 (also previewed in Section 1) and Corollary 2.6, the printed lower-left block `t • ℜ A + i (1 - t) • ℑ A` is refuted on `ContinuousLinearMap.jordanShiftFinTwo`, and the amended statements with `- i (1 - t) • ℑ A` are proved in full generality; see `## Formalization Notes`.

## Module Structure

- Umbrella module: [Papers/arxiv_2602_14460.lean](Papers/arxiv_2602_14460/)
- [Papers/arxiv_2602_14460/IntegralBounds.lean](Papers/arxiv_2602_14460/IntegralBounds.lean): convex triangle-inequality integral refinements in real seminormed spaces and `ℂ`, quadratic-form bounds, the numerical-radius and real-part integral inequalities, convex operator-norm bounds, and `EuclideanSpace ℂ (Fin 2)` strictness witnesses.
- [Papers/arxiv_2602_14460/BlockOperatorBounds.lean](Papers/arxiv_2602_14460/BlockOperatorBounds.lean): off-diagonal `2 × 2` block-operator integral refinements on `WithLp 2 (H × H)`, normal-operator equality, rotated Cartesian integral supremum identities, the imaginary-part and `max` symmetric/skew-symmetric integral bounds, the minimum block/norm bound, the combined sum–difference gap inequality, and nontrivial-Hilbert-space and `Fin 2` witnesses.
- [Papers/arxiv_2602_14460/Errata.lean](Papers/arxiv_2602_14460/Errata.lean): `Fin 2` counterexamples to the printed sign in the lower-left Cartesian block, proofs of the repaired `(S, i • T)` chain, repaired lower bound, and repaired square-zero equality wired directly to Theorem 2.3, and non-degenerate `Fin 2` strict-improvement and square-zero equality witnesses.
- Reusable operator-theory infrastructure resides in `PaperLib.Analysis.CartesianNumerical` (`PaperLib/Analysis/CartesianNumerical/Basic.lean` and `PaperLib/Analysis/CartesianNumerical/BlockIdentities.lean`).

## Result Mapping

| Source location (`w_Integral_Block.tex`) | Lean declaration (`Papers.arxiv_2602_14460`) | Module |
|:--- |:--- |:--- |
| Eq. (1.1) (Section 1) | `norm_add_le_two_mul_integral_convex`, `norm_add_le_two_mul_integral_convex_complex` | `IntegralBounds` |
| Theorem 2.1 (Section 2) | `numericalRadius_add_le_two_mul_integral` | `IntegralBounds` |
| Eq. (2.1) (Section 2) | `norm_inner_add_le_two_mul_integral` | `IntegralBounds` |
| Corollary 2.1 (Section 2) | `norm_realPart_le_integral_numericalRadius` | `IntegralBounds` |
| Proposition 2.1 & Eq. (2.4) (Section 2) | `norm_op_add_le_two_mul_integral`, `two_mul_integral_norm_op_le_norm_add_norm` | `IntegralBounds` |
| Theorem 2.2 (Section 2) | `norm_add_le_two_mul_integral_numericalRadius_blockOp` | `BlockOperatorBounds` |
| Corollary 2.2 (Section 2) | `numericalRadius_le_two_mul_integral_numericalRadius_blockOp`, `two_mul_integral_numericalRadius_blockOp_eq_opNorm_of_isStarNormal` | `BlockOperatorBounds` |
| Corollary 2.3 (Section 2) | `numericalRadius_eq_sSup_integral_convex_exp`, `opNorm_eq_sSup_integral_convex_exp_of_isStarNormal` | `BlockOperatorBounds` |
| Corollary 2.4 (Section 2) | `norm_imaginaryPart_le_integral_numericalRadius`, `max_integral_numericalRadius_sub_add_adjoint_le` | `BlockOperatorBounds` |
| Lemma 2.1 (Section 2) | `norm_add_le_two_mul_min_integral_blockOp_norm` | `BlockOperatorBounds` |
| Theorem 2.3 (Section 2) | `norm_add_add_abs_integral_sub_le_integral_add_le_norm_add` | `BlockOperatorBounds` |
| Corollary 2.5 & Section 1 preview (repaired) | `norm_add_I_smul_integral_block_repaired`, `norm_add_integral_block_realPart_imaginaryPart_repaired`, `lowerBound_numericalRadius_integral_block_repaired` (disproof: `errata_printed_corollary11_false`) | `Errata` |
| Corollary 2.6 (Section 2; repaired) | `integral_block_eq_integral_norm_of_sq_eq_zero_repaired` (disproof: `errata_printed_sq_zero_corollary_false`) | `Errata` |

## Non-Vacuity & Strictness Witnesses

- `jordanShiftFinTwo_norm_integral_strict_refinement`, `jordanShiftFinTwo_numericalRadius_integral_strict_refinement`, `jordanShiftFinTwo_realPart_integral_strict_refinement` (`IntegralBounds`): strict two-sided inequalities on `EuclideanSpace ℂ (Fin 2)` using `ContinuousLinearMap.jordanShiftFinTwo` and `ContinuousLinearMap.jordanShiftFinTwo + Complex.I • 1`.
- `nontrivial_normal_blockOp_integral_equality`, `nontrivial_blockOp_integral_strict_two_sided` (`BlockOperatorBounds`): equality for `Complex.I • 1` and strict two-sided bounds for `(1, Complex.I • 1)` on any `[Nontrivial H]`.
- `jordanShiftFinTwo_blockOp_integral_strict_refinement`, `jordanShiftFinTwo_blockOp_gap_strict_witness` (`BlockOperatorBounds`): strict block refinement (`1 / 2 < 3 / 4 < 1`) and nonzero integral gap (`1 / 4 > 0`) on `EuclideanSpace ℂ (Fin 2)`.
- `jordanShiftFinTwo_printed_corollary11_counterexample`, `diagOneIFinTwo_repaired_corollary11_strict_refinement`, `jordanShiftFinTwo_repaired_sq_zero_witness` (`Errata`): explicit `Fin 2` counterexample (`9 / 16 > 1 / 2`) to the printed lower bound, non-degenerate strict improvement (`1 / 2 < 5 / 8 < 1`) for the amended bound, and non-degenerate square-zero equality witness (`J ≠ 0`, `J ^ 2 = 0`, both integrals equal `1 / 2`).
