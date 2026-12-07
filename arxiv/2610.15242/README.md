# Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi**, *"Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space Operators"*, `arXiv:2610.15242v1` (submitted 2026-10-11, updated 2026-10-14).

## Formalization Notes

- **Convention for `0 ∈ ℕ` and trivial Hilbert spaces**: In Lean 4, `ℕ` includes `0` and an arbitrary Hilbert space `H` may be trivial (`Subsingleton H`), whereas the source paper's `2n`-th order formulas (Theorem 2.2(iii)–(iv), Corollary 2.2, and Remark 2.5) implicitly assume `n ≥ 1` or a nontrivial Hilbert space `H` (since on `H = {0}` at `n = 0`, `0 ^ 0 = 1` while the unit sphere is empty). Accordingly, those theorems are provided in paired forms: for `n ≠ 0` on arbitrary `H`, and for all `n : ℕ` under `[Nontrivial H]`.
- **Mild generalizations**: Theorem 2.1(i)–(iv) holds without requiring `T ≠ 0` (which is only needed for the sharpness of the constant `2` in Remark 2.1), and Theorem 2.1(iv) requires only the normalization `∫ t in 0..1, f t = 1` without continuity or nonnegativity hypotheses on `f`.

## Source & Attribution

- **Title**: Integral Representations and Sharp Numerical Radius Inequalities for Hilbert Space Operators
- **Authors**: Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi
- **Copyright**: Copyright © 2026 Wasim Audeh, Fuad Kittaneh, and Hamid Reza Moradi (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2610.15242 (`arXiv:2610.15242v1`, submitted 2026-10-11, updated 2026-10-14, `math.FA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is and without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2610_15242.lean` and `Papers/arxiv_2610_15242/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2610.15242v1`, translating its mathematical definitions, theorems, corollaries, remarks, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every lemma, theorem, corollary, and mathematical remark of `arXiv:2610.15242v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero imported megatheorems, and zero open-conjecture hypotheses.

All operators act on arbitrary complex Hilbert spaces `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]` (without finite-dimensionality or separability restrictions) via `H →L[ℂ] H`, `WithLp 2 (H × H)`, `WithLp 2 (H × WithLp 2 (H × H))`, `PiLp 2 (fun _ : Fin m ↦ H)`, `WeakDual ℂ (H →L[ℂ] H)`, `TauCeti.stateSpace (H →L[ℂ] H)`, and the ultraweak ($\sigma$-weak) topology `TauCeti.ContinuousLinearMapUltraweak ℂ H H`. All paper-specific declarations reside in `namespace Papers.arxiv_2610_15242.NumericalRadiusIntegral`.

## Section-to-Module Mapping

| Source item (`arXiv:2610.15242v1`) | Lean module | Key declarations (`Papers.arxiv_2610_15242.NumericalRadiusIntegral.*`) |
|:--- |:--- |:--- |
| Sec. 1 (lines 79–95): Cartesian decomposition & norm bounds $\|\Re T\|, \|\Im T\| \le \omega(T)$ | `Papers.arxiv_2610_15242.TrigCartesianDefs` | `opNorm_realPart_le_numericalRadius`, `opNorm_imaginaryPart_le_numericalRadius`, `adjoint_mul_self_add_self_mul_adjoint`, `realPart_sq_add_imaginaryPart_sq_eq_half` |
| Sec. 1 (line 119) & Sec. 2, Lemma 2.1 (`lem:offdiag-exact`, `eq:offdiag-exact`, `eq:offdiag-selfadjoint`) | `Papers.arxiv_2610_15242.BlockPathMatrices` | `offDiagBlockOp`, `opNorm_offDiagBlockOp`, `opNorm_offDiagBlockOp_adjoint`, `numericalRadius_offDiagBlockOp`, `numericalRadius_offDiagBlockOp_paperOrder`, `numericalRadius_offDiagBlockOp_adjoint` |
| Sec. 2, Theorem 2.1 (`thm:deep_3x3_operator_matrix`) & Remark 2.1 (`rem:3x3-strengthened`) | `Papers.arxiv_2610_15242.BlockPathMatrices` | `nilpotentThreeBlockOp`, `interpOffDiagBlockOp`, `numericalRadius_nilpotentThreeBlockOp`, `numericalRadius_interpOffDiagBlockOp_eq_sSup`, `numericalRadius_interpOffDiagBlockOp`, `sSup_numericalRadius_interpOffDiagBlockOp`, `numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul`, `numericalRadius_sq_nilpotentThreeBlockOp_eq_two_mul_integral`, `interpOffDiagDefect`, `interpOffDiagDefect_eq_zero`, `two_le_of_numericalRadius_sq_nilpotentThreeBlockOp_le` |
| Sec. 2, Corollary 2.1 (`cor:alternating-path`, `eq:alternating-path-radius`) & Remark 2.2 (`rem:path-structure`) | `Papers.arxiv_2610_15242.BlockPathMatrices` | `tridiagCosMatrix`, `tridiagCosEigenvec`, `quadForm_tridiagCosMatrix_le`, `alternatingPathOp`, `numericalRadius_alternatingPathOp`, `piLpTwoEquivWithLp`, `piLpThreeEquivWithLp`, `tendsto_numericalRadius_alternatingPathOp`, `unilateralShiftL2` |
| Sec. 1 (lines 215–223) & Sec. 2, Lemma 2.2 (`lem:trig-2n`, `eq:trig-2`) | `Papers.arxiv_2610_15242.TrigCartesianDefs` | `integral_cos_add_sin_pow_two_mul`, `integral_cos_add_sin_sq`, `integral_abs_cos_add_sin`, `cartesianPencil`, `vectorState`, `vectorStateSpace`, `IsUltraweaklyContinuousFunctional`, `normalStateSpace`, `seriesNormalState`, `seriesNormalState_mem_normalStateSpace` |
| Sec. 2, Theorem 2.2 (`thm:deep_cstar_state_integral`, `eq:2-6-main`–`eq:2-6-upper`) | `Papers.arxiv_2610_15242.IntegralRepresentations` | `re_inner_self_pow_two_mul_le`, `numericalRadius_eq_pi_div_two_mul_sSup_vectorState`, `numericalRadius_eq_pi_div_two_mul_sSup_normalState`, `numericalRadius_eq_pi_div_two_mul_sSup_sphere`, `pi_div_two_mul_integral_norm_vectorState_cartesianPencil`, `pi_div_two_mul_integral_norm_normalState_cartesianPencil_le`, `norm_inner_sq_eq_two_mul_integral_cartesianPencil`, `numericalRadius_sq_eq_two_mul_sSup_sphere`, `numericalRadius_sq_eq_two_mul_sSup_vectorState`, `norm_inner_pow_two_mul_eq_integral_cartesianPencil`, `numericalRadius_pow_two_mul_eq_sSup_sphere`, `numericalRadius_pow_two_mul_le_norm_integral_cartesianPencil`, `integral_cartesianPencil_sq`, `numericalRadius_sq_le_half_norm_adjoint_mul_self_add` |
| Sec. 2, Corollary 2.2 (`cor:sharpened-integral-sandwich`, `eq:sharpened-integral-sandwich`, `eq:kittaneh-both-sides`) | `Papers.arxiv_2610_15242.IntegralRepresentations` | `sharpened_integral_sandwich`, `sharpened_integral_sandwich_of_nontrivial`, `kittaneh_numericalRadius_sq_sandwich` |
| Sec. 2, Remark 2.3 (`rem:max-phase-kittaneh`, `eq:max-phase`) | `Papers.arxiv_2610_15242.IntegralRepresentations` | `numericalRadius_eq_sSup_opNorm_cartesianPencil`, `numericalRadius_eq_sSup_opNorm_realPart_exp_Icc`, `exists_mem_Icc_opNorm_cartesianPencil_eq_numericalRadius`, `exists_mem_Icc_opNorm_realPart_exp_eq_numericalRadius` |
| Sec. 2, Remark 2.4 (`rem:2-6`), Corollary 2.3 (`cor:explicit-fourth-order`), & Remark 2.5 (`rem:normal-exactness`) | `Papers.arxiv_2610_15242.IntegralRepresentations` | `integral_norm_state_cartesianPencil_one`, `exists_normalState_strict_lt_numericalRadius`, `not_exists_additive_compensation_numericalRadius`, `integral_cartesianPencil_pow_four`, `numericalRadius_pow_four_le`, `integral_cartesianPencil_pow_two_mul_of_isStarNormal`, `numericalRadius_pow_two_mul_eq_norm_integral_of_isStarNormal`, `numericalRadius_pow_four_eq_of_isStarNormal` |
