module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.GlobalConvergence

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import PaperLib.Probability.StochasticApproximation.MartingaleNoise
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Sketching Parameter Continuity and Almost-Sure Convergence of $B_t$ and $K_t$ (Lemma 4.1)

This module formalizes the deterministic Lipschitz continuity of the Nesterov sketching parameters
and operators with respect to the Hessian matrix (`appendix.tex:553–683, 1831–1858`), the Frobenius
martingale $L^2$ Hessian-average noise bound (`\eqref{equ:B_t_local_rate_term1}`), and Lemma 4.1
(`\label{lem:converge_rate_and_Bt_converge}`, `main.tex:422–426`) for Wang–Du–Na
(`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. **Deterministic Lipschitz bounds for sketching parameters and operators**:
   `norm_expectedSketchProj_sub_le` (`\eqref{equ:B_bound_projection}`), `abs_sketchParamMu_sub_le`
   (`\eqref{equ:mu_bound}`), `abs_sketchParamNu_sub_le` (`\eqref{equ:nu_bound}`),
   `abs_sketchParams_sub_le` (`\eqref{equ:alpha_beta_gamma_bounds}`),
   `norm_sketchExpectedMarginalOp_sub_le` (`\eqref{equ:K_t-Kstar}`), and
   `norm_sketchMarginalOpOfTuple_sub_le` (`\eqref{equ:89'}`).
2. **Frobenius-martingale $L^2$ Hessian noise bound (`\eqref{equ:B_t_local_rate_term1}`)**:
   `integral_norm_hessianAvg_noise_sq_le`.
3. **Lemma 4.1 (`\label{lem:converge_rate_and_Bt_converge}`)**:
   `tendsto_hessianAvg_and_sketchOps_ae` proving almost-sure convergence
   $B_t \to B^\star$, $(\alpha_t, \beta_t, \gamma_t) \to (\alpha^\star, \beta^\star, \gamma^\star)$,
   and $K_t \to K^\star$.

## Source correspondence

- Section 4.1 (`main.tex`, lines 422–426) and Appendix B.1 (`appendix.tex`, lines 530–683):
  `norm_expectedSketchProj_sub_le`, `abs_sketchParamMu_sub_le`, `abs_sketchParamNu_sub_le`,
  `abs_sketchParams_sub_le`, `norm_sketchExpectedMarginalOp_sub_le`,
  `tendsto_hessianAvg_and_sketchOps_ae`.
- Appendix B.3 (`appendix.tex`, lines 832–837): `integral_norm_hessianAvg_noise_sq_le`.
- Appendix B.13 (`appendix.tex`, lines 1831–1847, `\eqref{equ:89'}`):
  `norm_sketchMarginalOpOfTuple_sub_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Deterministic Lipschitz Bounds for Sketching Parameters and Operators -/

section SketchingLipschitzBounds

variable {d s : ℕ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}

private lemma norm_mul_mul_le {A B C : Matrix (Fin d) (Fin d) ℝ} {a b c : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    ‖A * B * C‖ ≤ a * b * c :=
  (norm_mul_le _ _).trans <| mul_le_mul ((norm_mul_le _ _).trans <|
    mul_le_mul ha hb (norm_nonneg _) ha0) hc (norm_nonneg _) (mul_nonneg ha0 hb0)

private lemma norm_sketchProj_sub_div_le {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} {γ_H : ℝ}
    (hγH : 0 < γ_H) (hB₁s : B₁.IsSymm) (hB₂s : B₂.IsSymm) (hB₁_lo : γ_H • 1 ≤ B₁)
    (hB₂_lo : γ_H • 1 ≤ B₂) (M : Matrix (Fin d) (Fin s) ℝ) :
    ‖sketchProj B₁ M - sketchProj B₂ M‖ ≤ (2 / γ_H) * ‖B₁ - B₂‖ * (‖M‖ * ‖M.pinv‖) := by
  have h1 := norm_sketchProj_sub_le_mul_norm_inv hB₁s (posDef_of_smul_one_le hγH hB₁_lo).isUnit
    hB₂s (posDef_of_smul_one_le hγH hB₂_lo).isUnit M
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (norm_inv_le_of_smul_one_le hγH hB₂_lo) (by positivity : 0 ≤ 2 * ‖B₁ - B₂‖))
    (by positivity : 0 ≤ ‖M‖ * ‖M.pinv‖)
  linarith only [h1, h2, show 2 * ‖B₁ - B₂‖ * (1 / γ_H) * (‖M‖ * ‖M.pinv‖) =
    2 / γ_H * ‖B₁ - B₂‖ * (‖M‖ * ‖M.pinv‖) by ring]

private lemma integral_norm_sketchProj_sub_le [IsProbabilityMeasure μ_S]
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_S : ℝ} (hγH : 0 < γ_H) (hB₁s : B₁.IsSymm)
    (hB₂s : B₂.IsSymm) (hB₁_lo : γ_H • 1 ≤ B₁) (hB₂_lo : γ_H • 1 ≤ B₂)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖sketchProj B₁ M - sketchProj B₂ M‖ ∂μ_S) ≤
      (2 * Υ_S / γ_H) * ‖B₁ - B₂‖ := by
  have h1 : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B₁ M) μ_S :=
    integrable_sketchProj (μ := μ_S) hB₁s aestronglyMeasurable_id
  have h2 : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B₂ M) μ_S :=
    integrable_sketchProj (μ := μ_S) hB₂s aestronglyMeasurable_id
  calc ∫ M, ‖sketchProj B₁ M - sketchProj B₂ M‖ ∂μ_S
      ≤ ∫ M, ((2 / γ_H) * ‖B₁ - B₂‖) * (‖M‖ * ‖M.pinv‖) ∂μ_S :=
        integral_mono (h1.sub h2).norm (hInt_cond.const_mul _)
          (norm_sketchProj_sub_div_le hγH hB₁s hB₂s hB₁_lo hB₂_lo)
    _ = ((2 / γ_H) * ‖B₁ - B₂‖) * ∫ M, ‖M‖ * ‖M.pinv‖ ∂μ_S := integral_const_mul _ _
    _ ≤ ((2 / γ_H) * ‖B₁ - B₂‖) * Υ_S := mul_le_mul_of_nonneg_left hΥ_S (by positivity)
    _ = (2 * Υ_S / γ_H) * ‖B₁ - B₂‖ := by ring

/-- **Expected sketching projection Lipschitz bound (`\eqref{equ:B_bound_projection}`)**:
`‖expectedSketchProj μ_S B₁ id - expectedSketchProj μ_S B₂ id‖ ≤ (2 * Υ_S / γ_H) * ‖B₁ - B₂‖`. -/
theorem norm_expectedSketchProj_sub_le [IsProbabilityMeasure μ_S]
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_S : ℝ} (hγH : 0 < γ_H) (hB₁s : B₁.IsSymm)
    (hB₂s : B₂.IsSymm) (hB₁_lo : γ_H • 1 ≤ B₁) (hB₂_lo : γ_H • 1 ≤ B₂)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    ‖expectedSketchProj μ_S B₁ id - expectedSketchProj μ_S B₂ id‖ ≤
      (2 * Υ_S / γ_H) * ‖B₁ - B₂‖ := by
  rw [expectedSketchProj_def, expectedSketchProj_def,
    ← integral_sub (integrable_sketchProj (μ := μ_S) hB₁s aestronglyMeasurable_id)
      (integrable_sketchProj (μ := μ_S) hB₂s aestronglyMeasurable_id)]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_sketchProj_sub_le hγH hB₁s hB₂s hB₁_lo hB₂_lo hInt_cond hΥ_S)

/-- **Lower spectral parameter Lipschitz bound (`\eqref{equ:mu_bound}`)**:
`|sketchParamMu μ_S B₁ - sketchParamMu μ_S B₂| ≤ (2 * Υ_S / γ_H) * ‖B₁ - B₂‖`. -/
theorem abs_sketchParamMu_sub_le [IsProbabilityMeasure μ_S]
    {B₁ B₂ : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_S : ℝ} (hγH : 0 < γ_H) (hB₁s : B₁.IsSymm)
    (hB₂s : B₂.IsSymm) (hB₁_lo : γ_H • 1 ≤ B₁) (hB₂_lo : γ_H • 1 ≤ B₂)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    |sketchParamMu μ_S B₁ - sketchParamMu μ_S B₂| ≤ (2 * Υ_S / γ_H) * ‖B₁ - B₂‖ := by
  rw [sketchParamMu_eq_paramMu hB₁s, sketchParamMu_eq_paramMu hB₂s, paramMu_def, paramMu_def]
  exact (abs_minEigenvalue_sub_le_norm (isSymm_expectedSketchProj hB₁s)
    (isSymm_expectedSketchProj hB₂s)).trans
    (norm_expectedSketchProj_sub_le hγH hB₁s hB₂s hB₁_lo hB₂_lo hInt_cond hΥ_S)

private lemma integrable_sketchSecondMoment [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {γ_S : ℝ} (hγS : 0 < γ_S)
    (hZ_lo : γ_S • 1 ≤ expectedSketchProj μ_S B id) :
    Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦
      sketchProj B M * (expectedSketchProj μ_S B id)⁻¹ * sketchProj B M) μ_S ∧
      ‖expectedSketchSecondMoment μ_S B id‖ ≤ 1 / γ_S := by
  set Z := expectedSketchProj μ_S B id
  have hpt : ∀ M : Matrix (Fin d) (Fin s) ℝ, ‖sketchProj B M * Z⁻¹ * sketchProj B M‖ ≤ 1 / γ_S :=
    fun M ↦ (norm_mul_mul_le (norm_sketchProj_le_one hB M) (norm_inv_le_of_smul_one_le hγS hZ_lo)
      (norm_sketchProj_le_one hB M) zero_le_one (by positivity)).trans_eq (by ring)
  have hm : Measurable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B M * Z⁻¹ * sketchProj B M) :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp
      (((continuous_fst.matrix_mul continuous_snd).measurable.comp
        ((measurable_sketchProj B).prodMk measurable_const)).prodMk (measurable_sketchProj B))
  have hInt : Integrable (fun M ↦ sketchProj B M * Z⁻¹ * sketchProj B M) μ_S :=
    Integrable.of_bound hm.aestronglyMeasurable (1 / γ_S) (Eventually.of_forall hpt)
  refine ⟨hInt, ?_⟩; rw [expectedSketchSecondMoment_def]; dsimp only [id_eq]
  simpa [integral_const, probReal_univ] using
    (norm_integral_le_integral_norm _).trans (integral_mono hInt.norm (integrable_const _) hpt)

/-- **Upper spectral parameter Lipschitz bound (`\eqref{equ:nu_bound}`)**:
there exists an explicit `C_ν > 0` (depending only on `γ_H, γ_S, Υ_S`) such that
`|sketchParamNu μ_S B₁ - sketchParamNu μ_S B₂| ≤ C_ν * ‖B₁ - B₂‖`. -/
theorem abs_sketchParamNu_sub_le [IsProbabilityMeasure μ_S]
    {γ_H γ_S Υ_S : ℝ} (hγH : 0 < γ_H) (hγS : 0 < γ_S) (hΥS : 0 < Υ_S)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    ∃ C_ν > 0, ∀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ, B₁.IsSymm → B₂.IsSymm →
      γ_H • 1 ≤ B₁ → γ_H • 1 ≤ B₂ → γ_S • 1 ≤ expectedSketchProj μ_S B₁ id →
      γ_S • 1 ≤ expectedSketchProj μ_S B₂ id →
      |sketchParamNu μ_S B₁ - sketchParamNu μ_S B₂| ≤ C_ν * ‖B₁ - B₂‖ := by
  refine ⟨(2 / γ_S ^ 3 + 2 / γ_S ^ 2) * (2 * Υ_S / γ_H), by positivity,
    fun B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo ↦ ?_⟩
  set Z₁ := expectedSketchProj μ_S B₁ id; set Z₂ := expectedSketchProj μ_S B₂ id
  obtain ⟨hIntA₁, hA₁_bd⟩ := integrable_sketchSecondMoment hB₁s hγS hZ₁lo
  obtain ⟨hIntA₂, hA₂_bd⟩ := integrable_sketchSecondMoment hB₂s hγS hZ₂lo
  have hIntP : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦
      ‖sketchProj B₁ M - sketchProj B₂ M‖) μ_S :=
    ((integrable_sketchProj (μ := μ_S) hB₁s aestronglyMeasurable_id).sub
      (integrable_sketchProj (μ := μ_S) hB₂s aestronglyMeasurable_id)).norm
  have hA_diff : ‖expectedSketchSecondMoment μ_S B₁ id - expectedSketchSecondMoment μ_S B₂ id‖ ≤
      (2 / γ_S) * (∫ M, ‖sketchProj B₁ M - sketchProj B₂ M‖ ∂μ_S) +
        (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖ := by
    rw [expectedSketchSecondMoment_def, expectedSketchSecondMoment_def]
    dsimp only [id_eq]; rw [← integral_sub hIntA₁ hIntA₂]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ M : Matrix (Fin d) (Fin s) ℝ,
        ‖sketchProj B₁ M * Z₁⁻¹ * sketchProj B₁ M - sketchProj B₂ M * Z₂⁻¹ * sketchProj B₂ M‖ ≤
          (2 / γ_S) * ‖sketchProj B₁ M - sketchProj B₂ M‖ + (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖ := fun M ↦ by
      set P₁ := sketchProj B₁ M; set P₂ := sketchProj B₂ M
      have hdecomp : P₁ * Z₁⁻¹ * P₁ - P₂ * Z₂⁻¹ * P₂ =
          (P₁ - P₂) * Z₁⁻¹ * P₁ + P₂ * (Z₁⁻¹ - Z₂⁻¹) * P₁ + P₂ * Z₂⁻¹ * (P₁ - P₂) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hdecomp]
      linarith only [
        norm_mul_mul_le le_rfl (norm_inv_le_of_smul_one_le hγS hZ₁lo)
          (norm_sketchProj_le_one hB₁s M) (norm_nonneg (P₁ - P₂)) (by positivity),
        norm_mul_mul_le (norm_sketchProj_le_one hB₂s M) (norm_inv_sub_inv_le hγS hZ₁lo hZ₂lo)
          (norm_sketchProj_le_one hB₁s M) zero_le_one (by positivity),
        norm_mul_mul_le (norm_sketchProj_le_one hB₂s M) (norm_inv_le_of_smul_one_le hγS hZ₂lo)
          (le_rfl : ‖P₁ - P₂‖ ≤ ‖P₁ - P₂‖) zero_le_one (by positivity),
        norm_add_le ((P₁ - P₂) * Z₁⁻¹ * P₁ + P₂ * (Z₁⁻¹ - Z₂⁻¹) * P₁) (P₂ * Z₂⁻¹ * (P₁ - P₂)),
        norm_add_le ((P₁ - P₂) * Z₁⁻¹ * P₁) (P₂ * (Z₁⁻¹ - Z₂⁻¹) * P₁),
        show ‖P₁ - P₂‖ * (1 / γ_S) * 1 + 1 * (1 / γ_S) * ‖P₁ - P₂‖ = 2 / γ_S * ‖P₁ - P₂‖ by ring,
        show 1 * (1 / γ_S ^ 2 * ‖Z₁ - Z₂‖) * 1 = 1 / γ_S ^ 2 * ‖Z₁ - Z₂‖ by ring]
    have hle := integral_mono
      (f := fun M ↦ ‖sketchProj B₁ M * Z₁⁻¹ * sketchProj B₁ M -
        sketchProj B₂ M * Z₂⁻¹ * sketchProj B₂ M‖)
      (g := fun M ↦ (2 / γ_S) * ‖sketchProj B₁ M - sketchProj B₂ M‖ + (1 / γ_S ^ 2) * ‖Z₁ - Z₂‖)
      (hIntA₁.sub hIntA₂).norm ((hIntP.const_mul (2 / γ_S)).add (integrable_const _)) hpt
    rwa [integral_add (hIntP.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hle
  change |paramNu Z₁ (expectedSketchSecondMoment μ_S B₁ id) -
    paramNu Z₂ (expectedSketchSecondMoment μ_S B₂ id)| ≤ _
  linarith only [abs_paramNu_sub_le hγS hZ₁lo hZ₂lo hA₁_bd hA₂_bd,
    mul_le_mul_of_nonneg_left hA_diff (by positivity : 0 ≤ 1 / γ_S),
    mul_le_mul_of_nonneg_left (norm_expectedSketchProj_sub_le hγH hB₁s hB₂s hB₁lo hB₂lo
      hInt_cond hΥ_S) (by positivity : 0 ≤ 2 / γ_S ^ 3),
    mul_le_mul_of_nonneg_left (integral_norm_sketchProj_sub_le hγH hB₁s hB₂s hB₁lo hB₂lo
      hInt_cond hΥ_S) (by positivity : 0 ≤ 2 / γ_S ^ 2),
    show 1 / γ_S ^ 3 * ‖Z₁ - Z₂‖ + 1 / γ_S * (2 / γ_S *
          (∫ M, ‖sketchProj B₁ M - sketchProj B₂ M‖ ∂μ_S) + 1 / γ_S ^ 2 * ‖Z₁ - Z₂‖) =
      2 / γ_S ^ 3 * ‖Z₁ - Z₂‖ + 2 / γ_S ^ 2 * ∫ M, ‖sketchProj B₁ M - sketchProj B₂ M‖ ∂μ_S by ring]

/-- **Nesterov parameter Lipschitz bounds (`\eqref{equ:alpha_beta_gamma_bounds}`)**:
there exists `C_p > 0` bounding `|α(B₁) - α(B₂)|`, `|β(B₁) - β(B₂)|`, and `|γ(B₁) - γ(B₂)|`
by `C_p * ‖B₁ - B₂‖`. -/
theorem abs_sketchParams_sub_le [IsProbabilityMeasure μ_S]
    {γ_H γ_S Υ_S : ℝ} (hγH : 0 < γ_H) (hγS : 0 < γ_S) (hΥS : 0 < Υ_S)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) :
    ∃ C_p > 0, ∀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ, B₁.IsSymm → B₂.IsSymm →
      γ_H • 1 ≤ B₁ → γ_H • 1 ≤ B₂ → γ_S • 1 ≤ expectedSketchProj μ_S B₁ id →
      γ_S • 1 ≤ expectedSketchProj μ_S B₂ id →
      |sketchParamAlpha μ_S B₁ - sketchParamAlpha μ_S B₂| ≤ C_p * ‖B₁ - B₂‖ ∧
        |sketchParamBeta μ_S B₁ - sketchParamBeta μ_S B₂| ≤ C_p * ‖B₁ - B₂‖ ∧
        |sketchParamGamma μ_S B₁ - sketchParamGamma μ_S B₂| ≤ C_p * ‖B₁ - B₂‖ := by
  obtain ⟨C_ν, hCν, hν_bd⟩ := abs_sketchParamNu_sub_le hγH hγS hΥS hInt_cond hΥ_S
  refine ⟨(1 / γ_S ^ 3) * (2 * Υ_S / γ_H + C_ν), by positivity,
    fun B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show B₁ = B₂ from Subsingleton.elim _ _]; simp
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases (expectedSketchProj_and_param_bounds hB₁s hγS hZ₁lo).2.2.2.2.2.2 inferInstance with
    ⟨hμ₁lo, hμ₁hi, hν₁lo, hν₁hi, _⟩
  rcases (expectedSketchProj_and_param_bounds hB₂s hγS hZ₂lo).2.2.2.2.2.2 inferInstance with
    ⟨hμ₂lo, hμ₂hi, hν₂lo, hν₂hi, _⟩
  have hγS1 := hμ₁lo.trans hμ₁hi
  have hν₁hi' := hν₁hi.trans ((inv_anti₀ hγS hμ₁lo).trans_eq (one_div γ_S).symm)
  have hν₂hi' := hν₂hi.trans ((inv_anti₀ hγS hμ₂lo).trans_eq (one_div γ_S).symm)
  have hsum : |sketchParamMu μ_S B₁ - sketchParamMu μ_S B₂| +
      |sketchParamNu μ_S B₁ - sketchParamNu μ_S B₂| ≤ (2 * Υ_S / γ_H + C_ν) * ‖B₁ - B₂‖ := by
    linarith only [abs_sketchParamMu_sub_le hγH hB₁s hB₂s hB₁lo hB₂lo hInt_cond hΥ_S,
      hν_bd B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo]
  have hc3 : 1 / (2 * γ_S ^ 2 * Real.sqrt γ_S) ≤ 1 / γ_S ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hγS 3) <| by
      have hsq : γ_S ≤ Real.sqrt γ_S := by
        simpa only [Real.sqrt_sq hγS.le] using Real.sqrt_le_sqrt (by nlinarith : γ_S ^ 2 ≤ γ_S)
      nlinarith [sq_nonneg γ_S, Real.sqrt_pos.mpr hγS]
  exact ⟨(abs_paramAlpha_sub_le hγS hγS1 ⟨hμ₁lo, hμ₁hi⟩ ⟨hν₁lo, hν₁hi'⟩ ⟨hμ₂lo, hμ₂hi⟩
      ⟨hν₂lo, hν₂hi'⟩).trans ((mul_le_mul (one_div_le_one_div_of_le (pow_pos hγS 3)
      (by nlinarith [pow_pos hγS 3])) hsum (by positivity) (by positivity)).trans_eq (by ring)),
    (abs_paramBeta_sub_le hγS ⟨hμ₁lo, hμ₁hi⟩ ⟨hν₁lo, hν₁hi'⟩ ⟨hμ₂lo, hμ₂hi⟩
      ⟨hν₂lo, hν₂hi'⟩).trans ((mul_le_mul (one_div_le_one_div_of_le (pow_pos hγS 3)
      (by nlinarith [sq_nonneg γ_S])) hsum (by positivity) (by positivity)).trans_eq (by ring)),
    (abs_paramGamma_sub_le hγS hγS1 ⟨hμ₁lo, hμ₁hi⟩ ⟨hν₁lo, hν₁hi'⟩ ⟨hμ₂lo, hμ₂hi⟩
      ⟨hν₂lo, hν₂hi'⟩).trans ((mul_le_mul hc3 hsum (by positivity) (by positivity)).trans_eq
      (by ring))⟩

private lemma norm_expectedSketchProj_le_one [IsProbabilityMeasure μ_S]
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) :
    ‖expectedSketchProj μ_S B id‖ ≤ 1 ∧ ‖1 - expectedSketchProj μ_S B id‖ ≤ 1 := by
  have hInt : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ sketchProj B M) μ_S :=
    integrable_sketchProj (μ := μ_S) hB aestronglyMeasurable_id
  refine ⟨?_, ?_⟩
  · rw [expectedSketchProj_def]; dsimp only [id_eq]
    simpa [integral_const, probReal_univ] using (norm_integral_le_integral_norm _).trans
      (integral_mono hInt.norm (integrable_const _) (norm_sketchProj_le_one hB))
  · rw [show (1 : Matrix (Fin d) (Fin d) ℝ) - expectedSketchProj μ_S B id =
        ∫ M, (1 - sketchProj B M) ∂μ_S by
      rw [expectedSketchProj_def]; dsimp only [id_eq]
      rw [integral_sub (integrable_const _) hInt, integral_const, probReal_univ, one_smul]]
    simpa [integral_const, probReal_univ] using (norm_integral_le_integral_norm _).trans
      (integral_mono ((integrable_const _).sub hInt).norm (integrable_const _)
        (norm_one_sub_sketchProj_le_one hB))

/-- **Expected marginal operator Lipschitz bound (`\eqref{equ:K_t-Kstar}`,
`appendix.tex:653–682`)**: there exists `C_op > 0` (depending only on `γ_H, γ_S, Υ_S, τ`) such that
`‖sketchExpectedMarginalOp μ_S τ B₁ - sketchExpectedMarginalOp μ_S τ B₂‖ ≤ C_op * ‖B₁ - B₂‖`. -/
theorem norm_sketchExpectedMarginalOp_sub_le [IsProbabilityMeasure μ_S]
    {γ_H γ_S Υ_S : ℝ} (hγH : 0 < γ_H) (hγS : 0 < γ_S) (hΥS : 0 < Υ_S)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) (τ : ℕ) :
    ∃ C_op > 0, ∀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ, B₁.IsSymm → B₂.IsSymm →
      γ_H • 1 ≤ B₁ → γ_H • 1 ≤ B₂ → γ_S • 1 ≤ expectedSketchProj μ_S B₁ id →
      γ_S • 1 ≤ expectedSketchProj μ_S B₂ id →
      ‖sketchExpectedMarginalOp μ_S τ B₁ - sketchExpectedMarginalOp μ_S τ B₂‖ ≤
        C_op * ‖B₁ - B₂‖ := by
  obtain ⟨C_p, hCp, hp_bd⟩ := abs_sketchParams_sub_le hγH hγS hΥS hInt_cond hΥ_S
  refine ⟨Real.sqrt 2 * ((τ : ℝ) + 1) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
      (6 + 2 / Real.sqrt γ_S) * (3 * C_p + 2 * Υ_S / γ_H), by positivity,
    fun B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo ↦ ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show sketchExpectedMarginalOp μ_S τ B₁ - sketchExpectedMarginalOp μ_S τ B₂ = 0 from
      Subsingleton.elim _ _, norm_zero]; positivity
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rcases (expectedSketchProj_and_param_bounds hB₁s hγS hZ₁lo).2.2.2.2.2.2 inferInstance with
    ⟨_, _, _, _, hα₁0, hα₁1, hβ₁0, hβ₁1, hγ₁0, hγ₁hi⟩
  rcases (expectedSketchProj_and_param_bounds hB₂s hγS hZ₂lo).2.2.2.2.2.2 inferInstance with
    ⟨_, _, _, _, hα₂0, hα₂1, hβ₂0, hβ₂1, hγ₂0, hγ₂hi⟩
  obtain ⟨hZ₁_1, h1Z₁_1⟩ := norm_expectedSketchProj_le_one (μ_S := μ_S) hB₁s
  obtain ⟨hZ₂_1, h1Z₂_1⟩ := norm_expectedSketchProj_le_one (μ_S := μ_S) hB₂s
  have h1 := norm_expectedMarginalOp_sub_le ⟨hα₁0.le, hα₁1.le⟩ ⟨hα₂0.le, hα₂1.le⟩
    ⟨hβ₁0, hβ₁1.le⟩ ⟨hβ₂0, hβ₂1.le⟩ ⟨zero_le_one.trans hγ₁0, hγ₁hi⟩
    ⟨zero_le_one.trans hγ₂0, hγ₂hi⟩ hZ₁_1 h1Z₁_1 hZ₂_1 h1Z₂_1 τ
  have h2 := norm_expectedBlockStep_sub_le (α₁ := sketchParamAlpha μ_S B₁)
    (β₂ := sketchParamBeta μ_S B₂) ⟨hα₂0.le, hα₂1.le⟩ ⟨hβ₁0, hβ₁1.le⟩
    ⟨zero_le_one.trans hγ₁0, hγ₁hi⟩ ⟨zero_le_one.trans hγ₂0, hγ₂hi⟩ hZ₁_1
    (Z₂ := expectedSketchProj μ_S B₂ id)
  obtain ⟨hαd, hβd, hγd⟩ := hp_bd B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo
  have hZd := norm_expectedSketchProj_sub_le hγH hB₁s hB₂s hB₁lo hB₂lo hInt_cond hΥ_S
  have hstep_le : ‖expectedBlockStep (sketchParamAlpha μ_S B₁) (sketchParamBeta μ_S B₁)
        (sketchParamGamma μ_S B₁) (expectedSketchProj μ_S B₁ id) -
      expectedBlockStep (sketchParamAlpha μ_S B₂) (sketchParamBeta μ_S B₂)
        (sketchParamGamma μ_S B₂) (expectedSketchProj μ_S B₂ id)‖ ≤
      (6 + 2 / Real.sqrt γ_S) * ((3 * C_p + 2 * Υ_S / γ_H) * ‖B₁ - B₂‖) :=
    h2.trans (mul_le_mul_of_nonneg_left (by linarith only [hαd, hβd, hγd, hZd]) (by positivity))
  have hbound : ‖sketchExpectedMarginalOp μ_S τ B₁ - sketchExpectedMarginalOp μ_S τ B₂‖ ≤
      Real.sqrt 2 * (τ : ℝ) * (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
        ((6 + 2 / Real.sqrt γ_S) * ((3 * C_p + 2 * Υ_S / γ_H) * ‖B₁ - B₂‖)) :=
    h1.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity))
  linarith only [hbound, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith : (τ : ℝ) ≤ (τ : ℝ) + 1) (Real.sqrt_nonneg 2))
    (show 0 ≤ (2 + 1 / Real.sqrt γ_S) ^ (τ - 1) *
      ((6 + 2 / Real.sqrt γ_S) * ((3 * C_p + 2 * Υ_S / γ_H) * ‖B₁ - B₂‖)) by positivity)]

private lemma norm_sketchBlockProd_sub_le {α₁ β₁ γ₁ α₂ β₂ γ₂ R : ℝ} (hR : 1 ≤ R)
    {Z₁ Z₂ : ℕ → Matrix (Fin d) (Fin d) ℝ} {k : ℕ}
    (h1 : ∀ j < k, ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j)‖ ≤ R)
    (h2 : ∀ j < k, ‖sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ ≤ R) :
    ‖sketchBlockProd α₁ β₁ γ₁ Z₁ k - sketchBlockProd α₂ β₂ γ₂ Z₂ k‖ ≤
      R ^ (k - 1) * ∑ j ∈ Finset.range k,
        ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j) - sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hprod1 : ∀ m ≤ k, ‖sketchBlockProd α₁ β₁ γ₁ Z₁ m‖ ≤ R ^ m := fun m hm ↦ by
    induction m with
    | zero => rw [sketchBlockProd_zero, pow_zero]; exact Matrix.l2_opNorm_one_le
    | succ m ih =>
      rw [sketchBlockProd_succ, pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (h1 m hm) (ih (Nat.le_of_succ_le hm))
        (norm_nonneg _) hR0)
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : sketchBlockProd α₁ β₁ γ₁ Z₁ (m + 1) - sketchBlockProd α₂ β₂ γ₂ Z₂ (m + 1) =
        (sketchBlockStep α₁ β₁ γ₁ (Z₁ m) - sketchBlockStep α₂ β₂ γ₂ (Z₂ m)) *
          sketchBlockProd α₁ β₁ γ₁ Z₁ m + sketchBlockStep α₂ β₂ γ₂ (Z₂ m) *
          (sketchBlockProd α₁ β₁ γ₁ Z₁ m - sketchBlockProd α₂ β₂ γ₂ Z₂ m) := by
      rw [sketchBlockProd_succ, sketchBlockProd_succ, Matrix.sub_mul, Matrix.mul_sub]; abel
    have ht1 := (norm_mul_le (sketchBlockStep α₁ β₁ γ₁ (Z₁ m) - sketchBlockStep α₂ β₂ γ₂ (Z₂ m))
      (sketchBlockProd α₁ β₁ γ₁ Z₁ m)).trans ((mul_le_mul_of_nonneg_left
      (hprod1 m (Nat.le_succ m)) (norm_nonneg _)).trans_eq (mul_comm _ _))
    have ht2 : ‖sketchBlockStep α₂ β₂ γ₂ (Z₂ m) *
        (sketchBlockProd α₁ β₁ γ₁ Z₁ m - sketchBlockProd α₂ β₂ γ₂ Z₂ m)‖ ≤
        R ^ m * ∑ j ∈ Finset.range m,
          ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j) - sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ := by
      cases m with
      | zero => simp
      | succ n =>
        have hih := ih (fun j hj ↦ h1 j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ h2 j (Nat.lt_succ_of_lt hj)) (fun r hr ↦ hprod1 r (hr.trans (Nat.le_succ _)))
        rw [Nat.add_sub_cancel] at hih
        exact ((norm_mul_le _ _).trans (mul_le_mul (h2 (n + 1) (Nat.lt_succ_self _)) hih
          (norm_nonneg _) hR0)).trans_eq (by rw [pow_succ', mul_assoc])
    rw [hsplit, Nat.add_sub_cancel, Finset.sum_range_succ, mul_add]
    exact (norm_add_le _ _).trans (by linarith only [ht1, ht2])

/-- **Pointwise random marginal operator perturbation (`\eqref{equ:89'}`,
`appendix.tex:1831–1847`)**: there exists `C_rand > 0` (depending only on `γ_H, γ_S, Υ_S, τ`)
such that for every sketching tuple `S_tuple`,
`‖sketchMarginalOpOfTuple μ_S τ B₁ S_tuple - sketchMarginalOpOfTuple μ_S τ B₂ S_tuple‖ ≤
  C_rand * ‖B₁ - B₂‖ * (1 + ∑ j : Fin τ, ‖S_tuple j‖ * ‖(S_tuple j).pinv‖)`. -/
theorem norm_sketchMarginalOpOfTuple_sub_le [IsProbabilityMeasure μ_S]
    {γ_H γ_S Υ_S : ℝ} (hγH : 0 < γ_H) (hγS : 0 < γ_S) (hΥS : 0 < Υ_S)
    (hInt_cond : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S)
    (hΥ_S : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S) (τ : ℕ) :
    ∃ C_rand > 0, ∀ B₁ B₂ : Matrix (Fin d) (Fin d) ℝ, B₁.IsSymm → B₂.IsSymm →
      γ_H • 1 ≤ B₁ → γ_H • 1 ≤ B₂ → γ_S • 1 ≤ expectedSketchProj μ_S B₁ id →
      γ_S • 1 ≤ expectedSketchProj μ_S B₂ id → ∀ S_tuple : Fin τ → Matrix (Fin d) (Fin s) ℝ,
        ‖sketchMarginalOpOfTuple μ_S τ B₁ S_tuple - sketchMarginalOpOfTuple μ_S τ B₂ S_tuple‖ ≤
          C_rand * ‖B₁ - B₂‖ * (1 + ∑ j : Fin τ, ‖S_tuple j‖ * ‖(S_tuple j).pinv‖) := by
  obtain ⟨C_p, hCp, hp_bd⟩ := abs_sketchParams_sub_le hγH hγS hΥS hInt_cond hΥ_S
  set R : ℝ := 2 + 1 / Real.sqrt γ_S; set M_c : ℝ := max ((τ : ℝ) * (3 * C_p) + 1) (2 / γ_H)
  set C_rand : ℝ := Real.sqrt 2 * R ^ (τ - 1) * (6 + 2 / Real.sqrt γ_S) * M_c
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [show (0 : ℝ) ≤ 1 / Real.sqrt γ_S by positivity]
  have hMc_pos : 0 < M_c := lt_of_lt_of_le (by positivity : 0 < 2 / γ_H) (le_max_right _ _)
  refine ⟨C_rand, by dsimp only [C_rand, R]; positivity,
    fun B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo S_tuple ↦ ?_⟩
  set S_sum := ∑ j : Fin τ, ‖S_tuple j‖ * ‖(S_tuple j).pinv‖
  have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show sketchMarginalOpOfTuple μ_S τ B₁ S_tuple -
        sketchMarginalOpOfTuple μ_S τ B₂ S_tuple = 0 from Subsingleton.elim _ _, norm_zero]
    have : 0 ≤ C_rand := by dsimp only [C_rand, R]; positivity
    positivity
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set α₁ := sketchParamAlpha μ_S B₁; set β₁ := sketchParamBeta μ_S B₁
  set γ₁ := sketchParamGamma μ_S B₁; set α₂ := sketchParamAlpha μ_S B₂
  set β₂ := sketchParamBeta μ_S B₂; set γ₂ := sketchParamGamma μ_S B₂
  rcases (expectedSketchProj_and_param_bounds hB₁s hγS hZ₁lo).2.2.2.2.2.2 inferInstance with
    ⟨_, _, _, _, hα₁0, hα₁1, hβ₁0, hβ₁1, hγ₁0, hγ₁hi⟩
  rcases (expectedSketchProj_and_param_bounds hB₂s hγS hZ₂lo).2.2.2.2.2.2 inferInstance with
    ⟨_, _, _, _, hα₂0, hα₂1, hβ₂0, hβ₂1, hγ₂0, hγ₂hi⟩
  obtain ⟨hαd, hβd, hγd⟩ := hp_bd B₁ B₂ hB₁s hB₂s hB₁lo hB₂lo hZ₁lo hZ₂lo
  let Z₁ : ℕ → Matrix (Fin d) (Fin d) ℝ :=
    fun j ↦ if h : j < τ then sketchProj B₁ (S_tuple ⟨j, h⟩) else 0
  let Z₂ : ℕ → Matrix (Fin d) (Fin d) ℝ :=
    fun j ↦ if h : j < τ then sketchProj B₂ (S_tuple ⟨j, h⟩) else 0
  have hstep1 : ∀ j < τ, ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j)‖ ≤ R := fun j hj ↦ by
    simp only [Z₁, hj, ↓reduceDIte]
    exact (norm_sketchBlockStep_le ⟨hα₁0.le, hα₁1.le⟩ ⟨hβ₁0, hβ₁1.le⟩ (zero_le_one.trans hγ₁0)
      (norm_sketchProj_le_one hB₁s _) (norm_one_sub_sketchProj_le_one hB₁s _)).trans (by linarith)
  have hstep2 : ∀ j < τ, ‖sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ ≤ R := fun j hj ↦ by
    simp only [Z₂, hj, ↓reduceDIte]
    exact (norm_sketchBlockStep_le ⟨hα₂0.le, hα₂1.le⟩ ⟨hβ₂0, hβ₂1.le⟩ (zero_le_one.trans hγ₂0)
      (norm_sketchProj_le_one hB₂s _) (norm_one_sub_sketchProj_le_one hB₂s _)).trans (by linarith)
  have hdiff_blk : sketchMarginalOpOfTuple μ_S τ B₁ S_tuple -
      sketchMarginalOpOfTuple μ_S τ B₂ S_tuple =
      (sketchBlockProd α₁ β₁ γ₁ Z₁ τ - sketchBlockProd α₂ β₂ γ₂ Z₂ τ).toBlocks₁₁ +
      (sketchBlockProd α₁ β₁ γ₁ Z₁ τ - sketchBlockProd α₂ β₂ γ₂ Z₂ τ).toBlocks₁₂ := by
    change sketchMarginalOp α₁ β₁ γ₁ Z₁ τ - sketchMarginalOp α₂ β₂ γ₂ Z₂ τ = _
    ext i j; simp only [sketchMarginalOp_def, Matrix.sub_apply, Matrix.add_apply, toBlocks₁₁,
      toBlocks₁₂, Matrix.of_apply]; ring
  have hterm : ∀ j ∈ Finset.range τ,
      ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j) - sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ ≤
        (6 + 2 / Real.sqrt γ_S) * (3 * C_p * ‖B₁ - B₂‖ + (2 / γ_H) * ‖B₁ - B₂‖ *
          (if h : j < τ then ‖S_tuple ⟨j, h⟩‖ * ‖(S_tuple ⟨j, h⟩).pinv‖ else 0)) := fun j hj ↦ by
    have hjlt : j < τ := Finset.mem_range.mp hj; simp only [Z₁, Z₂, hjlt, ↓reduceDIte]
    have hb := norm_expectedBlockStep_sub_le (α₁ := α₁) (β₂ := β₂) ⟨hα₂0.le, hα₂1.le⟩
      ⟨hβ₁0, hβ₁1.le⟩ ⟨zero_le_one.trans hγ₁0, hγ₁hi⟩ ⟨zero_le_one.trans hγ₂0, hγ₂hi⟩
      (norm_sketchProj_le_one hB₁s (S_tuple ⟨j, hjlt⟩)) (Z₂ := sketchProj B₂ (S_tuple ⟨j, hjlt⟩))
    have hZ_pt := norm_sketchProj_sub_div_le hγH hB₁s hB₂s hB₁lo hB₂lo (S_tuple ⟨j, hjlt⟩)
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith only [hαd, hβd, hγd, hZ_pt])
      (by positivity))
  have hsum_bd : ∑ j ∈ Finset.range τ,
      ‖sketchBlockStep α₁ β₁ γ₁ (Z₁ j) - sketchBlockStep α₂ β₂ γ₂ (Z₂ j)‖ ≤
      (6 + 2 / Real.sqrt γ_S) *
        ((τ : ℝ) * (3 * C_p) * ‖B₁ - B₂‖ + (2 / γ_H) * ‖B₁ - B₂‖ * S_sum) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.mul_sum,
      show ∑ j ∈ Finset.range τ,
          (if h : j < τ then ‖S_tuple ⟨j, h⟩‖ * ‖(S_tuple ⟨j, h⟩).pinv‖ else 0) = S_sum by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]]
    ring
  have hmax_bd : (τ : ℝ) * (3 * C_p) * ‖B₁ - B₂‖ + (2 / γ_H) * ‖B₁ - B₂‖ * S_sum ≤
      M_c * ‖B₁ - B₂‖ * (1 + S_sum) := by
    linarith only [
      mul_le_mul_of_nonneg_right ((by linarith : (τ : ℝ) * (3 * C_p) ≤ (τ : ℝ) * (3 * C_p) + 1
        ).trans (le_max_left _ (2 / γ_H))) (norm_nonneg (B₁ - B₂)),
      mul_le_mul_of_nonneg_right (le_max_right ((τ : ℝ) * (3 * C_p) + 1) (2 / γ_H))
        (mul_nonneg (norm_nonneg (B₁ - B₂)) hS_nn),
      show M_c * ‖B₁ - B₂‖ * (1 + S_sum) = M_c * ‖B₁ - B₂‖ + M_c * (‖B₁ - B₂‖ * S_sum) by ring]
  rw [hdiff_blk]
  exact ((norm_toBlocks₁₁_add_toBlocks₁₂_le _).trans <| mul_le_mul_of_nonneg_left
    ((norm_sketchBlockProd_sub_le hR1 hstep1 hstep2).trans <| mul_le_mul_of_nonneg_left
      (hsum_bd.trans <| mul_le_mul_of_nonneg_left hmax_bd (by positivity))
      (by dsimp only [R]; positivity)) (Real.sqrt_nonneg 2)).trans_eq
    (by dsimp only [C_rand, M_c, S_sum]; ring)

end SketchingLipschitzBounds

/-! ### 2. Lemma 4.1 (`lem:converge_rate_and_Bt_converge`) and Hessian Average $L^2$ Bound -/

section HessianAvgConvergence

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d s τ : ℕ}
  {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L C_g1 C_g2 γ_S Υ_S C_φ φ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
  {B₀ : Matrix (Fin d) (Fin d) ℝ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

private lemma norm_le_of_smul_bounds {M : Matrix (Fin d) (Fin d) ℝ} {γ_H Υ_H : ℝ}
    (hγH : 0 < γ_H) (hγΥ : γ_H ≤ Υ_H) (hlo : γ_H • 1 ≤ M) (hhi : M ≤ Υ_H • 1) : ‖M‖ ≤ Υ_H := by
  have hpd := posDef_of_smul_one_le hγH hlo
  have heq : ‖M‖ = hpd.posSemidef.isHermitian.isSymm.maxEigenvalue :=
    hpd.posSemidef.maxEigenvalue_eq_l2_opNorm.symm
  rw [heq]; rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]; linarith
  · have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine hpd.posSemidef.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simpa [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg]
      using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg c

private lemma continuous_hessian_of_obj
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) : Continuous H :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Υ_L, hf.2.2.1⟩) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hf.2.2.2.2.2 x y).continuous

private noncomputable def matToFrob (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d × Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (fun p : Fin d × Fin d ↦ M p.1 p.2),
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma norm_matToFrob_sq (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matToFrob d M‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; rfl

private lemma norm_le_norm_matToFrob (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖M‖ ≤ ‖matToFrob d M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_matToFrob_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)

private lemma norm_matToFrob_sq_le (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖matToFrob d M‖ ^ 2 ≤ (d : ℝ) * ‖M‖ ^ 2 := by
  rw [norm_matToFrob_sq, Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ = 1 := (sq_eq_one_iff.mp (by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [e, Pi.single_apply])).resolve_right
    (by linarith [norm_nonneg e])
  have hcol : ∑ i : Fin d, (M i j) ^ 2 = ‖M.toEuclideanLin e‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (M i j) ^ 2 = ((M *ᵥ e.ofLp) i) ^ 2; simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  rw [hcol]; have h1 := M.l2_opNorm_mulVec e; rw [he, mul_one] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1

private lemma isMartingaleDifference_hessianFrob [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hx_meas : ∀ t, Measurable[ℱ t] (x t))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω)) :
    IsMartingaleDifference (fun t ω ↦ matToFrob d (H_est t ω - H (x t ω))) ℱ P ∧
      (∀ t, MemLp (fun ω ↦ matToFrob d (H_est t ω - H (x t ω))) 2 P) ∧
      ∀ t ω, ‖matToFrob d (H_est t ω - H (x t ω))‖ ^ 2 ≤ (d : ℝ) * (2 * Υ_H) ^ 2 := by
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1
  have hfrob_sq : ∀ t ω, ‖matToFrob d (H_est t ω - H (x t ω))‖ ^ 2 ≤ (d : ℝ) * (2 * Υ_H) ^ 2 :=
    fun t ω ↦ (norm_matToFrob_sq_le _).trans <| mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr <| ((norm_sub_le _ _).trans <| add_le_add
        (norm_le_of_smul_bounds hγH hf.2.1.le (hH_bd t ω).2.1 (hH_bd t ω).2.2)
        (norm_le_of_smul_bounds hγH hf.2.1.le (hf.2.2.2.2.1 (x t ω)).1
          (hf.2.2.2.2.1 (x t ω)).2)).trans_eq (by ring)) (Nat.cast_nonneg d)
  have hHx_sm : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ H (x t ω)) := fun t ↦
    ((continuous_hessian_of_obj hf).measurable.comp (hx_meas t)).stronglyMeasurable
  have hHest_int : ∀ t, Integrable (H_est t) P := fun t ↦
    Integrable.of_bound ((hH_meas t).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable Υ_H
      (Eventually.of_forall fun ω ↦
        norm_le_of_smul_bounds hγH hf.2.1.le (hH_bd t ω).2.1 (hH_bd t ω).2.2)
  have hHx_int : ∀ t, Integrable (fun ω ↦ H (x t ω)) P := fun t ↦
    Integrable.of_bound ((hHx_sm t).mono (ℱ.le t)).aestronglyMeasurable Υ_H
      (Eventually.of_forall fun ω ↦
        norm_le_of_smul_bounds hγH hf.2.1.le (hf.2.2.2.2.1 (x t ω)).1 (hf.2.2.2.2.1 (x t ω)).2)
  have hsm_succ : ∀ t,
      StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ matToFrob d (H_est t ω - H (x t ω))) := fun t ↦
    (matToFrob d).continuous.comp_stronglyMeasurable
      ((hH_meas t).stronglyMeasurable.sub ((hHx_sm t).mono (ℱ.mono (Nat.le_succ t))))
  have hL2 : ∀ t, MemLp (fun ω ↦ matToFrob d (H_est t ω - H (x t ω))) 2 P := fun t ↦
    (memLp_two_iff_integrable_sq_norm
      ((hsm_succ t).mono (ℱ.le (t + 1))).aestronglyMeasurable).mpr <|
      Integrable.of_bound (((hsm_succ t).mono (ℱ.le (t + 1))).norm.pow 2).aestronglyMeasurable _
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hfrob_sq t ω)
  refine ⟨isMartingaleDifference_iff.mpr ⟨hsm_succ, fun t ↦ (hL2 t).integrable one_le_two,
    fun t ↦ ?_⟩, hL2, hfrob_sq⟩
  have hce_sub : P[H_est t - fun ω ↦ H (x t ω) | ℱ t] =ᵐ[P] 0 := by
    have h2 := condExp_of_stronglyMeasurable (ℱ.le t) (hHx_sm t) (hHx_int t)
    filter_upwards [condExp_sub (hHest_int t) (hHx_int t) (ℱ t), hH_unbiased t] with ω hs hu
    rw [hs, Pi.sub_apply, hu, h2, sub_self]; rfl
  filter_upwards [((matToFrob d).comp_condExp_comm ((hHest_int t).sub (hHx_int t)) (m := ℱ t)).symm,
    hce_sub] with ω hc hz
  change P[(matToFrob d) ∘ (H_est t - fun ω' ↦ H (x t ω')) | ℱ t] ω = 0
  rw [hc, Function.comp_apply, hz, Pi.zero_apply, map_zero]

/-- **Frobenius-martingale $L^2$ Hessian average noise bound (`\eqref{equ:B_t_local_rate_term1}`,
`appendix.tex:832–837`)**: for every `t ≥ 1`,
`∫ ω, ‖((1 : ℝ) / t) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P ≤
  (4 * d * Υ_H ^ 2) / t`. -/
theorem integral_norm_hessianAvg_noise_sq_le [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hx_meas : ∀ t, Measurable[ℱ t] (x t))
    (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω)) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P ≤
      (4 * (d : ℝ) * Υ_H ^ 2) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  obtain ⟨hmd, hL2, hfrob_sq⟩ :=
    isMartingaleDifference_hessianFrob hf hx_meas hH_meas hH_bd hH_unbiased
  let D : ℕ → Ω → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun i ω ↦ matToFrob d (H_est i ω - H (x i ω))
  have hsum_bd : ∫ ω, ‖martingaleSum D t ω‖ ^ 2 ∂P ≤ (t : ℝ) * ((d : ℝ) * (2 * Υ_H) ^ 2) := by
    rw [hmd.integral_norm_martingaleSum_sq_eq hL2 t]
    exact (Finset.sum_le_sum fun i _ ↦ by
      simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
        integral_mono ((memLp_two_iff_integrable_sq_norm (hL2 i).aestronglyMeasurable).mp (hL2 i))
          (integrable_const _) (hfrob_sq i)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hS_L2 : MemLp (martingaleSum D t) 2 P := by
    rw [show martingaleSum D t = weightedNoiseSum (fun _ _ ↦ (1 : ℝ)) D t from
      funext fun ω ↦ by rw [martingaleSum_def, weightedNoiseSum_def]; simp]
    exact memLp_weightedNoiseSum (fun k ↦ by simpa only [one_smul] using hL2 k) t
  have hS_sq_int := (memLp_two_iff_integrable_sq_norm hS_L2.aestronglyMeasurable).mp hS_L2
  have hpt : ∀ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ≤
      ((1 : ℝ) / (t : ℝ) ^ 2) * ‖martingaleSum D t ω‖ ^ 2 := fun ω ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, _root_.one_div_pow,
      martingaleSum_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := norm_le_norm_matToFrob (∑ i ∈ Finset.range t, (H_est i ω - H (x i ω)))
    rw [map_sum] at h1; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
  have hm : StronglyMeasurable (fun ω ↦
      ((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))) := by
    refine (continuous_const_smul ((1 : ℝ) / (t : ℝ))).comp_stronglyMeasurable ?_
    rw [show (fun ω ↦ ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))) =
        ∑ i ∈ Finset.range t, fun ω ↦ H_est i ω - H (x i ω) by ext; simp]
    exact Finset.stronglyMeasurable_sum _ fun i _ ↦
      ((hH_meas i).mono (ℱ.le (i + 1)) le_rfl).stronglyMeasurable.sub
        ((continuous_hessian_of_obj hf).measurable.comp
          ((hx_meas i).mono (ℱ.le i) le_rfl)).stronglyMeasurable
  have hlhs_int : Integrable (fun ω ↦
      ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2) P :=
    (hS_sq_int.const_mul ((1 : ℝ) / (t : ℝ) ^ 2)).mono' (hm.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt ω)
  calc ∫ ω, ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖ ^ 2 ∂P
      ≤ ∫ ω, ((1 : ℝ) / (t : ℝ) ^ 2) * ‖martingaleSum D t ω‖ ^ 2 ∂P :=
        integral_mono hlhs_int (hS_sq_int.const_mul _) hpt
    _ = ((1 : ℝ) / (t : ℝ) ^ 2) * ∫ ω, ‖martingaleSum D t ω‖ ^ 2 ∂P := integral_const_mul _ _
    _ ≤ ((1 : ℝ) / (t : ℝ) ^ 2) * ((t : ℝ) * ((d : ℝ) * (2 * Υ_H) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = (4 * (d : ℝ) * Υ_H ^ 2) / (t : ℝ) := by field_simp [ht_pos.ne']; ring

/-- Limiting sketching projection lower bound $Z^\star \succeq \gamma_S I$ derived from
$B_t \xrightarrow{\text{a.s.}} B^\star$, Assumption 3.4 ($q_S = 1$), and closedness of the
positive-semidefinite cone (`appendix.tex:691`). -/
theorem expectedSketchProj_lo_of_ae_tendsto [IsProbabilityMeasure P]
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    {Bstar : Matrix (Fin d) (Fin d) ℝ} (hγH : 0 < γ_H) (hBs : Bstar.IsSymm)
    (hBlo : γ_H • 1 ≤ Bstar) (hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω)
    (hB_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ B t ω) atTop (𝓝 Bstar)) :
    γ_S • 1 ≤ expectedSketchProj μ_S Bstar id := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1
  have hZ_all : ∀ᵐ ω ∂P, ∀ t, γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id :=
    ae_all_iff.mpr fun t ↦ (hSketch.2.2.2.2.2.2 t).2.2.2.2
  obtain ⟨ω, hBω, hZω⟩ := (hB_ae.and hZ_all).exists
  have hZ_tend : Tendsto (fun t ↦ expectedSketchProj μ_S (B t ω) id) atTop
      (𝓝 (expectedSketchProj μ_S Bstar id)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦
      norm_expectedSketchProj_sub_le hγH (hB_bd t ω).1 hBs (hB_bd t ω).2 hBlo hInt_c hΥ_c) ?_
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hBω).const_mul (2 * Υ_S / γ_H)
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_expectedSketchProj hBs).sub (isSymm_one.smul γ_S)))
    fun v ↦ ?_
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  have hquad_tend : Tendsto (fun t ↦ v ⬝ᵥ (expectedSketchProj μ_S (B t ω) id *ᵥ v)) atTop
      (𝓝 (v ⬝ᵥ (expectedSketchProj μ_S Bstar id *ᵥ v))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hvv_nn : 0 ≤ v ⬝ᵥ v := by
      have : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      linarith [sq_nonneg ‖WithLp.toLp 2 v‖]
    obtain ⟨N, hN⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hZ_tend).eventually
      (gt_mem_nhds (div_pos hε (by linarith : 0 < v ⬝ᵥ v + 1)))).exists_forall_of_atTop
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq, ← dotProduct_sub, ← sub_mulVec]
    calc |v ⬝ᵥ ((expectedSketchProj μ_S (B t ω) id - expectedSketchProj μ_S Bstar id) *ᵥ v)|
        ≤ ‖expectedSketchProj μ_S (B t ω) id - expectedSketchProj μ_S Bstar id‖ * (v ⬝ᵥ v) :=
          abs_dotProduct_mulVec_le_norm_mul _ _
      _ ≤ ‖expectedSketchProj μ_S (B t ω) id - expectedSketchProj μ_S Bstar id‖ * (v ⬝ᵥ v + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (v ⬝ᵥ v + 1)) * (v ⬝ᵥ v + 1) :=
          mul_lt_mul_of_pos_right (hN t ht) (by linarith)
      _ = ε := div_mul_cancel₀ ε (by linarith)
  exact ge_of_tendsto' hquad_tend fun t ↦ by
    have hpsd := (Matrix.le_iff.mp (hZω t)).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, sub_nonneg] at hpsd
    exact hpsd

/-- **Lemma 4.1 (`\label{lem:converge_rate_and_Bt_converge}`, `main.tex:422–426`,
`appendix.tex:530–683`)**: almost-sure convergence of `B t → H xStar`, `(α_t, β_t, γ_t)`, and
`K_t → K⋆`. -/
theorem tendsto_hessianAvg_and_sketchOps_ae [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 2 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ B t ω) atTop (𝓝 (H xStar))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ sketchParamAlpha μ_S (B t ω)) atTop
        (𝓝 (sketchParamAlpha μ_S (H xStar)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ sketchParamBeta μ_S (B t ω)) atTop
        (𝓝 (sketchParamBeta μ_S (H xStar)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ sketchParamGamma μ_S (B t ω)) atTop
        (𝓝 (sketchParamGamma μ_S (H xStar)))) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ sketchExpectedMarginalOp μ_S τ (B t ω)) atTop
        (𝓝 (sketchExpectedMarginalOp μ_S τ (H xStar)))) := by
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hγH := hf.1; have hγS := hSketch.2.1; have hΥS := hSketch.2.2.1
  have hx_meas := htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
    (fun i ↦ (hSketch.2.2.2.2.2.2 i).2.2.1)
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad hSketch htraj hB₀s hB₀
    hH_meas hH_bd hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  obtain ⟨hmd, hL2, hfrob_sq⟩ :=
    isMartingaleDifference_hessianFrob hf hx_meas hH_meas hH_bd hH_unbiased
  have hslln := hmd.ae_tendsto_inv_succ_smul_martingaleSum_zero hL2
    ⟨(d : ℝ) * (2 * Υ_H) ^ 2, fun n ↦ by
      simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, one_mul] using
        integral_mono ((memLp_two_iff_integrable_sq_norm (hL2 n).aestronglyMeasurable).mp (hL2 n))
          (integrable_const _) (hfrob_sq n)⟩
  have hB_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ B t ω) atTop (𝓝 (H xStar)) := by
    filter_upwards [hx_ae, hslln] with ω hxω hmω; rw [tendsto_iff_norm_sub_tendsto_zero]
    have hces : Tendsto (fun t : ℕ ↦ (Υ_L / (t : ℝ)) * ∑ i ∈ Finset.range t, ‖x i ω - xStar‖)
        atTop (𝓝 0) := by
      have h1 := (IsRegularMatrix.tendsto_toeplitzTransform (W := Filter.cesaroKernel)
        (tendsto_iff_norm_sub_tendsto_zero.mp hxω)).const_mul Υ_L
      rw [mul_zero] at h1
      exact h1.congr fun t ↦ by rw [Filter.toeplitzTransform_cesaroKernel, smul_eq_mul]; ring
    have hmart : Tendsto (fun t : ℕ ↦
        ‖((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω))‖) atTop (𝓝 0) := by
      have hratio : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) / (t : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun t : ℕ ↦ (1 : ℝ) + (t : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [add_zero] at h1
        refine h1.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun t ht ↦ ?_)
        have ht0 : (t : ℝ) ≠ 0 := by positivity
        field_simp [ht0]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [norm_zero, mul_zero] using hratio.mul hmω.norm)
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
      have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hle := norm_le_norm_matToFrob
        (((1 : ℝ) / (t : ℝ)) • ∑ i ∈ Finset.range t, (H_est i ω - H (x i ω)))
      rw [map_smul, map_sum] at hle; refine hle.trans_eq ?_
      rw [martingaleSum_def, norm_smul, Real.norm_of_nonneg (by positivity), norm_smul,
        Real.norm_of_nonneg (by positivity), ← mul_assoc]
      congr 1; field_simp [ht0.ne', (by positivity : (t : ℝ) + 1 ≠ 0)]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using hmart.add hces)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    rw [htraj.2.1 t ω]
    exact norm_hessianAvg_sub_le B₀ (fun i ↦ H_est i ω) H (fun i ↦ x i ω) xStar
      (fun y ↦ hf.2.2.2.2.2 y xStar) ht
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ Υ_S := by
    simpa only [Real.rpow_one] using hSketch.2.2.2.2.2.1
  obtain ⟨C_p, _, hp_bd⟩ := abs_sketchParams_sub_le hγH hγS hΥS hInt_c hΥ_c
  obtain ⟨C_op, _, hop_bd⟩ := norm_sketchExpectedMarginalOp_sub_le hγH hγS hΥS hInt_c hΥ_c τ
  have hZ_all : ∀ᵐ ω ∂P, ∀ t, γ_S • 1 ≤ expectedSketchProj μ_S (B t ω) id :=
    ae_all_iff.mpr fun t ↦ (hSketch.2.2.2.2.2.2 t).2.2.2.2
  have hB_bd : ∀ t ω, (B t ω).IsSymm ∧ γ_H • 1 ≤ B t ω := fun t ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t
    rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1⟩
  have hBs := (hf.2.2.2.1.2 xStar).2; have hBlo := (hf.2.2.2.2.1 xStar).1
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_lo_of_ae_tendsto hSketch hγH hBs hBlo hB_bd hB_ae
  have hlip : ∀ {E : Type} [SeminormedAddCommGroup E] (F : Matrix (Fin d) (Fin d) ℝ → E) (C : ℝ),
      (∀ B₁, B₁.IsSymm → γ_H • 1 ≤ B₁ → γ_S • 1 ≤ expectedSketchProj μ_S B₁ id →
        ‖F B₁ - F (H xStar)‖ ≤ C * ‖B₁ - H xStar‖) →
      ∀ᵐ ω ∂P, Tendsto (fun t ↦ F (B t ω)) atTop (𝓝 (F (H xStar))) := fun F C hC ↦ by
    filter_upwards [hB_ae, hZ_all] with ω hBω hZω; rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ hC (B t ω) (hB_bd t ω).1 (hB_bd t ω).2 (hZω t))
      (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hBω).const_mul C)
  exact ⟨hB_ae,
    hlip _ C_p fun B₁ hs hlo hZ ↦ (hp_bd B₁ (H xStar) hs hBs hlo hBlo hZ hZstar_lo).1,
    hlip _ C_p fun B₁ hs hlo hZ ↦ (hp_bd B₁ (H xStar) hs hBs hlo hBlo hZ hZstar_lo).2.1,
    hlip _ C_p fun B₁ hs hlo hZ ↦ (hp_bd B₁ (H xStar) hs hBs hlo hBlo hZ hZstar_lo).2.2,
    hlip _ C_op fun B₁ hs hlo hZ ↦ hop_bd B₁ (H xStar) hs hBs hlo hBlo hZ hZstar_lo⟩

/-- Corollary of Lemma 4.1 (`appendix.tex:691`): under the standing online Newton assumptions
with $q_S = 1$, the limiting sketching projection satisfies $Z^\star \succeq \gamma_S I$. -/
theorem expectedSketchProj_xStar_lo_of_onlineNewton [IsProbabilityMeasure P]
    (hf : IsStronglyConvexSmoothObjective f H γ_H Υ_H Υ_L) (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 2 C_g1 C_g2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S) (hB₀s : B₀.IsSymm)
    (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1) (hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t))
    (hH_bd : ∀ t ω, (H_est t ω).IsSymm ∧ γ_H • 1 ≤ H_est t ω ∧ H_est t ω ≤ Υ_H • 1)
    (hH_unbiased : ∀ t, P[H_est t | ℱ t] =ᵐ[P] fun ω ↦ H (x t ω))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hInt0 : Integrable (fun ω ↦ f (x 0 ω) - f xStar) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
  expectedSketchProj_lo_of_ae_tendsto hSketch hf.1 (hf.2.2.2.1.2 xStar).2 (hf.2.2.2.2.1 xStar).1
    (fun t ω ↦ by
      have hb := hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀ (fun i ↦ hH_bd i ω) t
      rw [htraj.2.1 t ω]; exact ⟨hb.1, hb.2.1⟩)
    (tendsto_hessianAvg_and_sketchOps_ae hf hxStar hGrad hSketch htraj hB₀s hB₀ hH_meas hH_bd
      hH_unbiased hCφ hφ1 hφ2 hInt0 hτ hτ_cond).1

end HessianAvgConvergence

end Papers.arxiv_2604_23436
