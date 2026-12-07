/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyn Kuketayev, "Connecting Riemannian
   Geometry and Statistical Inference for Correlation Matrices", arXiv:2608.27209,
   https://arxiv.org/abs/2608.27209v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.QuotientAffineDistance

/-!
# Quotient-Affine Metric and Jennrich's Quadratic Form Identity

This module under standard Lean axioms formalizes Sections 2 and 3 (and Equation (6) of
Section 4) of Argyn Kuketayev, *"Connecting Riemannian Geometry and Statistical Inference for
Correlation Matrices"* (`arXiv:2608.27209`):

* **Section 2 (Bivariate case)**: Closed-form quotient-affine metric
  `g^Q_{C(ρ)}(Y, Y) = 2 Y_{01}^2 / (1 - ρ^2)^2` and distance
  `d_Q(C(ρ₁), C(ρ₂)) = √2 |arctanh ρ₂ - arctanh ρ₁|`.
* **Section 3 (Proposition 1 & Schur complement)**: Exact quadratic-form identity
  `χ²_J(Y, C) = (1 / 2) g^Q_C(Y, Y)` for every `C ∈ Cor_+(p)` and `Y ∈ T_C Cor_+(p)`,
  together with the Gaussian Fisher metric `I_S = (1 / 2) G_S`, vertical log-scale inner
  products `I_C(E_k, E_l) = T(C)_{kl}`, horizontal information
  `I_eff(Y₁, Y₂) = I_C(Y₁^hor, Y₂^hor)`, and the Schur-complement identity
  `I_eff(Y, Y) = (1 / 2) g^Q_C(Y, Y) = χ²_J(Y, C)`.
* **Section 4, Equation (6)**: Two-sample Jennrich statistic
  `J_n = χ²_J(X_n, R̄) = (a_n / 2) g^Q_{R̄}(R₁ - R₂, R₁ - R₂)`.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2608_27209

/-! ### Section 2: The bivariate `p = 2` case -/

section Bivariate

/-- Closed-form quotient-affine metric on a bivariate correlation matrix `C(ρ)` (`ρ ∈ (-1, 1)`)
evaluated on a tangent vector `Y ∈ T_{C(ρ)} Cor_+(2)`:
`g^Q_{C(ρ)}(Y, Y) = 2 Y_{01}^2 / (1 - ρ^2)^2`. -/
theorem bivariateQuotientAffineMetric (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1)
    (Y : Matrix (Fin 2) (Fin 2) ℝ) (hY : PosDefCorrMatrix.IsTangent Y) :
    (PosDefCorrMatrix.bivariate ρ hρ : PosDefMatrix (Fin 2)).quotientAffineMetric Y Y =
      2 * Y 0 1 ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  let C : PosDefMatrix (Fin 2) := PosDefCorrMatrix.bivariate ρ hρ
  have h1ρ : 1 - ρ ^ 2 ≠ 0 := by nlinarith [hρ.1, hρ.2]
  have hY00 : Y 0 0 = 0 := hY.2 0
  have hY11 : Y 1 1 = 0 := hY.2 1
  have hY10 : Y 1 0 = Y 0 1 := hY.1.apply 0 1
  have hC00 : (C : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := rfl
  have hC01 : (C : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = ρ := rfl
  have hC10 : (C : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = ρ := rfl
  have hC11 : (C : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := rfl
  have hCinv : (C : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ (if i = j then 1 else -ρ) / (1 - ρ ^ 2) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hC00, hC01, hC10, hC11] <;> field_simp <;> ring
  have hT : C.scaleInfoMatrix =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (2 - ρ ^ 2) / (1 - ρ ^ 2) else -(ρ ^ 2) / (1 - ρ ^ 2) := by
    ext i j
    simp only [PosDefMatrix.scaleInfoMatrix_apply, hCinv, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [hC00, hC01, hC10, hC11] <;> field_simp <;> ring
  have hTinv : (C.scaleInfoMatrix)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (2 - ρ ^ 2) / 4 else (ρ ^ 2) / 4 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hT]
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  change C.quotientAffineMetric Y Y = 2 * Y 0 1 ^ 2 / (1 - ρ ^ 2) ^ 2
  rw [PosDefMatrix.quotientAffineMetric_def, PosDefMatrix.traceMetric_def]
  simp only [PosDefMatrix.diagInvMul_apply, hCinv, hTinv, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, trace, diag_apply, Matrix.of_apply, Fin.sum_univ_two, hY00, hY11, hY10]
  simp only [↓reduceIte, zero_ne_one, one_ne_zero]
  field_simp [h1ρ]
  ring

/-- Closed-form quotient-affine distance between two bivariate correlation matrices
(Section 2, quoting Thanwerdas and Pennec 2021, Theorem 6):
`d_Q(C(ρ₁), C(ρ₂)) = √2 |z(ρ₂) - z(ρ₁)|`. -/
theorem bivariateQuotientAffineDist (ρ₁ ρ₂ : ℝ) (h₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
    (h₂ : ρ₂ ∈ Set.Ioo (-1 : ℝ) 1) :
    PosDefMatrix.quotientAffineDist
        (PosDefCorrMatrix.bivariate ρ₁ h₁ : PosDefMatrix (Fin 2))
        (PosDefCorrMatrix.bivariate ρ₂ h₂ : PosDefMatrix (Fin 2)) =
      Real.sqrt 2 * |Real.fisherZ ρ₂ - Real.fisherZ ρ₁| :=
  PosDefMatrix.quotientAffineDist_bivariate ρ₁ ρ₂ h₁ h₂

end Bivariate

/-! ### Section 3: Jennrich's statistic, Proposition 1, and Fisher Schur complement -/

section JennrichAndFisher

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Jennrich's quadratic form (Jennrich 1970, eq. (3.9); paper eq. (2)):
`χ²_J(Y, C) = (1 / 2) tr(C⁻¹ Y C⁻¹ Y) - q_C(Y)ᵀ T(C)⁻¹ q_C(Y)`. -/
@[expose] def jennrichStat (C : PosDefMatrix n) (Y : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((C : Matrix n n ℝ)⁻¹ * Y * (C : Matrix n n ℝ)⁻¹ * Y).trace -
    dotProduct (C.diagInvMul Y) ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y))

theorem jennrichStat_def (C : PosDefMatrix n) (Y : Matrix n n ℝ) :
    jennrichStat C Y =
      (1 / 2 : ℝ) * ((C : Matrix n n ℝ)⁻¹ * Y * (C : Matrix n n ℝ)⁻¹ * Y).trace -
        dotProduct (C.diagInvMul Y) ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y)) := rfl

/-- **Proposition 1** (Kuketayev 2026, Section 3):
For every `C ∈ Cor_+(p)` and every `Y ∈ T_C Cor_+(p)`,
`χ²_J(Y, C) = (1 / 2) g^Q_C(Y, Y)`. -/
theorem jennrichStat_eq_half_quotientAffineMetric (C : PosDefCorrMatrix n)
    (Y : Matrix n n ℝ) (_hY : PosDefCorrMatrix.IsTangent Y) :
    jennrichStat C Y = (1 / 2 : ℝ) * (C : PosDefMatrix n).quotientAffineMetric Y Y := by
  rw [jennrichStat_def, PosDefMatrix.quotientAffineMetric_def, PosDefMatrix.traceMetric_def]
  ring

/-- The Gaussian Fisher information metric on positive definite covariance matrices
(Jennrich 1970, eq. (3.2); paper eq. (3)):
`I_S(A, B) = (1 / 2) tr(S⁻¹ A S⁻¹ B) = (1 / 2) G_S(A, B)`. -/
@[expose] def gaussianFisherMetric (S : PosDefMatrix n) (A B : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * PosDefMatrix.traceMetric S A B

theorem gaussianFisherMetric_def (S : PosDefMatrix n) (A B : Matrix n n ℝ) :
    gaussianFisherMetric S A B = (1 / 2 : ℝ) * PosDefMatrix.traceMetric S A B := rfl

/-- Gaussian Fisher inner product of vertical log-scale directions (Jennrich 1970, eq. (3.7);
paper Section 3): `I_C(E_k, E_l) = (1 / 2) ⟨E_k, E_l⟩_C = T(C)_{kl}`. -/
theorem gaussianFisherMetric_verticalScaleDir (C : PosDefMatrix n) (k l : n) :
    gaussianFisherMetric C (C.verticalScaleDir k) (C.verticalScaleDir l) =
      C.scaleInfoMatrix k l := by
  rw [gaussianFisherMetric_def, PosDefMatrix.traceMetric_verticalScaleDir]
  ring

/-- Gaussian Fisher pairing between a vertical log-scale direction `E_k` and a symmetric matrix
`Y` (paper Section 3): `I_C(E_k, Y) = q_C(Y)_k`. -/
theorem gaussianFisherMetric_verticalScaleDir_right (C : PosDefMatrix n) (k : n)
    {Y : Matrix n n ℝ} (hY : Y.IsSymm) :
    gaussianFisherMetric C (C.verticalScaleDir k) Y = C.diagInvMul Y k := by
  rw [gaussianFisherMetric_def, PosDefMatrix.traceMetric_verticalScaleDir_right C k hY]
  ring

/-- Efficient (profiled / horizontal) Fisher information obtained by taking the Schur complement
of the vertical log-scale directions `η_k = log σ_k` (Jennrich 1970, eq. (3.4); paper eq. (5)):
`I_eff(Y₁, Y₂) = I_C(Y₁, Y₂) - q_C(Y₁)ᵀ T(C)⁻¹ q_C(Y₂)`. -/
@[expose] def efficientFisherInfo (C : PosDefMatrix n) (Y₁ Y₂ : Matrix n n ℝ) : ℝ :=
  gaussianFisherMetric C Y₁ Y₂ -
    dotProduct (C.diagInvMul Y₁) ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y₂))

theorem efficientFisherInfo_def (C : PosDefMatrix n) (Y₁ Y₂ : Matrix n n ℝ) :
    efficientFisherInfo C Y₁ Y₂ =
      gaussianFisherMetric C Y₁ Y₂ -
        dotProduct (C.diagInvMul Y₁) ((C.scaleInfoMatrix)⁻¹.mulVec (C.diagInvMul Y₂)) := rfl

/-- The efficient Fisher information equals one half of the quotient-affine metric:
`I_eff(Y₁, Y₂) = (1 / 2) g^Q_C(Y₁, Y₂)`. -/
theorem efficientFisherInfo_eq_half_quotientAffineMetric (C : PosDefMatrix n)
    (Y₁ Y₂ : Matrix n n ℝ) :
    efficientFisherInfo C Y₁ Y₂ = (1 / 2 : ℝ) * C.quotientAffineMetric Y₁ Y₂ := by
  rw [efficientFisherInfo_def, gaussianFisherMetric_def, PosDefMatrix.quotientAffineMetric_def]
  ring

/-- Schur complement equals the horizontal information (Fewster and Jupp 2013, Remark 1;
paper Section 3): `I_eff(Y₁, Y₂) = I_C(Y₁^hor, Y₂^hor)`. -/
theorem efficientFisherInfo_eq_horizontal (C : PosDefMatrix n)
    {Y₁ Y₂ : Matrix n n ℝ} (hY₁ : Y₁.IsSymm) (hY₂ : Y₂.IsSymm) :
    efficientFisherInfo C Y₁ Y₂ =
      gaussianFisherMetric C (C.horizontalLift Y₁) (C.horizontalLift Y₂) := by
  rw [efficientFisherInfo_eq_half_quotientAffineMetric,
    C.quotientAffineMetric_eq_traceMetric_horizontalLift hY₁ hY₂, gaussianFisherMetric_def]

/-- Combined Section 3 quadratic-form chain for `C ∈ Cor_+(p)` and `Y ∈ T_C Cor_+(p)`:
`I_eff(Y, Y) = I_C(Y^hor, Y^hor) = (1 / 2) g^Q_C(Y, Y) = χ²_J(Y, C)`. -/
theorem efficientFisherInfo_self_eq_jennrichStat (C : PosDefCorrMatrix n)
    (Y : Matrix n n ℝ) (hY : PosDefCorrMatrix.IsTangent Y) :
    efficientFisherInfo C Y Y = jennrichStat C Y := by
  rw [efficientFisherInfo_eq_half_quotientAffineMetric,
    jennrichStat_eq_half_quotientAffineMetric C Y hY]

end JennrichAndFisher

/-! ### Section 4, Equation (6): Two-sample Jennrich statistic -/

section TwoSample

/-- Two-sample harmonic rate `a_n = n₁ n₂ / (n₁ + n₂)` (Section 4). -/
@[expose] def twoSampleRate (n₁ n₂ : ℝ) : ℝ :=
  (n₁ * n₂) / (n₁ + n₂)

theorem twoSampleRate_def (n₁ n₂ : ℝ) :
    twoSampleRate n₁ n₂ = (n₁ * n₂) / (n₁ + n₂) := rfl

theorem twoSampleRate_pos {n₁ n₂ : ℝ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    0 < twoSampleRate n₁ n₂ := by
  rw [twoSampleRate_def]
  positivity

/-- Effective sample size `n_eff = 2 a_n = 2 n₁ n₂ / (n₁ + n₂)` (Section 4). -/
@[expose] def effectiveSampleSize (n₁ n₂ : ℝ) : ℝ :=
  2 * twoSampleRate n₁ n₂

theorem effectiveSampleSize_def (n₁ n₂ : ℝ) :
    effectiveSampleSize n₁ n₂ = 2 * twoSampleRate n₁ n₂ := rfl

theorem effectiveSampleSize_eq_self {n₀ : ℝ} (hn₀ : n₀ ≠ 0) :
    effectiveSampleSize n₀ n₀ = n₀ := by
  rw [effectiveSampleSize_def, twoSampleRate_def]
  field_simp [hn₀]
  ring

/-- Sample-size-weighted pooled correlation matrix `R̄ = (n₁ R₁ + n₂ R₂) / (n₁ + n₂)`
(Section 4), which lies in `Cor_+(p)` whenever `n₁, n₂ > 0` and `R₁, R₂ ∈ Cor_+(p)`. -/
@[expose] def pooledCorrMatrix {n : Type*} (n₁ n₂ : ℝ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (R₁ R₂ : PosDefCorrMatrix n) : PosDefCorrMatrix n where
  val :=
    ⟨(n₁ + n₂)⁻¹ • (n₁ • (R₁ : Matrix n n ℝ) + n₂ • (R₂ : Matrix n n ℝ)), by
      have hsum : 0 < n₁ + n₂ := add_pos hn₁ hn₂
      have hpos1 : (n₁ • (R₁ : Matrix n n ℝ)).PosDef := R₁.val.prop.smul hn₁
      have hpos2 : (n₂ • (R₂ : Matrix n n ℝ)).PosDef := R₂.val.prop.smul hn₂
      exact (hpos1.add hpos2).smul (inv_pos.mpr hsum)⟩
  diag_eq_one i := by
    have hsum : n₁ + n₂ ≠ 0 := (add_pos hn₁ hn₂).ne'
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, R₁.diag_eq_one, R₂.diag_eq_one,
      mul_one]
    field_simp [hsum]

@[simp]
theorem coe_pooledCorrMatrix {n : Type*} (n₁ n₂ : ℝ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (R₁ R₂ : PosDefCorrMatrix n) :
    ((pooledCorrMatrix n₁ n₂ hn₁ hn₂ R₁ R₂ : PosDefMatrix n) : Matrix n n ℝ) =
      (n₁ + n₂)⁻¹ • (n₁ • (R₁ : Matrix n n ℝ) + n₂ • (R₂ : Matrix n n ℝ)) := rfl

/-- Scaled two-sample correlation difference `X_n = √a_n (R₁ - R₂)` (Section 4),
which belongs to the tangent space `T_{R̄} Cor_+(p)`. -/
@[expose] def twoSampleContrast {n : Type*} (n₁ n₂ : ℝ) (R₁ R₂ : PosDefCorrMatrix n) :
    Matrix n n ℝ :=
  Real.sqrt (twoSampleRate n₁ n₂) • ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))

theorem twoSampleContrast_def {n : Type*} (n₁ n₂ : ℝ) (R₁ R₂ : PosDefCorrMatrix n) :
    twoSampleContrast n₁ n₂ R₁ R₂ =
      Real.sqrt (twoSampleRate n₁ n₂) • ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ)) := rfl

theorem isTangent_twoSampleContrast {n : Type*} (n₁ n₂ : ℝ) (R₁ R₂ : PosDefCorrMatrix n) :
    PosDefCorrMatrix.IsTangent (twoSampleContrast n₁ n₂ R₁ R₂) := by
  have hsub := PosDefCorrMatrix.isTangent_sub R₁ R₂
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [twoSampleContrast_def, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hsub.1.apply j i]
  · intro i
    simp only [twoSampleContrast_def, Matrix.smul_apply, smul_eq_mul, hsub.2 i, mul_zero]

/-- **Equation (6)** (Kuketayev 2026, Section 4):
Jennrich's two-sample statistic `J_n = χ²_J(X_n, R̄)` satisfies
`J_n = (a_n / 2) g^Q_{R̄}(R₁ - R₂, R₁ - R₂)`. -/
theorem twoSampleJennrichStat_eq {n : Type*} [Fintype n] [DecidableEq n]
    (n₁ n₂ : ℝ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (R₁ R₂ : PosDefCorrMatrix n) :
    jennrichStat (pooledCorrMatrix n₁ n₂ hn₁ hn₂ R₁ R₂) (twoSampleContrast n₁ n₂ R₁ R₂) =
      (twoSampleRate n₁ n₂ / 2) *
        (pooledCorrMatrix n₁ n₂ hn₁ hn₂ R₁ R₂ : PosDefMatrix n).quotientAffineMetric
          ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))
          ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ)) := by
  let Rbar : PosDefCorrMatrix n := pooledCorrMatrix n₁ n₂ hn₁ hn₂ R₁ R₂
  have htan := isTangent_twoSampleContrast n₁ n₂ R₁ R₂
  change jennrichStat Rbar (twoSampleContrast n₁ n₂ R₁ R₂) =
    (twoSampleRate n₁ n₂ / 2) *
      (Rbar : PosDefMatrix n).quotientAffineMetric
        ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))
        ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))
  rw [jennrichStat_eq_half_quotientAffineMetric Rbar _ htan,
    twoSampleContrast_def, PosDefMatrix.quotientAffineMetric_def, PosDefMatrix.traceMetric_def]
  simp only [PosDefMatrix.diagInvMul_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.diag_smul, trace_smul, smul_eq_mul]
  have hvec : ((Rbar : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
      (Real.sqrt (twoSampleRate n₁ n₂) •
        ((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag) =
      Real.sqrt (twoSampleRate n₁ n₂) •
        ((Rbar : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
          (((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag) :=
    Matrix.mulVec_smul _ _ _
  rw [hvec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have hsq : Real.sqrt (twoSampleRate n₁ n₂) * Real.sqrt (twoSampleRate n₁ n₂) =
      twoSampleRate n₁ n₂ :=
    Real.mul_self_sqrt (twoSampleRate_pos hn₁ hn₂).le
  calc
    1 / 2 * (Real.sqrt (twoSampleRate n₁ n₂) *
        (Real.sqrt (twoSampleRate n₁ n₂) *
          ((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ)) *
            (Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).trace) -
        2 * (Real.sqrt (twoSampleRate n₁ n₂) *
          (Real.sqrt (twoSampleRate n₁ n₂) *
            (((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag ⬝ᵥ
              ((Rbar : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
                (((Rbar : Matrix n n ℝ)⁻¹ *
                  ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag)))))
        = 1 / 2 * ((Real.sqrt (twoSampleRate n₁ n₂) * Real.sqrt (twoSampleRate n₁ n₂)) *
            ((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ)) *
              (Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).trace -
            2 * ((Real.sqrt (twoSampleRate n₁ n₂) * Real.sqrt (twoSampleRate n₁ n₂)) *
              (((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag ⬝ᵥ
                ((Rbar : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
                  (((Rbar : Matrix n n ℝ)⁻¹ *
                    ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag)))) := by ring
    _ = twoSampleRate n₁ n₂ / 2 *
          (((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ)) *
            (Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).trace -
          2 * (((Rbar : Matrix n n ℝ)⁻¹ * ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag ⬝ᵥ
            ((Rbar : PosDefMatrix n).scaleInfoMatrix)⁻¹.mulVec
              (((Rbar : Matrix n n ℝ)⁻¹ *
                ((R₁ : Matrix n n ℝ) - (R₂ : Matrix n n ℝ))).diag))) := by
          rw [hsq]; ring

end TwoSample

/-! ### Non-vacuity witness on `Fin 3` -/

section Witness

/-- Concrete non-vacuity witness on `Fin 3` (`p = 3` correlation matrix and nonzero symmetric
hollow tangent vector) verifying that the hypotheses of Proposition 1 are jointly satisfiable
and yield a strictly positive quadratic form value. -/
theorem witness_jennrich_fin_three :
    ∃ (C : PosDefCorrMatrix (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ),
      PosDefCorrMatrix.IsTangent Y ∧ Y ≠ 0 ∧
        jennrichStat C Y = (1 / 2 : ℝ) * (C : PosDefMatrix (Fin 3)).quotientAffineMetric Y Y ∧
        0 < jennrichStat C Y := by
  let C : PosDefCorrMatrix (Fin 3) := 1
  let Y : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦ if i = j then 0 else 1
  have hY : PosDefCorrMatrix.IsTangent Y :=
    ⟨by
      ext i j
      simp [Y, eq_comm],
     fun i ↦ by simp [Y]⟩
  have hY_ne : Y ≠ 0 := by
    intro h0
    have h01 := congr_fun (congr_fun h0 0) 1
    simp [Y] at h01
  refine ⟨C, Y, hY, hY_ne, jennrichStat_eq_half_quotientAffineMetric C Y hY, ?_⟩
  rw [jennrichStat_eq_half_quotientAffineMetric C Y hY,
    (C : PosDefMatrix (Fin 3)).quotientAffineMetric_eq_traceMetric_horizontalLift
      hY.1 hY.1]
  have hhor_ne : (C : PosDefMatrix (Fin 3)).horizontalLift Y ≠ 0 := by
    intro hhor0
    have hq0 : (C : PosDefMatrix (Fin 3)).diagInvMul Y = 0 := by
      ext i; fin_cases i <;> simp [C, Y, Fin.sum_univ_three, Matrix.one_apply]
    have h01 := congr_fun (congr_fun hhor0 0) 1
    simp [PosDefMatrix.horizontalLift_def, hq0, Y] at h01
  have hpos := ((C : PosDefMatrix (Fin 3)).traceMetric_self_eq_zero_iff
    ((C : PosDefMatrix (Fin 3)).isSymm_horizontalLift hY.1)).not.mpr hhor_ne
  have hnonneg := (C : PosDefMatrix (Fin 3)).traceMetric_self_nonneg
    ((C : PosDefMatrix (Fin 3)).isSymm_horizontalLift hY.1)
  have hgt : 0 < (C : PosDefMatrix (Fin 3)).traceMetric
      ((C : PosDefMatrix (Fin 3)).horizontalLift Y)
      ((C : PosDefMatrix (Fin 3)).horizontalLift Y) :=
    lt_of_le_of_ne hnonneg (Ne.symm hpos)
  linarith

end Witness

end Papers.arxiv_2608_27209
