module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_09545.ProjectionTarget
public import TauCeti.Probability.Distributions.MatrixNormal.PDF

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.LinearAlgebra.Matrix.Vec
import TauCeti.Probability.Distributions.MatrixNormal.Transforms

/-!
# Gaussian Noise Model and Fisher Information Bound (`arXiv:2605.09545`, Section 5.1)

Formalization of the conditional Gaussian regression noise model, Fisher-type information matrix,
score identities, and spectral lower bound from Section 5.1 (lines 279–291) of Yue Wu,
*Diagnostic Certificates of Data Quality and Regression Identifiability for Koopman Identification*
(`main.tex`, `arXiv:2605.09545`).

## Main declarations

* `Papers.arxiv_2605_09545.fisherInfoMatrix`,
  `Papers.arxiv_2605_09545.fisherInfoMatrix_def`,
  `Papers.arxiv_2605_09545.fisherInfoMatrix_posSemidef`,
  `Papers.arxiv_2605_09545.fisherInfoMatrix_isSymm`
* `Papers.arxiv_2605_09545.map_row_gaussianNoiseModel`,
  `Papers.arxiv_2605_09545.iIndepFun_row_gaussianNoiseModel`,
  `Papers.arxiv_2605_09545.indepFun_row_gaussianNoiseModel`,
  `Papers.arxiv_2605_09545.gaussianRegLogLikelihood`,
  `Papers.arxiv_2605_09545.gaussianRegScore`,
  `Papers.arxiv_2605_09545.hasDerivAt_gaussianRegLogLikelihood`,
  `Papers.arxiv_2605_09545.gaussianRegScore_eq_trace`,
  `Papers.arxiv_2605_09545.integral_gaussianRegScore_eq_zero`,
  `Papers.arxiv_2605_09545.variance_scoreTrace_eq_fisherInfo`,
  `Papers.arxiv_2605_09545.variance_gaussianRegScore_eq_fisherInfo`
* `Papers.arxiv_2605_09545.fisherInfoMatrix_lambdaMin_ge`,
  `Papers.arxiv_2605_09545.fisherInfoMatrix_activeStdMatrix_edmdc_lambdaMin_ge`

## Source correspondence

* `main.tex`, Section 5.1 (lines 279–291):
  Equations (19)–(20) (`fisherInfoMatrix`, `variance_gaussianRegScore_eq_fisherInfo`,
  `fisherInfoMatrix_lambdaMin_ge`, `fisherInfoMatrix_activeStdMatrix_edmdc_lambdaMin_ge`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix MatrixOrder

section GaussianFisher

section FisherDefs

variable {N : ℕ} {p q : Type*} [Fintype q] [DecidableEq q]

/-- Fisher information matrix `SigmaE⁻¹ ⊗ₖ (PhiBarᵀ * PhiBar)`. -/
def fisherInfoMatrix (PhiBar : Matrix (Fin N) p ℝ) (SigmaE : Matrix q q ℝ) :
    Matrix (q × p) (q × p) ℝ := SigmaE⁻¹ ⊗ₖ (PhiBarᵀ * PhiBar)

/-- Definitional unfolding of `fisherInfoMatrix`. -/
lemma fisherInfoMatrix_def (PhiBar : Matrix (Fin N) p ℝ) (SigmaE : Matrix q q ℝ) :
    fisherInfoMatrix PhiBar SigmaE = SigmaE⁻¹ ⊗ₖ (PhiBarᵀ * PhiBar) := by rfl

/-- When `SigmaE.PosDef`, `fisherInfoMatrix PhiBar SigmaE` is positive semidefinite. -/
theorem fisherInfoMatrix_posSemidef (PhiBar : Matrix (Fin N) p ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) :
    (fisherInfoMatrix PhiBar SigmaE).PosSemidef := by
  rw [fisherInfoMatrix_def]
  have hG : (PhiBarᵀ * PhiBar).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial PhiBar]
    exact Matrix.posSemidef_conjTranspose_mul_self PhiBar
  exact hSigma.inv.posSemidef.kronecker hG

/-- When `SigmaE.PosDef`, `fisherInfoMatrix PhiBar SigmaE` is symmetric. -/
theorem fisherInfoMatrix_isSymm (PhiBar : Matrix (Fin N) p ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) :
    (fisherInfoMatrix PhiBar SigmaE).IsSymm :=
  (fisherInfoMatrix_posSemidef PhiBar hSigma).isHermitian.isSymm

end FisherDefs

section GaussianScore

variable {N : ℕ} {p q : Type*} [Fintype p] [Fintype q] [DecidableEq q]

/-- Each row `k : Fin N` under `matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE` has marginal
law `multivariateGaussian (WithLp.toLp 2 ((PhiBar * K + RN) k)) SigmaE`. -/
theorem map_row_gaussianNoiseModel (PhiBar : Matrix (Fin N) p ℝ) (K : Matrix p q ℝ)
    (RN : Matrix (Fin N) q ℝ) {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosSemidef) (k : Fin N) :
    (TauCeti.Probability.matrixNormalMeasure (PhiBar * K + RN)
      (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE).map (fun Ybar ↦ WithLp.toLp 2 (Ybar k)) =
      multivariateGaussian (WithLp.toLp 2 ((PhiBar * K + RN) k)) SigmaE := by
  simpa only [Matrix.one_apply_eq, one_smul] using
    TauCeti.Probability.map_row_matrixNormalMeasure (PhiBar * K + RN)
      (Matrix.PosDef.one (n := Fin N)).posSemidef hSigma k

/-- Rows of `matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE` are mutually independent. -/
theorem iIndepFun_row_gaussianNoiseModel (PhiBar : Matrix (Fin N) p ℝ) (K : Matrix p q ℝ)
    (RN : Matrix (Fin N) q ℝ) {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosSemidef) :
    iIndepFun (fun (k : Fin N) (Ybar : Matrix (Fin N) q ℝ) ↦ Ybar k)
      (TauCeti.Probability.matrixNormalMeasure (PhiBar * K + RN)
        (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE) := by
  let M := PhiBar * K + RN
  let μ := TauCeti.Probability.matrixNormalMeasure M (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE
  have hvec : HasLaw (fun Ybar : Matrix (Fin N) q ℝ ↦ WithLp.toLp 2 Ybar.vec)
      (multivariateGaussian (WithLp.toLp 2 M.vec) (SigmaE ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ))) μ :=
    ⟨by fun_prop, TauCeti.Probability.map_vec_matrixNormalMeasure M
      (Matrix.PosDef.one (n := Fin N)).posSemidef hSigma⟩
  let L : EuclideanSpace ℝ (q × Fin N) →L[ℝ] (Fin N → q → ℝ) :=
    { toFun := fun v i j ↦ v (j, i), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := by fun_prop }
  refine (hvec.hasGaussianLaw.map_of_measurable L (by fun_prop)).iIndepFun_of_covariance_eval
    fun i j hij k l ↦ ?_
  have hcov := TauCeti.Probability.covariance_matrixNormalMeasure M
    (Matrix.PosDef.one (n := Fin N)).posSemidef hSigma i j k l
  rwa [Matrix.one_apply_ne hij, zero_mul] at hcov

/-- Distinct rows `k₁ ≠ k₂` of `matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE` are independent. -/
theorem indepFun_row_gaussianNoiseModel (PhiBar : Matrix (Fin N) p ℝ) (K : Matrix p q ℝ)
    (RN : Matrix (Fin N) q ℝ) {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosSemidef)
    {k₁ k₂ : Fin N} (hk : k₁ ≠ k₂) : IndepFun (fun Ybar : Matrix (Fin N) q ℝ ↦ Ybar k₁)
      (fun Ybar : Matrix (Fin N) q ℝ ↦ Ybar k₂) (TauCeti.Probability.matrixNormalMeasure
        (PhiBar * K + RN) (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE) :=
  (iIndepFun_row_gaussianNoiseModel PhiBar K RN hSigma).indepFun hk

/-- Gaussian regression log-likelihood
`Real.log (matrixNormalPDFReal (PhiBar * K + RN) 1 SigmaE Ybar)`. -/
def gaussianRegLogLikelihood (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    (SigmaE : Matrix q q ℝ) (Ybar : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) : ℝ :=
  Real.log (TauCeti.Probability.matrixNormalPDFReal (PhiBar * K + RN) 1 SigmaE Ybar)

/-- Definitional unfolding of `gaussianRegLogLikelihood`. -/
lemma gaussianRegLogLikelihood_def (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    (SigmaE : Matrix q q ℝ) (Ybar : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) :
    gaussianRegLogLikelihood PhiBar RN SigmaE Ybar K =
      Real.log (TauCeti.Probability.matrixNormalPDFReal (PhiBar * K + RN) 1 SigmaE Ybar) := by rfl

/-- Directional derivative (score) of `K' ↦ gaussianRegLogLikelihood PhiBar RN SigmaE Ybar K'`
at `K` along perturbation `Δ`. -/
def gaussianRegScore (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    (SigmaE : Matrix q q ℝ) (Δ : Matrix p q ℝ) (Ybar : Matrix (Fin N) q ℝ)
    (K : Matrix p q ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ gaussianRegLogLikelihood PhiBar RN SigmaE Ybar (K + t • Δ)) 0

/-- Definitional unfolding of `gaussianRegScore`. -/
lemma gaussianRegScore_def (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    (SigmaE : Matrix q q ℝ) (Δ : Matrix p q ℝ) (Ybar : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) :
    gaussianRegScore PhiBar RN SigmaE Δ Ybar K =
      deriv (fun t : ℝ ↦ gaussianRegLogLikelihood PhiBar RN SigmaE Ybar (K + t • Δ)) 0 := by rfl

/-- Directional derivative of `gaussianRegLogLikelihood` at `K` along `Δ` when `SigmaE.PosDef`. -/
theorem hasDerivAt_gaussianRegLogLikelihood (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) (Δ : Matrix p q ℝ)
    (Ybar : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) :
    HasDerivAt (fun t : ℝ ↦ gaussianRegLogLikelihood PhiBar RN SigmaE Ybar (K + t • Δ))
      ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace 0 := by
  let R := Ybar - (PhiBar * K + RN); let B := PhiBar * Δ
  let C : ℝ := (2 * Real.pi) ^ (-((Fintype.card (Fin N) : ℝ) * Fintype.card q) / 2) *
    (1 : Matrix (Fin N) (Fin N) ℝ).det ^ (-(Fintype.card q : ℝ) / 2) *
    SigmaE.det ^ (-(Fintype.card (Fin N) : ℝ) / 2)
  have hC : 0 < C := by
    have hdetS := hSigma.det_pos; dsimp only [C]; rw [Matrix.det_one]; positivity
  have hcross : (SigmaE⁻¹ * Rᵀ * B).trace = (Bᵀ * R * SigmaE⁻¹).trace :=
    calc (SigmaE⁻¹ * Rᵀ * B).trace = ((SigmaE⁻¹ * Rᵀ * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Bᵀ * R * SigmaE⁻¹).trace := by
          rw [Matrix.transpose_mul (SigmaE⁻¹ * Rᵀ) B, Matrix.transpose_mul SigmaE⁻¹ Rᵀ,
            Matrix.transpose_transpose, hSigma.isHermitian.isSymm.inv.eq,
            ← Matrix.mul_assoc Bᵀ R SigmaE⁻¹]
  have hcycle : (SigmaE⁻¹ * Bᵀ * R).trace = (Bᵀ * R * SigmaE⁻¹).trace := by
    rw [Matrix.mul_assoc SigmaE⁻¹ Bᵀ R, Matrix.trace_mul_comm]
  have hlog (t : ℝ) : gaussianRegLogLikelihood PhiBar RN SigmaE Ybar (K + t • Δ) =
      Real.log C + (-(SigmaE⁻¹ * Rᵀ * R).trace / 2 + t * (Bᵀ * R * SigmaE⁻¹).trace -
        t ^ 2 * ((SigmaE⁻¹ * Bᵀ * B).trace / 2)) := by
    have hres : Ybar - (PhiBar * (K + t • Δ) + RN) = R - t • B := by
      dsimp only [R, B]; rw [Matrix.mul_add, Matrix.mul_smul]; abel
    rw [gaussianRegLogLikelihood_def,
      TauCeti.Probability.matrixNormalPDFReal_of_posDef _ Ybar Matrix.PosDef.one hSigma,
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, hres, inv_one, Matrix.mul_one,
      Matrix.transpose_sub, Matrix.transpose_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul]
    rw [hcross, hcycle]; ring
  rw [show (fun t : ℝ ↦ gaussianRegLogLikelihood PhiBar RN SigmaE Ybar (K + t • Δ)) = _ from
    funext hlog]
  have hd1 : HasDerivAt (fun t : ℝ ↦ -(SigmaE⁻¹ * Rᵀ * R).trace / 2 +
      t * (Bᵀ * R * SigmaE⁻¹).trace) (Bᵀ * R * SigmaE⁻¹).trace 0 := by
    simpa using (hasDerivAt_id 0 |>.mul_const (Bᵀ * R * SigmaE⁻¹).trace).const_add
      (-(SigmaE⁻¹ * Rᵀ * R).trace / 2)
  have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((SigmaE⁻¹ * Bᵀ * B).trace / 2)) 0 0 := by
    simpa using (hasDerivAt_pow 2 0).mul_const ((SigmaE⁻¹ * Bᵀ * B).trace / 2)
  simpa [B, R] using (hd1.sub hd2).const_add (Real.log C)

/-- Exact trace representation of the directional score when `SigmaE.PosDef`. -/
theorem gaussianRegScore_eq_trace (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) (Δ : Matrix p q ℝ)
    (Ybar : Matrix (Fin N) q ℝ) (K : Matrix p q ℝ) : gaussianRegScore PhiBar RN SigmaE Δ Ybar K =
      ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace := by
  rw [gaussianRegScore_def]
  exact (hasDerivAt_gaussianRegLogLikelihood PhiBar RN hSigma Δ Ybar K).deriv

private lemma scoreTrace_eq_sub (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) (Δ : Matrix p q ℝ) (K : Matrix p q ℝ)
    (Ybar : Matrix (Fin N) q ℝ) :
    ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace =
      ((PhiBar * Δ * SigmaE⁻¹)ᵀ * Ybar).trace -
        ((PhiBar * Δ * SigmaE⁻¹)ᵀ * (PhiBar * K + RN)).trace := by
  have hT : (PhiBar * Δ * SigmaE⁻¹)ᵀ = SigmaE⁻¹ * (PhiBar * Δ)ᵀ := by
    rw [Matrix.transpose_mul, hSigma.isHermitian.isSymm.inv.eq]
  calc ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace
      = (SigmaE⁻¹ * ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)))).trace :=
          Matrix.trace_mul_comm _ _
    _ = ((PhiBar * Δ * SigmaE⁻¹)ᵀ * (Ybar - (PhiBar * K + RN))).trace := by
          rw [← Matrix.mul_assoc, ← hT]
    _ = _ := by rw [Matrix.mul_sub, Matrix.trace_sub]

/-- Under `matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE` with `SigmaE.PosDef`, the score has
mean zero. -/
theorem integral_gaussianRegScore_eq_zero (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) (Δ : Matrix p q ℝ) (K : Matrix p q ℝ) :
    ∫ Ybar, gaussianRegScore PhiBar RN SigmaE Δ Ybar K ∂
      TauCeti.Probability.matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE = 0 := by
  let M := PhiBar * K + RN; let T := PhiBar * Δ * SigmaE⁻¹
  let μ := TauCeti.Probability.matrixNormalMeasure M (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE
  have hscore : (fun Ybar ↦ gaussianRegScore PhiBar RN SigmaE Δ Ybar K) =
      fun Ybar ↦ (Tᵀ * Ybar).trace - (Tᵀ * M).trace := funext fun Ybar ↦ by
    rw [gaussianRegScore_eq_trace PhiBar RN hSigma Δ Ybar K, scoreTrace_eq_sub PhiBar RN hSigma]
  have hint : Integrable (fun Ybar : Matrix (Fin N) q ℝ ↦ (Tᵀ * Ybar).trace) μ :=
    (TauCeti.Probability.memLp_trace_transpose_mul_matrixNormalMeasure M T 1 SigmaE 1).integrable
      le_rfl
  have hmean : ∫ Ybar, (Tᵀ * Ybar).trace ∂μ = (Tᵀ * M).trace :=
    calc ∫ Ybar, (Tᵀ * Ybar).trace ∂μ
        = ∫ x : ℝ, x ∂(μ.map fun Ybar ↦ (Tᵀ * Ybar).trace) :=
          (integral_map hint.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x : ℝ, x ∂gaussianReal (Tᵀ * M).trace _ := by
          rw [TauCeti.Probability.map_trace_transpose_mul_matrixNormalMeasure M T
            (Matrix.PosDef.one (n := Fin N)).posSemidef hSigma.posSemidef]
      _ = (Tᵀ * M).trace := integral_id_gaussianReal
  rw [hscore, integral_sub hint (integrable_const _), hmean, integral_const, probReal_univ,
    smul_eq_mul, one_mul, sub_self]

/-- Statistical Fisher-information variance identity (trace form): the score variance equals the
quadratic form `Δ.vec ⬝ᵥ fisherInfoMatrix PhiBar SigmaE *ᵥ Δ.vec`. -/
theorem variance_scoreTrace_eq_fisherInfo (PhiBar : Matrix (Fin N) p ℝ) (RN : Matrix (Fin N) q ℝ)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) (Δ : Matrix p q ℝ) (K : Matrix p q ℝ) :
    Var[fun Ybar ↦ ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace;
      TauCeti.Probability.matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE] =
      Δ.vec ⬝ᵥ (fisherInfoMatrix PhiBar SigmaE *ᵥ Δ.vec) := by
  let M := PhiBar * K + RN; let T := PhiBar * Δ * SigmaE⁻¹
  let μ := TauCeti.Probability.matrixNormalMeasure M (1 : Matrix (Fin N) (Fin N) ℝ) SigmaE
  have hfun : (fun Ybar : Matrix (Fin N) q ℝ ↦ ((PhiBar * Δ)ᵀ * (Ybar - M) * SigmaE⁻¹).trace) =
      fun Ybar ↦ (Tᵀ * Ybar).trace + (-(Tᵀ * M).trace) := funext fun Ybar ↦ by
    rw [scoreTrace_eq_sub PhiBar RN hSigma, sub_eq_add_neg]
  have hmeas : AEStronglyMeasurable (fun Ybar : Matrix (Fin N) q ℝ ↦ (Tᵀ * Ybar).trace) μ :=
    (TauCeti.Probability.memLp_trace_transpose_mul_matrixNormalMeasure M T 1 SigmaE
      1).aestronglyMeasurable
  rw [hfun, variance_add_const hmeas,
    TauCeti.Probability.variance_trace_transpose_mul_matrixNormalMeasure M T
      (Matrix.PosDef.one (n := Fin N)).posSemidef hSigma.posSemidef]
  have hsymmInv : (SigmaE⁻¹).IsSymm := hSigma.isHermitian.isSymm.inv
  have htr : (Tᵀ * (1 : Matrix (Fin N) (Fin N) ℝ) * T * SigmaE).trace =
      (Δᵀ * (PhiBarᵀ * PhiBar) * Δ * SigmaE⁻¹).trace := by
    have hT : Tᵀ = SigmaE⁻¹ * (PhiBar * Δ)ᵀ := by
      dsimp only [T]; rw [Matrix.transpose_mul, hsymmInv.eq]
    rw [hT, Matrix.mul_one]
    calc (SigmaE⁻¹ * (PhiBar * Δ)ᵀ * (PhiBar * Δ * SigmaE⁻¹) * SigmaE).trace
        = (SigmaE⁻¹ * (Δᵀ * PhiBarᵀ * PhiBar * Δ) * (SigmaE⁻¹ * SigmaE)).trace := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (SigmaE⁻¹ * (Δᵀ * (PhiBarᵀ * PhiBar) * Δ)).trace := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'),
            Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Δᵀ * (PhiBarᵀ * PhiBar) * Δ * SigmaE⁻¹).trace := Matrix.trace_mul_comm _ _
  rw [htr, fisherInfoMatrix_def, hsymmInv.vec_dotProduct_kronecker_mulVec_vec]

/-- Variance of `gaussianRegScore` equals `Δ.vec ⬝ᵥ fisherInfoMatrix PhiBar SigmaE *ᵥ Δ.vec`. -/
theorem variance_gaussianRegScore_eq_fisherInfo (PhiBar : Matrix (Fin N) p ℝ)
    (RN : Matrix (Fin N) q ℝ) {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef)
    (Δ : Matrix p q ℝ) (K : Matrix p q ℝ) :
    Var[fun Ybar ↦ gaussianRegScore PhiBar RN SigmaE Δ Ybar K;
      TauCeti.Probability.matrixNormalMeasure (PhiBar * K + RN) 1 SigmaE] =
      Δ.vec ⬝ᵥ (fisherInfoMatrix PhiBar SigmaE *ᵥ Δ.vec) :=
  (funext fun Ybar ↦ gaussianRegScore_eq_trace PhiBar RN hSigma Δ Ybar K :
    (fun Ybar ↦ gaussianRegScore PhiBar RN SigmaE Δ Ybar K) =
      fun Ybar ↦ ((PhiBar * Δ)ᵀ * (Ybar - (PhiBar * K + RN)) * SigmaE⁻¹).trace) ▸
    variance_scoreTrace_eq_fisherInfo PhiBar RN hSigma Δ K

end GaussianScore

private lemma inv_smul_one_eq {q : Type*} [Fintype q] [DecidableEq q] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix q q ℝ))⁻¹ = c⁻¹ • (1 : Matrix q q ℝ) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Fisher spectral lower bound: for nonempty `p` and `q` and positive definite `SigmaE`,
`(PhiBarᵀ * PhiBar).lambdaMin / SigmaE.lambdaMax ≤ (fisherInfoMatrix PhiBar SigmaE).lambdaMin`. -/
theorem fisherInfoMatrix_lambdaMin_ge {N : ℕ} {p q : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] [Fintype q] [DecidableEq q] [Nonempty q]
    (PhiBar : Matrix (Fin N) p ℝ) {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) :
    (PhiBarᵀ * PhiBar).lambdaMin / SigmaE.lambdaMax ≤
      (fisherInfoMatrix PhiBar SigmaE).lambdaMin := by
  let q0 : q := Classical.arbitrary q
  have hmax_pos : 0 < SigmaE.lambdaMax :=
    lt_of_lt_of_le (hSigma.eigenvalues_pos q0) (hSigma.isHermitian.le_lambdaMax_eigenvalues q0)
  have hinv_ge : (SigmaE.lambdaMax)⁻¹ • (1 : Matrix q q ℝ) ≤ SigmaE⁻¹ := by
    have h := hSigma.inv_le_inv ((hSigma.isHermitian.lambdaMax_le_iff_le_smul_one _).mp le_rfl)
    rwa [inv_smul_one_eq hmax_pos.ne'] at h
  let G := PhiBarᵀ * PhiBar
  have hGpsd : G.PosSemidef := by
    dsimp only [G]; rw [← Matrix.conjTranspose_eq_transpose_of_trivial PhiBar]
    exact Matrix.posSemidef_conjTranspose_mul_self PhiBar
  have hGdiff : (G - G.lambdaMin • (1 : Matrix p p ℝ)).PosSemidef :=
    Matrix.le_iff.mp ((hGpsd.isHermitian.le_lambdaMin_iff_smul_one_le _).mp le_rfl)
  have hsum : ((SigmaE⁻¹ - (SigmaE.lambdaMax)⁻¹ • (1 : Matrix q q ℝ)) ⊗ₖ G +
      ((SigmaE.lambdaMax)⁻¹ • (1 : Matrix q q ℝ)) ⊗ₖ
        (G - G.lambdaMin • (1 : Matrix p p ℝ))).PosSemidef :=
    ((Matrix.le_iff.mp hinv_ge).kronecker hGpsd).add
      ((Matrix.PosDef.one.posSemidef.smul (inv_nonneg.mpr hmax_pos.le)).kronecker hGdiff)
  have hid : (SigmaE⁻¹ - (SigmaE.lambdaMax)⁻¹ • (1 : Matrix q q ℝ)) ⊗ₖ G +
      ((SigmaE.lambdaMax)⁻¹ • (1 : Matrix q q ℝ)) ⊗ₖ (G - G.lambdaMin • (1 : Matrix p p ℝ)) =
      fisherInfoMatrix PhiBar SigmaE -
        (G.lambdaMin / SigmaE.lambdaMax) • (1 : Matrix (q × p) (q × p) ℝ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; dsimp only [G]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, fisherInfoMatrix_def, Prod.mk.injEq]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] <;> ring
  rw [hid, ← Matrix.le_iff] at hsum
  exact ((fisherInfoMatrix_isSymm PhiBar hSigma).le_lambdaMin_iff_smul_one_le _).mpr hsum

/-- Specialized Fisher spectral lower bound on active standardized EDMDc coordinates. -/
theorem fisherInfoMatrix_activeStdMatrix_edmdc_lambdaMin_ge {N nx dPsi nu : ℕ} {q : Type*}
    [Fintype q] [DecidableEq q] [Nonempty q]
    (ψ : (Fin nx → ℝ) → (Fin dPsi → ℝ)) (X : Matrix (Fin N) (Fin nx) ℝ)
    (U : Matrix (Fin N) (Fin nu) ℝ) (θ : ℝ)
    (hne : (activeCols (edmdcDesignMatrix ψ X U) θ).Nonempty)
    {SigmaE : Matrix q q ℝ} (hSigma : SigmaE.PosDef) :
    (N : ℝ) * regIsotropy ψ X U θ / SigmaE.lambdaMax ≤
      (fisherInfoMatrix (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) SigmaE).lambdaMin := by
  obtain ⟨j₀, hj₀⟩ := hne
  have : Nonempty {j : Fin dPsi ⊕ Fin nu // j ∈ activeCols (edmdcDesignMatrix ψ X U) θ} :=
    ⟨⟨j₀, hj₀⟩⟩
  have hge := fisherInfoMatrix_lambdaMin_ge (activeStdMatrix (edmdcDesignMatrix ψ X U) θ) hSigma
  rwa [lambdaMin_transpose_mul_activeStdMatrix, ← regIsotropy_def] at hge

end GaussianFisher

end Papers.arxiv_2605_09545
