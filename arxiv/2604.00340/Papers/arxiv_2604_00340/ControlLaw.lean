module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Sungil Kwon, Kwame Jyamfi,
Quinten Cole, Isaac Roybal, AJ Garcia, Phil Torrez, and Lawrence Castellano,
"Extended State Observer for Localized Fault Awareness in RF Accelerating Structures",
arXiv:2604.00340 (v3), https://arxiv.org/abs/2604.00340.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2604_00340.DriftObservers

import Mathlib.Analysis.Matrix.Order
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# One-Step Deadbeat Feedforward and Linear-Quadratic Feedback Control Law

Formalization of the observer-based feedforward and one-step linear-quadratic regulation (LQR)
feedback control architecture from Section IV and the LANSCE 805 MHz LQR weight parameters from
Table I of Luke S. Baker et al., *Extended State Observer for Localized Fault Awareness in RF
Accelerating Structures*, `arXiv:2604.00340v3`:

1. **One-step deadbeat feedforward control (`feedforwardCommand`, `nominalFeedforwardCommand`)**:
   model-inversion feedforward command `Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat)`, exact
   one-step deadbeat prediction and uniqueness (`esoPredictedState_feedforwardCommand`,
   `esoPredictedState_eq_iff_eq_feedforwardCommand`), explicit scalar-reciprocal evaluations and
   nonsingularity specializations for `cavityControlMat` (`ωHalf ≠ 0`) and `eulerControlMat`
   (`Ts ≠ 0`, `ωHalf ≠ 0`), exact one-step plant tracking under matched model and
   state/disturbance estimates (`discreteBasebandStep_feedforwardCommand_exact_tracking`), and
   reference-centered nominal feedforward error reduction
   (`esoPredictedState_sub_of_nominalFeedforwardCommand`).
2. **One-step linear-quadratic feedback (`estimatedTrackingError`, `feedbackCommand`,
   `totalControlCommand`, `oneStepLqrCost`, `oneStepLqrHessian`, `oneStepLqrGain`)**: estimated
   tracking error `xhat - xStar`, state-feedback and combined feedforward-feedback control commands,
   one-step quadratic performance index and bridge to `Matrix.lqrControlHessian`, `Matrix.lqrGain`,
   and `Matrix.riccatiStep`, disjunctive positive-definiteness of the control Hessian whenever `Q`
   and `R` are positive semidefinite with `Q.PosDef ∨ R.PosDef` and `IsUnit Bhat`
   (`posDef_oneStepLqrHessian`), completion of squares (`oneStepLqrCost_completion_of_squares`),
   global lower bound, unique minimizer, and `IsLeast` characterization
   (`oneStepLqrCost_feedbackCommand_le`, `oneStepLqrCost_eq_feedbackCommand_iff`,
   `isLeast_range_oneStepLqrCost`), and closed-form `2 × 2` adjugate and isotropic
   scalar-denominator FPGA gain formulas (`oneStepLqrGain_eq_det_inv_smul_adjugate`,
   `oneStepLqrGain_eq_fin_two_adjugate`, `oneStepLqrHessian_isotropic`, `oneStepLqrGain_isotropic`,
   `sub_mul_oneStepLqrGain_isotropic`).
3. **LANSCE 805 MHz LQR weight matrices and closed-loop instantiation (`lansceStateWeightQ`,
   `lansceControlWeightR`)**: positive-definite weight matrices `Q = 0.1 • 1` and `R = 100 • 1`,
   concrete scalar-denominator gain evaluation and unique global one-step optimality
   (`oneStepLqrGain_lansce_optimal`), and Schur stability of the closed-loop error matrix across
   `|Δω| ≤ 10⁵` rad/s and arbitrary forward phase drift (`isSchurStable_closedLoop_lansce`).

## Main declarations

- `feedforwardCommand`, `esoPredictedState_feedforwardCommand`,
  `esoPredictedState_eq_iff_eq_feedforwardCommand`, `feedforwardCommand_cavityControlMat`,
  `esoPredictedState_feedforwardCommand_cavityControlMat`, `feedforwardCommand_eulerControlMat`,
  `esoPredictedState_feedforwardCommand_eulerControlMat`,
  `discreteBasebandStep_feedforwardCommand_exact_tracking`, `nominalFeedforwardCommand`,
  `esoPredictedState_sub_of_nominalFeedforwardCommand`.
- `estimatedTrackingError`, `feedbackCommand`,
  `feedbackCommand_eq_neg_mulVec_estimatedTrackingError`, `totalControlCommand`,
  `estimatedTrackingError_esoPredictedState_totalControlCommand`.
- `oneStepLqrCost`, `oneStepLqrCost_nonneg`, `oneStepLqrHessian`,
  `oneStepLqrHessian_eq_lqrControlHessian`, `oneStepLqrGain`, `oneStepLqrGain_eq_lqrGain`,
  `posDef_oneStepLqrHessian_of_posDef_right`, `posDef_oneStepLqrHessian`,
  `isUnit_oneStepLqrHessian`, `oneStepLqrCost_completion_of_squares`,
  `oneStepLqrCost_feedbackCommand_eq_riccatiStep`, `oneStepLqrCost_feedbackCommand_le`,
  `oneStepLqrCost_eq_feedbackCommand_iff`, `isLeast_range_oneStepLqrCost`,
  `oneStepLqrCost_feedbackCommand_le_of_posDef_right`.
- `oneStepLqrGain_eq_det_inv_smul_adjugate`, `oneStepLqrGain_eq_fin_two_adjugate`,
  `oneStepLqrHessian_isotropic`, `oneStepLqrGain_isotropic`, `sub_mul_oneStepLqrGain_isotropic`.
- `lansceStateWeightQ`, `posDef_lansceStateWeightQ`, `lansceControlWeightR`,
  `posDef_lansceControlWeightR`, `esoPredictedState_feedforwardCommand_lansce`,
  `oneStepLqrGain_lansce_optimal`, `isSchurStable_closedLoop_lansce`.

## Source correspondence

- Section IV (`IEEE.tex`, lines 531–574):
  - Section IV-A, Eq. (19) (lines 537–548): `feedforwardCommand`,
    `esoPredictedState_feedforwardCommand`, `esoPredictedState_eq_iff_eq_feedforwardCommand`,
    `feedforwardCommand_cavityControlMat`, `esoPredictedState_feedforwardCommand_cavityControlMat`,
    `esoPredictedState_eq_iff_cavityControlMat`, `feedforwardCommand_eulerControlMat`,
    `esoPredictedState_feedforwardCommand_eulerControlMat`,
    `esoPredictedState_eq_iff_eulerControlMat`,
    `discreteBasebandStep_feedforwardCommand_exact_tracking`, `nominalFeedforwardCommand`,
    `esoPredictedState_sub_of_nominalFeedforwardCommand`,
    `esoPredictedState_sub_of_feedforwardCommand`.
  - Section IV-B, Eqs. (20)–(22) (lines 549–574): `estimatedTrackingError`, `feedbackCommand`,
    `feedbackCommand_eq_neg_mulVec_estimatedTrackingError`, `totalControlCommand`,
    `estimatedTrackingError_esoPredictedState_totalControlCommand`, `oneStepLqrCost`,
    `oneStepLqrCost_nonneg`, `oneStepLqrHessian`, `oneStepLqrHessian_eq_lqrControlHessian`,
    `oneStepLqrGain`, `oneStepLqrGain_eq_lqrGain`, `posDef_oneStepLqrHessian_of_posDef_right`,
    `posDef_oneStepLqrHessian`, `isUnit_oneStepLqrHessian`,
    `oneStepLqrCost_completion_of_squares`, `oneStepLqrCost_feedbackCommand_eq_riccatiStep`,
    `oneStepLqrCost_feedbackCommand_le`, `oneStepLqrCost_eq_feedbackCommand_iff`,
    `isLeast_range_oneStepLqrCost`, `oneStepLqrCost_feedbackCommand_le_of_posDef_right`,
    `oneStepLqrGain_eq_det_inv_smul_adjugate`, `oneStepLqrGain_eq_fin_two_adjugate`,
    `oneStepLqrHessian_isotropic`, `oneStepLqrGain_isotropic`,
    `sub_mul_oneStepLqrGain_isotropic`.
- Table I (`IEEE.tex`, lines 592–602):
  `lansceStateWeightQ`, `posDef_lansceStateWeightQ`, `posSemidef_lansceStateWeightQ`,
  `lansceControlWeightR`, `posDef_lansceControlWeightR`, `posSemidef_lansceControlWeightR`,
  `esoPredictedState_feedforwardCommand_lansce`, `oneStepLqrGain_lansce_optimal`,
  `isSchurStable_closedLoop_lansce`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2604_00340

/-! ### 1. One-step deadbeat feedforward control -/

/-- One-step deadbeat feedforward control command
`Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat)` driving the ESO predicted cavity state to the
next-step reference `xStarNext`. -/
noncomputable def feedforwardCommand (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xhat dhat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat)

/-- Curried definitional identity for `feedforwardCommand`. -/
theorem feedforwardCommand_def (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) :
    feedforwardCommand Ahat Bhat =
      fun xStarNext xhat dhat ↦ Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat) := by rfl

/-- Evaluation formula for `feedforwardCommand`. -/
@[simp, grind =]
theorem feedforwardCommand_apply (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xhat dhat : Fin 2 → ℝ) :
    feedforwardCommand Ahat Bhat xStarNext xhat dhat =
      Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat) := by rfl

/-- **Exact one-step deadbeat prediction**: when `Bhat` is invertible, substituting
`feedforwardCommand` into `esoPredictedState` drives the predicted state to
`xStarNext` in one step. -/
theorem esoPredictedState_feedforwardCommand {Bhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (Ahat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xhat dhat : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat (feedforwardCommand Ahat Bhat xStarNext xhat dhat) dhat =
      xStarNext := by
  have hdet : IsUnit Bhat.det := (Matrix.isUnit_iff_isUnit_det Bhat).mp hB
  rw [esoPredictedState_apply, feedforwardCommand_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  abel

/-- **Uniqueness of the one-step deadbeat feedforward command**: when `Bhat` is invertible, a
control vector `u` drives `esoPredictedState Ahat Bhat xhat u dhat` to `xStarNext` if and only if
`u = feedforwardCommand Ahat Bhat xStarNext xhat dhat`. -/
theorem esoPredictedState_eq_iff_eq_feedforwardCommand {Bhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (Ahat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xhat dhat u : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat u dhat = xStarNext ↔
      u = feedforwardCommand Ahat Bhat xStarNext xhat dhat := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ esoPredictedState_feedforwardCommand hB Ahat xStarNext xhat dhat⟩
  have hdet : IsUnit Bhat.det := (Matrix.isUnit_iff_isUnit_det Bhat).mp hB
  have hBu : Bhat *ᵥ u = xStarNext - Ahat *ᵥ xhat - dhat := by
    rw [esoPredictedState_apply] at h
    calc Bhat *ᵥ u
        = (Ahat *ᵥ xhat + Bhat *ᵥ u + dhat) - Ahat *ᵥ xhat - dhat := by abel
      _ = xStarNext - Ahat *ᵥ xhat - dhat := by rw [h]
  have hmul := congr_arg (Bhat⁻¹ *ᵥ ·) hBu
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    ← feedforwardCommand_apply] at hmul

/-- Division-only closed-form expression of `feedforwardCommand` for
`cavityControlMat ωHalf φFwdHat` at any nonzero loaded half-bandwidth `ωHalf ≠ 0`. -/
theorem feedforwardCommand_cavityControlMat {ωHalf : ℝ} (hω : ωHalf ≠ 0) (φFwdHat : ℝ)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat : Fin 2 → ℝ) :
    feedforwardCommand Ahat (cavityControlMat ωHalf φFwdHat) xStarNext xhat dhat =
      (ωHalf * (1 + φFwdHat ^ 2))⁻¹ •
        (iqSmallAngleRot (-φFwdHat) *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat)) := by
  rw [feedforwardCommand_apply, inv_cavityControlMat hω, Matrix.smul_mulVec]

/-- One-step deadbeat prediction for `cavityControlMat ωHalf φFwdHat` at any nonzero loaded
half-bandwidth `ωHalf ≠ 0` and arbitrary forward phase-drift estimate `φFwdHat`. -/
theorem esoPredictedState_feedforwardCommand_cavityControlMat {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (φFwdHat : ℝ) (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat : Fin 2 → ℝ) :
    esoPredictedState Ahat (cavityControlMat ωHalf φFwdHat) xhat
      (feedforwardCommand Ahat (cavityControlMat ωHalf φFwdHat) xStarNext xhat dhat) dhat =
      xStarNext :=
  esoPredictedState_feedforwardCommand (isUnit_cavityControlMat_iff.mpr hω)
    Ahat xStarNext xhat dhat

/-- Uniqueness of the one-step deadbeat feedforward command for `cavityControlMat ωHalf φFwdHat`
whenever `ωHalf ≠ 0`. -/
theorem esoPredictedState_eq_iff_cavityControlMat {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (φFwdHat : ℝ) (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat u : Fin 2 → ℝ) :
    esoPredictedState Ahat (cavityControlMat ωHalf φFwdHat) xhat u dhat = xStarNext ↔
      u = feedforwardCommand Ahat (cavityControlMat ωHalf φFwdHat) xStarNext xhat dhat :=
  esoPredictedState_eq_iff_eq_feedforwardCommand (isUnit_cavityControlMat_iff.mpr hω)
    Ahat xStarNext xhat dhat u

/-- Division-only closed-form expression of `feedforwardCommand` for the forward-Euler
control matrix `eulerControlMat Ts ωHalf φFwdHat` when `Ts ≠ 0` and `ωHalf ≠ 0`. -/
theorem feedforwardCommand_eulerControlMat {Ts ωHalf : ℝ} (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0)
    (φFwdHat : ℝ) (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat : Fin 2 → ℝ) :
    feedforwardCommand Ahat (eulerControlMat Ts ωHalf φFwdHat) xStarNext xhat dhat =
      (Ts * ωHalf * (1 + φFwdHat ^ 2))⁻¹ •
        (iqSmallAngleRot (-φFwdHat) *ᵥ (xStarNext - Ahat *ᵥ xhat - dhat)) := by
  rw [feedforwardCommand_apply, inv_eulerControlMat hTs hω, Matrix.smul_mulVec]

/-- One-step deadbeat prediction for `eulerControlMat Ts ωHalf φFwdHat` at any nonzero sampling
period `Ts ≠ 0`, nonzero loaded half-bandwidth `ωHalf ≠ 0`, and forward phase-drift estimate
`φFwdHat`. -/
theorem esoPredictedState_feedforwardCommand_eulerControlMat {Ts ωHalf : ℝ}
    (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0) (φFwdHat : ℝ)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat : Fin 2 → ℝ) :
    esoPredictedState Ahat (eulerControlMat Ts ωHalf φFwdHat) xhat
      (feedforwardCommand Ahat (eulerControlMat Ts ωHalf φFwdHat) xStarNext xhat dhat) dhat =
      xStarNext :=
  esoPredictedState_feedforwardCommand (isUnit_eulerControlMat_iff.mpr ⟨hTs, hω⟩)
    Ahat xStarNext xhat dhat

/-- Uniqueness of the one-step deadbeat feedforward command for `eulerControlMat Ts ωHalf φFwdHat`
whenever `Ts ≠ 0` and `ωHalf ≠ 0`. -/
theorem esoPredictedState_eq_iff_eulerControlMat {Ts ωHalf : ℝ}
    (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0) (φFwdHat : ℝ)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xhat dhat u : Fin 2 → ℝ) :
    esoPredictedState Ahat (eulerControlMat Ts ωHalf φFwdHat) xhat u dhat = xStarNext ↔
      u = feedforwardCommand Ahat (eulerControlMat Ts ωHalf φFwdHat) xStarNext xhat dhat :=
  esoPredictedState_eq_iff_eq_feedforwardCommand (isUnit_eulerControlMat_iff.mpr ⟨hTs, hω⟩)
    Ahat xStarNext xhat dhat u

/-- **Exact one-step plant tracking under matched model and observer estimates**: when `Bk` is
invertible and `(Ahat, Bhat, xhat, dhat) = (Ak, Bk, xk, dk)`, applying `feedforwardCommand`
drives the noiseless discrete baseband plant `discreteBasebandStep Ak Bk xk u dk` to `xStarNext` in
one step. -/
theorem discreteBasebandStep_feedforwardCommand_exact_tracking
    {Ak Bk Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ} {xk xhat dk dhat : Fin 2 → ℝ}
    (hB : IsUnit Bk) (hA : Ahat = Ak) (hBm : Bhat = Bk) (hx : xhat = xk) (hd : dhat = dk)
    (xStarNext : Fin 2 → ℝ) :
    discreteBasebandStep Ak Bk xk (feedforwardCommand Ahat Bhat xStarNext xhat dhat) dk =
      xStarNext := by
  rw [hA, hBm, hx, hd, ← esoPredictedState_eq_discreteBasebandStep]
  exact esoPredictedState_feedforwardCommand hB Ak xStarNext xk dk

/-- Reference-centered nominal feedforward command
`Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xStar - dhat)` canceling the reference transition and estimated
additive disturbance so that additive feedback acts directly on the tracking error `xhat - xStar`.
-/
noncomputable def nominalFeedforwardCommand (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xStar dhat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xStar - dhat)

/-- Curried definitional identity for `nominalFeedforwardCommand`. -/
theorem nominalFeedforwardCommand_def (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) :
    nominalFeedforwardCommand Ahat Bhat =
      fun xStarNext xStar dhat ↦ Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xStar - dhat) := by rfl

/-- Evaluation formula for `nominalFeedforwardCommand`. -/
@[simp, grind =]
theorem nominalFeedforwardCommand_apply (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xStar dhat : Fin 2 → ℝ) :
    nominalFeedforwardCommand Ahat Bhat xStarNext xStar dhat =
      Bhat⁻¹ *ᵥ (xStarNext - Ahat *ᵥ xStar - dhat) := by rfl

/-- `nominalFeedforwardCommand` coincides with `feedforwardCommand` evaluated at
the reference state `xStar`. -/
theorem nominalFeedforwardCommand_eq_feedforwardCommand (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xStar dhat : Fin 2 → ℝ) :
    nominalFeedforwardCommand Ahat Bhat xStarNext xStar dhat =
      feedforwardCommand Ahat Bhat xStarNext xStar dhat := by rfl

/-- **Homogeneous one-step tracking-error reduction under nominal feedforward plus feedback**: when
`Bhat` is invertible, applying `nominalFeedforwardCommand Ahat Bhat xStarNext xStar dhat + uFb`
reduces the next-step predicted tracking error to `Ahat *ᵥ (xhat - xStar) + Bhat *ᵥ uFb`. -/
theorem esoPredictedState_sub_of_nominalFeedforwardCommand {Bhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (Ahat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xStar xhat dhat uFb : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat
        (nominalFeedforwardCommand Ahat Bhat xStarNext xStar dhat + uFb) dhat - xStarNext =
      Ahat *ᵥ (xhat - xStar) + Bhat *ᵥ uFb := by
  have hdet : IsUnit Bhat.det := (Matrix.isUnit_iff_isUnit_det Bhat).mp hB
  rw [esoPredictedState_apply, nominalFeedforwardCommand_apply, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, Matrix.mulVec_sub]
  abel

/-- Perturbing `feedforwardCommand` by an additive input `uFb` shifts the ESO predicted
state relative to `xStarNext` by `Bhat *ᵥ uFb`. -/
theorem esoPredictedState_sub_of_feedforwardCommand {Bhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (Ahat : Matrix (Fin 2) (Fin 2) ℝ)
    (xStarNext xhat dhat uFb : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat
        (feedforwardCommand Ahat Bhat xStarNext xhat dhat + uFb) dhat - xStarNext =
      Bhat *ᵥ uFb := by
  have hdet : IsUnit Bhat.det := (Matrix.isUnit_iff_isUnit_det Bhat).mp hB
  rw [esoPredictedState_apply, feedforwardCommand_apply, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  abel

/-! ### 2. One-step linear-quadratic feedback control -/

/-- Estimated cavity tracking error `ehat = xhat - xStar` comparing the state estimate `xhat`
against the target reference vector `xStar`. -/
def estimatedTrackingError (xhat xStar : Fin 2 → ℝ) : Fin 2 → ℝ := xhat - xStar

/-- Definitional unfolding of `estimatedTrackingError`. -/
theorem estimatedTrackingError_def (xhat xStar : Fin 2 → ℝ) :
    estimatedTrackingError xhat xStar = xhat - xStar := by rfl

/-- Coordinatewise evaluation of `estimatedTrackingError`. -/
@[simp, grind =]
theorem estimatedTrackingError_apply (xhat xStar : Fin 2 → ℝ) (i : Fin 2) :
    estimatedTrackingError xhat xStar i = xhat i - xStar i := by rfl

/-- Zero estimated tracking error when the state estimate equals the reference `x`. -/
@[simp]
theorem estimatedTrackingError_self (x : Fin 2 → ℝ) :
    estimatedTrackingError x x = 0 := sub_self x

/-- `estimatedTrackingError xhat xStar` vanishes if and only if `xhat = xStar`. -/
theorem estimatedTrackingError_eq_zero_iff {xhat xStar : Fin 2 → ℝ} :
    estimatedTrackingError xhat xStar = 0 ↔ xhat = xStar := sub_eq_zero

/-- State-feedback control command `Kk *ᵥ (xStar - xhat)` acting on the negative estimated tracking
error `xStar - xhat`. -/
def feedbackCommand (Kk : Matrix (Fin 2) (Fin 2) ℝ) (xStar xhat : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Kk *ᵥ (xStar - xhat)

/-- Curried definitional identity for `feedbackCommand`. -/
theorem feedbackCommand_def (Kk : Matrix (Fin 2) (Fin 2) ℝ) :
    feedbackCommand Kk = fun xStar xhat ↦ Kk *ᵥ (xStar - xhat) := by rfl

/-- Evaluation formula for `feedbackCommand`. -/
@[simp, grind =]
theorem feedbackCommand_apply (Kk : Matrix (Fin 2) (Fin 2) ℝ) (xStar xhat : Fin 2 → ℝ) :
    feedbackCommand Kk xStar xhat = Kk *ᵥ (xStar - xhat) := by rfl

/-- Expresses `feedbackCommand` in negative-error LQR sign convention
`-(Kk *ᵥ estimatedTrackingError xhat xStar)`. -/
theorem feedbackCommand_eq_neg_mulVec_estimatedTrackingError
    (Kk : Matrix (Fin 2) (Fin 2) ℝ) (xStar xhat : Fin 2 → ℝ) :
    feedbackCommand Kk xStar xhat = -(Kk *ᵥ estimatedTrackingError xhat xStar) := by
  rw [feedbackCommand_apply, estimatedTrackingError_def, ← Matrix.mulVec_neg, neg_sub]

/-- Combined feedforward plus feedback control command `uFf + uFb`. -/
def totalControlCommand (uFf uFb : Fin 2 → ℝ) : Fin 2 → ℝ := uFf + uFb

/-- Curried definitional identity for `totalControlCommand`. -/
theorem totalControlCommand_def : totalControlCommand = fun uFf uFb ↦ uFf + uFb := by rfl

/-- Evaluation formula for `totalControlCommand`. -/
@[simp, grind =]
theorem totalControlCommand_apply (uFf uFb : Fin 2 → ℝ) :
    totalControlCommand uFf uFb = uFf + uFb := by rfl

/-- Closed-loop one-step transition of `estimatedTrackingError` under combined nominal
feedforward and state feedback `feedbackCommand Kk xStar xhat`. -/
theorem estimatedTrackingError_esoPredictedState_totalControlCommand
    {Bhat : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit Bhat)
    (Ahat Kk : Matrix (Fin 2) (Fin 2) ℝ) (xStarNext xStar xhat dhat : Fin 2 → ℝ) :
    estimatedTrackingError
      (esoPredictedState Ahat Bhat xhat
        (totalControlCommand
          (nominalFeedforwardCommand Ahat Bhat xStarNext xStar dhat)
          (feedbackCommand Kk xStar xhat))
        dhat)
      xStarNext =
      (Ahat - Bhat * Kk) *ᵥ estimatedTrackingError xhat xStar := by
  rw [estimatedTrackingError_def, totalControlCommand_apply,
    esoPredictedState_sub_of_nominalFeedforwardCommand hB,
    feedbackCommand_eq_neg_mulVec_estimatedTrackingError, ← estimatedTrackingError_def,
    Matrix.mulVec_neg, Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- One-step quadratic tracking and control-effort performance index
`(Ahat *ᵥ ehat + Bhat *ᵥ u) ⬝ᵥ (Q *ᵥ (Ahat *ᵥ ehat + Bhat *ᵥ u)) + u ⬝ᵥ (R *ᵥ u)`. -/
def oneStepLqrCost (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) (ehat u : Fin 2 → ℝ) : ℝ :=
  (Ahat *ᵥ ehat + Bhat *ᵥ u) ⬝ᵥ (Q *ᵥ (Ahat *ᵥ ehat + Bhat *ᵥ u)) + u ⬝ᵥ (R *ᵥ u)

/-- Definitional unfolding of `oneStepLqrCost`. -/
theorem oneStepLqrCost_def (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) (ehat u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R ehat u =
      (Ahat *ᵥ ehat + Bhat *ᵥ u) ⬝ᵥ (Q *ᵥ (Ahat *ᵥ ehat + Bhat *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) := by rfl

/-- Identification of `oneStepLqrCost` with the `1`-step finite-horizon LQR cost
`Matrix.lqrFiniteCost Ahat Bhat 0 R Q 1 ehat (fun _ ↦ u)`. -/
theorem oneStepLqrCost_eq_lqrFiniteCost (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ)
    (ehat u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R ehat u =
      Matrix.lqrFiniteCost Ahat Bhat 0 R Q 1 ehat (fun _ ↦ u) := by
  rw [Matrix.lqrFiniteCost_succ, oneStepLqrCost_def]
  simp [add_comm]

/-- Nonnegativity of `oneStepLqrCost` whenever `Q` and `R` are positive semidefinite. -/
theorem oneStepLqrCost_nonneg (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (ehat u : Fin 2 → ℝ) :
    0 ≤ oneStepLqrCost Ahat Bhat Q R ehat u := by
  rw [oneStepLqrCost_def]
  have h1 : 0 ≤ (Ahat *ᵥ ehat + Bhat *ᵥ u) ⬝ᵥ (Q *ᵥ (Ahat *ᵥ ehat + Bhat *ᵥ u)) := by
    simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (Ahat *ᵥ ehat + Bhat *ᵥ u)
  have h2 : 0 ≤ u ⬝ᵥ (R *ᵥ u) := by
    simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u
  linarith

/-- One-step LQR control-Hessian matrix `Bhatᵀ * Q * Bhat + R`. -/
def oneStepLqrHessian (Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Bhatᵀ * Q * Bhat + R

/-- Definitional unfolding of `oneStepLqrHessian`. -/
theorem oneStepLqrHessian_def (Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrHessian Bhat Q R = Bhatᵀ * Q * Bhat + R := by rfl

/-- Entrywise evaluation of `oneStepLqrHessian`. -/
@[simp, grind =]
theorem oneStepLqrHessian_apply (Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    oneStepLqrHessian Bhat Q R i j = (Bhatᵀ * Q * Bhat + R) i j := by rfl

/-- Exact agreement of `oneStepLqrHessian` with `Matrix.lqrControlHessian Bhat R Q`. -/
theorem oneStepLqrHessian_eq_lqrControlHessian (Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrHessian Bhat Q R = Matrix.lqrControlHessian Bhat R Q := by
  rw [oneStepLqrHessian_def, Matrix.lqrControlHessian_def, add_comm]

/-- Symmetry of `oneStepLqrHessian` when `Q` and `R` are symmetric. -/
theorem isSymm_oneStepLqrHessian (Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) :
    (oneStepLqrHessian Bhat Q R).IsSymm := by
  rw [oneStepLqrHessian_eq_lqrControlHessian]
  exact Matrix.isSymm_lqrControlHessian Bhat hR hQ

/-- Optimal one-step LQR feedback gain matrix `(Bhatᵀ * Q * Bhat + R)⁻¹ * (Bhatᵀ * Q * Ahat)`. -/
noncomputable def oneStepLqrGain (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (Bhatᵀ * Q * Bhat + R)⁻¹ * (Bhatᵀ * Q * Ahat)

/-- Definitional unfolding of `oneStepLqrGain`. -/
theorem oneStepLqrGain_def (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrGain Ahat Bhat Q R = (Bhatᵀ * Q * Bhat + R)⁻¹ * (Bhatᵀ * Q * Ahat) := by rfl

/-- Entrywise evaluation of `oneStepLqrGain`. -/
@[simp, grind =]
theorem oneStepLqrGain_apply (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    oneStepLqrGain Ahat Bhat Q R i j =
      ((Bhatᵀ * Q * Bhat + R)⁻¹ * (Bhatᵀ * Q * Ahat)) i j := by rfl

/-- Exact agreement of `oneStepLqrGain` with the Kalman–LQR gain
`Matrix.lqrGain Ahat Bhat R Q`. -/
theorem oneStepLqrGain_eq_lqrGain (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrGain Ahat Bhat Q R = Matrix.lqrGain Ahat Bhat R Q := by
  rw [oneStepLqrGain_def, ← oneStepLqrHessian_def, oneStepLqrHessian_eq_lqrControlHessian,
    Matrix.lqrGain_def]

/-- Normal-equation identity `oneStepLqrHessian Bhat Q R * oneStepLqrGain Ahat Bhat Q R =
Bhatᵀ * Q * Ahat` whenever `oneStepLqrHessian Bhat Q R` is invertible. -/
theorem oneStepLqrHessian_mul_oneStepLqrGain (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    {Q R : Matrix (Fin 2) (Fin 2) ℝ} (hS : IsUnit (oneStepLqrHessian Bhat Q R)) :
    oneStepLqrHessian Bhat Q R * oneStepLqrGain Ahat Bhat Q R = Bhatᵀ * Q * Ahat := by
  rw [oneStepLqrHessian_eq_lqrControlHessian, oneStepLqrGain_eq_lqrGain]
  rw [oneStepLqrHessian_eq_lqrControlHessian] at hS
  exact Matrix.lqrControlHessian_mul_lqrGain Ahat Bhat hS

/-! ### Disjunctive positive-definiteness and unique global optimality -/

/-- When `Q` is positive semidefinite and `R` is strictly positive definite,
`oneStepLqrHessian Bhat Q R` is strictly positive definite for every `Bhat` (without requiring
invertibility of `Bhat`). -/
theorem posDef_oneStepLqrHessian_of_posDef_right {Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (Bhat : Matrix (Fin 2) (Fin 2) ℝ) (hQ : Q.PosSemidef) (hR : R.PosDef) :
    (oneStepLqrHessian Bhat Q R).PosDef := by
  rw [oneStepLqrHessian_eq_lqrControlHessian]
  exact Matrix.posDef_lqrControlHessian Bhat hR hQ

private lemma posDef_transpose_mul_mul_of_isUnit {Bhat Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosDef) :
    (Bhatᵀ * Q * Bhat).PosDef := by
  have hQsymm : Q.IsSymm := hQ.isHermitian.isSymm
  have hsymm : (Bhatᵀ * Q * Bhat).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hQsymm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hdet : IsUnit Bhat.det := (Matrix.isUnit_iff_isUnit_det Bhat).mp hB
  have hBx : Bhat *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have hmul := congr_arg (Bhat⁻¹ *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
  have hquad : x ⬝ᵥ ((Bhatᵀ * Q * Bhat) *ᵥ x) = (Bhat *ᵥ x) ⬝ᵥ (Q *ᵥ (Bhat *ᵥ x)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec x Bhatᵀ (Q *ᵥ (Bhat *ᵥ x)), Matrix.vecMul_transpose]
  rw [star_trivial, hquad]
  simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hBx

/-- **Disjunctive positive-definiteness of `oneStepLqrHessian`**: when `Bhat` is
invertible and `Q, R` are positive semidefinite with at least one of `Q` or `R` strictly positive
definite, `oneStepLqrHessian Bhat Q R` is strictly positive definite. -/
theorem posDef_oneStepLqrHessian {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef) :
    (oneStepLqrHessian Bhat Q R).PosDef := by
  rcases hQR with hQpos | hRpos
  · rw [oneStepLqrHessian_def]
    exact (posDef_transpose_mul_mul_of_isUnit hB hQpos).add_posSemidef hR
  · exact posDef_oneStepLqrHessian_of_posDef_right Bhat hQ hRpos

/-- Nonsingularity of `oneStepLqrHessian` when `Bhat` is invertible and `Q, R` are
positive semidefinite with `Q.PosDef ∨ R.PosDef`. -/
theorem isUnit_oneStepLqrHessian {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef) :
    IsUnit (oneStepLqrHessian Bhat Q R) :=
  (posDef_oneStepLqrHessian hB hQ hR hQR).isUnit

private lemma dotProduct_transpose_mul_mul_mulVec (M S : Matrix (Fin 2) (Fin 2) ℝ)
    (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), Matrix.vecMul_transpose]

/-- Algebraic completion of squares for `oneStepLqrCost` whenever `Q, R` are symmetric and
`oneStepLqrHessian Bhat Q R` is invertible. -/
private lemma oneStepLqrCost_eq_riccatiStep_add_quad {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQsymm : Q.IsSymm) (hRsymm : R.IsSymm) (hS : IsUnit (oneStepLqrHessian Bhat Q R))
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (ehat u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R ehat u =
      ehat ⬝ᵥ (Matrix.riccatiStep Ahat Bhat 0 R Q *ᵥ ehat) +
        (u + oneStepLqrGain Ahat Bhat Q R *ᵥ ehat) ⬝ᵥ
          (oneStepLqrHessian Bhat Q R *ᵥ (u + oneStepLqrGain Ahat Bhat Q R *ᵥ ehat)) := by
  set S := oneStepLqrHessian Bhat Q R
  set K := oneStepLqrGain Ahat Bhat Q R
  have hSsymm : S.IsSymm := isSymm_oneStepLqrHessian Bhat hQsymm hRsymm
  have hS_lqr : IsUnit (Matrix.lqrControlHessian Bhat R Q) := by
    rwa [← oneStepLqrHessian_eq_lqrControlHessian]
  have hKTSK : Kᵀ * S * K = Ahatᵀ * Q * Bhat * S⁻¹ * (Bhatᵀ * Q * Ahat) := by
    have htr : Kᵀ * S = Ahatᵀ * Q * Bhat := by
      dsimp only [K, S]
      rw [oneStepLqrGain_eq_lqrGain, oneStepLqrHessian_eq_lqrControlHessian]
      exact Matrix.transpose_lqrGain_mul_lqrControlHessian Ahat Bhat hRsymm hQsymm hS_lqr
    rw [htr]
    dsimp only [K, S]
    rw [oneStepLqrGain_def, oneStepLqrHessian_def, ← Matrix.mul_assoc]
  have hcross : (Ahat *ᵥ ehat) ⬝ᵥ (Q *ᵥ (Bhat *ᵥ u)) = u ⬝ᵥ (S *ᵥ (K *ᵥ ehat)) := by
    dsimp only [K, S]
    rw [Matrix.mulVec_mulVec ehat _ _, oneStepLqrHessian_mul_oneStepLqrGain Ahat Bhat hS,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec u Bhatᵀ (Q *ᵥ (Ahat *ᵥ ehat)), Matrix.vecMul_transpose,
      hQsymm.dotProduct_mulVec_comm]
  have hSu : u ⬝ᵥ (S *ᵥ u) = u ⬝ᵥ ((Bhatᵀ * Q * Bhat) *ᵥ u) + u ⬝ᵥ (R *ᵥ u) := by
    dsimp only [S]
    rw [oneStepLqrHessian_def, Matrix.add_mulVec, dotProduct_add]
  have hricc : ehat ⬝ᵥ (Matrix.riccatiStep Ahat Bhat 0 R Q *ᵥ ehat) =
      ehat ⬝ᵥ ((Ahatᵀ * Q * Ahat) *ᵥ ehat) - ehat ⬝ᵥ ((Kᵀ * S * K) *ᵥ ehat) := by
    rw [Matrix.riccatiStep_def, zero_add, ← oneStepLqrHessian_eq_lqrControlHessian]
    change ehat ⬝ᵥ ((Ahatᵀ * Q * Ahat - Ahatᵀ * Q * Bhat * S⁻¹ * (Bhatᵀ * Q * Ahat)) *ᵥ ehat) = _
    rw [← hKTSK, Matrix.sub_mulVec, dotProduct_sub]
  rw [oneStepLqrCost_def, hQsymm.add_dotProduct_mulVec_add, hSsymm.add_dotProduct_mulVec_add,
    hricc, hcross, ← dotProduct_transpose_mul_mul_mulVec Ahat Q ehat,
    ← dotProduct_transpose_mul_mul_mulVec Bhat Q u,
    ← dotProduct_transpose_mul_mul_mulVec K S ehat, hSu]
  ring

/-- Evaluation of `oneStepLqrCost` at the optimal feedback command
`feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat` equals the single-step Riccati value
`ehat ⬝ᵥ (Matrix.riccatiStep Ahat Bhat 0 R Q *ᵥ ehat)`. -/
theorem oneStepLqrCost_feedbackCommand_eq_riccatiStep {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar : Fin 2 → ℝ) :
    let ehat := estimatedTrackingError xhat xStar
    let uFb := feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat
    oneStepLqrCost Ahat Bhat Q R ehat uFb =
      ehat ⬝ᵥ (Matrix.riccatiStep Ahat Bhat 0 R Q *ᵥ ehat) := by
  intro ehat uFb
  have hS : IsUnit (oneStepLqrHessian Bhat Q R) := isUnit_oneStepLqrHessian hB hQ hR hQR
  rw [oneStepLqrCost_eq_riccatiStep_add_quad hQ.isHermitian.isSymm hR.isHermitian.isSymm hS]
  have hzero : uFb + oneStepLqrGain Ahat Bhat Q R *ᵥ ehat = 0 := by
    dsimp only [uFb, ehat]
    rw [feedbackCommand_eq_neg_mulVec_estimatedTrackingError, neg_add_cancel]
  rw [hzero, Matrix.mulVec_zero, dotProduct_zero, add_zero]

/-- **One-step LQR completion of squares**: under `IsUnit Bhat`, `Q.PosSemidef`, `R.PosSemidef`,
and `Q.PosDef ∨ R.PosDef`, the one-step performance index decomposes into its optimal value at
`uFb = feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat` plus the positive-definite
quadratic deviation `(u - uFb) ⬝ᵥ (oneStepLqrHessian Bhat Q R *ᵥ (u - uFb))`. -/
theorem oneStepLqrCost_completion_of_squares {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar u : Fin 2 → ℝ) :
    let ehat := estimatedTrackingError xhat xStar
    let uFb := feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat
    oneStepLqrCost Ahat Bhat Q R ehat u =
      oneStepLqrCost Ahat Bhat Q R ehat uFb +
        (u - uFb) ⬝ᵥ (oneStepLqrHessian Bhat Q R *ᵥ (u - uFb)) := by
  intro ehat uFb
  have hS : IsUnit (oneStepLqrHessian Bhat Q R) := isUnit_oneStepLqrHessian hB hQ hR hQR
  have hsub : u - uFb = u + oneStepLqrGain Ahat Bhat Q R *ᵥ ehat := by
    dsimp only [uFb, ehat]
    rw [feedbackCommand_eq_neg_mulVec_estimatedTrackingError, sub_neg_eq_add]
  rw [oneStepLqrCost_eq_riccatiStep_add_quad hQ.isHermitian.isSymm hR.isHermitian.isSymm hS,
    oneStepLqrCost_feedbackCommand_eq_riccatiStep hB hQ hR hQR Ahat xhat xStar, hsub]

/-- **Global one-step LQR optimality**: `feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat`
minimizes `oneStepLqrCost` over all control vectors `u : Fin 2 → ℝ` whenever `Bhat` is invertible
and `Q, R` are positive semidefinite with `Q.PosDef ∨ R.PosDef`. -/
theorem oneStepLqrCost_feedbackCommand_le {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar)
      (feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat) ≤
      oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar) u := by
  rw [oneStepLqrCost_completion_of_squares hB hQ hR hQR Ahat xhat xStar u]
  have hpos := (posDef_oneStepLqrHessian hB hQ hR hQR).posSemidef.dotProduct_mulVec_nonneg
    (u - feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat)
  simpa only [star_trivial, le_add_iff_nonneg_right] using hpos

/-- **Uniqueness of the one-step LQR minimizer**: under `IsUnit Bhat`, `Q.PosSemidef`,
`R.PosSemidef`, and `Q.PosDef ∨ R.PosDef`, a control vector `u` attains the minimum one-step cost
if and only if `u = feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat`. -/
theorem oneStepLqrCost_eq_feedbackCommand_iff {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar) u =
      oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar)
        (feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat) ↔
      u = feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat := by
  have hPD : (oneStepLqrHessian Bhat Q R).PosDef := posDef_oneStepLqrHessian hB hQ hR hQR
  rw [oneStepLqrCost_completion_of_squares hB hQ hR hQR Ahat xhat xStar u, add_eq_left]
  set uFb := feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, sub_self, Matrix.mulVec_zero, dotProduct_zero]⟩
  have hmul : oneStepLqrHessian Bhat Q R *ᵥ (u - uFb) = 0 :=
    hPD.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h0)
  exact sub_eq_zero.mp (hPD.mulVec_injective (hmul.trans (Matrix.mulVec_zero _).symm))

/-- `IsLeast` characterization of the minimum value of `oneStepLqrCost` over all control
inputs `u : Fin 2 → ℝ`. -/
theorem isLeast_range_oneStepLqrCost {Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : IsUnit Bhat) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hQR : Q.PosDef ∨ R.PosDef)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar : Fin 2 → ℝ) :
    IsLeast
      (Set.range (oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar)))
      (oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar)
        (feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat)) :=
  ⟨⟨feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat, rfl⟩,
    by rintro _ ⟨u, rfl⟩; exact oneStepLqrCost_feedbackCommand_le hB hQ hR hQR Ahat xhat xStar u⟩

/-- Global one-step LQR lower bound when `Q` is positive semidefinite and `R` is strictly positive
definite, valid for arbitrary (possibly singular) `Bhat`. -/
theorem oneStepLqrCost_feedbackCommand_le_of_posDef_right {Q R : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef)
    (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) (xhat xStar u : Fin 2 → ℝ) :
    oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar)
      (feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat) ≤
      oneStepLqrCost Ahat Bhat Q R (estimatedTrackingError xhat xStar) u := by
  let ehat := estimatedTrackingError xhat xStar
  let uFb := feedbackCommand (oneStepLqrGain Ahat Bhat Q R) xStar xhat
  have hcost : ∀ v : Fin 2 → ℝ,
      oneStepLqrCost Ahat Bhat Q R ehat v =
        ehat ⬝ᵥ ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ehat) + v ⬝ᵥ (R *ᵥ v) +
          (Ahat *ᵥ ehat + Bhat *ᵥ v) ⬝ᵥ (Q *ᵥ (Ahat *ᵥ ehat + Bhat *ᵥ v)) := fun v ↦ by
    rw [oneStepLqrCost_def, Matrix.zero_mulVec, dotProduct_zero, zero_add, add_comm]
  have huFb : uFb = -(Matrix.lqrGain Ahat Bhat R Q *ᵥ ehat) := by
    dsimp only [uFb, ehat]
    rw [feedbackCommand_eq_neg_mulVec_estimatedTrackingError, oneStepLqrGain_eq_lqrGain]
  have hmin : oneStepLqrCost Ahat Bhat Q R ehat uFb =
      ehat ⬝ᵥ (Matrix.riccatiStep Ahat Bhat 0 R Q *ᵥ ehat) := by
    rw [hcost uFb]
    exact (Matrix.lqr_step_cost_eq_iff Ahat Bhat 0 hR hQ ehat uFb).mpr huFb
  rw [hmin, hcost u]
  exact Matrix.le_lqr_step_cost Ahat Bhat 0 hR hQ ehat u

/-! ### Closed-form `2 × 2` adjugate and isotropic scalar-denominator FPGA gain formulas -/

/-- Adjugate-determinant closed form of `oneStepLqrGain`:
`(oneStepLqrHessian Bhat Q R).det⁻¹ • (oneStepLqrHessian Bhat Q R).adjugate * (Bhatᵀ * Q * Ahat)`.
-/
theorem oneStepLqrGain_eq_det_inv_smul_adjugate
    (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrGain Ahat Bhat Q R =
      (oneStepLqrHessian Bhat Q R).det⁻¹ •
        (oneStepLqrHessian Bhat Q R).adjugate * (Bhatᵀ * Q * Ahat) := by
  rw [oneStepLqrGain_def, ← oneStepLqrHessian_def, Matrix.inv_def, Ring.inverse_eq_inv']

/-- Explicit `2 × 2` entrywise adjugate closed form of `oneStepLqrGain` for direct
arithmetic implementation without iterative matrix inversion. -/
theorem oneStepLqrGain_eq_fin_two_adjugate
    (Ahat Bhat Q R : Matrix (Fin 2) (Fin 2) ℝ) :
    let S := oneStepLqrHessian Bhat Q R
    oneStepLqrGain Ahat Bhat Q R =
      S.det⁻¹ •
        Matrix.of ![![S 1 1, -S 0 1], ![-S 1 0, S 0 0]] * (Bhatᵀ * Q * Ahat) := by
  intro S
  dsimp only [S]
  rw [oneStepLqrGain_eq_det_inv_smul_adjugate, Matrix.adjugate_fin_two]

/-- **Scalar-matrix reduction of `oneStepLqrHessian` under isotropic weights**: for
`Bhat = β • iqSmallAngleRot φFwdHat`, `Q = q • 1`, and `R = r • 1`, the `2 × 2` control Hessian
collapses to the scalar multiple `(q * β ^ 2 * (1 + φFwdHat ^ 2) + r) • 1`. -/
theorem oneStepLqrHessian_isotropic (β φFwdHat q r : ℝ) :
    oneStepLqrHessian (β • iqSmallAngleRot φFwdHat) (q • 1) (r • 1) =
      (q * β ^ 2 * (1 + φFwdHat ^ 2) + r) • 1 := by
  rw [oneStepLqrHessian_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    transpose_mul_iqSmallAngleRot, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Division-only closed-form FPGA gain formula under isotropic weights**: when
`q * β ^ 2 * (1 + φFwdHat ^ 2) + r ≠ 0`, `oneStepLqrGain` for `Bhat = β • iqSmallAngleRot φFwdHat`,
`Q = q • 1`, and `R = r • 1` reduces to a single scalar division multiplying
`iqSmallAngleRot (-φFwdHat) * Ahat`. -/
theorem oneStepLqrGain_isotropic {β φFwdHat q r : ℝ}
    (hden : q * β ^ 2 * (1 + φFwdHat ^ 2) + r ≠ 0)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) :
    oneStepLqrGain Ahat (β • iqSmallAngleRot φFwdHat) (q • 1) (r • 1) =
      ((q * β) / (q * β ^ 2 * (1 + φFwdHat ^ 2) + r)) •
        (iqSmallAngleRot (-φFwdHat) * Ahat) := by
  let d : ℝ := q * β ^ 2 * (1 + φFwdHat ^ 2) + r
  have hinv : ((d • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) = d⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hden,
      one_smul]
  rw [oneStepLqrGain_def, ← oneStepLqrHessian_def, oneStepLqrHessian_isotropic]
  change (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *
      ((β • iqSmallAngleRot φFwdHat)ᵀ * (q • 1) * Ahat) =
    ((q * β) / d) • (iqSmallAngleRot (-φFwdHat) * Ahat)
  rw [hinv, Matrix.transpose_smul, transpose_iqSmallAngleRot, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
    smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- **Isotropic closed-loop scalar contraction identity**: for `Bhat = β • iqSmallAngleRot φFwdHat`
and isotropic weights `Q = q • 1`, `R = r • 1` with nonzero Hessian scalar
`q * β ^ 2 * (1 + φFwdHat ^ 2) + r ≠ 0`, the closed-loop error transition matrix
`Ahat - Bhat * oneStepLqrGain Ahat Bhat (q • 1) (r • 1)` equals the scalar contraction
`(r / (q * β ^ 2 * (1 + φFwdHat ^ 2) + r)) • Ahat`, independent of the direction of `φFwdHat`. -/
theorem sub_mul_oneStepLqrGain_isotropic {β φFwdHat q r : ℝ}
    (hden : q * β ^ 2 * (1 + φFwdHat ^ 2) + r ≠ 0)
    (Ahat : Matrix (Fin 2) (Fin 2) ℝ) :
    Ahat - (β • iqSmallAngleRot φFwdHat) *
        oneStepLqrGain Ahat (β • iqSmallAngleRot φFwdHat) (q • 1) (r • 1) =
      (r / (q * β ^ 2 * (1 + φFwdHat ^ 2) + r)) • Ahat := by
  let d : ℝ := q * β ^ 2 * (1 + φFwdHat ^ 2) + r
  have hrot : iqSmallAngleRot φFwdHat * iqSmallAngleRot (-φFwdHat) = (1 + φFwdHat ^ 2) • 1 := by
    rw [iqSmallAngleRot_eq_iqPencil, iqSmallAngleRot_eq_iqPencil, iqPencil_mul_iqPencil]
    have h1 : 1 * 1 - φFwdHat * -φFwdHat = 1 + φFwdHat ^ 2 := by ring
    have h2 : 1 * -φFwdHat + φFwdHat * 1 = 0 := by ring
    rw [h1, h2, iqPencil_zero_right]
  rw [oneStepLqrGain_isotropic hden, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, hrot,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, smul_smul]
  nth_rw 1 [← one_smul ℝ Ahat]
  rw [← sub_smul]
  congr 1
  change 1 - β * (q * β / d) * (1 + φFwdHat ^ 2) = r / d
  have hnum : d - q * β ^ 2 * (1 + φFwdHat ^ 2) = r := by dsimp only [d]; ring
  calc 1 - β * (q * β / d) * (1 + φFwdHat ^ 2)
      = d / d - (q * β ^ 2 * (1 + φFwdHat ^ 2)) / d := by rw [div_self hden]; ring
    _ = (d - q * β ^ 2 * (1 + φFwdHat ^ 2)) / d := (sub_div _ _ _).symm
    _ = r / d := by rw [hnum]

/-! ### 3. Table I LQR weight constants and LANSCE 805 MHz instantiation -/

/-- State tracking error weight matrix `Q = 0.1 • 1` for the LANSCE 805 MHz controller. -/
noncomputable def lansceStateWeightQ : Matrix (Fin 2) (Fin 2) ℝ := (0.1 : ℝ) • 1

/-- Definitional unfolding of `lansceStateWeightQ`. -/
theorem lansceStateWeightQ_def : lansceStateWeightQ = (0.1 : ℝ) • 1 := by rfl

/-- Strict positive-definiteness of `lansceStateWeightQ`. -/
theorem posDef_lansceStateWeightQ : lansceStateWeightQ.PosDef := by
  rw [lansceStateWeightQ_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive-semidefiniteness of `lansceStateWeightQ`. -/
theorem posSemidef_lansceStateWeightQ : lansceStateWeightQ.PosSemidef :=
  posDef_lansceStateWeightQ.posSemidef

/-- Control-effort weight matrix `R = 100 • 1` for the LANSCE 805 MHz controller. -/
noncomputable def lansceControlWeightR : Matrix (Fin 2) (Fin 2) ℝ := (100 : ℝ) • 1

/-- Definitional unfolding of `lansceControlWeightR`. -/
theorem lansceControlWeightR_def : lansceControlWeightR = (100 : ℝ) • 1 := by rfl

/-- Strict positive-definiteness of `lansceControlWeightR`. -/
theorem posDef_lansceControlWeightR : lansceControlWeightR.PosDef := by
  rw [lansceControlWeightR_def]
  exact Matrix.PosDef.one.smul (by norm_num)

/-- Positive-semidefiniteness of `lansceControlWeightR`. -/
theorem posSemidef_lansceControlWeightR : lansceControlWeightR.PosSemidef :=
  posDef_lansceControlWeightR.posSemidef

/-- One-step deadbeat prediction of `feedforwardCommand` on the LANSCE 805 MHz
forward-Euler cavity model for every detuning `Δω` and forward phase-drift estimate `φFwdHat`. -/
theorem esoPredictedState_feedforwardCommand_lansce (Δω φFwdHat : ℝ)
    (xStarNext xhat dhat : Fin 2 → ℝ) :
    let Ahat := eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω
    let Bhat := eulerControlMat lansceSamplingPeriod lansceHalfBandwidth φFwdHat
    esoPredictedState Ahat Bhat xhat (feedforwardCommand Ahat Bhat xStarNext xhat dhat) dhat =
      xStarNext :=
  esoPredictedState_feedforwardCommand (isUnit_eulerControlMat_lansce φFwdHat)
    (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω) xStarNext xhat dhat

/-- **Closed-form evaluation and unique global one-step optimality of the LANSCE 805 MHz LQR
gain**: for any detuning `Δω` and forward phase-drift estimate `φFwdHat`, `oneStepLqrGain` on
`eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω` and
`eulerControlMat lansceSamplingPeriod lansceHalfBandwidth φFwdHat` with weights
`lansceStateWeightQ` and `lansceControlWeightR` admits the division-only closed form and uniquely
minimizes `oneStepLqrCost` over all control vectors `u : Fin 2 → ℝ`. -/
theorem oneStepLqrGain_lansce_optimal (Δω φFwdHat : ℝ) (xhat xStar : Fin 2 → ℝ) :
    let Ahat := eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω
    let Bhat := eulerControlMat lansceSamplingPeriod lansceHalfBandwidth φFwdHat
    let β := lansceSamplingPeriod * lansceHalfBandwidth
    let K := oneStepLqrGain Ahat Bhat lansceStateWeightQ lansceControlWeightR
    let ehat := estimatedTrackingError xhat xStar
    let uFb := feedbackCommand K xStar xhat
    K = ((0.1 * β) / (0.1 * β ^ 2 * (1 + φFwdHat ^ 2) + 100)) •
          (iqSmallAngleRot (-φFwdHat) * Ahat) ∧
      IsLeast (Set.range (oneStepLqrCost Ahat Bhat lansceStateWeightQ lansceControlWeightR ehat))
        (oneStepLqrCost Ahat Bhat lansceStateWeightQ lansceControlWeightR ehat uFb) ∧
      ∀ u : Fin 2 → ℝ,
        oneStepLqrCost Ahat Bhat lansceStateWeightQ lansceControlWeightR ehat u =
          oneStepLqrCost Ahat Bhat lansceStateWeightQ lansceControlWeightR ehat uFb ↔
          u = uFb := by
  intro Ahat Bhat β K ehat uFb
  have hB_eq : Bhat = β • iqSmallAngleRot φFwdHat := by
    dsimp only [Bhat, β]
    rw [eulerControlMat_def, cavityControlMat_def, smul_smul]
  have hden_pos : 0 < 0.1 * β ^ 2 * (1 + φFwdHat ^ 2) + 100 := by positivity
  have hB : IsUnit Bhat := isUnit_eulerControlMat_lansce φFwdHat
  have hQR : lansceStateWeightQ.PosDef ∨ lansceControlWeightR.PosDef :=
    Or.inr posDef_lansceControlWeightR
  refine ⟨?_,
    isLeast_range_oneStepLqrCost hB posSemidef_lansceStateWeightQ
      posSemidef_lansceControlWeightR hQR Ahat xhat xStar,
    fun u ↦ oneStepLqrCost_eq_feedbackCommand_iff hB posSemidef_lansceStateWeightQ
      posSemidef_lansceControlWeightR hQR Ahat xhat xStar u⟩
  dsimp only [K]
  rw [hB_eq, lansceStateWeightQ_def, lansceControlWeightR_def]
  exact oneStepLqrGain_isotropic hden_pos.ne' Ahat

/-- **Schur stability of the LANSCE 805 MHz one-step LQR closed-loop error transition matrix**:
across the detuning range `|Δω| ≤ 10⁵` rad/s and for every forward phase-drift estimate
`φFwdHat : ℝ`, `Ahat - Bhat * oneStepLqrGain Ahat Bhat lansceStateWeightQ lansceControlWeightR` is
discrete-time Schur stable. -/
theorem isSchurStable_closedLoop_lansce {Δω : ℝ} (hΔω : |Δω| ≤ 1e5) (φFwdHat : ℝ) :
    let Ahat := eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω
    let Bhat := eulerControlMat lansceSamplingPeriod lansceHalfBandwidth φFwdHat
    (Ahat - Bhat * oneStepLqrGain Ahat Bhat lansceStateWeightQ lansceControlWeightR).IsSchurStable
      := by
  intro Ahat Bhat
  let β : ℝ := lansceSamplingPeriod * lansceHalfBandwidth
  let d : ℝ := 0.1 * β ^ 2 * (1 + φFwdHat ^ 2) + 100
  have hB_eq : Bhat = β • iqSmallAngleRot φFwdHat := by
    dsimp only [Bhat, β]
    rw [eulerControlMat_def, cavityControlMat_def, smul_smul]
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hcl : Ahat - Bhat * oneStepLqrGain Ahat Bhat lansceStateWeightQ lansceControlWeightR =
      (100 / d) • Ahat := by
    rw [hB_eq, lansceStateWeightQ_def, lansceControlWeightR_def]
    exact sub_mul_oneStepLqrGain_isotropic hd_pos.ne' Ahat
  have hc_nonneg : 0 ≤ 100 / d := div_nonneg (by norm_num) hd_pos.le
  have hc_le_one : 100 / d ≤ 1 := by
    rw [div_le_one hd_pos]
    dsimp only [d]
    have hnonneg : 0 ≤ 0.1 * β ^ 2 * (1 + φFwdHat ^ 2) := by positivity
    linarith
  have hc_sq : (100 / d) ^ 2 ≤ 1 := by nlinarith
  have hA_schur : ((1 - β) ^ 2 + (lansceSamplingPeriod * Δω) ^ 2) < 1 := by
    have hS := isSchurStable_eulerStateMat_lansce hΔω
    rwa [isSchurStable_eulerStateMat_iff] at hS
  rw [hcl]
  dsimp only [Ahat]
  rw [eulerStateMat_eq_iqPencil, smul_iqPencil, isSchurStable_iqPencil_iff]
  have hexpand : ((100 / d) * (1 - β)) ^ 2 + ((100 / d) * (lansceSamplingPeriod * Δω)) ^ 2 =
      (100 / d) ^ 2 * ((1 - β) ^ 2 + (lansceSamplingPeriod * Δω) ^ 2) := by ring
  rw [hexpand]
  have hsum_nonneg : 0 ≤ (1 - β) ^ 2 + (lansceSamplingPeriod * Δω) ^ 2 := by positivity
  nlinarith

end Papers.arxiv_2604_00340
