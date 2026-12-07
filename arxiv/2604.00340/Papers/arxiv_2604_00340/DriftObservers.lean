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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2604_00340.BasebandModel

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Extended State Observer, Forward and Receiver Phase Drift Observers, and Frame Alignment

Formalization of the discrete-time state and disturbance extended state observer (ESO), forward
drive-chain phase drift observer, receiver-chain phase drift observer with reference-frame
innovation alignment, and LANSCE 805 MHz observer gain parameters and Schur stability certificates
from Section III-A, Section III-B, Section III-D, and Table II of Luke S. Baker et al.,
*Extended State Observer for Localized Fault Awareness in RF Accelerating Structures*,
`arXiv:2604.00340v3`:

1. **State and disturbance extended state observer (`esoPredictedState`, `esoInnovation`,
   `esoUpdateState`, `esoUpdateDisturbance`)**: one-step predictor, output innovation, state and
   additive disturbance updates, control-invariant estimation-error recurrences (`esoStateError_eq`,
   `esoDisturbanceError_eq`), scalar-channel error matrix `esoScalarErrorMat` with `αd`-invariant
   determinant and exact Jury/Schur stability characterization
   `isSchurStable_esoScalarErrorMat_iff`,
   and `4 × 4` block error matrix `esoFullErrorMat` governing the joint error vector
   `Sum.elim (xk - xhatk) (dk - dhatk)` with multi-step rollout `esoJointError_pow_eq`, asymptotic
   convergence `tendsto_esoError_zero_of_isSchurStable`, and decoupled scalar equivalence
   `isSchurStable_esoFullErrorMat_smul_one_iff`.
2. **Forward-chain phase drift observer (`planarAngle`, `rawForwardDrift`, `forwardDriftUpdate`)**:
   planar IQ orientation `arctan (z 1 / z 0)` taking values in `(-π / 2, π / 2)` for `z 0 ≠ 0`,
   positive-ray scale invariance, exact recovery of planar rotation angles on the open right
   half-plane (`planarAngle_iqExactRot_mulVec`), raw forward phase-drift measurement and exact
   extraction of `φ` from `iqExactRot` and `forwardEnvelope`, and low-bandwidth integrator update.
3. **Receiver-chain phase drift observer and frame-aligned innovations (`rawReceiverDrift`,
   `receiverDriftUpdate`, `alignedInnovationCtrl`, `alignedInnovationDrifted`)**: raw receiver
   phase-drift measurement from pickup vs predicted state orientations (connecting to `iqExactRot`
   and `pickupEnvelope`), low-bandwidth filter update, controller-frame and drifted-frame aligned
   innovations, matrix intertwining `alignedInnovationDrifted_eq_cavityMeasMat_mulVec`,
   zero-innovation equivalence `alignedInnovationDrifted_eq_zero_iff`, and exact noiseless
   cancellation under matched receiver drift (`alignedInnovationCtrl_matched`,
   `alignedInnovationDrifted_matched`).
4. **LANSCE 805 MHz observer gain parameters and ESO Schur stability**: proposed and standard ESO
   gains `lansceAlphaX`, `lansceProposedAlphaD`, `lansceStandardAlphaD`, `lansceAlphaFwd`,
   `lansceAlphaRec` in `(0, 1)`, and unconditional Schur stability of the `4 × 4` on-resonance
   LANSCE ESO error matrix for both the proposed and standard observer configurations
   (`isSchurStable_esoFullErrorMat_lansce_proposed`,
   `isSchurStable_esoFullErrorMat_lansce_standard`).

## Main declarations

- `esoPredictedState`, `esoPredictedState_eq_discreteBasebandStep`, `esoInnovation`,
  `esoUpdateState`, `esoUpdateDisturbance`.
- `esoStateError_eq`, `esoDisturbanceError_eq`, `esoScalarErrorMat`, `det_esoScalarErrorMat`,
  `trace_esoScalarErrorMat`, `isSchurStable_esoScalarErrorMat_iff`, `esoFullErrorMat`,
  `esoFullErrorMat_mulVec_sumElim`, `esoJointError_eq`, `esoJointError_pow_eq`,
  `tendsto_esoError_zero_of_isSchurStable`, `isSchurStable_esoFullErrorMat_smul_one_iff`.
- `planarAngle`, `planarAngle_zero`, `planarAngle_mem_Ioo`,
  `planarAngle_smul_of_pos`, `planarAngle_iqExactRot_mulVec`, `rawForwardDrift`,
  `rawForwardDrift_iqExactRot`, `rawForwardDrift_iqEquiv_forwardEnvelope`, `forwardDriftUpdate`,
  `sub_forwardDriftUpdate_sub`.
- `rawReceiverDrift`, `rawReceiverDrift_iqExactRot`, `rawReceiverDrift_iqEquiv_pickupEnvelope`,
  `receiverDriftUpdate`, `sub_receiverDriftUpdate_sub`, `alignedInnovationCtrl`,
  `alignedInnovationDrifted`, `alignedInnovationDrifted_eq_cavityMeasMat_mulVec`,
  `alignedInnovationDrifted_eq_zero_iff`, `alignedInnovationCtrl_matched`,
  `alignedInnovationDrifted_matched`.
- `lansceAlphaX`, `lansceProposedAlphaD`, `lansceStandardAlphaD`, `lansceAlphaFwd`,
  `lansceAlphaRec`, `isSchurStable_esoFullErrorMat_lansce_proposed`,
  `isSchurStable_esoFullErrorMat_lansce_standard`.

## Source correspondence

- Section III (`IEEE.tex`, lines 401–530):
  - Section III-A, Eqs. (10)–(12) (lines 417–450): `esoPredictedState`, `esoInnovation`,
    `esoUpdateState`, `esoUpdateDisturbance`, `esoStateError_eq`, `esoDisturbanceError_eq`,
    `esoScalarErrorMat`, `isSchurStable_esoScalarErrorMat_iff`, `esoFullErrorMat`,
    `esoJointError_eq`, `esoJointError_pow_eq`, `tendsto_esoError_zero_of_isSchurStable`,
    `isSchurStable_esoFullErrorMat_smul_one_iff`.
  - Section III-B, Eqs. (13)–(14) (lines 452–477): `planarAngle`, `planarAngle_iqExactRot_mulVec`,
    `rawForwardDrift`, `rawForwardDrift_iqExactRot`, `rawForwardDrift_iqEquiv_forwardEnvelope`,
    `forwardDriftUpdate`, `sub_forwardDriftUpdate_sub`.
  - Section III-D, Eqs. (17)–(18) (lines 505–530): `rawReceiverDrift`,
    `rawReceiverDrift_iqExactRot`, `rawReceiverDrift_iqEquiv_pickupEnvelope`, `receiverDriftUpdate`,
    `sub_receiverDriftUpdate_sub`, `alignedInnovationCtrl`, `alignedInnovationDrifted`,
    `alignedInnovationDrifted_eq_cavityMeasMat_mulVec`, `alignedInnovationDrifted_eq_zero_iff`,
    `alignedInnovationCtrl_matched`, `alignedInnovationDrifted_matched`.
- Table II (`IEEE.tex`, lines 604–614):
  `lansceAlphaX`, `lansceProposedAlphaD`, `lansceStandardAlphaD`, `lansceAlphaFwd`,
  `lansceAlphaRec`, `isSchurStable_esoFullErrorMat_lansce_proposed`,
  `isSchurStable_esoFullErrorMat_lansce_standard`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2604_00340

/-! ### 1. State and disturbance extended state observer (ESO) -/

/-- One-step predicted IQ cavity state `Ahat *ᵥ xhat + Bhat *ᵥ u + dhat` of the extended state
observer over propagation interval `[k - 1, k)`. -/
def esoPredictedState (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) (xhat u dhat : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  Ahat *ᵥ xhat + Bhat *ᵥ u + dhat

/-- Curried definitional identity for `esoPredictedState`. -/
theorem esoPredictedState_def (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ) :
    esoPredictedState Ahat Bhat = fun xhat u dhat ↦ Ahat *ᵥ xhat + Bhat *ᵥ u + dhat := by rfl

/-- Evaluation formula for `esoPredictedState`. -/
@[simp, grind =]
theorem esoPredictedState_apply (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xhat u dhat : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat u dhat = Ahat *ᵥ xhat + Bhat *ᵥ u + dhat := by rfl

/-- Exact agreement of `esoPredictedState` with the discrete-time baseband transition map
`discreteBasebandStep`. -/
theorem esoPredictedState_eq_discreteBasebandStep (Ahat Bhat : Matrix (Fin 2) (Fin 2) ℝ)
    (xhat u dhat : Fin 2 → ℝ) :
    esoPredictedState Ahat Bhat xhat u dhat = discreteBasebandStep Ahat Bhat xhat u dhat := by
  simp

/-- Extended state observer output innovation `r_k = y_k - xhatPred_k` comparing pickup measurement
`y` with predicted state `xhatPred`. -/
def esoInnovation (y xhatPred : Fin 2 → ℝ) : Fin 2 → ℝ := y - xhatPred

/-- Curried definitional identity for `esoInnovation`. -/
theorem esoInnovation_def : esoInnovation = fun y xhatPred ↦ y - xhatPred := by rfl

/-- Evaluation formula for `esoInnovation`. -/
@[simp, grind =]
theorem esoInnovation_apply (y xhatPred : Fin 2 → ℝ) :
    esoInnovation y xhatPred = y - xhatPred := by rfl

/-- Posterior IQ cavity state estimate update `xhatPred + αx • r` with state adaptation gain
`αx`. -/
def esoUpdateState (αx : ℝ) (xhatPred r : Fin 2 → ℝ) : Fin 2 → ℝ := xhatPred + αx • r

/-- Curried definitional identity for `esoUpdateState`. -/
theorem esoUpdateState_def (αx : ℝ) :
    esoUpdateState αx = fun xhatPred r ↦ xhatPred + αx • r := by rfl

/-- Evaluation formula for `esoUpdateState`. -/
@[simp, grind =]
theorem esoUpdateState_apply (αx : ℝ) (xhatPred r : Fin 2 → ℝ) :
    esoUpdateState αx xhatPred r = xhatPred + αx • r := by rfl

/-- Posterior lumped additive disturbance update `dhat + αd • r` with disturbance adaptation gain
`αd`. -/
def esoUpdateDisturbance (αd : ℝ) (dhat r : Fin 2 → ℝ) : Fin 2 → ℝ := dhat + αd • r

/-- Curried definitional identity for `esoUpdateDisturbance`. -/
theorem esoUpdateDisturbance_def (αd : ℝ) :
    esoUpdateDisturbance αd = fun dhat r ↦ dhat + αd • r := by rfl

/-- Evaluation formula for `esoUpdateDisturbance`. -/
@[simp, grind =]
theorem esoUpdateDisturbance_apply (αd : ℝ) (dhat r : Fin 2 → ℝ) :
    esoUpdateDisturbance αd dhat r = dhat + αd • r := by rfl

/-- **Control-invariant one-step ESO state estimation error recurrence**: when the plant evolves via
`xk = discreteBasebandStep A B xPrev uPrev dPrev` with pickup `yk = xk + νk` and matched observer
matrices `(A, B)`, the posterior state error is independent of `uPrev` and equals
`(1 - αx) • (A *ᵥ (xPrev - xhatPrev) + (dPrev - dhatPrev)) - αx • νk`. -/
theorem esoStateError_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} {αx : ℝ}
    {xPrev xhatPrev uPrev dPrev dhatPrev νk xk yk : Fin 2 → ℝ}
    (hxk : xk = discreteBasebandStep A B xPrev uPrev dPrev)
    (hyk : yk = xk + νk) :
    xk - esoUpdateState αx (esoPredictedState A B xhatPrev uPrev dhatPrev)
        (esoInnovation yk (esoPredictedState A B xhatPrev uPrev dhatPrev)) =
      (1 - αx) • (A *ᵥ (xPrev - xhatPrev) + (dPrev - dhatPrev)) - αx • νk := by
  subst hxk
  subst hyk
  ext i
  simp only [esoUpdateState_apply, esoPredictedState_apply, esoInnovation_apply,
    discreteBasebandStep_apply, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- **Control-invariant one-step ESO disturbance estimation error recurrence**: when the plant
evolves via `xk = discreteBasebandStep A B xPrev uPrev dPrev` with pickup `yk = xk + νk` and
matched observer matrices `(A, B)`, the posterior disturbance error is independent of `uPrev` and
equals `-αd • (A *ᵥ (xPrev - xhatPrev)) + (1 - αd) • (dPrev - dhatPrev) + (dk - dPrev) - αd • νk`.
-/
theorem esoDisturbanceError_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} {αd : ℝ}
    {xPrev xhatPrev uPrev dPrev dhatPrev dk νk xk yk : Fin 2 → ℝ}
    (hxk : xk = discreteBasebandStep A B xPrev uPrev dPrev)
    (hyk : yk = xk + νk) :
    dk - esoUpdateDisturbance αd dhatPrev
        (esoInnovation yk (esoPredictedState A B xhatPrev uPrev dhatPrev)) =
      -αd • (A *ᵥ (xPrev - xhatPrev)) + (1 - αd) • (dPrev - dhatPrev) + (dk - dPrev) - αd • νk := by
  subst hxk
  subst hyk
  ext i
  simp only [esoUpdateDisturbance_apply, esoPredictedState_apply, esoInnovation_apply,
    discreteBasebandStep_apply, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- Scalar-channel `2 × 2` ESO estimation-error transition matrix
`![![(1 - αx) * a, 1 - αx], ![-αd * a, 1 - αd]]` for a single scalar mode `a`. -/
def esoScalarErrorMat (a αx αd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 - αx) * a, 1 - αx], ![-αd * a, 1 - αd]]

/-- Definitional unfolding of `esoScalarErrorMat`. -/
theorem esoScalarErrorMat_def (a αx αd : ℝ) :
    esoScalarErrorMat a αx αd = Matrix.of ![![(1 - αx) * a, 1 - αx], ![-αd * a, 1 - αd]] := by rfl

/-- Determinant `(esoScalarErrorMat a αx αd).det = (1 - αx) * a`, independent of the disturbance
gain `αd`. -/
@[simp]
theorem det_esoScalarErrorMat (a αx αd : ℝ) :
    (esoScalarErrorMat a αx αd).det = (1 - αx) * a := by
  simp only [esoScalarErrorMat_def, Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul,
    Matrix.det_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, mul_neg, sub_neg_eq_add]
  ring

/-- Trace `(esoScalarErrorMat a αx αd).trace = (1 - αx) * a + (1 - αd)`. -/
@[simp]
theorem trace_esoScalarErrorMat (a αx αd : ℝ) :
    (esoScalarErrorMat a αx αd).trace = (1 - αx) * a + (1 - αd) := by
  simp [esoScalarErrorMat_def, Matrix.trace_fin_two]

/-- Jury unit-disk criterion for a monic real quadratic polynomial `μ ^ 2 - t * μ + d` over `ℂ`. -/
private lemma forall_complex_quad_norm_lt_one_iff (t d : ℝ) :
    (∀ μ : ℂ, μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = 0 → ‖μ‖ < 1) ↔
      |d| < 1 ∧ 0 < 1 - t + d ∧ 0 < 1 + t + d := by
  rcases le_or_gt (4 * d) (t ^ 2) with hdisc | hdisc
  · let s : ℝ := √(t ^ 2 - 4 * d)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt (by linarith)
    let r₁ : ℝ := (t + s) / 2
    let r₂ : ℝ := (t - s) / 2
    have hsum : r₁ + r₂ = t := by dsimp [r₁, r₂]; ring
    have hprod : r₁ * r₂ = d := by dsimp [r₁, r₂]; nlinarith [hs_sq]
    have hfac : ∀ μ : ℂ, μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - (r₁ : ℂ)) * (μ - (r₂ : ℂ)) :=
      fun μ ↦ by rw [← hsum, ← hprod]; push_cast; ring
    refine ⟨fun h ↦ ?_, fun ⟨hd, h1, h2⟩ μ hμ ↦ ?_⟩
    · have hr₁ : |r₁| < 1 := by simpa [Complex.norm_real] using h r₁ (by rw [hfac]; simp)
      have hr₂ : |r₂| < 1 := by simpa [Complex.norm_real] using h r₂ (by rw [hfac]; simp)
      rw [abs_lt] at hr₁ hr₂
      refine ⟨abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [← hprod]; nlinarith
      · rw [← hprod]; nlinarith
      · rw [← hsum, ← hprod]; nlinarith
      · rw [← hsum, ← hprod]; nlinarith
    · rw [abs_lt] at hd
      have hs_lt1 : s < 2 - t := by nlinarith [hs_sq]
      have hs_lt2 : s < 2 + t := by nlinarith [hs_sq]
      have hr₁_lo : -1 < r₁ := by dsimp [r₁]; linarith
      have hr₁_hi : r₁ < 1 := by dsimp [r₁]; linarith
      have hr₂_lo : -1 < r₂ := by dsimp [r₂]; linarith
      have hr₂_hi : r₂ < 1 := by dsimp [r₂]; linarith
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl
      · simpa [Complex.norm_real, abs_lt] using ⟨hr₁_lo, hr₁_hi⟩
      · simpa [Complex.norm_real, abs_lt] using ⟨hr₂_lo, hr₂_hi⟩
  · let s : ℝ := √(4 * d - t ^ 2)
    have hs_sq : s ^ 2 = 4 * d - t ^ 2 := Real.sq_sqrt (by linarith)
    let μ₁ : ℂ := (t / 2 : ℂ) + Complex.I * (s / 2 : ℂ)
    let μ₂ : ℂ := (t / 2 : ℂ) - Complex.I * (s / 2 : ℂ)
    have hsum : μ₁ + μ₂ = (t : ℂ) := by dsimp [μ₁, μ₂]; ring
    have hprod : μ₁ * μ₂ = (d : ℂ) := by
      have hd_eq : (t ^ 2 + s ^ 2) / 4 = d := by linarith [hs_sq]
      calc μ₁ * μ₂
          = (t / 2 : ℂ) ^ 2 - Complex.I ^ 2 * (s / 2 : ℂ) ^ 2 := by dsimp [μ₁, μ₂]; ring
        _ = (((t ^ 2 + s ^ 2) / 4 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
        _ = (d : ℂ) := by rw [hd_eq]
    have hfac : ∀ μ : ℂ, μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = (μ - μ₁) * (μ - μ₂) :=
      fun μ ↦ by rw [← hsum, ← hprod]; ring
    have hnorm₁ : ‖μ₁‖ ^ 2 = d := by
      rw [Complex.sq_norm]
      have hre : μ₁.re = t / 2 := by simp [μ₁]
      have him : μ₁.im = s / 2 := by simp [μ₁]
      rw [Complex.normSq_apply, hre, him]
      linarith [hs_sq]
    have hnorm₂ : ‖μ₂‖ ^ 2 = d := by
      rw [Complex.sq_norm]
      have hre : μ₂.re = t / 2 := by simp [μ₂]
      have him : μ₂.im = -(s / 2) := by simp [μ₂]
      rw [Complex.normSq_apply, hre, him]
      linarith [hs_sq]
    refine ⟨fun h ↦ ?_, fun ⟨hd, _, _⟩ μ hμ ↦ ?_⟩
    · have hlt : ‖μ₁‖ < 1 := h μ₁ (by rw [hfac]; simp)
      have hpos : 0 ≤ ‖μ₁‖ := norm_nonneg μ₁
      have hd_pos : 0 < d := by nlinarith [sq_nonneg t]
      have hd_lt : d < 1 := by nlinarith [hnorm₁]
      refine ⟨abs_lt.mpr ⟨by linarith, hd_lt⟩, ?_, ?_⟩
      · nlinarith [sq_nonneg (2 - t)]
      · nlinarith [sq_nonneg (2 + t)]
    · have hd_lt : d < 1 := (abs_lt.mp hd).2
      rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
      rcases hμ with rfl | rfl
      · nlinarith [norm_nonneg μ₁, hnorm₁]
      · nlinarith [norm_nonneg μ₂, hnorm₂]

/-- **Exact Jury/Schur stability characterization of `esoScalarErrorMat`**: the scalar ESO
error matrix `esoScalarErrorMat a αx αd` is Schur stable if and only if `|(1 - αx) * a| < 1`,
`0 < αd`, and `αd < 2 + 2 * (1 - αx) * a`. -/
theorem isSchurStable_esoScalarErrorMat_iff {a αx αd : ℝ} :
    (esoScalarErrorMat a αx αd).IsSchurStable ↔
      |(1 - αx) * a| < 1 ∧ 0 < αd ∧ αd < 2 + 2 * (1 - αx) * a := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  let t : ℝ := (1 - αx) * a + (1 - αd)
  let d : ℝ := (1 - αx) * a
  have hspec : ∀ μ : ℂ,
      μ ∈ spectrum ℂ ((esoScalarErrorMat a αx αd).map Complex.ofRealHom) ↔
        μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = 0 := fun μ ↦ by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hdet :
        (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) μ -
            (esoScalarErrorMat a αx αd).map Complex.ofRealHom).det =
          μ ^ 2 - (t : ℂ) * μ + (d : ℂ) := by
      simp only [Algebra.algebraMap_eq_smul_one, esoScalarErrorMat_def, Nat.succ_eq_add_one,
        Nat.reduceAdd, neg_mul, Matrix.det_fin_two, Fin.isValue, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.map_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
        Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
        Matrix.cons_val_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
        zero_sub, neg_sub, one_ne_zero, Complex.ofReal_neg, sub_neg_eq_add, zero_add,
        Complex.ofReal_add, t, d]
      ring
    rw [hdet]
  simp_rw [hspec]
  rw [forall_complex_quad_norm_lt_one_iff]
  dsimp [t, d]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Full `4 × 4` block ESO estimation-error transition matrix
`fromBlocks ((1 - αx) • A) ((1 - αx) • 1) (-αd • A) ((1 - αd) • 1)` on `Fin 2 ⊕ Fin 2`. -/
def esoFullErrorMat (A : Matrix (Fin 2) (Fin 2) ℝ) (αx αd : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks ((1 - αx) • A) ((1 - αx) • 1) (-αd • A) ((1 - αd) • 1)

/-- Definitional unfolding of `esoFullErrorMat`. -/
theorem esoFullErrorMat_def (A : Matrix (Fin 2) (Fin 2) ℝ) (αx αd : ℝ) :
    esoFullErrorMat A αx αd =
      Matrix.fromBlocks ((1 - αx) • A) ((1 - αx) • 1) (-αd • A) ((1 - αd) • 1) := by rfl

/-- Action of `esoFullErrorMat` on a block error vector `Sum.elim ex ed`. -/
theorem esoFullErrorMat_mulVec_sumElim (A : Matrix (Fin 2) (Fin 2) ℝ) (αx αd : ℝ)
    (ex ed : Fin 2 → ℝ) :
    esoFullErrorMat A αx αd *ᵥ Sum.elim ex ed =
      Sum.elim ((1 - αx) • (A *ᵥ ex + ed)) (-αd • (A *ᵥ ex) + (1 - αd) • ed) := by
  rw [esoFullErrorMat_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.smul_mulVec, Matrix.neg_mulVec, smul_add]

/-- **Joint `4 × 4` ESO estimation-error transition under constant disturbance and zero pickup
noise**: for matched observer matrices `(A, B)`, constant disturbance `dk = dPrev`, and noiseless
pickup `yk = xk`, the joint error vector `Sum.elim (xk - xhatk) (dk - dhatk)` evolves linearly by
`esoFullErrorMat A αx αd` independently of the control input `uPrev`. -/
theorem esoJointError_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} {αx αd : ℝ}
    {xPrev xhatPrev uPrev dPrev dhatPrev dk xk yk xhatk dhatk : Fin 2 → ℝ}
    (hxk : xk = discreteBasebandStep A B xPrev uPrev dPrev)
    (hyk : yk = xk)
    (hdk : dk = dPrev)
    (hxhatk : xhatk = esoUpdateState αx (esoPredictedState A B xhatPrev uPrev dhatPrev)
      (esoInnovation yk (esoPredictedState A B xhatPrev uPrev dhatPrev)))
    (hdhatk : dhatk = esoUpdateDisturbance αd dhatPrev
      (esoInnovation yk (esoPredictedState A B xhatPrev uPrev dhatPrev))) :
    Sum.elim (xk - xhatk) (dk - dhatk) =
      esoFullErrorMat A αx αd *ᵥ Sum.elim (xPrev - xhatPrev) (dPrev - dhatPrev) := by
  have hy0 : yk = xk + 0 := by rw [hyk, add_zero]
  rw [hxhatk, hdhatk, esoStateError_eq hxk hy0, esoDisturbanceError_eq hxk hy0, hdk,
    esoFullErrorMat_mulVec_sumElim]
  simp

/-- **Multi-step joint ESO estimation-error rollout**: along any discrete baseband plant trajectory
with constant disturbance `d₀`, noiseless pickup, matched matrices `(A, B)`, and arbitrary control
sequence `u : ℕ → Fin 2 → ℝ`, the `k`-step joint estimation error equals
`(esoFullErrorMat A αx αd) ^ k *ᵥ Sum.elim (x 0 - xhat 0) (d₀ - dhat 0)`. -/
theorem esoJointError_pow_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} {αx αd : ℝ}
    {d₀ : Fin 2 → ℝ} {u x xhat dhat : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, x (k + 1) = discreteBasebandStep A B (x k) (u k) d₀)
    (hxhat : ∀ k, xhat (k + 1) =
      esoUpdateState αx (esoPredictedState A B (xhat k) (u k) (dhat k))
        (esoInnovation (x (k + 1)) (esoPredictedState A B (xhat k) (u k) (dhat k))))
    (hdhat : ∀ k, dhat (k + 1) =
      esoUpdateDisturbance αd (dhat k)
        (esoInnovation (x (k + 1)) (esoPredictedState A B (xhat k) (u k) (dhat k))))
    (k : ℕ) :
    Sum.elim (x k - xhat k) (d₀ - dhat k) =
      (esoFullErrorMat A αx αd) ^ k *ᵥ Sum.elim (x 0 - xhat 0) (d₀ - dhat 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [esoJointError_eq (hx k) rfl rfl (hxhat k) (hdhat k), ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- **Asymptotic convergence of state and disturbance ESO estimates**: if `esoFullErrorMat A αx αd`
is Schur stable, then under constant disturbance `d₀`, noiseless pickup, matched matrices `(A, B)`,
and any arbitrary control sequence `u : ℕ → Fin 2 → ℝ`, both `x k - xhat k → 0` and
`d₀ - dhat k → 0` as `k → ∞`. -/
theorem tendsto_esoError_zero_of_isSchurStable {A B : Matrix (Fin 2) (Fin 2) ℝ} {αx αd : ℝ}
    (hS : (esoFullErrorMat A αx αd).IsSchurStable)
    {d₀ : Fin 2 → ℝ} {u x xhat dhat : ℕ → Fin 2 → ℝ}
    (hx : ∀ k, x (k + 1) = discreteBasebandStep A B (x k) (u k) d₀)
    (hxhat : ∀ k, xhat (k + 1) =
      esoUpdateState αx (esoPredictedState A B (xhat k) (u k) (dhat k))
        (esoInnovation (x (k + 1)) (esoPredictedState A B (xhat k) (u k) (dhat k))))
    (hdhat : ∀ k, dhat (k + 1) =
      esoUpdateDisturbance αd (dhat k)
        (esoInnovation (x (k + 1)) (esoPredictedState A B (xhat k) (u k) (dhat k)))) :
    Tendsto (fun k ↦ x k - xhat k) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ d₀ - dhat k) atTop (𝓝 0) := by
  let e₀ : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (x 0 - xhat 0) (d₀ - dhat 0)
  have hcont : Continuous (fun M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ ↦ M *ᵥ e₀) := by
    fun_prop
  have hlim := (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hS)
  rw [Matrix.zero_mulVec] at hlim
  have hev : Tendsto (fun k ↦ Sum.elim (x k - xhat k) (d₀ - dhat k)) atTop (𝓝 0) :=
    hlim.congr fun k ↦ (esoJointError_pow_eq hx hxhat hdhat k).symm
  rw [tendsto_pi_nhds] at hev
  exact ⟨tendsto_pi_nhds.mpr fun i ↦ hev (Sum.inl i),
    tendsto_pi_nhds.mpr fun i ↦ hev (Sum.inr i)⟩

/-- Embedding of a `2 × 2` matrix `M` as a `4 × 4` block matrix of scalar `2 × 2` blocks
`fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1)`. -/
private def scalarBlockLift (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (M 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (M 0 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (M 1 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (M 1 1 • (1 : Matrix (Fin 2) (Fin 2) ℝ))

private lemma scalarBlockLift_pow (M : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    (scalarBlockLift M) ^ k = scalarBlockLift (M ^ k) := by
  induction k with
  | zero =>
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [scalarBlockLift, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ, scalarBlockLift, scalarBlockLift, scalarBlockLift,
      Matrix.fromBlocks_multiply]
    congr 1 <;>
      (ext i j
       simp only [Fin.isValue, Algebra.mul_smul_comm, mul_one, smul_smul, Matrix.add_apply,
         Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
       ring)

private lemma tendsto_smul_one_entry_zero {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (i j : Fin 2) :
    Tendsto (fun k ↦ (c k • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) atTop (𝓝 0) := by
  by_cases hij : i = j
  · subst hij; simpa using hc
  · simp [hij]

/-- **Schur stability equivalence between the `4 × 4` scalar-plant ESO error matrix and
`esoScalarErrorMat`**: for any scalar state matrix `a • 1` (such as the on-resonance
forward-Euler cavity matrix), `esoFullErrorMat (a • 1) αx αd` decouples into two identical copies of
`esoScalarErrorMat a αx αd` and is Schur stable if and only if `esoScalarErrorMat a αx αd` is Schur
stable. -/
theorem isSchurStable_esoFullErrorMat_smul_one_iff (a αx αd : ℝ) :
    (esoFullErrorMat (a • 1) αx αd).IsSchurStable ↔
      (esoScalarErrorMat a αx αd).IsSchurStable := by
  have heq : esoFullErrorMat (a • 1) αx αd = scalarBlockLift (esoScalarErrorMat a αx αd) := by
    rw [esoFullErrorMat_def, scalarBlockLift, esoScalarErrorMat_def]
    congr 1
    · rw [smul_smul]; rfl
    · ext i j
      simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, smul_eq_mul]
      ring
  have hmat_iff : ∀ {n : Type} {f : ℕ → Matrix n n ℝ},
      Tendsto f atTop (𝓝 0) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) atTop (𝓝 0) :=
    fun {_} {_} ↦ tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)
  rw [heq, Matrix.isSchurStable_iff, Matrix.isSchurStable_iff, hmat_iff, hmat_iff]
  simp_rw [scalarBlockLift_pow]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j
    · simpa [scalarBlockLift] using h (Sum.inl 0) (Sum.inl 0)
    · simpa [scalarBlockLift] using h (Sum.inl 0) (Sum.inr 0)
    · simpa [scalarBlockLift] using h (Sum.inr 0) (Sum.inl 0)
    · simpa [scalarBlockLift] using h (Sum.inr 0) (Sum.inr 0)
  · rcases i with i | i <;> rcases j with j | j
    · simpa [scalarBlockLift] using tendsto_smul_one_entry_zero (h 0 0) i j
    · simpa [scalarBlockLift] using tendsto_smul_one_entry_zero (h 0 1) i j
    · simpa [scalarBlockLift] using tendsto_smul_one_entry_zero (h 1 0) i j
    · simpa [scalarBlockLift] using tendsto_smul_one_entry_zero (h 1 1) i j

/-! ### 2. Forward-chain phase drift observer -/

/-- Planar orientation `arctan (z 1 / z 0)` of a real IQ baseband vector `z : Fin 2 → ℝ`. -/
noncomputable def planarAngle (z : Fin 2 → ℝ) : ℝ := Real.arctan (z 1 / z 0)

/-- Definitional unfolding of `planarAngle`. -/
theorem planarAngle_def (z : Fin 2 → ℝ) : planarAngle z = Real.arctan (z 1 / z 0) := by rfl

/-- Along the horizontal axis (`z 0 ≠ 0` and `z 1 = 0`), `planarAngle z = 0`. -/
theorem planarAngle_zero {z : Fin 2 → ℝ} (_hz₀ : z 0 ≠ 0) (hz₁ : z 1 = 0) :
    planarAngle z = 0 := by
  rw [planarAngle_def, hz₁, zero_div, Real.arctan_zero]

/-- For `z 0 ≠ 0`, `planarAngle z` lies strictly inside `(-π / 2, π / 2)`. -/
theorem planarAngle_mem_Ioo {z : Fin 2 → ℝ} (_hz : z 0 ≠ 0) :
    planarAngle z ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  rw [planarAngle_def, neg_div]
  exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- Positive scalar invariance `planarAngle (c • z) = planarAngle z` for `0 < c` and
`z 0 ≠ 0`. -/
theorem planarAngle_smul_of_pos {c : ℝ} (hc : 0 < c) {z : Fin 2 → ℝ} (_hz : z 0 ≠ 0) :
    planarAngle (c • z) = planarAngle z := by
  rw [planarAngle_def, planarAngle_def, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne']

/-- **Exact planar rotation angle recovery**: for any right-half-plane IQ vector `z` (`0 < z 0`)
and rotation angle `θ` keeping `planarAngle z + θ ∈ (-π / 2, π / 2)`, rotating `z` by
`iqExactRot θ` shifts its planar orientation by exactly `θ`. -/
theorem planarAngle_iqExactRot_mulVec {θ : ℝ} {z : Fin 2 → ℝ} (hz : 0 < z 0)
    (hθ : planarAngle z + θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    planarAngle (iqExactRot θ *ᵥ z) = planarAngle z + θ := by
  let α : ℝ := planarAngle z
  have hα : α ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    simpa [neg_div] using planarAngle_mem_Ioo hz.ne'
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo hα
  have htan : Real.sin α / Real.cos α = z 1 / z 0 := by
    rw [← Real.tan_eq_sin_div_cos]
    dsimp [α]
    rw [planarAngle_def, Real.tan_arctan]
  let r : ℝ := z 0 / Real.cos α
  have hr : 0 < r := div_pos hz hcos
  have hz0 : z 0 = r * Real.cos α := (div_mul_cancel₀ (z 0) hcos.ne').symm
  have hz1 : z 1 = r * Real.sin α := by
    have hcross : Real.sin α * z 0 = z 1 * Real.cos α :=
      (div_eq_div_iff hcos.ne' hz.ne').mp htan
    dsimp [r]
    rw [div_mul_eq_mul_div, mul_comm (z 0), hcross, mul_div_cancel_right₀ _ hcos.ne']
  have hrot0 : (iqExactRot θ *ᵥ z) 0 = r * Real.cos (α + θ) := by
    rw [iqExactRot_eq_iqPencil, mulVec_iqPencil_zero, hz0, hz1, Real.cos_add]
    ring
  have hrot1 : (iqExactRot θ *ᵥ z) 1 = r * Real.sin (α + θ) := by
    rw [iqExactRot_eq_iqPencil, mulVec_iqPencil_one, hz0, hz1, Real.sin_add]
    ring
  have hθ_lo : -(Real.pi / 2) < α + θ := by linarith [hθ.1]
  rw [planarAngle_def, hrot0, hrot1, mul_div_mul_left _ _ hr.ne', ← Real.tan_eq_sin_div_cos,
    Real.arctan_tan hθ_lo hθ.2]

/-- Raw forward-chain phase drift measurement `planarAngle uFwd - planarAngle u` comparing measured
incident forward drive `uFwd` against commanded drive `u`. -/
noncomputable def rawForwardDrift (uFwd u : Fin 2 → ℝ) : ℝ :=
  planarAngle uFwd - planarAngle u

/-- Definitional unfolding of `rawForwardDrift`. -/
theorem rawForwardDrift_def (uFwd u : Fin 2 → ℝ) :
    rawForwardDrift uFwd u = planarAngle uFwd - planarAngle u := by rfl

/-- Zero raw forward drift when `uFwd = u`. -/
@[simp]
theorem rawForwardDrift_self (u : Fin 2 → ℝ) : rawForwardDrift u u = 0 := sub_self _

/-- **Exact raw forward phase-drift extraction**: when `uFwd = iqExactRot φ *ᵥ u` for `0 < u 0` and
`planarAngle u + φ ∈ (-π / 2, π / 2)`, `rawForwardDrift (iqExactRot φ *ᵥ u) u = φ`. -/
theorem rawForwardDrift_iqExactRot {φ : ℝ} {u : Fin 2 → ℝ} (hu : 0 < u 0)
    (hφ : planarAngle u + φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    rawForwardDrift (iqExactRot φ *ᵥ u) u = φ := by
  rw [rawForwardDrift_def, planarAngle_iqExactRot_mulVec hu hφ, add_sub_cancel_left]

/-- Complex-envelope bridge: `rawForwardDrift` recovers `φFwd` directly from the IQ images of
`forwardEnvelope φFwd V` and `V` whenever `0 < V.re` and
`planarAngle (iqEquiv V) + φFwd ∈ (-π / 2, π / 2)`. -/
theorem rawForwardDrift_iqEquiv_forwardEnvelope {φFwd : ℝ} {V : ℂ} (hV : 0 < V.re)
    (hφ : planarAngle (iqEquiv V) + φFwd ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    rawForwardDrift (iqEquiv (forwardEnvelope φFwd V)) (iqEquiv V) = φFwd := by
  rw [forwardEnvelope_def, iqEquiv_exp_I_mul]
  exact rawForwardDrift_iqExactRot (by rwa [iqEquiv_apply_zero]) hφ

/-- Low-bandwidth integrator update `φHatPrev + αFwd * tildePhiFwd` for the forward-chain phase
drift estimate. -/
def forwardDriftUpdate (αFwd φHatPrev tildePhiFwd : ℝ) : ℝ :=
  φHatPrev + αFwd * tildePhiFwd

/-- Definitional unfolding of `forwardDriftUpdate`. -/
theorem forwardDriftUpdate_def (αFwd φHatPrev tildePhiFwd : ℝ) :
    forwardDriftUpdate αFwd φHatPrev tildePhiFwd = φHatPrev + αFwd * tildePhiFwd := by rfl

/-- Zero adaptation gain leaves the forward phase-drift estimate unchanged. -/
@[simp]
theorem forwardDriftUpdate_zero_gain (φHatPrev tildePhiFwd : ℝ) :
    forwardDriftUpdate 0 φHatPrev tildePhiFwd = φHatPrev := by
  simp [forwardDriftUpdate_def]

/-- Zero raw phase-drift measurement leaves the forward phase-drift estimate unchanged. -/
@[simp]
theorem forwardDriftUpdate_zero_meas (αFwd φHatPrev : ℝ) :
    forwardDriftUpdate αFwd φHatPrev 0 = φHatPrev := by
  simp [forwardDriftUpdate_def]

/-- One-step error contraction `φFwd - forwardDriftUpdate αFwd φHatPrev (φFwd - φHatPrev) =
(1 - αFwd) * (φFwd - φHatPrev)` under residual phase-error feedback `φFwd - φHatPrev`. -/
theorem sub_forwardDriftUpdate_sub (αFwd φFwd φHatPrev : ℝ) :
    φFwd - forwardDriftUpdate αFwd φHatPrev (φFwd - φHatPrev) =
      (1 - αFwd) * (φFwd - φHatPrev) := by
  rw [forwardDriftUpdate_def]; ring

/-! ### 3. Receiver-chain phase drift observer and frame-aligned innovations -/

/-- Raw receiver-chain phase drift measurement `planarAngle y - planarAngle xhatPred` comparing
measured cavity pickup `y` against predicted state `xhatPred`. -/
noncomputable def rawReceiverDrift (y xhatPred : Fin 2 → ℝ) : ℝ :=
  planarAngle y - planarAngle xhatPred

/-- Definitional unfolding of `rawReceiverDrift`. -/
theorem rawReceiverDrift_def (y xhatPred : Fin 2 → ℝ) :
    rawReceiverDrift y xhatPred = planarAngle y - planarAngle xhatPred := by rfl

/-- Zero raw receiver drift when `y = xhatPred`. -/
@[simp]
theorem rawReceiverDrift_self (xhatPred : Fin 2 → ℝ) :
    rawReceiverDrift xhatPred xhatPred = 0 := sub_self _

/-- **Exact raw receiver phase-drift extraction**: when `y = iqExactRot φ *ᵥ xhatPred` for
`0 < xhatPred 0` and `planarAngle xhatPred + φ ∈ (-π / 2, π / 2)`,
`rawReceiverDrift (iqExactRot φ *ᵥ xhatPred) xhatPred = φ`. -/
theorem rawReceiverDrift_iqExactRot {φ : ℝ} {xhatPred : Fin 2 → ℝ} (hx : 0 < xhatPred 0)
    (hφ : planarAngle xhatPred + φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    rawReceiverDrift (iqExactRot φ *ᵥ xhatPred) xhatPred = φ := by
  rw [rawReceiverDrift_def, planarAngle_iqExactRot_mulVec hx hφ, add_sub_cancel_left]

/-- Complex-envelope bridge: `rawReceiverDrift` recovers `φRec` from noiseless pickup
`pickupEnvelope φRec Vcav 0` and matched prediction `Vcav` whenever `0 < Vcav.re` and
`planarAngle (iqEquiv Vcav) + φRec ∈ (-π / 2, π / 2)`. -/
theorem rawReceiverDrift_iqEquiv_pickupEnvelope {φRec : ℝ} {Vcav : ℂ} (hV : 0 < Vcav.re)
    (hφ : planarAngle (iqEquiv Vcav) + φRec ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    rawReceiverDrift (iqEquiv (pickupEnvelope φRec Vcav 0)) (iqEquiv Vcav) = φRec := by
  rw [pickupEnvelope_def, add_zero, iqEquiv_exp_I_mul]
  exact rawReceiverDrift_iqExactRot (by rwa [iqEquiv_apply_zero]) hφ

/-- Low-bandwidth filter update `φHatPrev + αRec * tildePhiRec` for the receiver-chain phase drift
estimate. -/
def receiverDriftUpdate (αRec φHatPrev tildePhiRec : ℝ) : ℝ :=
  φHatPrev + αRec * tildePhiRec

/-- Definitional unfolding of `receiverDriftUpdate`. -/
theorem receiverDriftUpdate_def (αRec φHatPrev tildePhiRec : ℝ) :
    receiverDriftUpdate αRec φHatPrev tildePhiRec = φHatPrev + αRec * tildePhiRec := by rfl

/-- Zero adaptation gain leaves the receiver phase-drift estimate unchanged. -/
@[simp]
theorem receiverDriftUpdate_zero_gain (φHatPrev tildePhiRec : ℝ) :
    receiverDriftUpdate 0 φHatPrev tildePhiRec = φHatPrev := by
  simp [receiverDriftUpdate_def]

/-- Zero raw phase-drift measurement leaves the receiver phase-drift estimate unchanged. -/
@[simp]
theorem receiverDriftUpdate_zero_meas (αRec φHatPrev : ℝ) :
    receiverDriftUpdate αRec φHatPrev 0 = φHatPrev := by
  simp [receiverDriftUpdate_def]

/-- One-step error contraction `φRec - receiverDriftUpdate αRec φHatPrev (φRec - φHatPrev) =
(1 - αRec) * (φRec - φHatPrev)` under residual phase-error feedback `φRec - φHatPrev`. -/
theorem sub_receiverDriftUpdate_sub (αRec φRec φHatPrev : ℝ) :
    φRec - receiverDriftUpdate αRec φHatPrev (φRec - φHatPrev) =
      (1 - αRec) * (φRec - φHatPrev) := by
  rw [receiverDriftUpdate_def]; ring

/-- Controller-frame aligned innovation `(cavityMeasMat φRecHat)⁻¹ *ᵥ y - xhatPred` obtained by
inversely rotating the pickup measurement `y` back to the controller reference frame. -/
noncomputable def alignedInnovationCtrl (φRecHat : ℝ) (y xhatPred : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (cavityMeasMat φRecHat)⁻¹ *ᵥ y - xhatPred

/-- Definitional unfolding of `alignedInnovationCtrl`. -/
theorem alignedInnovationCtrl_def (φRecHat : ℝ) (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationCtrl φRecHat y xhatPred = (cavityMeasMat φRecHat)⁻¹ *ᵥ y - xhatPred := by rfl

/-- At zero receiver drift `φRecHat = 0`, `alignedInnovationCtrl` reduces to `esoInnovation`. -/
@[simp]
theorem alignedInnovationCtrl_zero_drift (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationCtrl 0 y xhatPred = esoInnovation y xhatPred := by
  rw [alignedInnovationCtrl_def, inv_cavityMeasMat, neg_zero, iqSmallAngleRot_zero]
  simp

/-- Drifted-frame aligned innovation `y - cavityMeasMat φRecHat *ᵥ xhatPred` obtained by rotating
the predicted cavity state `xhatPred` forward into the drifted receiver reference frame. -/
def alignedInnovationDrifted (φRecHat : ℝ) (y xhatPred : Fin 2 → ℝ) : Fin 2 → ℝ :=
  y - cavityMeasMat φRecHat *ᵥ xhatPred

/-- Definitional unfolding of `alignedInnovationDrifted`. -/
theorem alignedInnovationDrifted_def (φRecHat : ℝ) (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationDrifted φRecHat y xhatPred = y - cavityMeasMat φRecHat *ᵥ xhatPred := by rfl

/-- At zero receiver drift `φRecHat = 0`, `alignedInnovationDrifted` reduces to `esoInnovation`. -/
@[simp]
theorem alignedInnovationDrifted_zero_drift (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationDrifted 0 y xhatPred = esoInnovation y xhatPred := by
  rw [alignedInnovationDrifted_def, cavityMeasMat_def, iqSmallAngleRot_zero, Matrix.one_mulVec,
    esoInnovation_apply]

/-- **Linear intertwining between drifted-frame and controller-frame aligned innovations**:
`alignedInnovationDrifted φRecHat y xhatPred` equals `cavityMeasMat φRecHat` applied to
`alignedInnovationCtrl φRecHat y xhatPred` for every real angle `φRecHat`. -/
theorem alignedInnovationDrifted_eq_cavityMeasMat_mulVec (φRecHat : ℝ)
    (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationDrifted φRecHat y xhatPred =
      cavityMeasMat φRecHat *ᵥ alignedInnovationCtrl φRecHat y xhatPred := by
  have hdet : IsUnit (cavityMeasMat φRecHat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cavityMeasMat φRecHat)
  rw [alignedInnovationDrifted_def, alignedInnovationCtrl_def, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **Zero-innovation equivalence**: the drifted-frame and controller-frame aligned innovations
vanish simultaneously for every real angle `φRecHat`. -/
theorem alignedInnovationDrifted_eq_zero_iff (φRecHat : ℝ) (y xhatPred : Fin 2 → ℝ) :
    alignedInnovationDrifted φRecHat y xhatPred = 0 ↔
      alignedInnovationCtrl φRecHat y xhatPred = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdet : IsUnit (cavityMeasMat φRecHat).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cavityMeasMat φRecHat)
    have hmul := congr_arg ((cavityMeasMat φRecHat)⁻¹ *ᵥ ·) h
    rwa [alignedInnovationDrifted_eq_cavityMeasMat_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  · rw [alignedInnovationDrifted_eq_cavityMeasMat_mulVec, h, Matrix.mulVec_zero]

/-- **Exact noiseless cancellation for `alignedInnovationCtrl`**: when `y` is the noiseless
pickup `discreteBasebandOutput (cavityMeasMat φRec) x 0` and `(φRecHat, xhatPred) = (φRec, x)`, the
controller-frame aligned innovation vanishes identically. -/
theorem alignedInnovationCtrl_matched (φRec : ℝ) (x : Fin 2 → ℝ) :
    alignedInnovationCtrl φRec (discreteBasebandOutput (cavityMeasMat φRec) x 0) x = 0 := by
  have hdet : IsUnit (cavityMeasMat φRec).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cavityMeasMat φRec)
  rw [alignedInnovationCtrl_def, discreteBasebandOutput_apply, add_zero, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, sub_self]

/-- **Exact noiseless cancellation for `alignedInnovationDrifted`**: when `y` is the
noiseless pickup `discreteBasebandOutput (cavityMeasMat φRec) x 0` and
`(φRecHat, xhatPred) = (φRec, x)`, the drifted-frame aligned innovation vanishes identically. -/
theorem alignedInnovationDrifted_matched (φRec : ℝ) (x : Fin 2 → ℝ) :
    alignedInnovationDrifted φRec (discreteBasebandOutput (cavityMeasMat φRec) x 0) x = 0 := by
  rw [alignedInnovationDrifted_eq_zero_iff]
  exact alignedInnovationCtrl_matched φRec x

/-! ### 4. LANSCE 805 MHz observer gain parameters and ESO Schur stability -/

/-- State observer gain `α_x = 0.1` used by both the proposed and standard LANSCE observers. -/
noncomputable def lansceAlphaX : ℝ := 0.1

/-- Definitional unfolding of `lansceAlphaX`. -/
theorem lansceAlphaX_def : lansceAlphaX = 0.1 := by rfl

/-- Strict positivity `0 < lansceAlphaX`. -/
theorem lansceAlphaX_pos : 0 < lansceAlphaX := by rw [lansceAlphaX_def]; norm_num

/-- Upper unit bound `lansceAlphaX < 1`. -/
theorem lansceAlphaX_lt_one : lansceAlphaX < 1 := by rw [lansceAlphaX_def]; norm_num

/-- Strict `(0, 1)` interval membership of `lansceAlphaX`. -/
theorem lansceAlphaX_mem_Ioo : lansceAlphaX ∈ Set.Ioo 0 1 := ⟨lansceAlphaX_pos, lansceAlphaX_lt_one⟩

/-- Residual disturbance observer gain `α_d = 10⁻⁴` of the proposed LANSCE observer. -/
noncomputable def lansceProposedAlphaD : ℝ := 1e-4

/-- Definitional unfolding of `lansceProposedAlphaD`. -/
theorem lansceProposedAlphaD_def : lansceProposedAlphaD = 1e-4 := by rfl

/-- Strict positivity `0 < lansceProposedAlphaD`. -/
theorem lansceProposedAlphaD_pos : 0 < lansceProposedAlphaD := by
  rw [lansceProposedAlphaD_def]; norm_num

/-- Upper unit bound `lansceProposedAlphaD < 1`. -/
theorem lansceProposedAlphaD_lt_one : lansceProposedAlphaD < 1 := by
  rw [lansceProposedAlphaD_def]; norm_num

/-- Strict `(0, 1)` interval membership of `lansceProposedAlphaD`. -/
theorem lansceProposedAlphaD_mem_Ioo : lansceProposedAlphaD ∈ Set.Ioo 0 1 :=
  ⟨lansceProposedAlphaD_pos, lansceProposedAlphaD_lt_one⟩

/-- Lumped disturbance observer gain `α_d = 0.3` of the standard LANSCE ESO observer. -/
noncomputable def lansceStandardAlphaD : ℝ := 0.3

/-- Definitional unfolding of `lansceStandardAlphaD`. -/
theorem lansceStandardAlphaD_def : lansceStandardAlphaD = 0.3 := by rfl

/-- Strict positivity `0 < lansceStandardAlphaD`. -/
theorem lansceStandardAlphaD_pos : 0 < lansceStandardAlphaD := by
  rw [lansceStandardAlphaD_def]; norm_num

/-- Upper unit bound `lansceStandardAlphaD < 1`. -/
theorem lansceStandardAlphaD_lt_one : lansceStandardAlphaD < 1 := by
  rw [lansceStandardAlphaD_def]; norm_num

/-- Strict `(0, 1)` interval membership of `lansceStandardAlphaD`. -/
theorem lansceStandardAlphaD_mem_Ioo : lansceStandardAlphaD ∈ Set.Ioo 0 1 :=
  ⟨lansceStandardAlphaD_pos, lansceStandardAlphaD_lt_one⟩

/-- Forward-chain phase drift observer gain `α_fwd = 0.9754` for the proposed LANSCE observer. -/
noncomputable def lansceAlphaFwd : ℝ := 0.9754

/-- Definitional unfolding of `lansceAlphaFwd`. -/
theorem lansceAlphaFwd_def : lansceAlphaFwd = 0.9754 := by rfl

/-- Strict positivity `0 < lansceAlphaFwd`. -/
theorem lansceAlphaFwd_pos : 0 < lansceAlphaFwd := by rw [lansceAlphaFwd_def]; norm_num

/-- Upper unit bound `lansceAlphaFwd < 1`. -/
theorem lansceAlphaFwd_lt_one : lansceAlphaFwd < 1 := by rw [lansceAlphaFwd_def]; norm_num

/-- Strict `(0, 1)` interval membership of `lansceAlphaFwd`. -/
theorem lansceAlphaFwd_mem_Ioo : lansceAlphaFwd ∈ Set.Ioo 0 1 :=
  ⟨lansceAlphaFwd_pos, lansceAlphaFwd_lt_one⟩

/-- Receiver-chain phase drift observer gain `α_rec = 0.7316` for the proposed LANSCE observer. -/
noncomputable def lansceAlphaRec : ℝ := 0.7316

/-- Definitional unfolding of `lansceAlphaRec`. -/
theorem lansceAlphaRec_def : lansceAlphaRec = 0.7316 := by rfl

/-- Strict positivity `0 < lansceAlphaRec`. -/
theorem lansceAlphaRec_pos : 0 < lansceAlphaRec := by rw [lansceAlphaRec_def]; norm_num

/-- Upper unit bound `lansceAlphaRec < 1`. -/
theorem lansceAlphaRec_lt_one : lansceAlphaRec < 1 := by rw [lansceAlphaRec_def]; norm_num

/-- Strict `(0, 1)` interval membership of `lansceAlphaRec`. -/
theorem lansceAlphaRec_mem_Ioo : lansceAlphaRec ∈ Set.Ioo 0 1 :=
  ⟨lansceAlphaRec_pos, lansceAlphaRec_lt_one⟩

/-- **Schur stability of the `4 × 4` on-resonance LANSCE ESO error matrix for the proposed observer
gains** (`α_x = 0.1`, `α_d = 10⁻⁴`). -/
theorem isSchurStable_esoFullErrorMat_lansce_proposed :
    (esoFullErrorMat (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0)
      lansceAlphaX lansceProposedAlphaD).IsSchurStable := by
  have heuler :
      eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0 =
        (1 - lansceSamplingPeriod * lansceHalfBandwidth) • 1 := by
    rw [eulerStateMat_eq_iqPencil, mul_zero, iqPencil_zero_right]
  rw [heuler, isSchurStable_esoFullErrorMat_smul_one_iff, isSchurStable_esoScalarErrorMat_iff,
    lansceSamplingPeriod_def, lansceHalfBandwidth_eq, lansceAlphaX_def, lansceProposedAlphaD_def,
    abs_lt]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  refine ⟨⟨by linarith, by linarith⟩, by norm_num, by linarith⟩

/-- **Schur stability of the `4 × 4` on-resonance LANSCE ESO error matrix for the standard observer
gains** (`α_x = 0.1`, `α_d = 0.3`). -/
theorem isSchurStable_esoFullErrorMat_lansce_standard :
    (esoFullErrorMat (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0)
      lansceAlphaX lansceStandardAlphaD).IsSchurStable := by
  have heuler :
      eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0 =
        (1 - lansceSamplingPeriod * lansceHalfBandwidth) • 1 := by
    rw [eulerStateMat_eq_iqPencil, mul_zero, iqPencil_zero_right]
  rw [heuler, isSchurStable_esoFullErrorMat_smul_one_iff, isSchurStable_esoScalarErrorMat_iff,
    lansceSamplingPeriod_def, lansceHalfBandwidth_eq, lansceAlphaX_def, lansceStandardAlphaD_def,
    abs_lt]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  refine ⟨⟨by linarith, by linarith⟩, by norm_num, by linarith⟩

end Papers.arxiv_2604_00340
