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

public import Papers.arxiv_2604_00340.DetuningObserver
public import Papers.arxiv_2604_00340.DriftObservers

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Regulation Error Metrics, False-Localization Likelihood, and Multi-Channel Fault Separability

Formalization of the cavity regulation metrics, receiver-drift regulation contrast, finite-horizon
false-localization probability, multi-channel steady-state fault separability versus single-pickup
aliasing, and LANSCE 805 MHz joint observer benchmark from Section V and Tables I–II of Luke S.
Baker et al., *Extended State Observer for Localized Fault Awareness in RF Accelerating Structures*,
`arXiv:2604.00340v3`:

1. **Cavity amplitude and phase regulation error metrics (`cavityAmplitude`, `amplitudeError`,
   `phaseError`)**: Euclidean cavity field amplitude `√(x 0 ^ 2 + x 1 ^ 2)` (rotation-invariant
   under `iqExactRot` and equal to `‖z‖` on `iqEquiv z`), amplitude regulation error, phase
   regulation error, and the exact analytical contrast at equilibrium:
   - under exact receiver phase rotation `iqExactRot φRec`, the standard uncompensated ESO
     achieves zero amplitude error but incurs exact phase error `-φRec`
     (`standardEso_eq_of_iqExactRot_equilibrium`, `standardEso_amplitudeError_eq_zero`,
     `standardEso_phaseError_eq_neg_drift`);
   - under linearized receiver matrix `cavityMeasMat φRec`, standard ESO equilibrium equals the
     true setpoint `xStar ≠ 0` if and only if `φRec = 0` (`standardEso_eq_inv_cavityMeasMat`,
     `standardEso_eq_setpoint_iff_zero_drift`);
   - the proposed receiver-aligned ESO achieves exact setpoint tracking with zero amplitude and
     phase errors (`alignedEso_zero_amplitude_and_phase_error`,
     `alignedEso_zero_amplitude_and_phase_error_of_drifted`).
2. **Time-averaged drift error and false-localization likelihood (`timeAvgAbsError`,
   `IsFalseLocalizationEvent`, `falseLocalizationProb`)**: guarded finite-horizon time-averaged
   estimation error over `Fin K` (`[NeZero K]`), threshold exceedance predicate, and empirical Monte
   Carlo exceedance fraction over `Fin M` (`[NeZero M]`), with nonnegativity, unit upper bound,
   threshold antitonicity, and exact zero value on identical trajectories.
3. **Multi-channel steady-state fault separability vs single-pickup aliasing
   (`multiChannelSteadyObs`, `multiChannelExactRotObs`)**: global injectivity of the three-channel
   observation map `(uFwd, uRefl, y)` across all `(φFwd, Δω, φRec) ∈ ℝ³` for linearized rotations
   (`multiChannelSteadyObs_injective`) and across `(-π / 2, π / 2) × ℝ × (-π / 2, π / 2)` for
   exact rotations (`multiChannelExactRotObs_injective_on`), contrasted with three pairwise-distinct
   constant single-pickup fault configurations producing identical state and pickup trajectories
   (`exists_aliased_fault_channels_single_pickup`,
   `singlePickupEstimator_falseLocalization_of_aliased`).
4. **LANSCE 805 MHz joint observer and fault-awareness benchmark
   (`lansce805MHz_observer_fault_benchmark`)**: simultaneous verification of positive
   half-bandwidth, discrete Euler stability, proposed and standard `4 × 4` ESO Schur stability,
   multi-channel fault separability, sub-bandwidth detuning convergence, and receiver-drift phase
   error contrast on the Table I–II LANSCE parameters.

## Main declarations

- `cavityAmplitude`, `cavityAmplitude_zero`, `cavityAmplitude_nonneg`, `cavityAmplitude_sq`,
  `cavityAmplitude_eq_zero_iff`, `cavityAmplitude_iqExactRot`, `cavityAmplitude_iqEquiv`.
- `amplitudeError`, `amplitudeError_self`, `phaseError`, `phaseError_self`.
- `standardEso_eq_of_iqExactRot_equilibrium`, `standardEso_amplitudeError_eq_zero`,
  `standardEso_phaseError_eq_neg_drift`, `standardEso_eq_inv_cavityMeasMat`,
  `standardEso_eq_setpoint_iff_zero_drift`, `alignedEso_zero_amplitude_and_phase_error`,
  `alignedEso_zero_amplitude_and_phase_error_of_drifted`.
- `timeAvgAbsError`, `timeAvgAbsError_nonneg`, `timeAvgAbsError_symm`,
  `timeAvgAbsError_eq_zero_iff`, `timeAvgAbsError_triangle`, `timeAvgAbsError_const`,
  `IsFalseLocalizationEvent`, `falseLocalizationProb`, `falseLocalizationProb_nonneg`,
  `falseLocalizationProb_le_one`, `falseLocalizationProb_antitone`,
  `falseLocalizationProb_self_eq_zero`.
- `multiChannelSteadyObs`, `multiChannelSteadyObs_injective`, `multiChannelExactRotObs`,
  `multiChannelExactRotObs_injective_on`, `exists_aliased_fault_channels_single_pickup`,
  `singlePickupEstimator_falseLocalization_of_aliased`.
- `lansce805MHz_observer_fault_benchmark`.

## Source correspondence

- Section V (`IEEE.tex`, lines 575–647):
  - Tables I–II (`IEEE.tex`, lines 592–614): `lansce805MHz_observer_fault_benchmark`.
  - Section V-B, Eq. (23) (`IEEE.tex`, lines 617–631): `cavityAmplitude`, `amplitudeError`,
    `phaseError`, `standardEso_eq_of_iqExactRot_equilibrium`,
    `standardEso_amplitudeError_eq_zero`, `standardEso_phaseError_eq_neg_drift`,
    `standardEso_eq_inv_cavityMeasMat`, `standardEso_eq_setpoint_iff_zero_drift`,
    `alignedEso_zero_amplitude_and_phase_error`,
    `alignedEso_zero_amplitude_and_phase_error_of_drifted`.
  - Section V-C (`IEEE.tex`, lines 633–647): `timeAvgAbsError`, `IsFalseLocalizationEvent`,
    `falseLocalizationProb`, `multiChannelSteadyObs`, `multiChannelSteadyObs_injective`,
    `multiChannelExactRotObs`, `multiChannelExactRotObs_injective_on`,
    `exists_aliased_fault_channels_single_pickup`,
    `singlePickupEstimator_falseLocalization_of_aliased`.
-/

public section

open Filter
open scoped Matrix Topology

namespace Papers.arxiv_2604_00340

/-! ### 1. Cavity amplitude, phase error metrics, and receiver-drift equilibrium contrast -/

/-- Euclidean cavity field amplitude `√(x 0 ^ 2 + x 1 ^ 2)` of a real IQ vector `x : Fin 2 → ℝ`. -/
noncomputable def cavityAmplitude (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- Definitional unfolding of `cavityAmplitude`. -/
theorem cavityAmplitude_def (x : Fin 2 → ℝ) :
    cavityAmplitude x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

/-- Zero IQ vector has zero cavity amplitude. -/
@[simp]
theorem cavityAmplitude_zero : cavityAmplitude 0 = 0 := by
  rw [cavityAmplitude_def]; simp

/-- Nonnegativity of `cavityAmplitude`. -/
theorem cavityAmplitude_nonneg (x : Fin 2 → ℝ) : 0 ≤ cavityAmplitude x :=
  Real.sqrt_nonneg _

/-- Squared cavity amplitude equals the Euclidean inner product `x ⬝ᵥ x`. -/
theorem cavityAmplitude_sq (x : Fin 2 → ℝ) : cavityAmplitude x ^ 2 = x ⬝ᵥ x := by
  rw [cavityAmplitude_def, Real.sq_sqrt (by positivity), dotProduct, Fin.sum_univ_two]
  ring

/-- Cavity amplitude vanishes if and only if `x = 0`. -/
theorem cavityAmplitude_eq_zero_iff {x : Fin 2 → ℝ} : cavityAmplitude x = 0 ↔ x = 0 := by
  rw [cavityAmplitude_def, Real.sqrt_eq_zero (by positivity)]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 1)])
  have h1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0)])
  ext i
  fin_cases i <;> simp [h0, h1]

/-- Exact planar rotation `iqExactRot θ` preserves `cavityAmplitude`. -/
@[simp]
theorem cavityAmplitude_iqExactRot (θ : ℝ) (x : Fin 2 → ℝ) :
    cavityAmplitude (iqExactRot θ *ᵥ x) = cavityAmplitude x := by
  have hsq : cavityAmplitude (iqExactRot θ *ᵥ x) ^ 2 = cavityAmplitude x ^ 2 := by
    rw [cavityAmplitude_sq, cavityAmplitude_sq, dotProduct_iqExactRot_mulVec]
  nlinarith [cavityAmplitude_nonneg (iqExactRot θ *ᵥ x), cavityAmplitude_nonneg x]

/-- Under `iqEquiv`, `cavityAmplitude (iqEquiv z)` equals the complex norm `‖z‖`. -/
theorem cavityAmplitude_iqEquiv (z : ℂ) : cavityAmplitude (iqEquiv z) = ‖z‖ := by
  have hsq : cavityAmplitude (iqEquiv z) ^ 2 = ‖z‖ ^ 2 := by
    rw [cavityAmplitude_sq, iqEquiv_dotProduct_self, Complex.sq_norm]
  nlinarith [cavityAmplitude_nonneg (iqEquiv z), norm_nonneg z]

/-- Cavity field amplitude regulation error `cavityAmplitude x - cavityAmplitude xStar`. -/
noncomputable def amplitudeError (x xStar : Fin 2 → ℝ) : ℝ :=
  cavityAmplitude x - cavityAmplitude xStar

/-- Definitional unfolding of `amplitudeError`. -/
theorem amplitudeError_def (x xStar : Fin 2 → ℝ) :
    amplitudeError x xStar = cavityAmplitude x - cavityAmplitude xStar := by rfl

/-- Zero amplitude error when `x = xStar`. -/
@[simp]
theorem amplitudeError_self (x : Fin 2 → ℝ) : amplitudeError x x = 0 := sub_self _

/-- Cavity field phase regulation error `planarAngle x - planarAngle xStar`. -/
noncomputable def phaseError (x xStar : Fin 2 → ℝ) : ℝ :=
  planarAngle x - planarAngle xStar

/-- Definitional unfolding of `phaseError`. -/
theorem phaseError_def (x xStar : Fin 2 → ℝ) :
    phaseError x xStar = planarAngle x - planarAngle xStar := by rfl

/-- Zero phase error when `x = xStar`. -/
@[simp]
theorem phaseError_self (x : Fin 2 → ℝ) : phaseError x x = 0 := sub_self _

/-- **Standard uncompensated ESO equilibrium under exact receiver rotation**: if
`y = iqExactRot φRec *ᵥ x`, `esoInnovation y xhatPred = 0`, and `xhatPred = xStar`, then the true
cavity field is counter-rotated to `x = iqExactRot (-φRec) *ᵥ xStar`. -/
theorem standardEso_eq_of_iqExactRot_equilibrium
    {φRec : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = iqExactRot φRec *ᵥ x)
    (hr : esoInnovation y xhatPred = 0)
    (hpred : xhatPred = xStar) :
    x = iqExactRot (-φRec) *ᵥ xStar := by
  rw [esoInnovation_apply, hpred, sub_eq_zero, hy] at hr
  have hmul := congr_arg (iqExactRot (-φRec) *ᵥ ·) hr
  rw [Matrix.mulVec_mulVec, ← iqExactRot_add, neg_add_cancel, iqExactRot_zero,
    Matrix.one_mulVec] at hmul
  exact hmul

/-- **Zero amplitude error at standard ESO equilibrium under exact receiver rotation**: an exact
receiver phase rotation leaves `amplitudeError x xStar = 0` at a zero-innovation standard ESO
equilibrium. -/
theorem standardEso_amplitudeError_eq_zero
    {φRec : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = iqExactRot φRec *ᵥ x)
    (hr : esoInnovation y xhatPred = 0)
    (hpred : xhatPred = xStar) :
    amplitudeError x xStar = 0 := by
  rw [standardEso_eq_of_iqExactRot_equilibrium hy hr hpred, amplitudeError_def,
    cavityAmplitude_iqExactRot, sub_self]

/-- **Exact receiver-drift phase error of the standard uncompensated ESO**: at a zero-innovation
standard ESO equilibrium under exact receiver rotation `φRec` with `0 < xStar 0` and
`planarAngle xStar - φRec ∈ (-π / 2, π / 2)`, the cavity field incurs exact phase error
`phaseError x xStar = -φRec` (vanishing if and only if `φRec = 0`). -/
theorem standardEso_phaseError_eq_neg_drift
    {φRec : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = iqExactRot φRec *ᵥ x)
    (hr : esoInnovation y xhatPred = 0)
    (hpred : xhatPred = xStar)
    (hxStar : 0 < xStar 0)
    (hφ : planarAngle xStar - φRec ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    phaseError x xStar = -φRec := by
  rw [standardEso_eq_of_iqExactRot_equilibrium hy hr hpred, phaseError_def,
    planarAngle_iqExactRot_mulVec hxStar (by simpa [sub_eq_add_neg] using hφ)]
  ring

/-- **Standard ESO equilibrium under linearized receiver matrix `cavityMeasMat φRec`**: if
`y = discreteBasebandOutput (cavityMeasMat φRec) x 0`, `esoInnovation y xhatPred = 0`, and
`xhatPred = xStar`, then `x = (cavityMeasMat φRec)⁻¹ *ᵥ xStar`. -/
theorem standardEso_eq_inv_cavityMeasMat
    {φRec : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = discreteBasebandOutput (cavityMeasMat φRec) x 0)
    (hr : esoInnovation y xhatPred = 0)
    (hpred : xhatPred = xStar) :
    x = (cavityMeasMat φRec)⁻¹ *ᵥ xStar := by
  rw [esoInnovation_apply, hpred, hy, discreteBasebandOutput_apply, add_zero, sub_eq_zero] at hr
  have hdet : IsUnit (cavityMeasMat φRec).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cavityMeasMat φRec)
  have hmul := congr_arg ((cavityMeasMat φRec)⁻¹ *ᵥ ·) hr
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hmul

/-- **Exact zero-drift setpoint necessity for the standard ESO**: under linearized receiver matrix
`cavityMeasMat φRec` and nonzero setpoint `xStar ≠ 0`, a zero-innovation standard ESO equilibrium
tracks `x = xStar` if and only if receiver drift vanishes (`φRec = 0`). -/
theorem standardEso_eq_setpoint_iff_zero_drift
    {φRec : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = discreteBasebandOutput (cavityMeasMat φRec) x 0)
    (hr : esoInnovation y xhatPred = 0)
    (hpred : xhatPred = xStar)
    (hxStar : xStar ≠ 0) :
    x = xStar ↔ φRec = 0 := by
  rw [esoInnovation_apply, hpred, hy, discreteBasebandOutput_apply, add_zero, sub_eq_zero] at hr
  refine ⟨fun hx ↦ ?_, fun h0 ↦ ?_⟩
  · subst hx
    have heq : iqPencil 1 φRec *ᵥ x = iqPencil 1 0 *ᵥ x := by
      rw [← iqSmallAngleRot_eq_iqPencil, ← cavityMeasMat_def, hr, iqPencil_one_zero,
        Matrix.one_mulVec]
    exact ((iqPencil_eq_iff_of_mulVec_ne_zero hxStar).mp heq).2
  · rw [h0, cavityMeasMat_def, iqSmallAngleRot_zero, Matrix.one_mulVec] at hr
    exact hr

/-- **Exact amplitude and phase regulation of the proposed receiver-aligned ESO**: when the
controller-frame aligned innovation vanishes with matched receiver drift `φRecHat = φRec` and
prediction `xhatPred = xStar`, the true cavity state equals `xStar` and both `amplitudeError` and
`phaseError` vanish identically. -/
theorem alignedEso_zero_amplitude_and_phase_error
    {φRec φRecHat : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = discreteBasebandOutput (cavityMeasMat φRec) x 0)
    (hr : alignedInnovationCtrl φRecHat y xhatPred = 0)
    (hφ : φRecHat = φRec)
    (hpred : xhatPred = xStar) :
    x = xStar ∧ amplitudeError x xStar = 0 ∧ phaseError x xStar = 0 := by
  rw [hφ, hpred] at hr
  rw [alignedInnovationCtrl_def, hy, discreteBasebandOutput_apply, add_zero,
    Matrix.mulVec_mulVec] at hr
  have hdet : IsUnit (cavityMeasMat φRec).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cavityMeasMat φRec)
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec, sub_eq_zero] at hr
  exact ⟨hr, by rw [hr, amplitudeError_self], by rw [hr, phaseError_self]⟩

/-- Drifted-frame companion to `alignedEso_zero_amplitude_and_phase_error` using
`alignedInnovationDrifted`. -/
theorem alignedEso_zero_amplitude_and_phase_error_of_drifted
    {φRec φRecHat : ℝ} {x y xhatPred xStar : Fin 2 → ℝ}
    (hy : y = discreteBasebandOutput (cavityMeasMat φRec) x 0)
    (hr : alignedInnovationDrifted φRecHat y xhatPred = 0)
    (hφ : φRecHat = φRec)
    (hpred : xhatPred = xStar) :
    x = xStar ∧ amplitudeError x xStar = 0 ∧ phaseError x xStar = 0 :=
  alignedEso_zero_amplitude_and_phase_error hy
    ((alignedInnovationDrifted_eq_zero_iff φRecHat y xhatPred).mp hr) hφ hpred

/-! ### 2. Time-averaged drift error and false-localization likelihood -/

/-- Guarded finite-horizon time-averaged absolute estimation error `(∑ k : Fin K, |θHat k -
θTrue k|) / K` over a nonempty discrete horizon `Fin K` (`[NeZero K]`). -/
@[nolint unusedArguments]
noncomputable def timeAvgAbsError {K : ℕ} [NeZero K] (θHat θTrue : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, |θHat k - θTrue k|) / K

/-- Definitional unfolding of `timeAvgAbsError`. -/
theorem timeAvgAbsError_def {K : ℕ} [NeZero K] (θHat θTrue : Fin K → ℝ) :
    timeAvgAbsError θHat θTrue = (∑ k : Fin K, |θHat k - θTrue k|) / K := by rfl

/-- Zero time-averaged estimation error for identical sequences. -/
@[simp]
theorem timeAvgAbsError_self {K : ℕ} [NeZero K] (θ : Fin K → ℝ) :
    timeAvgAbsError θ θ = 0 := by
  simp [timeAvgAbsError_def]

/-- Nonnegativity of `timeAvgAbsError`. -/
theorem timeAvgAbsError_nonneg {K : ℕ} [NeZero K] (θHat θTrue : Fin K → ℝ) :
    0 ≤ timeAvgAbsError θHat θTrue := by
  rw [timeAvgAbsError_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg K)

/-- Symmetry of `timeAvgAbsError`. -/
theorem timeAvgAbsError_symm {K : ℕ} [NeZero K] (θHat θTrue : Fin K → ℝ) :
    timeAvgAbsError θHat θTrue = timeAvgAbsError θTrue θHat := by
  rw [timeAvgAbsError_def, timeAvgAbsError_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ abs_sub_comm (θHat k) (θTrue k)

/-- `timeAvgAbsError θHat θTrue` vanishes if and only if `θHat = θTrue`. -/
theorem timeAvgAbsError_eq_zero_iff {K : ℕ} [NeZero K] {θHat θTrue : Fin K → ℝ} :
    timeAvgAbsError θHat θTrue = 0 ↔ θHat = θTrue := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [timeAvgAbsError_def, div_eq_zero_iff, or_iff_left hK,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  refine ⟨fun h ↦ funext fun k ↦ sub_eq_zero.mp (abs_eq_zero.mp (h k (Finset.mem_univ k))),
    fun h k _ ↦ by simp [h]⟩

/-- Triangle inequality for `timeAvgAbsError`. -/
theorem timeAvgAbsError_triangle {K : ℕ} [NeZero K] (θ₁ θ₂ θ₃ : Fin K → ℝ) :
    timeAvgAbsError θ₁ θ₃ ≤ timeAvgAbsError θ₁ θ₂ + timeAvgAbsError θ₂ θ₃ := by
  rw [timeAvgAbsError_def, timeAvgAbsError_def, timeAvgAbsError_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg K)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ abs_sub_le (θ₁ k) (θ₂ k) (θ₃ k)

/-- Evaluation of `timeAvgAbsError` on constant sequences over `Fin K`. -/
theorem timeAvgAbsError_const {K : ℕ} [NeZero K] (c₁ c₂ : ℝ) :
    timeAvgAbsError (K := K) (fun _ ↦ c₁) (fun _ ↦ c₂) = |c₁ - c₂| := by
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  rw [timeAvgAbsError_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hK]

/-- False-localization event predicate asserting that the time-averaged estimation error exceeds
threshold `τ : ℝ`. -/
def IsFalseLocalizationEvent {K : ℕ} [NeZero K] (τ : ℝ) (θHat θTrue : Fin K → ℝ) : Prop :=
  τ < timeAvgAbsError θHat θTrue

/-- Definitional unfolding of `IsFalseLocalizationEvent`. -/
theorem isFalseLocalizationEvent_def {K : ℕ} [NeZero K] (τ : ℝ) (θHat θTrue : Fin K → ℝ) :
    IsFalseLocalizationEvent τ θHat θTrue = (τ < timeAvgAbsError θHat θTrue) := by rfl

/-- Threshold characterization of `IsFalseLocalizationEvent`. -/
@[simp, grind =]
theorem isFalseLocalizationEvent_iff {K : ℕ} [NeZero K] {τ : ℝ} {θHat θTrue : Fin K → ℝ} :
    IsFalseLocalizationEvent τ θHat θTrue ↔ τ < timeAvgAbsError θHat θTrue := Iff.rfl

/-- Empirical false-localization exceedance probability across `M` Monte Carlo realizations
(`[NeZero M]`), defined as the fraction of trials in `Fin M` satisfying
`IsFalseLocalizationEvent τ (θHat m) (θTrue m)`. -/
@[nolint unusedArguments]
noncomputable def falseLocalizationProb {M K : ℕ} [NeZero M] [NeZero K] (τ : ℝ)
    (θHat θTrue : Fin M → Fin K → ℝ) : ℝ :=
  ({m : Fin M | IsFalseLocalizationEvent τ (θHat m) (θTrue m)}.ncard : ℝ) / M

/-- Definitional unfolding of `falseLocalizationProb`. -/
theorem falseLocalizationProb_def {M K : ℕ} [NeZero M] [NeZero K] (τ : ℝ)
    (θHat θTrue : Fin M → Fin K → ℝ) :
    falseLocalizationProb τ θHat θTrue =
      ({m : Fin M | IsFalseLocalizationEvent τ (θHat m) (θTrue m)}.ncard : ℝ) / M := by rfl

/-- Nonnegativity of `falseLocalizationProb`. -/
theorem falseLocalizationProb_nonneg {M K : ℕ} [NeZero M] [NeZero K] (τ : ℝ)
    (θHat θTrue : Fin M → Fin K → ℝ) :
    0 ≤ falseLocalizationProb τ θHat θTrue := by
  rw [falseLocalizationProb_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg M)

/-- Unit upper bound `falseLocalizationProb τ θHat θTrue ≤ 1`. -/
theorem falseLocalizationProb_le_one {M K : ℕ} [NeZero M] [NeZero K] (τ : ℝ)
    (θHat θTrue : Fin M → Fin K → ℝ) :
    falseLocalizationProb τ θHat θTrue ≤ 1 := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  rw [falseLocalizationProb_def, div_le_one hM]
  have hcard : ({m : Fin M | IsFalseLocalizationEvent τ (θHat m) (θTrue m)}.ncard : ℝ) ≤
      ((Set.univ : Set (Fin M)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard (Set.subset_univ _)
  simpa [Set.ncard_univ] using hcard

/-- Antitonicity of `falseLocalizationProb` in the threshold `τ`. -/
theorem falseLocalizationProb_antitone {M K : ℕ} [NeZero M] [NeZero K] {τ₁ τ₂ : ℝ}
    (hτ : τ₁ ≤ τ₂) (θHat θTrue : Fin M → Fin K → ℝ) :
    falseLocalizationProb τ₂ θHat θTrue ≤ falseLocalizationProb τ₁ θHat θTrue := by
  rw [falseLocalizationProb_def, falseLocalizationProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  exact_mod_cast Set.ncard_le_ncard fun m hm ↦ lt_of_le_of_lt hτ hm

/-- Exact zero false-localization probability at nonnegative thresholds `0 ≤ τ` when estimates
match the true trajectories identically. -/
theorem falseLocalizationProb_self_eq_zero {M K : ℕ} [NeZero M] [NeZero K] {τ : ℝ}
    (hτ : 0 ≤ τ) (θTrue : Fin M → Fin K → ℝ) :
    falseLocalizationProb τ θTrue θTrue = 0 := by
  have hempty : {m : Fin M | IsFalseLocalizationEvent τ (θTrue m) (θTrue m)} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, isFalseLocalizationEvent_iff, timeAvgAbsError_self,
      Set.mem_empty_iff_false, iff_false, not_lt]
    exact hτ
  rw [falseLocalizationProb_def, hempty, Set.ncard_empty, Nat.cast_zero, zero_div]

/-! ### 3. Multi-channel steady-state fault separability vs single-pickup aliasing -/

private lemma mulVec_iqSmallAngleRot_ne_zero {θ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    iqSmallAngleRot θ *ᵥ v ≠ 0 := by
  intro h0
  have hdet : IsUnit (iqSmallAngleRot θ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_iqSmallAngleRot θ)
  have hmul := congr_arg ((iqSmallAngleRot θ)⁻¹ *ᵥ ·) h0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hv hmul

private lemma mulVec_iqExactRot_ne_zero {θ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    iqExactRot θ *ᵥ v ≠ 0 := by
  intro h0
  have hmul := congr_arg (iqExactRot (-θ) *ᵥ ·) h0
  rw [Matrix.mulVec_mulVec, ← iqExactRot_add, neg_add_cancel, iqExactRot_zero, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hv hmul

private lemma mulVec_inv_detuningResolvMat_ne_zero {ωHalf : ℝ} (hω : ωHalf ≠ 0) (Δω : ℝ)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    (detuningResolvMat ωHalf Δω)⁻¹ *ᵥ v ≠ 0 := by
  intro h0
  have hdet : IsUnit (detuningResolvMat ωHalf Δω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_detuningResolvMat hω Δω)
  have hmul := congr_arg (detuningResolvMat ωHalf Δω *ᵥ ·) h0
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hmul
  exact hv hmul

/-- Three-channel steady-state observation map `(φFwd, Δω, φRec) ↦ (uFwd, uRefl, y)` using the
linearized forward/receiver rotation matrices `iqSmallAngleRot φFwd` and `cavityMeasMat φRec`,
steady-state cavity field `x = (detuningResolvMat ωHalf Δω)⁻¹ *ᵥ uFwd`, and coupler reflected
wave `uRefl = reflectedWaveModel κ uFwd x`. -/
noncomputable def multiChannelSteadyObs (κ ωHalf : ℝ) (u : Fin 2 → ℝ)
    (p : ℝ × ℝ × ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let uFwd := iqSmallAngleRot p.1 *ᵥ u
  let x := (detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ uFwd
  let uRefl := reflectedWaveModel κ uFwd x
  let y := cavityMeasMat p.2.2 *ᵥ x
  (uFwd, uRefl, y)

/-- Definitional unfolding of `multiChannelSteadyObs`. -/
theorem multiChannelSteadyObs_def (κ ωHalf : ℝ) (u : Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) :
    multiChannelSteadyObs κ ωHalf u p =
      (iqSmallAngleRot p.1 *ᵥ u,
        reflectedWaveModel κ (iqSmallAngleRot p.1 *ᵥ u)
          ((detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ (iqSmallAngleRot p.1 *ᵥ u)),
        cavityMeasMat p.2.2 *ᵥ
          ((detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ (iqSmallAngleRot p.1 *ᵥ u))) := by rfl

/-- Componentwise evaluation of `multiChannelSteadyObs` on `(φFwd, Δω, φRec)`. -/
@[simp, grind =]
theorem multiChannelSteadyObs_apply (κ ωHalf : ℝ) (u : Fin 2 → ℝ)
    (φFwd Δω φRec : ℝ) :
    multiChannelSteadyObs κ ωHalf u (φFwd, Δω, φRec) =
      (iqSmallAngleRot φFwd *ᵥ u,
        reflectedWaveModel κ (iqSmallAngleRot φFwd *ᵥ u)
          ((detuningResolvMat ωHalf Δω)⁻¹ *ᵥ (iqSmallAngleRot φFwd *ᵥ u)),
        cavityMeasMat φRec *ᵥ
          ((detuningResolvMat ωHalf Δω)⁻¹ *ᵥ (iqSmallAngleRot φFwd *ᵥ u))) := by rfl

/-- **Global multi-channel subsystem separability**: for nonzero coupler coupling `κ ≠ 0`,
nonzero cavity half-bandwidth `ωHalf ≠ 0`, and nonzero drive `u ≠ 0`, the three-channel
steady-state observation map `multiChannelSteadyObs κ ωHalf u` is globally injective on all of
`ℝ × ℝ × ℝ`. -/
theorem multiChannelSteadyObs_injective {κ ωHalf : ℝ} (hκ : κ ≠ 0) (hω : ωHalf ≠ 0)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    Function.Injective (multiChannelSteadyObs κ ωHalf u) := by
  rintro ⟨φFwd₁, Δω₁, φRec₁⟩ ⟨φFwd₂, Δω₂, φRec₂⟩ heq
  simp only [multiChannelSteadyObs_apply, Prod.mk.injEq] at heq
  rcases heq with ⟨hfwd, hrefl, hy⟩
  have hφFwd : φFwd₁ = φFwd₂ := by
    rw [iqSmallAngleRot_eq_iqPencil, iqSmallAngleRot_eq_iqPencil,
      iqPencil_eq_iff_of_mulVec_ne_zero hu] at hfwd
    exact hfwd.2
  subst hφFwd
  set uFwd : Fin 2 → ℝ := iqSmallAngleRot φFwd₁ *ᵥ u
  have huFwd : uFwd ≠ 0 := mulVec_iqSmallAngleRot_ne_zero hu
  have hΔω : Δω₁ = Δω₂ := by
    rw [← reflectedWaveEstimate_eq_detuningResolvMat,
      ← reflectedWaveEstimate_eq_detuningResolvMat,
      reflectedWaveEstimate_inj_detuning hκ hω huFwd] at hrefl
    exact hrefl
  subst hΔω
  set x : Fin 2 → ℝ := (detuningResolvMat ωHalf Δω₁)⁻¹ *ᵥ uFwd
  have hx : x ≠ 0 := mulVec_inv_detuningResolvMat_ne_zero hω Δω₁ huFwd
  have hφRec : φRec₁ = φRec₂ := by
    rw [cavityMeasMat_def, cavityMeasMat_def, iqSmallAngleRot_eq_iqPencil,
      iqSmallAngleRot_eq_iqPencil, iqPencil_eq_iff_of_mulVec_ne_zero hx] at hy
    exact hy.2
  subst hφRec
  rfl

/-- Exact-rotation variant of the three-channel steady-state observation map
`(φFwd, Δω, φRec) ↦ (uFwd, uRefl, y)` using `iqExactRot` on the forward and receiver chains. -/
noncomputable def multiChannelExactRotObs (κ ωHalf : ℝ) (u : Fin 2 → ℝ)
    (p : ℝ × ℝ × ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let uFwd := iqExactRot p.1 *ᵥ u
  let x := (detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ uFwd
  let uRefl := reflectedWaveModel κ uFwd x
  let y := iqExactRot p.2.2 *ᵥ x
  (uFwd, uRefl, y)

/-- Definitional unfolding of `multiChannelExactRotObs`. -/
theorem multiChannelExactRotObs_def (κ ωHalf : ℝ) (u : Fin 2 → ℝ) (p : ℝ × ℝ × ℝ) :
    multiChannelExactRotObs κ ωHalf u p =
      (iqExactRot p.1 *ᵥ u,
        reflectedWaveModel κ (iqExactRot p.1 *ᵥ u)
          ((detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ (iqExactRot p.1 *ᵥ u)),
        iqExactRot p.2.2 *ᵥ
          ((detuningResolvMat ωHalf p.2.1)⁻¹ *ᵥ (iqExactRot p.1 *ᵥ u))) := by rfl

/-- Componentwise evaluation of `multiChannelExactRotObs` on `(φFwd, Δω, φRec)`. -/
@[simp, grind =]
theorem multiChannelExactRotObs_apply (κ ωHalf : ℝ) (u : Fin 2 → ℝ)
    (φFwd Δω φRec : ℝ) :
    multiChannelExactRotObs κ ωHalf u (φFwd, Δω, φRec) =
      (iqExactRot φFwd *ᵥ u,
        reflectedWaveModel κ (iqExactRot φFwd *ᵥ u)
          ((detuningResolvMat ωHalf Δω)⁻¹ *ᵥ (iqExactRot φFwd *ᵥ u)),
        iqExactRot φRec *ᵥ
          ((detuningResolvMat ωHalf Δω)⁻¹ *ᵥ (iqExactRot φFwd *ᵥ u))) := by rfl

private lemma iqExactRot_injOn_Ioo {θ₁ θ₂ : ℝ} {v : Fin 2 → ℝ} (hv : v ≠ 0)
    (h₁ : θ₁ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h₂ : θ₂ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (heq : iqExactRot θ₁ *ᵥ v = iqExactRot θ₂ *ᵥ v) :
    θ₁ = θ₂ := by
  rw [iqExactRot_eq_iqPencil, iqExactRot_eq_iqPencil,
    iqPencil_eq_iff_of_mulVec_ne_zero hv] at heq
  have hIcc : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact Real.strictMonoOn_sin.injOn (hIcc h₁) (hIcc h₂) heq.2

/-- **Exact-rotation multi-channel separability**: for `κ ≠ 0`, `ωHalf ≠ 0`, and `u ≠ 0`,
`multiChannelExactRotObs κ ωHalf u` is injective on `(-π / 2, π / 2) × ℝ × (-π / 2, π / 2)`. -/
theorem multiChannelExactRotObs_injective_on {κ ωHalf : ℝ} (hκ : κ ≠ 0) (hω : ωHalf ≠ 0)
    {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    Set.InjOn (multiChannelExactRotObs κ ωHalf u)
      (Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ (Set.univ : Set ℝ) ×ˢ
        Set.Ioo (-Real.pi / 2) (Real.pi / 2)) := by
  rintro ⟨φFwd₁, Δω₁, φRec₁⟩ hp₁ ⟨φFwd₂, Δω₂, φRec₂⟩ hp₂ heq
  simp only [Set.mem_prod, Set.mem_univ, true_and] at hp₁ hp₂
  simp only [multiChannelExactRotObs_apply, Prod.mk.injEq] at heq
  rcases heq with ⟨hfwd, hrefl, hy⟩
  have hφFwd : φFwd₁ = φFwd₂ := iqExactRot_injOn_Ioo hu hp₁.1 hp₂.1 hfwd
  subst hφFwd
  set uFwd : Fin 2 → ℝ := iqExactRot φFwd₁ *ᵥ u
  have huFwd : uFwd ≠ 0 := mulVec_iqExactRot_ne_zero hu
  have hΔω : Δω₁ = Δω₂ := by
    rw [← reflectedWaveEstimate_eq_detuningResolvMat,
      ← reflectedWaveEstimate_eq_detuningResolvMat,
      reflectedWaveEstimate_inj_detuning hκ hω huFwd] at hrefl
    exact hrefl
  subst hΔω
  set x : Fin 2 → ℝ := (detuningResolvMat ωHalf Δω₁)⁻¹ *ᵥ uFwd
  have hx : x ≠ 0 := mulVec_inv_detuningResolvMat_ne_zero hω Δω₁ huFwd
  have hφRec : φRec₁ = φRec₂ := iqExactRot_injOn_Ioo hx hp₁.2 hp₂.2 hy
  subst hφRec
  rfl

private lemma discreteBasebandTrajectory_const_equilibrium
    (A B : Matrix (Fin 2) (Fin 2) ℝ) (xStar uConst : Fin 2 → ℝ) (k : ℕ) :
    let d := xStar - (A *ᵥ xStar + B *ᵥ uConst)
    discreteBasebandTrajectory (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ d)
      xStar (fun _ ↦ uConst) k = xStar := by
  intro d
  induction k with
  | zero => exact discreteBasebandTrajectory_zero _ _ _ _ _
  | succ k ih =>
      rw [discreteBasebandTrajectory_succ, ih, discreteBasebandStep_apply]
      dsimp only [d]
      abel

/-- **Single-pickup standard ESO fault aliasing / non-identifiability**: in the discrete baseband
model, for any `Ts ≠ 0`, `ωHalf ≠ 0`, nonzero setpoint `xStar ≠ 0`, nonzero drive `uConst ≠ 0`,
nonzero forward drift `φFwd ≠ 0`, and nonzero detuning `Δω ≠ 0`, there exist three pairwise-distinct
constant fault configurations `(φFwd, 0, d₁)`, `(0, Δω, d₂)`, and `(0, 0, d₃)` (with `d₁ ≠ d₃` and
`d₂ ≠ d₃`) producing the exact same constant state trajectory `x k = xStar` and pickup output
trajectory `y k = discreteBasebandOutput (cavityMeasMat 0) (x k) 0` for all `k : ℕ`. -/
theorem exists_aliased_fault_channels_single_pickup
    {Ts ωHalf φFwd Δω : ℝ} (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0) (hφ : φFwd ≠ 0) (hΔω : Δω ≠ 0)
    {xStar uConst : Fin 2 → ℝ} (hxStar : xStar ≠ 0) (huConst : uConst ≠ 0) :
    ∃ d₁ d₂ d₃ : Fin 2 → ℝ,
      (φFwd, (0 : ℝ), d₁) ≠ ((0 : ℝ), Δω, d₂) ∧
      (φFwd, (0 : ℝ), d₁) ≠ ((0 : ℝ), (0 : ℝ), d₃) ∧
      ((0 : ℝ), Δω, d₂) ≠ ((0 : ℝ), (0 : ℝ), d₃) ∧
      d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
      let x₁ := discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
        (fun _ ↦ eulerControlMat Ts ωHalf φFwd) (fun _ ↦ d₁) xStar (fun _ ↦ uConst)
      let x₂ := discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf Δω)
        (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₂) xStar (fun _ ↦ uConst)
      let x₃ := discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
        (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar (fun _ ↦ uConst)
      (∀ k, x₁ k = xStar ∧ x₂ k = xStar ∧ x₃ k = xStar) ∧
      (∀ k,
        discreteBasebandOutput (cavityMeasMat 0) (x₁ k) 0 =
          discreteBasebandOutput (cavityMeasMat 0) xStar 0 ∧
        discreteBasebandOutput (cavityMeasMat 0) (x₂ k) 0 =
          discreteBasebandOutput (cavityMeasMat 0) xStar 0 ∧
        discreteBasebandOutput (cavityMeasMat 0) (x₃ k) 0 =
          discreteBasebandOutput (cavityMeasMat 0) xStar 0) := by
  let d₁ : Fin 2 → ℝ :=
    xStar - (eulerStateMat Ts ωHalf 0 *ᵥ xStar + eulerControlMat Ts ωHalf φFwd *ᵥ uConst)
  let d₂ : Fin 2 → ℝ :=
    xStar - (eulerStateMat Ts ωHalf Δω *ᵥ xStar + eulerControlMat Ts ωHalf 0 *ᵥ uConst)
  let d₃ : Fin 2 → ℝ :=
    xStar - (eulerStateMat Ts ωHalf 0 *ᵥ xStar + eulerControlMat Ts ωHalf 0 *ᵥ uConst)
  have hd₁₃ : d₁ ≠ d₃ := by
    intro heq
    have hdiff : d₃ - d₁ = 0 := sub_eq_zero.mpr heq.symm
    have hctrl :
        (eulerControlMat Ts ωHalf φFwd - eulerControlMat Ts ωHalf 0) *ᵥ uConst = 0 := by
      have hid :
          (eulerControlMat Ts ωHalf φFwd - eulerControlMat Ts ωHalf 0) *ᵥ uConst = d₃ - d₁ := by
        rw [Matrix.sub_mulVec]
        dsimp only [d₁, d₃]
        abel
      rwa [hdiff] at hid
    have hpencil : iqPencil 0 (Ts * ωHalf * φFwd) *ᵥ uConst = iqPencil 0 0 *ᵥ uConst := by
      rw [eulerControlMat_def, eulerControlMat_def, cavityControlMat_eq_iqPencil,
        cavityControlMat_eq_iqPencil, smul_iqPencil, smul_iqPencil, iqPencil_sub] at hctrl
      have hsub1 : Ts * ωHalf - Ts * ωHalf = 0 := sub_self _
      have hsub2 : Ts * (ωHalf * φFwd) - Ts * (ωHalf * 0) = Ts * ωHalf * φFwd := by ring
      rw [hsub1, hsub2] at hctrl
      rw [hctrl, iqPencil_zero_right, zero_smul, Matrix.zero_mulVec]
    have hzero := ((iqPencil_eq_iff_of_mulVec_ne_zero huConst).mp hpencil).2
    exact mul_ne_zero (mul_ne_zero hTs hω) hφ hzero
  have hd₂₃ : d₂ ≠ d₃ := by
    intro heq
    have hdiff : d₃ - d₂ = 0 := sub_eq_zero.mpr heq.symm
    have hstate : (eulerStateMat Ts ωHalf Δω - eulerStateMat Ts ωHalf 0) *ᵥ xStar = 0 := by
      have hid : (eulerStateMat Ts ωHalf Δω - eulerStateMat Ts ωHalf 0) *ᵥ xStar = d₃ - d₂ := by
        rw [Matrix.sub_mulVec]
        dsimp only [d₂, d₃]
        abel
      rwa [hdiff] at hid
    have hpencil : iqPencil 0 (Ts * Δω) *ᵥ xStar = iqPencil 0 0 *ᵥ xStar := by
      rw [eulerStateMat_eq_iqPencil, eulerStateMat_eq_iqPencil, iqPencil_sub] at hstate
      have hsub1 : (1 - Ts * ωHalf) - (1 - Ts * ωHalf) = 0 := sub_self _
      have hsub2 : Ts * Δω - Ts * 0 = Ts * Δω := by ring
      rw [hsub1, hsub2] at hstate
      rw [hstate, iqPencil_zero_right, zero_smul, Matrix.zero_mulVec]
    have hzero := ((iqPencil_eq_iff_of_mulVec_ne_zero hxStar).mp hpencil).2
    exact mul_ne_zero hTs hΔω hzero
  have h12 : (φFwd, (0 : ℝ), d₁) ≠ ((0 : ℝ), Δω, d₂) := by
    intro h; exact hφ (congr_arg Prod.fst h)
  have h13 : (φFwd, (0 : ℝ), d₁) ≠ ((0 : ℝ), (0 : ℝ), d₃) := by
    intro h; exact hφ (congr_arg Prod.fst h)
  have h23 : ((0 : ℝ), Δω, d₂) ≠ ((0 : ℝ), (0 : ℝ), d₃) := by
    intro h; exact hΔω (congr_arg (fun p ↦ p.2.1) h)
  refine ⟨d₁, d₂, d₃, h12, h13, h23, hd₁₃, hd₂₃, ?_, ?_⟩
  · intro k
    exact ⟨discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k,
      discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k,
      discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k⟩
  · intro k
    have hx₁ :
        discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf φFwd) (fun _ ↦ d₁) xStar (fun _ ↦ uConst) k =
        xStar :=
      discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k
    have hx₂ :
        discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf Δω)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₂) xStar (fun _ ↦ uConst) k =
        xStar :=
      discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k
    have hx₃ :
        discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar (fun _ ↦ uConst) k =
        xStar :=
      discreteBasebandTrajectory_const_equilibrium _ _ xStar uConst k
    rw [hx₁, hx₂, hx₃]
    exact ⟨rfl, rfl, rfl⟩

private lemma falseLocalizationProb_two_ge_half {K : ℕ} [NeZero K] {τ : ℝ}
    {θHat θ₀ θ₁ : Fin K → ℝ}
    (h : IsFalseLocalizationEvent τ θHat θ₀ ∨ IsFalseLocalizationEvent τ θHat θ₁) :
    (1 / 2 : ℝ) ≤ falseLocalizationProb τ ![θHat, θHat] ![θ₀, θ₁] := by
  rw [falseLocalizationProb_def]
  let S : Set (Fin 2) :=
    {m : Fin 2 | IsFalseLocalizationEvent τ (![θHat, θHat] m) (![θ₀, θ₁] m)}
  have hne : S.Nonempty := by
    rcases h with h0 | h1
    · exact ⟨0, by simpa [S] using h0⟩
    · exact ⟨1, by simpa [S] using h1⟩
  have hcast : (1 : ℝ) ≤ (S.ncard : ℝ) := Nat.one_le_cast.mpr hne.ncard_pos
  change (1 / 2 : ℝ) ≤ (S.ncard : ℝ) / ((2 : ℕ) : ℝ)
  rw [Nat.cast_ofNat]
  linarith

/-- **Unavoidable false localization for single-pickup estimators**: any estimator observing solely
the commanded drive `u` and pickup output `y` receives identical observations across the three
aliased channels of `exists_aliased_fault_channels_single_pickup`, and therefore
necessarily triggers `IsFalseLocalizationEvent` (and `1 / 2 ≤ falseLocalizationProb`) on
at least one of the aliased forward-drift vs nominal-drive or detuned vs on-resonance configurations
for every threshold `τ < |φFwd| / 2` (respectively `τ < |Δω| / 2`). -/
theorem singlePickupEstimator_falseLocalization_of_aliased
    {Ts ωHalf φFwd Δω τFwd τDet : ℝ} (hTs : Ts ≠ 0) (hω : ωHalf ≠ 0)
    (hφ : φFwd ≠ 0) (hΔω : Δω ≠ 0) {xStar uConst : Fin 2 → ℝ} (hxStar : xStar ≠ 0)
    (huConst : uConst ≠ 0) {K : ℕ} [NeZero K]
    (estFwd estDet : (ℕ → Fin 2 → ℝ) → (ℕ → Fin 2 → ℝ) → Fin K → ℝ)
    (hτFwd : τFwd < |φFwd| / 2) (hτDet : τDet < |Δω| / 2) :
    ∃ d₁ d₂ d₃ : Fin 2 → ℝ,
      d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
      let y₁ := fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf φFwd) (fun _ ↦ d₁) xStar (fun _ ↦ uConst) k) 0
      let y₂ := fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf Δω)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₂) xStar (fun _ ↦ uConst) k) 0
      let y₃ := fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar (fun _ ↦ uConst) k) 0
      (y₁ = y₃ ∧ y₂ = y₃) ∧
      (IsFalseLocalizationEvent τFwd (estFwd (fun _ ↦ uConst) y₁) (fun _ ↦ φFwd) ∨
        IsFalseLocalizationEvent τFwd (estFwd (fun _ ↦ uConst) y₃) (fun _ ↦ 0)) ∧
      (IsFalseLocalizationEvent τDet (estDet (fun _ ↦ uConst) y₂) (fun _ ↦ Δω) ∨
        IsFalseLocalizationEvent τDet (estDet (fun _ ↦ uConst) y₃) (fun _ ↦ 0)) ∧
      (1 / 2 : ℝ) ≤ falseLocalizationProb τFwd
        ![estFwd (fun _ ↦ uConst) y₁, estFwd (fun _ ↦ uConst) y₃]
        ![fun _ ↦ φFwd, fun _ ↦ 0] ∧
      (1 / 2 : ℝ) ≤ falseLocalizationProb τDet
        ![estDet (fun _ ↦ uConst) y₂, estDet (fun _ ↦ uConst) y₃]
        ![fun _ ↦ Δω, fun _ ↦ 0] := by
  obtain ⟨d₁, d₂, d₃, _, _, _, hd₁₃, hd₂₃, _, hy⟩ :=
    exists_aliased_fault_channels_single_pickup hTs hω hφ hΔω hxStar huConst
  have hy13 :
      (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf φFwd) (fun _ ↦ d₁) xStar
          (fun _ ↦ uConst) k) 0) =
      (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
          (fun _ ↦ uConst) k) 0) :=
    funext fun k ↦ (hy k).1.trans (hy k).2.2.symm
  have hy23 :
      (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf Δω)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₂) xStar
          (fun _ ↦ uConst) k) 0) =
      (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
        (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
          (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
          (fun _ ↦ uConst) k) 0) :=
    funext fun k ↦ (hy k).2.1.trans (hy k).2.2.symm
  have hfwd :
      IsFalseLocalizationEvent τFwd (estFwd (fun _ ↦ uConst)
        (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
          (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
            (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
            (fun _ ↦ uConst) k) 0)) (fun _ ↦ φFwd) ∨
      IsFalseLocalizationEvent τFwd (estFwd (fun _ ↦ uConst)
        (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
          (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
            (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
            (fun _ ↦ uConst) k) 0)) (fun _ ↦ 0) := by
    set θHat := estFwd (fun _ ↦ uConst) _
    have htri := timeAvgAbsError_triangle (K := K) (fun _ ↦ φFwd) θHat (fun _ ↦ 0)
    rw [timeAvgAbsError_const, sub_zero, timeAvgAbsError_symm (fun _ ↦ φFwd) θHat] at htri
    by_contra! hnot
    simp only [isFalseLocalizationEvent_iff, not_lt] at hnot
    linarith
  have hdet :
      IsFalseLocalizationEvent τDet (estDet (fun _ ↦ uConst)
        (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
          (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
            (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
            (fun _ ↦ uConst) k) 0)) (fun _ ↦ Δω) ∨
      IsFalseLocalizationEvent τDet (estDet (fun _ ↦ uConst)
        (fun k ↦ discreteBasebandOutput (cavityMeasMat 0)
          (discreteBasebandTrajectory (fun _ ↦ eulerStateMat Ts ωHalf 0)
            (fun _ ↦ eulerControlMat Ts ωHalf 0) (fun _ ↦ d₃) xStar
            (fun _ ↦ uConst) k) 0)) (fun _ ↦ 0) := by
    set θHat := estDet (fun _ ↦ uConst) _
    have htri := timeAvgAbsError_triangle (K := K) (fun _ ↦ Δω) θHat (fun _ ↦ 0)
    rw [timeAvgAbsError_const, sub_zero, timeAvgAbsError_symm (fun _ ↦ Δω) θHat] at htri
    by_contra! hnot
    simp only [isFalseLocalizationEvent_iff, not_lt] at hnot
    linarith
  refine ⟨d₁, d₂, d₃, hd₁₃, hd₂₃, ⟨hy13, hy23⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [hy13] using hfwd
  · simpa only [hy23] using hdet
  · simpa only [hy13] using falseLocalizationProb_two_ge_half hfwd
  · simpa only [hy23] using falseLocalizationProb_two_ge_half hdet

/-! ### 4. LANSCE 805 MHz joint observer and fault-awareness benchmark -/

/-- **LANSCE 805 MHz joint observer and fault-awareness benchmark**: on the exact Table I–II LANSCE
system and observer parameters (`lansceSamplingPeriod`, `lansceLoadedQ`, `lansceNominalOmega0`,
`lansceHalfBandwidth`, `lansceAlphaX`, `lansceProposedAlphaD`, `lansceStandardAlphaD`,
`lansceAlphaOmega`, `lanscePortCoupling`) with `u = ![1, 0]`, `xStar = ![1, 0]`, detuning
`Δω = 1000` rad/s, forward drift `φFwd = 0.02` rad, and receiver drift `φRec = -0.015` rad:
1. `lansceHalfBandwidth = loadedHalfBandwidth lansceNominalOmega0 lansceLoadedQ > 0`;
2. the discrete forward-Euler cavity matrix `eulerStateMat` at `Δω = 1000` is Schur stable;
3. both the proposed (`αd = 10⁻⁴`) and standard (`αd = 0.3`) on-resonance `4 × 4` ESO error
   matrices are Schur stable;
4. the three-channel steady-state map
   `multiChannelSteadyObs lanscePortCoupling lansceHalfBandwidth u` is globally injective on
   `ℝ × ℝ × ℝ`, and the repaired detuning observer converges globally from `0` to `Δω` under
   `uFwd = iqSmallAngleRot φFwd *ᵥ u`;
5. under receiver drift `φRec = -0.015`, the standard ESO equilibrium incurs nonzero phase error
   `0.015 ≠ 0` while the aligned ESO equilibrium achieves zero amplitude and phase errors. -/
theorem lansce805MHz_observer_fault_benchmark :
    let u : Fin 2 → ℝ := ![1, 0]
    let xStar : Fin 2 → ℝ := ![1, 0]
    let Δω : ℝ := 1000
    let φFwd : ℝ := 0.02
    let φRec : ℝ := -0.015
    (lansceHalfBandwidth = loadedHalfBandwidth lansceNominalOmega0 lansceLoadedQ ∧
      0 < lansceHalfBandwidth) ∧
    (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth Δω).IsSchurStable ∧
    ((esoFullErrorMat (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0)
        lansceAlphaX lansceProposedAlphaD).IsSchurStable ∧
      (esoFullErrorMat (eulerStateMat lansceSamplingPeriod lansceHalfBandwidth 0)
        lansceAlphaX lansceStandardAlphaD).IsSchurStable) ∧
    Function.Injective (multiChannelSteadyObs lanscePortCoupling lansceHalfBandwidth u) ∧
    Tendsto
      (detuningTrajectory lanscePortCoupling lansceHalfBandwidth lansceAlphaOmega Δω
        (iqSmallAngleRot φFwd *ᵥ u) 0)
      atTop (𝓝 Δω) ∧
    ((∀ x y : Fin 2 → ℝ,
        y = iqExactRot φRec *ᵥ x → esoInnovation y xStar = 0 →
          amplitudeError x xStar = 0 ∧
          phaseError x xStar = (0.015 : ℝ) ∧ phaseError x xStar ≠ 0) ∧
      (esoInnovation xStar xStar = 0 ∧
        xStar = iqExactRot φRec *ᵥ (iqExactRot (-φRec) *ᵥ xStar)) ∧
      (∀ x y : Fin 2 → ℝ,
        y = discreteBasebandOutput (cavityMeasMat φRec) x 0 →
          alignedInnovationCtrl φRec y xStar = 0 →
            x = xStar ∧ amplitudeError x xStar = 0 ∧ phaseError x xStar = 0) ∧
      alignedInnovationCtrl φRec
        (discreteBasebandOutput (cavityMeasMat φRec) xStar 0) xStar = 0) := by
  dsimp only
  have hu_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have h00 := congr_fun h0 0
    simp at h00
  have hω_gt : (150000 : ℝ) < lansceHalfBandwidth := by
    rw [lansceHalfBandwidth_eq]
    linarith [Real.pi_gt_three]
  have hΔω_lt : |(1000 : ℝ)| < lansceHalfBandwidth := by
    rw [abs_of_pos (by norm_num)]
    linarith
  have hΔω₀_lt : |(0 : ℝ)| < lansceHalfBandwidth := by
    rw [abs_zero]
    exact lansceHalfBandwidth_pos
  have hFwd_ne : iqSmallAngleRot (0.02 : ℝ) *ᵥ ![1, 0] ≠ 0 :=
    mulVec_iqSmallAngleRot_ne_zero hu_ne
  have hFwd_dot :
      (iqSmallAngleRot (0.02 : ℝ) *ᵥ ![1, 0]) ⬝ᵥ (iqSmallAngleRot (0.02 : ℝ) *ᵥ ![1, 0]) ≤
        750 := by
    rw [iqSmallAngleRot_eq_iqPencil, dotProduct_iqPencil_mulVec]
    norm_num [dotProduct, Fin.sum_univ_two]
  refine ⟨⟨lansceHalfBandwidth_def, lansceHalfBandwidth_pos⟩,
    isSchurStable_eulerStateMat_lansce (by norm_num),
    ⟨isSchurStable_esoFullErrorMat_lansce_proposed,
      isSchurStable_esoFullErrorMat_lansce_standard⟩,
    multiChannelSteadyObs_injective lanscePortCoupling_pos.ne' lansceHalfBandwidth_pos.ne' hu_ne,
    detuningTrajectory_lansce_converges hFwd_ne hFwd_dot hΔω_lt hΔω₀_lt,
    ⟨?_, ?_, ?_, alignedInnovationCtrl_matched (-0.015) ![1, 0]⟩⟩
  · intro x y hy hr
    have hamp := standardEso_amplitudeError_eq_zero hy hr rfl
    have hxStar0 : (0 : ℝ) < (![1, 0] : Fin 2 → ℝ) 0 := by norm_num
    have hangle : planarAngle (![1, 0] : Fin 2 → ℝ) - (-0.015 : ℝ) ∈
        Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
      have hpa : planarAngle (![1, 0] : Fin 2 → ℝ) = 0 := by
        rw [planarAngle_def]
        norm_num
      rw [hpa]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      exact ⟨by linarith, by linarith⟩
    have hph := standardEso_phaseError_eq_neg_drift hy hr rfl hxStar0 hangle
    have hph_val : phaseError x ![1, 0] = 0.015 := by linarith
    exact ⟨hamp, hph_val, by rw [hph_val]; norm_num⟩
  · refine ⟨esoInnovation_apply _ _ ▸ sub_self _, ?_⟩
    rw [Matrix.mulVec_mulVec, ← iqExactRot_add, add_neg_cancel, iqExactRot_zero, Matrix.one_mulVec]
  · intro x y hy hr
    exact alignedEso_zero_amplitude_and_phase_error hy hr rfl rfl

end Papers.arxiv_2604_00340
