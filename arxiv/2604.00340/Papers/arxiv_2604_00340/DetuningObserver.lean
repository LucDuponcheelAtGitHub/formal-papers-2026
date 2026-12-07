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

public import Papers.arxiv_2604_00340.BasebandModel

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cavity Detuning Observer, Reflected-Wave Sensitivity Calculus, and Gradient-Descent Convergence

Formalization of the input-coupler reflected-wave port model, steady-state cavity resolvent,
reflected-phasor estimation, squared-innovation gradient calculus, and discrete-time detuning
observer from Section III-C and Table II of Luke S. Baker et al., *Extended State Observer for
Localized Fault Awareness in RF Accelerating Structures*, `arXiv:2604.00340v3`:

1. **Linear coupler port model and steady-state cavity resolvent**: reflected-wave model
   `reflectedWaveModel`, normalized detuning resolvent matrix `detuningResolvMat`
   (`I - (Δω / ωHalf) J`), nonsingularity and closed-form inverse for `ωHalf ≠ 0`, steady-state
   equivalence `steadyState_cavityStateMat_iff`, reflected-phasor estimator `reflectedWaveEstimate`,
   steady-state port substitution `reflectedWaveEstimate_eq_reflectedWaveModel_of_steadyState`, and
   global detuning identifiability `reflectedWaveEstimate_inj_detuning`.
2. **Reflected innovation, squared-norm objective, and sensitivity calculus**: reflected innovation
   `reflectedInnovation`, squared Euclidean innovation norm `reflectedObjSq`, closed-form rational
   landscape `reflectedObjSq_reflectedWaveEstimate_eq`, exact derivatives
   `hasDerivAt_reflectedWaveEstimate` and `hasDerivAt_reflectedObjSq` at arbitrary detuning,
   on-resonance gradient formula `hasDerivAt_reflectedObjSq_zero` / `deriv_reflectedObjSq_zero` with
   positive sensitivity factor `2 * κ / ωHalf`, and exact orthogonal-projection identity
   `dotProduct_reflectedInnovation_iqRotJ_mulVec`.
3. **Printed vs repaired gradient-descent detuning observer and global sub-bandwidth convergence**:
   LANSCE Table II parameters `lansceAlphaOmega` and `lanscePortCoupling`, printed update
   `detuningUpdatePrinted` (Eq. (16)) with strict sub-bandwidth error expansion
   `detuningUpdatePrinted_strict_error_expansion` and concrete LANSCE counterexample
   `detuningUpdatePrinted_lansce_counterexample`, and repaired gradient-descent update
   `detuningUpdate` and trajectory `detuningTrajectory` with first-order descent
   `detuningUpdate_firstOrder_descent`, convex-combination sub-bandwidth invariance
   `abs_detuningUpdate_le_max`, strict contraction `abs_detuningUpdate_sub_lt`, and global
   geometric convergence `tendsto_detuningTrajectory` across the open cavity bandwidth
   `(-ωHalf, ωHalf)` (specialized to LANSCE parameters in `detuningTrajectory_lansce_converges`).

## Main declarations

- `reflectedWaveModel`, `detuningResolvMat`, `inv_detuningResolvMat`,
  `steadyState_cavityStateMat_iff`, `reflectedWaveEstimate`,
  `reflectedWaveEstimate_eq_reflectedWaveModel_of_steadyState`,
  `reflectedWaveEstimate_inj_detuning`.
- `reflectedInnovation`, `reflectedObjSq`, `reflectedObjSq_reflectedWaveEstimate_eq`,
  `hasDerivAt_reflectedWaveEstimate`, `hasDerivAt_reflectedObjSq`,
  `hasDerivAt_reflectedObjSq_zero`, `deriv_reflectedObjSq_zero`,
  `dotProduct_reflectedInnovation_iqRotJ_mulVec`.
- `lansceAlphaOmega`, `lanscePortCoupling`, `detuningUpdatePrinted`,
  `detuningUpdatePrinted_strict_error_expansion`, `detuningUpdatePrinted_lansce_counterexample`,
  `detuningUpdate`, `detuningTrajectory`, `detuningUpdate_firstOrder_descent`,
  `abs_detuningUpdate_sub_lt`, `tendsto_detuningTrajectory`, `detuningTrajectory_lansce_converges`.

## Source correspondence

- Section III-C (`IEEE.tex`, lines 478–504):
  - Input-coupler reflected-wave port relation and steady-state cavity substitution (Eq. (15),
    lines 482–493): `reflectedWaveModel`, `detuningResolvMat`, `steadyState_cavityStateMat_iff`,
    `reflectedWaveEstimate`, `reflectedWaveEstimate_eq_reflectedWaveModel_of_steadyState`,
    `reflectedWaveEstimate_inj_detuning`.
  - Reflected-wave innovation, squared-norm objective, first-order detuning gradient, and
    discrete-time detuning integrator (Eq. (16), lines 494–503): `reflectedInnovation`,
    `reflectedObjSq`, `hasDerivAt_reflectedWaveEstimate`, `hasDerivAt_reflectedObjSq`,
    `hasDerivAt_reflectedObjSq_zero`, `deriv_reflectedObjSq_zero`,
    `dotProduct_reflectedInnovation_iqRotJ_mulVec`, `detuningUpdatePrinted`, `detuningUpdate`,
    `detuningTrajectory`, `detuningUpdate_firstOrder_descent`, `abs_detuningUpdate_sub_lt`,
    `tendsto_detuningTrajectory`.
- Table II (`IEEE.tex`, lines 604–614):
  `lansceAlphaOmega`, `lanscePortCoupling`, `detuningUpdatePrinted_lansce_counterexample`,
  `detuningTrajectory_lansce_converges`.
-/

public section

open Filter PaperLib
open scoped Matrix Topology

namespace Papers.arxiv_2604_00340

/-! ### Planar Euclidean dot-product helpers -/

private lemma dotProduct_self_nonneg (v : Fin 2 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]

private lemma dotProduct_self_pos_of_ne_zero {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hv01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra! h0; apply hv; ext i; fin_cases i
    · exact h0.1
    · exact h0.2
  simp only [dotProduct, Fin.sum_univ_two]
  rcases hv01 with h0 | h1
  · nlinarith [mul_self_pos.mpr h0, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.mpr h1, mul_self_nonneg (v 0)]

private lemma dotProduct_self_eq_zero_iff {v : Fin 2 → ℝ} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hv
  exact (dotProduct_self_pos_of_ne_zero hv).ne' h0

private lemma dotProduct_iqPencil_mulVec_iqRotJ_mulVec (a b : ℝ) (u : Fin 2 → ℝ) :
    (iqPencil a b *ᵥ u) ⬝ᵥ (iqRotJ *ᵥ u) = b * (u ⬝ᵥ u) := by
  rw [iqPencil_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_iqRotJ_mulVec_self,
    dotProduct_iqRotJ_mulVec_iqRotJ, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]

/-! ### 1. Linear coupler port model, steady-state cavity resolvent, and reflected-wave estimate -/

/-- Linear input-coupler reflected-wave model `uFwd - κ • x` superposing direct reflection of the
incident forward wave `uFwd` and radiation from the stored cavity field `x` with port coupling
coefficient `κ`. -/
def reflectedWaveModel (κ : ℝ) (uFwd x : Fin 2 → ℝ) : Fin 2 → ℝ := uFwd - κ • x

/-- Definitional unfolding of `reflectedWaveModel`. -/
theorem reflectedWaveModel_def (κ : ℝ) (uFwd x : Fin 2 → ℝ) :
    reflectedWaveModel κ uFwd x = uFwd - κ • x := by rfl

/-- Coordinatewise evaluation of `reflectedWaveModel`. -/
@[simp, grind =]
theorem reflectedWaveModel_apply (κ : ℝ) (uFwd x : Fin 2 → ℝ) (i : Fin 2) :
    reflectedWaveModel κ uFwd x i = uFwd i - κ * x i := by rfl

/-- Normalized steady-state cavity detuning resolvent matrix `I - (Δω / ωHalf) J` mapping the
steady-state cavity baseband state `x` to the incident forward drive `uFwd`. -/
noncomputable def detuningResolvMat (ωHalf Δω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - (Δω / ωHalf) • iqRotJ

/-- Definitional unfolding of `detuningResolvMat`. -/
theorem detuningResolvMat_def (ωHalf Δω : ℝ) :
    detuningResolvMat ωHalf Δω = 1 - (Δω / ωHalf) • iqRotJ := by rfl

/-- Representation of `detuningResolvMat` as the small-angle rotation matrix
`iqSmallAngleRot (-(Δω / ωHalf))`. -/
theorem detuningResolvMat_eq_iqSmallAngleRot (ωHalf Δω : ℝ) :
    detuningResolvMat ωHalf Δω = iqSmallAngleRot (-(Δω / ωHalf)) := by
  rw [detuningResolvMat_def, iqSmallAngleRot_def, neg_smul, sub_eq_add_neg]

/-- On resonance (`Δω = 0`) and for nonzero half-bandwidth `ωHalf ≠ 0`, `detuningResolvMat ωHalf 0`
equals the identity matrix. -/
theorem detuningResolvMat_zero_detuning {ωHalf : ℝ} (_hω : ωHalf ≠ 0) :
    detuningResolvMat ωHalf 0 = 1 := by
  rw [detuningResolvMat_eq_iqSmallAngleRot, zero_div, neg_zero, iqSmallAngleRot_zero]

/-- Determinant `(detuningResolvMat ωHalf Δω).det = 1 + (Δω / ωHalf) ^ 2` for `ωHalf ≠ 0`. -/
theorem det_detuningResolvMat {ωHalf : ℝ} (_hω : ωHalf ≠ 0) (Δω : ℝ) :
    (detuningResolvMat ωHalf Δω).det = 1 + (Δω / ωHalf) ^ 2 := by
  rw [detuningResolvMat_eq_iqSmallAngleRot, det_iqSmallAngleRot, neg_sq]

/-- Nonsingularity of `detuningResolvMat ωHalf Δω` for `ωHalf ≠ 0` and any real `Δω`. -/
theorem isUnit_detuningResolvMat {ωHalf : ℝ} (_hω : ωHalf ≠ 0) (Δω : ℝ) :
    IsUnit (detuningResolvMat ωHalf Δω) := by
  rw [detuningResolvMat_eq_iqSmallAngleRot]
  exact isUnit_iqSmallAngleRot _

/-- Closed-form inverse `(detuningResolvMat ωHalf Δω)⁻¹ = (1 + (Δω / ωHalf) ^ 2)⁻¹ •
iqSmallAngleRot (Δω / ωHalf)` for `ωHalf ≠ 0`. -/
theorem inv_detuningResolvMat {ωHalf : ℝ} (_hω : ωHalf ≠ 0) (Δω : ℝ) :
    (detuningResolvMat ωHalf Δω)⁻¹ =
      (1 + (Δω / ωHalf) ^ 2)⁻¹ • iqSmallAngleRot (Δω / ωHalf) := by
  rw [detuningResolvMat_eq_iqSmallAngleRot, inv_iqSmallAngleRot, neg_sq, neg_neg]

private lemma cavityStateMat_eq_neg_smul_detuningResolvMat {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (Δω : ℝ) :
    cavityStateMat ωHalf Δω = -(ωHalf • detuningResolvMat ωHalf Δω) := by
  rw [cavityStateMat_def, detuningResolvMat_def, smul_sub, smul_smul, mul_div_cancel₀ Δω hω,
    neg_sub]

/-- **Steady-state cavity equilibrium characterization**: for nonzero loaded half-bandwidth
`ωHalf ≠ 0` and zero disturbance, a state `x` satisfies `cavityStateMat ωHalf Δω *ᵥ x +
ωHalf • uFwd = 0` if and only if `x = (detuningResolvMat ωHalf Δω)⁻¹ *ᵥ uFwd`. -/
theorem steadyState_cavityStateMat_iff {ωHalf : ℝ} (hω : ωHalf ≠ 0) (Δω : ℝ)
    (uFwd x : Fin 2 → ℝ) :
    cavityStateMat ωHalf Δω *ᵥ x + ωHalf • uFwd = 0 ↔
      x = (detuningResolvMat ωHalf Δω)⁻¹ *ᵥ uFwd := by
  rw [cavityStateMat_eq_neg_smul_detuningResolvMat hω, Matrix.neg_mulVec, Matrix.smul_mulVec]
  have hunit : IsUnit (detuningResolvMat ωHalf Δω).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_detuningResolvMat hω Δω)
  have hlin : -(ωHalf • (detuningResolvMat ωHalf Δω *ᵥ x)) + ωHalf • uFwd = 0 ↔
      detuningResolvMat ωHalf Δω *ᵥ x = uFwd := by
    rw [neg_add_eq_zero]
    exact ⟨fun h ↦ smul_right_injective (Fin 2 → ℝ) hω h, fun h ↦ by rw [h]⟩
  rw [hlin]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
  · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Steady-state reflected-wave phasor estimator `uFwd - κ • ((1 - (ΔωHat / ωHalf) • iqRotJ)⁻¹
*ᵥ uFwd)` at detuning estimate `ΔωHat`. -/
noncomputable def reflectedWaveEstimate (κ ωHalf ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) : Fin 2 → ℝ :=
  uFwd - κ • ((1 - (ΔωHat / ωHalf) • iqRotJ)⁻¹ *ᵥ uFwd)

/-- Definitional unfolding of `reflectedWaveEstimate`. -/
theorem reflectedWaveEstimate_def (κ ωHalf ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) :
    reflectedWaveEstimate κ ωHalf ΔωHat uFwd =
      uFwd - κ • ((1 - (ΔωHat / ωHalf) • iqRotJ)⁻¹ *ᵥ uFwd) := by rfl

/-- Representation of `reflectedWaveEstimate` via `reflectedWaveModel` and
`detuningResolvMat`. -/
theorem reflectedWaveEstimate_eq_detuningResolvMat (κ ωHalf ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) :
    reflectedWaveEstimate κ ωHalf ΔωHat uFwd =
      reflectedWaveModel κ uFwd ((detuningResolvMat ωHalf ΔωHat)⁻¹ *ᵥ uFwd) := by rfl

/-- Closed-form planar rotation-pencil representation of `reflectedWaveEstimate` for
`ωHalf ≠ 0`. -/
theorem reflectedWaveEstimate_eq_iqPencil {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ ΔωHat : ℝ)
    (uFwd : Fin 2 → ℝ) :
    reflectedWaveEstimate κ ωHalf ΔωHat uFwd =
      iqPencil
        (1 - κ * (1 + (ΔωHat / ωHalf) ^ 2)⁻¹)
        (-(κ * ((1 + (ΔωHat / ωHalf) ^ 2)⁻¹ * (ΔωHat / ωHalf)))) *ᵥ uFwd := by
  rw [reflectedWaveEstimate_eq_detuningResolvMat, reflectedWaveModel_def, inv_detuningResolvMat hω,
    iqSmallAngleRot_eq_iqPencil, smul_iqPencil, mul_one, ← Matrix.smul_mulVec, smul_iqPencil]
  conv_lhs =>
    arg 1
    rw [← Matrix.one_mulVec uFwd, ← iqPencil_one_zero]
  rw [← Matrix.sub_mulVec, iqPencil_sub, zero_sub]

/-- On resonance (`ΔωHat = 0`) and for `ωHalf ≠ 0`, the reflected-wave estimate reduces to
`(1 - κ) • uFwd`. -/
theorem reflectedWaveEstimate_zero_detuning {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ : ℝ)
    (uFwd : Fin 2 → ℝ) :
    reflectedWaveEstimate κ ωHalf 0 uFwd = (1 - κ) • uFwd := by
  rw [reflectedWaveEstimate_eq_iqPencil hω]
  simp [iqPencil_def, Matrix.smul_mulVec]

/-- **Steady-state port substitution**: if `x` is the disturbance-free steady-state cavity field
for detuning `Δω` and nonzero half-bandwidth `ωHalf ≠ 0`, the linear port output
`reflectedWaveModel κ uFwd x` coincides with `reflectedWaveEstimate κ ωHalf Δω uFwd`. -/
theorem reflectedWaveEstimate_eq_reflectedWaveModel_of_steadyState {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (κ Δω : ℝ) {uFwd x : Fin 2 → ℝ}
    (hx : cavityStateMat ωHalf Δω *ᵥ x + ωHalf • uFwd = 0) :
    reflectedWaveModel κ uFwd x = reflectedWaveEstimate κ ωHalf Δω uFwd := by
  rw [(steadyState_cavityStateMat_iff hω Δω uFwd x).mp hx,
    reflectedWaveEstimate_eq_detuningResolvMat]

/-- **Global detuning identifiability from the reflected-wave estimate**: for nonzero port coupling
`κ ≠ 0`, nonzero half-bandwidth `ωHalf ≠ 0`, and any nonzero forward drive `uFwd ≠ 0`, the map
`Δω ↦ reflectedWaveEstimate κ ωHalf Δω uFwd` is globally injective on all of `ℝ`. -/
theorem reflectedWaveEstimate_inj_detuning {κ ωHalf : ℝ} (hκ : κ ≠ 0) (hω : ωHalf ≠ 0)
    {uFwd : Fin 2 → ℝ} (hu : uFwd ≠ 0) {Δω₁ Δω₂ : ℝ} :
    reflectedWaveEstimate κ ωHalf Δω₁ uFwd = reflectedWaveEstimate κ ωHalf Δω₂ uFwd ↔
      Δω₁ = Δω₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rw [reflectedWaveEstimate_eq_iqPencil hω, reflectedWaveEstimate_eq_iqPencil hω,
    iqPencil_eq_iff_of_mulVec_ne_zero hu] at heq
  rcases heq with ⟨ha, hb⟩
  have hinv_eq : (1 + (Δω₁ / ωHalf) ^ 2)⁻¹ = (1 + (Δω₂ / ωHalf) ^ 2)⁻¹ :=
    mul_left_cancel₀ hκ (by linarith)
  have hmul_eq :
      (1 + (Δω₂ / ωHalf) ^ 2)⁻¹ * (Δω₁ / ωHalf) =
        (1 + (Δω₂ / ωHalf) ^ 2)⁻¹ * (Δω₂ / ωHalf) := by
    rw [hinv_eq] at hb
    exact mul_left_cancel₀ hκ (by linarith)
  have hinv_ne : (1 + (Δω₂ / ωHalf) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hdiv_eq : Δω₁ / ωHalf = Δω₂ / ωHalf := mul_left_cancel₀ hinv_ne hmul_eq
  exact (div_left_inj₀ hω).mp hdiv_eq

/-! ### 2. Reflected innovation, squared-norm objective, and sensitivity calculus -/

/-- Reflected-wave innovation `uRefl - uReflHat` comparing measured reflected phasor `uRefl`
against estimated reflected phasor `uReflHat`. -/
def reflectedInnovation (uRefl uReflHat : Fin 2 → ℝ) : Fin 2 → ℝ := uRefl - uReflHat

/-- Definitional unfolding of `reflectedInnovation`. -/
theorem reflectedInnovation_def (uRefl uReflHat : Fin 2 → ℝ) :
    reflectedInnovation uRefl uReflHat = uRefl - uReflHat := by rfl

/-- Coordinatewise evaluation of `reflectedInnovation`. -/
@[simp, grind =]
theorem reflectedInnovation_apply (uRefl uReflHat : Fin 2 → ℝ) (i : Fin 2) :
    reflectedInnovation uRefl uReflHat i = uRefl i - uReflHat i := by rfl

/-- Zero innovation when measured and estimated reflected phasors agree. -/
@[simp]
theorem reflectedInnovation_self (u : Fin 2 → ℝ) :
    reflectedInnovation u u = 0 := sub_self u

/-- Squared Euclidean norm `rRefl ⬝ᵥ rRefl` of the reflected innovation
`rRefl = uRefl - reflectedWaveEstimate κ ωHalf δ uFwd` as a function of candidate detuning `δ`. -/
noncomputable def reflectedObjSq (κ ωHalf : ℝ) (uRefl uFwd : Fin 2 → ℝ) (δ : ℝ) : ℝ :=
  reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf δ uFwd) ⬝ᵥ
    reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf δ uFwd)

/-- Definitional unfolding of `reflectedObjSq`. -/
theorem reflectedObjSq_def (κ ωHalf : ℝ) (uRefl uFwd : Fin 2 → ℝ) (δ : ℝ) :
    reflectedObjSq κ ωHalf uRefl uFwd δ =
      reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf δ uFwd) ⬝ᵥ
        reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf δ uFwd) := by rfl

/-- Nonnegativity of the squared reflected-innovation objective `reflectedObjSq`. -/
theorem reflectedObjSq_nonneg (κ ωHalf : ℝ) (uRefl uFwd : Fin 2 → ℝ) (δ : ℝ) :
    0 ≤ reflectedObjSq κ ωHalf uRefl uFwd δ :=
  dotProduct_self_nonneg _

/-- The squared reflected-innovation objective vanishes if and only if the reflected-wave estimate
matches the measured reflected wave `uRefl`. -/
theorem reflectedObjSq_eq_zero_iff {κ ωHalf : ℝ} {uRefl uFwd : Fin 2 → ℝ} {δ : ℝ} :
    reflectedObjSq κ ωHalf uRefl uFwd δ = 0 ↔
      reflectedWaveEstimate κ ωHalf δ uFwd = uRefl := by
  rw [reflectedObjSq_def, dotProduct_self_eq_zero_iff, reflectedInnovation_def, sub_eq_zero,
    eq_comm]

private lemma reflectedInnovation_reflectedWaveEstimate_eq_iqPencil {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (κ Δω ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) :
    reflectedInnovation
        (reflectedWaveEstimate κ ωHalf Δω uFwd)
        (reflectedWaveEstimate κ ωHalf ΔωHat uFwd) =
      iqPencil
        (κ * ((1 + (ΔωHat / ωHalf) ^ 2)⁻¹ - (1 + (Δω / ωHalf) ^ 2)⁻¹))
        (-κ * (((Δω / ωHalf - ΔωHat / ωHalf) * (1 - (Δω / ωHalf) * (ΔωHat / ωHalf))) /
          ((1 + (Δω / ωHalf) ^ 2) * (1 + (ΔωHat / ωHalf) ^ 2)))) *ᵥ uFwd := by
  set s := Δω / ωHalf
  set shat := ΔωHat / ωHalf
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have hshat : 1 + shat ^ 2 ≠ 0 := by positivity
  rw [reflectedInnovation_def, reflectedWaveEstimate_eq_iqPencil hω,
    reflectedWaveEstimate_eq_iqPencil hω, ← Matrix.sub_mulVec, iqPencil_sub]
  congr 2
  · ring
  · dsimp only [s, shat] at hs hshat ⊢
    field_simp
    ring

/-- **Exact closed-form rational landscape of `reflectedObjSq`**: for `ωHalf ≠ 0`, when the
reflected wave matches the steady-state model at true detuning `Δω`, the squared innovation norm at
candidate detuning `δ` equals `κ ^ 2 * ((s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2))) *
(uFwd ⬝ᵥ uFwd)` where `s = Δω / ωHalf` and `t = δ / ωHalf`. -/
theorem reflectedObjSq_reflectedWaveEstimate_eq {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (κ Δω δ : ℝ) (uFwd : Fin 2 → ℝ) :
    reflectedObjSq κ ωHalf (reflectedWaveEstimate κ ωHalf Δω uFwd) uFwd δ =
      κ ^ 2 * (((Δω / ωHalf - δ / ωHalf) ^ 2) /
        ((1 + (Δω / ωHalf) ^ 2) * (1 + (δ / ωHalf) ^ 2))) * (uFwd ⬝ᵥ uFwd) := by
  set s := Δω / ωHalf
  set t := δ / ωHalf
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  have ht : 1 + t ^ 2 ≠ 0 := by positivity
  rw [reflectedObjSq_def, reflectedInnovation_reflectedWaveEstimate_eq_iqPencil hω,
    dotProduct_iqPencil_mulVec]
  congr 1
  dsimp only [s, t] at hs ht ⊢
  field_simp
  ring

/-- For nonzero coupling `κ ≠ 0`, nonzero half-bandwidth `ωHalf ≠ 0`, and nonzero forward drive
`uFwd ≠ 0`, the true detuning `Δω` is the unique global zero of `reflectedObjSq`. -/
theorem reflectedObjSq_eq_zero_iff_detuning {κ ωHalf : ℝ} (hκ : κ ≠ 0) (hω : ωHalf ≠ 0)
    {uFwd : Fin 2 → ℝ} (hu : uFwd ≠ 0) {Δω δ : ℝ} :
    reflectedObjSq κ ωHalf (reflectedWaveEstimate κ ωHalf Δω uFwd) uFwd δ = 0 ↔ δ = Δω := by
  rw [reflectedObjSq_eq_zero_iff, reflectedWaveEstimate_inj_detuning hκ hω hu]

private lemma inv_detuningResolvMat_mul_iqRotJ_mul_inv_eq_iqPencil {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (δ : ℝ) :
    (detuningResolvMat ωHalf δ)⁻¹ * iqRotJ * (detuningResolvMat ωHalf δ)⁻¹ =
      ((1 + (δ / ωHalf) ^ 2)⁻¹ ^ 2) •
        iqPencil (-2 * (δ / ωHalf)) (1 - (δ / ωHalf) ^ 2) := by
  have hJ : iqRotJ = iqPencil 0 1 := by
    rw [iqPencil_def, zero_smul, one_smul, zero_add]
  rw [inv_detuningResolvMat hω, iqSmallAngleRot_eq_iqPencil, hJ, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, ← sq, iqPencil_mul_iqPencil, iqPencil_mul_iqPencil]
  congr 2 <;> ring

private lemma reflectedWaveEstimate_eq_unnormalized {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ s : ℝ)
    (uFwd : Fin 2 → ℝ) :
    reflectedWaveEstimate κ ωHalf s uFwd =
      iqPencil
        (1 - κ * ωHalf ^ 2 / (ωHalf ^ 2 + s ^ 2))
        (-(κ * ωHalf * s) / (ωHalf ^ 2 + s ^ 2)) *ᵥ uFwd := by
  have hden : ωHalf ^ 2 + s ^ 2 ≠ 0 := by
    have hω2 : 0 < ωHalf ^ 2 := sq_pos_of_ne_zero hω
    positivity
  rw [reflectedWaveEstimate_eq_iqPencil hω]
  congr 2 <;> field_simp

/-- **Exact detuning derivative of `reflectedWaveEstimate`**: for `ωHalf ≠ 0` and any `δ : ℝ`,
differentiating `s ↦ reflectedWaveEstimate κ ωHalf s uFwd` at `δ` yields
`-(κ / ωHalf) • (((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ * (detuningResolvMat ωHalf δ)⁻¹)
*ᵥ uFwd)`. -/
theorem hasDerivAt_reflectedWaveEstimate {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ : ℝ)
    (uFwd : Fin 2 → ℝ) (δ : ℝ) :
    HasDerivAt (fun s ↦ reflectedWaveEstimate κ ωHalf s uFwd)
      (-(κ / ωHalf) •
        (((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ *
          (detuningResolvMat ωHalf δ)⁻¹) *ᵥ uFwd)) δ := by
  have hden : ωHalf ^ 2 + δ ^ 2 ≠ 0 := by
    have hω2 : 0 < ωHalf ^ 2 := sq_pos_of_ne_zero hω
    positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ ωHalf ^ 2 + s ^ 2) (2 * δ) δ := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * δ) δ := by
      convert (hasDerivAt_id δ).fun_mul (hasDerivAt_id δ) using 1
      · ext s; exact sq s
      · simp only [id]; ring
    simpa only [zero_add] using (hasDerivAt_const δ (ωHalf ^ 2)).fun_add hpow
  have ha : HasDerivAt (fun s : ℝ ↦ 1 - κ * ωHalf ^ 2 / (ωHalf ^ 2 + s ^ 2))
      (2 * κ * ωHalf ^ 2 * δ / (ωHalf ^ 2 + δ ^ 2) ^ 2) δ := by
    convert (hasDerivAt_const δ (1 : ℝ)).fun_sub
      ((hasDerivAt_const δ (κ * ωHalf ^ 2)).div hsq hden) using 1
    field_simp; ring
  have hb : HasDerivAt (fun s : ℝ ↦ -(κ * ωHalf * s) / (ωHalf ^ 2 + s ^ 2))
      (-(κ * ωHalf * (ωHalf ^ 2 - δ ^ 2)) / (ωHalf ^ 2 + δ ^ 2) ^ 2) δ := by
    have hnum : HasDerivAt (fun s : ℝ ↦ -(κ * ωHalf * s)) (-(κ * ωHalf)) δ := by
      convert (hasDerivAt_id δ).const_mul (-(κ * ωHalf)) using 1
      · ext s; simp only [id]; ring
      · ring
    convert hnum.div hsq hden using 1
    field_simp; ring
  rw [hasDerivAt_pi]
  intro i
  have htarget_eq :
      (-(κ / ωHalf) •
        (((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ *
          (detuningResolvMat ωHalf δ)⁻¹) *ᵥ uFwd)) i =
        (iqPencil
          (2 * κ * ωHalf ^ 2 * δ / (ωHalf ^ 2 + δ ^ 2) ^ 2)
          (-(κ * ωHalf * (ωHalf ^ 2 - δ ^ 2)) / (ωHalf ^ 2 + δ ^ 2) ^ 2) *ᵥ uFwd) i := by
    rw [inv_detuningResolvMat_mul_iqRotJ_mul_inv_eq_iqPencil hω, ← Matrix.smul_mulVec, smul_smul,
      smul_iqPencil]
    have h1 : 1 + (δ / ωHalf) ^ 2 ≠ 0 := by positivity
    fin_cases i
    · change (iqPencil _ _ *ᵥ uFwd) 0 = (iqPencil _ _ *ᵥ uFwd) 0
      simp only [mulVec_iqPencil_zero]; field_simp
    · change (iqPencil _ _ *ᵥ uFwd) 1 = (iqPencil _ _ *ᵥ uFwd) 1
      simp only [mulVec_iqPencil_one]; field_simp
  rw [htarget_eq]
  have hfun_eq : (fun s ↦ reflectedWaveEstimate κ ωHalf s uFwd i) =
      fun s ↦ (iqPencil
        (1 - κ * ωHalf ^ 2 / (ωHalf ^ 2 + s ^ 2))
        (-(κ * ωHalf * s) / (ωHalf ^ 2 + s ^ 2)) *ᵥ uFwd) i := by
    ext s; rw [reflectedWaveEstimate_eq_unnormalized hω]
  rw [hfun_eq]
  fin_cases i
  · change HasDerivAt (fun s ↦ (iqPencil _ _ *ᵥ uFwd) 0) ((iqPencil _ _ *ᵥ uFwd) 0) δ
    simp only [mulVec_iqPencil_zero]
    exact (ha.mul_const (uFwd 0)).fun_sub (hb.mul_const (uFwd 1))
  · change HasDerivAt (fun s ↦ (iqPencil _ _ *ᵥ uFwd) 1) ((iqPencil _ _ *ᵥ uFwd) 1) δ
    simp only [mulVec_iqPencil_one]
    exact (ha.mul_const (uFwd 1)).fun_add (hb.mul_const (uFwd 0))

/-- **Exact detuning derivative of `reflectedObjSq`**: for `ωHalf ≠ 0` and any `δ : ℝ`, the
derivative of `reflectedObjSq κ ωHalf uRefl uFwd` at `δ` equals `(2 * κ / ωHalf) * (rRefl(δ) ⬝ᵥ
(((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ * (detuningResolvMat ωHalf δ)⁻¹) *ᵥ uFwd))`. -/
theorem hasDerivAt_reflectedObjSq {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ : ℝ)
    (uRefl uFwd : Fin 2 → ℝ) (δ : ℝ) :
    HasDerivAt (reflectedObjSq κ ωHalf uRefl uFwd)
      ((2 * κ / ωHalf) *
        (reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf δ uFwd) ⬝ᵥ
          (((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ *
            (detuningResolvMat ωHalf δ)⁻¹) *ᵥ uFwd))) δ := by
  have hw := hasDerivAt_pi.mp (hasDerivAt_reflectedWaveEstimate hω κ uFwd δ)
  let r : ℝ → Fin 2 → ℝ := fun s ↦
    reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf s uFwd)
  let w : Fin 2 → ℝ :=
    ((detuningResolvMat ωHalf δ)⁻¹ * iqRotJ * (detuningResolvMat ωHalf δ)⁻¹) *ᵥ uFwd
  have hr : ∀ i : Fin 2, HasDerivAt (fun s ↦ r s i) ((κ / ωHalf) * w i) δ := fun i ↦ by
    have hsub := (hasDerivAt_const δ (uRefl i)).fun_sub (hw i)
    have hd : 0 - (-(κ / ωHalf) • w) i = (κ / ωHalf) * w i := by
      rw [Pi.smul_apply, smul_eq_mul]; ring
    rwa [hd] at hsub
  have hsum := ((hr 0).fun_mul (hr 0)).fun_add ((hr 1).fun_mul (hr 1))
  have hval :
      (κ / ωHalf * w 0 * r δ 0 + r δ 0 * (κ / ωHalf * w 0)) +
        (κ / ωHalf * w 1 * r δ 1 + r δ 1 * (κ / ωHalf * w 1)) =
        (2 * κ / ωHalf) * (r δ ⬝ᵥ w) := by
    simp only [dotProduct, Fin.sum_univ_two]; ring
  rw [hval] at hsum
  exact hsum.congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp [reflectedObjSq_def, r, dotProduct, Fin.sum_univ_two])

/-- **On-resonance / first-order gradient formula for `reflectedObjSq`**: at `δ = 0` for
`ωHalf ≠ 0`, `reflectedObjSq κ ωHalf uRefl uFwd` has derivative `(2 * κ / ωHalf) *
(reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd) ⬝ᵥ (iqRotJ *ᵥ uFwd))`, with a
positive prefactor `+2 * κ / ωHalf` when `0 < κ` and `0 < ωHalf`. -/
theorem hasDerivAt_reflectedObjSq_zero {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ : ℝ)
    (uRefl uFwd : Fin 2 → ℝ) :
    HasDerivAt (reflectedObjSq κ ωHalf uRefl uFwd)
      ((2 * κ / ωHalf) *
        (reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd) ⬝ᵥ
          (iqRotJ *ᵥ uFwd))) 0 := by
  simpa [detuningResolvMat_zero_detuning hω] using hasDerivAt_reflectedObjSq hω κ uRefl uFwd 0

/-- Evaluation of `deriv (reflectedObjSq κ ωHalf uRefl uFwd) 0` for `ωHalf ≠ 0`. -/
theorem deriv_reflectedObjSq_zero {ωHalf : ℝ} (hω : ωHalf ≠ 0) (κ : ℝ)
    (uRefl uFwd : Fin 2 → ℝ) :
    deriv (reflectedObjSq κ ωHalf uRefl uFwd) 0 =
      (2 * κ / ωHalf) *
        (reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd) ⬝ᵥ
          (iqRotJ *ᵥ uFwd)) :=
  (hasDerivAt_reflectedObjSq_zero hω κ uRefl uFwd).deriv

/-- **Closed-form orthogonal-projection identity for `(r^refl)' J u^fwd`**: for `ωHalf ≠ 0`,
projecting the steady-state reflected innovation between true detuning `Δω` and estimated detuning
`ΔωHat` onto `iqRotJ *ᵥ uFwd` isolates the skew component of the resolvent difference and yields
`-κ * (((s - shat) * (1 - s * shat)) / ((1 + s ^ 2) * (1 + shat ^ 2))) * (uFwd ⬝ᵥ uFwd)` where
`s = Δω / ωHalf` and `shat = ΔωHat / ωHalf`. -/
theorem dotProduct_reflectedInnovation_iqRotJ_mulVec {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (κ Δω ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) :
    let s := Δω / ωHalf
    let shat := ΔωHat / ωHalf
    reflectedInnovation
        (reflectedWaveEstimate κ ωHalf Δω uFwd)
        (reflectedWaveEstimate κ ωHalf ΔωHat uFwd) ⬝ᵥ (iqRotJ *ᵥ uFwd) =
      -κ * (((s - shat) * (1 - s * shat)) / ((1 + s ^ 2) * (1 + shat ^ 2))) *
        (uFwd ⬝ᵥ uFwd) := by
  dsimp only
  have hω2 : 0 < ωHalf ^ 2 := sq_pos_of_ne_zero hω
  have hden1 : ωHalf ^ 2 + Δω ^ 2 ≠ 0 := by positivity
  have hden2 : ωHalf ^ 2 + ΔωHat ^ 2 ≠ 0 := by positivity
  have hs1 : 1 + (Δω / ωHalf) ^ 2 ≠ 0 := by positivity
  have hs2 : 1 + (ΔωHat / ωHalf) ^ 2 ≠ 0 := by positivity
  rw [reflectedInnovation_def, reflectedWaveEstimate_eq_unnormalized hω,
    reflectedWaveEstimate_eq_unnormalized hω, ← Matrix.sub_mulVec, iqPencil_sub,
    dotProduct_iqPencil_mulVec_iqRotJ_mulVec]
  congr 1; field_simp; ring

/-! ### 3. LANSCE Table II parameters, printed update discrepancy, and repaired observer -/

/-- Detuning observer adaptation gain `α_ω = 1.0` from Table II for the LANSCE 805 MHz observer. -/
noncomputable def lansceAlphaOmega : ℝ := 1.0

/-- Definitional unfolding of `lansceAlphaOmega`. -/
theorem lansceAlphaOmega_def : lansceAlphaOmega = 1.0 := by rfl

/-- Strict positivity of `lansceAlphaOmega`. -/
theorem lansceAlphaOmega_pos : 0 < lansceAlphaOmega := by rw [lansceAlphaOmega_def]; norm_num

private lemma lansceAlphaOmega_eq_one : lansceAlphaOmega = 1 := by
  rw [lansceAlphaOmega_def]; norm_num

/-- Input-coupler reflected-wave coupling coefficient `κ = 200` from Table II for the LANSCE
805 MHz observer. -/
noncomputable def lanscePortCoupling : ℝ := 200

/-- Definitional unfolding of `lanscePortCoupling`. -/
theorem lanscePortCoupling_def : lanscePortCoupling = 200 := by rfl

/-- Strict positivity of `lanscePortCoupling`. -/
theorem lanscePortCoupling_pos : 0 < lanscePortCoupling := by rw [lanscePortCoupling_def]; norm_num

/-- Printed detuning update `ΔωHat + αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd))` with a `+` sign, which
steps in the positive gradient (ascent) direction of `reflectedObjSq` when `αω > 0`. -/
def detuningUpdatePrinted (αω ΔωHat : ℝ) (rRefl uFwd : Fin 2 → ℝ) : ℝ :=
  ΔωHat + αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd))

/-- Definitional unfolding of `detuningUpdatePrinted`. -/
theorem detuningUpdatePrinted_def (αω ΔωHat : ℝ) (rRefl uFwd : Fin 2 → ℝ) :
    detuningUpdatePrinted αω ΔωHat rRefl uFwd =
      ΔωHat + αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd)) := by rfl

private lemma one_sub_mul_div_pos_of_abs_lt {ωHalf Δω ΔωHat : ℝ} (hω : 0 < ωHalf)
    (hΔω : |Δω| < ωHalf) (hΔωHat : |ΔωHat| < ωHalf) :
    0 < (1 - (Δω / ωHalf) * (ΔωHat / ωHalf)) /
      ((1 + (Δω / ωHalf) ^ 2) * (1 + (ΔωHat / ωHalf) ^ 2)) := by
  have hs : |Δω / ωHalf| < 1 := by rw [abs_div, abs_of_pos hω]; exact (div_lt_one hω).mpr hΔω
  have hshat : |ΔωHat / ωHalf| < 1 := by
    rw [abs_div, abs_of_pos hω]; exact (div_lt_one hω).mpr hΔωHat
  have hprod_abs : |(Δω / ωHalf) * (ΔωHat / ωHalf)| < 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Δω / ωHalf), abs_nonneg (ΔωHat / ωHalf)]
  have hnum : 0 < 1 - (Δω / ωHalf) * (ΔωHat / ωHalf) := by
    linarith [le_abs_self ((Δω / ωHalf) * (ΔωHat / ωHalf))]
  exact div_pos hnum (by positivity)

private lemma one_sub_mul_div_le_one (s shat : ℝ) :
    (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [show 0 ≤ (s + shat / 2) ^ 2 + 3 / 4 * shat ^ 2 + (s * shat) ^ 2 by positivity]

/-- **Strict sub-bandwidth error expansion of `detuningUpdatePrinted`**: for any positive
half-bandwidth `0 < ωHalf`, positive coupling `0 < κ`, positive gain `0 < αω`, nonzero forward
drive `uFwd ≠ 0`, and distinct sub-bandwidth detunings `|Δω| < ωHalf`, `|ΔωHat| < ωHalf` with
`ΔωHat ≠ Δω`, the printed `+αω` update strictly increases the estimation error `|ΔωHat - Δω|`. -/
theorem detuningUpdatePrinted_strict_error_expansion
    {ωHalf κ αω Δω ΔωHat : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 < κ) (hα : 0 < αω) (hu : uFwd ≠ 0)
    (hΔω : |Δω| < ωHalf) (hΔωHat : |ΔωHat| < ωHalf) (hne : ΔωHat ≠ Δω) :
    |ΔωHat - Δω| <
      |detuningUpdatePrinted αω ΔωHat
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd - Δω| := by
  set s := Δω / ωHalf; set shat := ΔωHat / ωHalf
  have hu_pos : 0 < uFwd ⬝ᵥ uFwd := dotProduct_self_pos_of_ne_zero hu
  have hfrac_pos : 0 < (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) :=
    one_sub_mul_div_pos_of_abs_lt hω hΔω hΔωHat
  set γ := (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)))
  have hγ_pos : 0 < γ := mul_pos (by positivity) hfrac_pos
  have herr :
      detuningUpdatePrinted αω ΔωHat
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd - Δω =
        (1 + γ) * (ΔωHat - Δω) := by
    rw [detuningUpdatePrinted_def,
      dotProduct_reflectedInnovation_iqRotJ_mulVec hω.ne' κ Δω ΔωHat uFwd]
    dsimp only [γ, s, shat]; have hω_ne : ωHalf ≠ 0 := hω.ne'; field_simp; ring
  rw [herr, abs_mul, abs_of_pos (by linarith : 0 < 1 + γ)]
  nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

private lemma detuningUpdatePrinted_lansce_aux {uFwd : Fin 2 → ℝ} (hu_dot : uFwd ⬝ᵥ uFwd = 1) :
    let uRefl := reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 1000 uFwd
    let r₀ := reflectedInnovation uRefl
      (reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 0 uFwd)
    let δ₁ := detuningUpdatePrinted lansceAlphaOmega 0 r₀ uFwd
    δ₁ < 0 ∧
      |(0 : ℝ) - 1000| < |δ₁ - 1000| ∧
      0 < deriv (reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd) 0 *
        (δ₁ - 0) ∧
      reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd 0 <
        reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd δ₁ := by
  dsimp only
  set uRefl := reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 1000 uFwd
  set r₀ := reflectedInnovation uRefl
    (reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 0 uFwd)
  set δ₁ := detuningUpdatePrinted lansceAlphaOmega 0 r₀ uFwd
  have hω_pos : 0 < lansceHalfBandwidth := lansceHalfBandwidth_pos
  have h1000 : (0 : ℝ) < 1000 := by norm_num
  have hω_gt : (150000 : ℝ) < lansceHalfBandwidth := by
    rw [lansceHalfBandwidth_eq]; linarith [Real.pi_gt_three]
  set s := (1000 : ℝ) / lansceHalfBandwidth
  have hs_pos : 0 < s := div_pos h1000 hω_pos
  have hs_lt_one : s < 1 := (div_lt_one hω_pos).mpr (by linarith)
  have hs_den : 0 < 1 + s ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg s)
  have hr_dot : r₀ ⬝ᵥ (iqRotJ *ᵥ uFwd) = -lanscePortCoupling * (s / (1 + s ^ 2)) := by
    have hproj := dotProduct_reflectedInnovation_iqRotJ_mulVec hω_pos.ne'
      lanscePortCoupling 1000 0 uFwd
    dsimp only [r₀, uRefl] at hproj ⊢
    rw [hproj, hu_dot]
    simp only [zero_div, sub_zero, mul_zero, zero_pow two_ne_zero, add_zero, mul_one]
    rfl
  have hr_neg : r₀ ⬝ᵥ (iqRotJ *ᵥ uFwd) < 0 := by
    rw [hr_dot, lanscePortCoupling_def]; linarith [div_pos hs_pos hs_den]
  have hδ₁_eq : δ₁ = r₀ ⬝ᵥ (iqRotJ *ᵥ uFwd) := by
    dsimp only [δ₁]; rw [detuningUpdatePrinted_def, lansceAlphaOmega_eq_one]; ring
  have hδ₁_neg : δ₁ < 0 := by linarith
  have herr_lt : |(0 : ℝ) - 1000| < |δ₁ - 1000| := by
    rw [abs_of_neg (sub_neg.mpr h1000), abs_of_neg (sub_neg.mpr (hδ₁_neg.trans h1000))]
    linarith
  have hascent :
      0 < deriv (reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd) 0 *
        (δ₁ - 0) := by
    rw [deriv_reflectedObjSq_zero hω_pos.ne', hδ₁_eq, sub_zero]
    have hpref : 0 < 2 * lanscePortCoupling / lansceHalfBandwidth :=
      div_pos (mul_pos two_pos lanscePortCoupling_pos) hω_pos
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpref hr_neg) hr_neg
  have hobj_lt :
      reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd 0 <
        reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd δ₁ := by
    dsimp only [uRefl]
    rw [reflectedObjSq_reflectedWaveEstimate_eq hω_pos.ne',
      reflectedObjSq_reflectedWaveEstimate_eq hω_pos.ne', hu_dot]
    simp only [zero_div, sub_zero, zero_pow two_ne_zero, add_zero, mul_one]
    set t₁ := δ₁ / lansceHalfBandwidth
    have ht₁_neg : t₁ < 0 := div_neg_of_neg_of_pos hδ₁_neg hω_pos
    have ht_den : 0 < 1 + t₁ ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t₁)
    refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos lanscePortCoupling_pos)
    change s ^ 2 / (1 + s ^ 2) < (s - t₁) ^ 2 / ((1 + s ^ 2) * (1 + t₁ ^ 2))
    rw [div_lt_div_iff₀ hs_den (mul_pos hs_den ht_den)]
    nlinarith [mul_pos (by nlinarith : 0 < 1 - s ^ 2) (sq_pos_of_neg ht₁_neg),
      mul_pos hs_den (by nlinarith : 0 < -2 * s * t₁)]
  exact ⟨hδ₁_neg, herr_lt, hascent, hobj_lt⟩

/-- **Concrete LANSCE Table I–II gradient-ascent witness for `detuningUpdatePrinted`**:
at the LANSCE 805 MHz parameters (`lansceHalfBandwidth`, `lanscePortCoupling`, `lansceAlphaOmega`),
forward drive `uFwd = ![1, 0]`, sub-bandwidth true detuning `Δω = 1000` rad/s, and initial estimate
`ΔωHat = 0`, one step `δ₁` of `detuningUpdatePrinted` simultaneously (1) moves to `δ₁ < 0`
opposite to `Δω = 1000 > 0`, (2) strictly increases the detuning error `|0 - 1000| < |δ₁ - 1000|`,
(3) satisfies `0 < deriv (reflectedObjSq ...) 0 * (δ₁ - 0)` (strict first-order gradient ascent),
and (4) strictly increases the squared innovation norm objective `reflectedObjSq ... 0 <
reflectedObjSq ... δ₁`. -/
theorem detuningUpdatePrinted_lansce_counterexample :
    let uFwd : Fin 2 → ℝ := ![1, 0]
    let uRefl := reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 1000 uFwd
    let r₀ := reflectedInnovation uRefl
      (reflectedWaveEstimate lanscePortCoupling lansceHalfBandwidth 0 uFwd)
    let δ₁ := detuningUpdatePrinted lansceAlphaOmega 0 r₀ uFwd
    δ₁ < 0 ∧
      |(0 : ℝ) - 1000| < |δ₁ - 1000| ∧
      0 < deriv (reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd) 0 *
        (δ₁ - 0) ∧
      reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd 0 <
        reflectedObjSq lanscePortCoupling lansceHalfBandwidth uRefl uFwd δ₁ :=
  detuningUpdatePrinted_lansce_aux (by simp [dotProduct, Fin.sum_univ_two])

/-- Repaired gradient-descent detuning observer update `ΔωHat - αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd))`
stepping in the negative first-order gradient direction of `reflectedObjSq`. -/
def detuningUpdate (αω ΔωHat : ℝ) (rRefl uFwd : Fin 2 → ℝ) : ℝ :=
  ΔωHat - αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd))

/-- Definitional unfolding of `detuningUpdate`. -/
theorem detuningUpdate_def (αω ΔωHat : ℝ) (rRefl uFwd : Fin 2 → ℝ) :
    detuningUpdate αω ΔωHat rRefl uFwd =
      ΔωHat - αω * (rRefl ⬝ᵥ (iqRotJ *ᵥ uFwd)) := by rfl

/-- Multi-step discrete-time trajectory of the repaired detuning observer rolled out from initial
detuning estimate `ΔωHat₀` under constant true detuning `Δω` and forward drive `uFwd`. -/
noncomputable def detuningTrajectory (κ ωHalf αω Δω : ℝ) (uFwd : Fin 2 → ℝ)
    (ΔωHat₀ : ℝ) : ℕ → ℝ :=
  Dynamics.stateRollout
    (fun _ δ _ ↦
      detuningUpdate αω δ
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf δ uFwd))
        uFwd)
    ΔωHat₀ (fun _ ↦ ())

/-- Definitional unfolding of `detuningTrajectory` via `PaperLib.Dynamics.stateRollout`. -/
theorem detuningTrajectory_def (κ ωHalf αω Δω : ℝ) (uFwd : Fin 2 → ℝ) (ΔωHat₀ : ℝ) :
    detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ =
      Dynamics.stateRollout
        (fun _ δ _ ↦
          detuningUpdate αω δ
            (reflectedInnovation
              (reflectedWaveEstimate κ ωHalf Δω uFwd)
              (reflectedWaveEstimate κ ωHalf δ uFwd))
            uFwd)
        ΔωHat₀ (fun _ ↦ ()) := by rfl

/-- Initial detuning estimate `detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ 0 = ΔωHat₀`. -/
@[simp, grind =]
theorem detuningTrajectory_zero (κ ωHalf αω Δω : ℝ) (uFwd : Fin 2 → ℝ) (ΔωHat₀ : ℝ) :
    detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ 0 = ΔωHat₀ := by rfl

/-- One-step recurrence of `detuningTrajectory`. -/
@[simp, grind =]
theorem detuningTrajectory_succ (κ ωHalf αω Δω : ℝ) (uFwd : Fin 2 → ℝ) (ΔωHat₀ : ℝ) (k : ℕ) :
    detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ (k + 1) =
      detuningUpdate αω (detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ k)
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf (detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ k) uFwd))
        uFwd := by rfl

/-- **Strict first-order gradient descent of `detuningUpdate`**: for `0 < ωHalf`,
`0 < κ`, `0 < αω`, and nonzero projected innovation `r₀ ⬝ᵥ (iqRotJ *ᵥ uFwd) ≠ 0` at `ΔωHat = 0`,
the repaired update increment has strictly negative directional derivative along
`reflectedObjSq`. -/
theorem detuningUpdate_firstOrder_descent {ωHalf κ αω : ℝ} {uRefl uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 < κ) (hα : 0 < αω)
    (hr : reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd) ⬝ᵥ
      (iqRotJ *ᵥ uFwd) ≠ 0) :
    (detuningUpdate αω 0
        (reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd)) uFwd - 0) *
      deriv (reflectedObjSq κ ωHalf uRefl uFwd) 0 < 0 := by
  rw [detuningUpdate_def, deriv_reflectedObjSq_zero hω.ne']
  set p := reflectedInnovation uRefl (reflectedWaveEstimate κ ωHalf 0 uFwd) ⬝ᵥ (iqRotJ *ᵥ uFwd)
  have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hr
  have hcoeff : 0 < 2 * αω * κ / ωHalf := by positivity
  have heq : (0 - αω * p - 0) * (2 * κ / ωHalf * p) = -(2 * αω * κ / ωHalf * p ^ 2) := by ring
  rw [heq]
  linarith [mul_pos hcoeff hp2]

private lemma detuningUpdate_sub_eq_one_sub_mul {ωHalf : ℝ} (hω : ωHalf ≠ 0)
    (κ αω Δω ΔωHat : ℝ) (uFwd : Fin 2 → ℝ) :
    detuningUpdate αω ΔωHat
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd - Δω =
      (1 - (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) *
        ((1 - (Δω / ωHalf) * (ΔωHat / ωHalf)) /
          ((1 + (Δω / ωHalf) ^ 2) * (1 + (ΔωHat / ωHalf) ^ 2)))) * (ΔωHat - Δω) := by
  rw [detuningUpdate_def, dotProduct_reflectedInnovation_iqRotJ_mulVec hω κ Δω ΔωHat uFwd]
  field_simp
  ring

/-- **Convex-combination sub-bandwidth invariance of `detuningUpdate`**: whenever
`0 < ωHalf`, `0 ≤ κ`, `0 ≤ αω`, `αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf`, `|Δω| < ωHalf`, and
`|ΔωHat| < ωHalf`, the updated detuning estimate is a convex combination of `ΔωHat` and `Δω` and
therefore satisfies `|detuningUpdate ...| ≤ max |ΔωHat| |Δω|`. -/
theorem abs_detuningUpdate_le_max {ωHalf κ αω Δω ΔωHat : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 ≤ κ) (hα : 0 ≤ αω)
    (hstep : αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf)
    (hΔω : |Δω| < ωHalf) (hΔωHat : |ΔωHat| < ωHalf) :
    |detuningUpdate αω ΔωHat
      (reflectedInnovation
        (reflectedWaveEstimate κ ωHalf Δω uFwd)
        (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd| ≤ max |ΔωHat| |Δω| := by
  set s := Δω / ωHalf
  set shat := ΔωHat / ωHalf
  set γ := (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) *
    ((1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)))
  have hu_nn : 0 ≤ uFwd ⬝ᵥ uFwd := dotProduct_self_nonneg uFwd
  have hfrac_pos : 0 < (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) :=
    one_sub_mul_div_pos_of_abs_lt hω hΔω hΔωHat
  have hγ_nn : 0 ≤ γ := mul_nonneg (div_nonneg (by positivity) hω.le) hfrac_pos.le
  have hgain_le : αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf ≤ 1 := (div_le_one hω).mpr hstep
  have hfrac_le : (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) ≤ 1 :=
    one_sub_mul_div_le_one s shat
  have hγ_le_one : γ ≤ 1 := by
    nlinarith [div_nonneg (mul_nonneg (mul_nonneg hα hκ) hu_nn) hω.le]
  have hconv :
      detuningUpdate αω ΔωHat
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd =
        (1 - γ) * ΔωHat + γ * Δω := by
    have hsub := detuningUpdate_sub_eq_one_sub_mul hω.ne' κ αω Δω ΔωHat uFwd
    linarith
  rw [hconv]
  calc
    |(1 - γ) * ΔωHat + γ * Δω|
        ≤ |(1 - γ) * ΔωHat| + |γ * Δω| := abs_add_le _ _
    _ = (1 - γ) * |ΔωHat| + γ * |Δω| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - γ), abs_of_nonneg hγ_nn]
    _ ≤ (1 - γ) * max |ΔωHat| |Δω| + γ * max |ΔωHat| |Δω| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hγ_nn)
    _ = max |ΔωHat| |Δω| := by ring

/-- Open sub-bandwidth invariance: under `αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf`, if `|Δω| < ωHalf` and
`|ΔωHat| < ωHalf`, then `|detuningUpdate ...| < ωHalf`. -/
theorem abs_detuningUpdate_lt {ωHalf κ αω Δω ΔωHat : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 ≤ κ) (hα : 0 ≤ αω)
    (hstep : αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf)
    (hΔω : |Δω| < ωHalf) (hΔωHat : |ΔωHat| < ωHalf) :
    |detuningUpdate αω ΔωHat
      (reflectedInnovation
        (reflectedWaveEstimate κ ωHalf Δω uFwd)
        (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd| < ωHalf :=
  (abs_detuningUpdate_le_max hω hκ hα hstep hΔω hΔωHat).trans_lt (max_lt hΔωHat hΔω)

/-- **Strict sub-bandwidth error contraction of `detuningUpdate`**: whenever `0 < ωHalf`,
`0 < κ`, `0 < αω`, `uFwd ≠ 0`, `αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf`, `|Δω| < ωHalf`,
`|ΔωHat| < ωHalf`, and `ΔωHat ≠ Δω`, the repaired gradient-descent update strictly reduces the
detuning estimation error `|ΔωHat - Δω|`. -/
theorem abs_detuningUpdate_sub_lt {ωHalf κ αω Δω ΔωHat : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 < κ) (hα : 0 < αω) (hu : uFwd ≠ 0)
    (hstep : αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf)
    (hΔω : |Δω| < ωHalf) (hΔωHat : |ΔωHat| < ωHalf) (hne : ΔωHat ≠ Δω) :
    |detuningUpdate αω ΔωHat
      (reflectedInnovation
        (reflectedWaveEstimate κ ωHalf Δω uFwd)
        (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd - Δω| < |ΔωHat - Δω| := by
  set s := Δω / ωHalf; set shat := ΔωHat / ωHalf
  set γ := (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)))
  have hu_pos : 0 < uFwd ⬝ᵥ uFwd := dotProduct_self_pos_of_ne_zero hu
  have hfrac_pos : 0 < (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) :=
    one_sub_mul_div_pos_of_abs_lt hω hΔω hΔωHat
  have hγ_pos : 0 < γ := mul_pos (div_pos (by positivity) hω) hfrac_pos
  have hgain_le : αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf ≤ 1 := (div_le_one hω).mpr hstep
  have hfrac_le : (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) ≤ 1 :=
    one_sub_mul_div_le_one s shat
  have hγ_le_one : γ ≤ 1 := by nlinarith [div_pos (mul_pos (mul_pos hα hκ) hu_pos) hω]
  rw [detuningUpdate_sub_eq_one_sub_mul hω.ne' κ αω Δω ΔωHat uFwd, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ 1 - γ)]
  nlinarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

private lemma abs_detuningUpdate_sub_le_contraction
    {ωHalf κ αω M Δω ΔωHat : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 < κ) (hα : 0 < αω) (hu : uFwd ≠ 0)
    (hstep : αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf)
    (hM_nn : 0 ≤ M) (hM_lt : M < ωHalf)
    (hΔω : |Δω| ≤ M) (hΔωHat : |ΔωHat| ≤ M) :
    let r := M / ωHalf
    let q := 1 - (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - r ^ 2) / (1 + r ^ 2) ^ 2)
    0 ≤ q ∧ q < 1 ∧
      |detuningUpdate αω ΔωHat
        (reflectedInnovation
          (reflectedWaveEstimate κ ωHalf Δω uFwd)
          (reflectedWaveEstimate κ ωHalf ΔωHat uFwd)) uFwd - Δω| ≤ q * |ΔωHat - Δω| := by
  intro r q
  set s := Δω / ωHalf
  set shat := ΔωHat / ωHalf
  have hr_nn : 0 ≤ r := div_nonneg hM_nn hω.le
  have hr_lt_one : r < 1 := (div_lt_one hω).mpr hM_lt
  have hs_le : |s| ≤ r := by
    rw [abs_div, abs_of_pos hω]; exact div_le_div_of_nonneg_right hΔω hω.le
  have hshat_le : |shat| ≤ r := by
    rw [abs_div, abs_of_pos hω]; exact div_le_div_of_nonneg_right hΔωHat hω.le
  have hs2_le : s ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have hshat2_le : shat ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg shat]
  have hprod_le : s * shat ≤ r ^ 2 :=
    (le_abs_self _).trans (by rw [abs_mul]; nlinarith [abs_nonneg s, abs_nonneg shat])
  have hnum_ge : 1 - r ^ 2 ≤ 1 - s * shat := by linarith
  have hnum_r_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hden_le : (1 + s ^ 2) * (1 + shat ^ 2) ≤ (1 + r ^ 2) ^ 2 := by
    rw [sq (1 + r ^ 2)]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hfrac_ge :
      (1 - r ^ 2) / (1 + r ^ 2) ^ 2 ≤ (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) := by
    refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
    exact (mul_le_mul_of_nonneg_left hden_le hnum_r_pos.le).trans
      (mul_le_mul_of_nonneg_right hnum_ge (by positivity))
  have hu_pos : 0 < uFwd ⬝ᵥ uFwd := dotProduct_self_pos_of_ne_zero hu
  have hgain_pos : 0 < αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf := div_pos (by positivity) hω
  have hgain_le : αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf ≤ 1 := (div_le_one hω).mpr hstep
  set γ := (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) *
    ((1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)))
  have hfrac_le_one : (1 - s * shat) / ((1 + s ^ 2) * (1 + shat ^ 2)) ≤ 1 :=
    one_sub_mul_div_le_one s shat
  have hγ_le_one : γ ≤ 1 := by
    nlinarith [lt_of_lt_of_le (div_pos hnum_r_pos (by positivity)) hfrac_ge]
  have hc_pos : 0 < (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - r ^ 2) / (1 + r ^ 2) ^ 2) :=
    mul_pos hgain_pos (div_pos hnum_r_pos (by positivity))
  have hc_le_γ : (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - r ^ 2) / (1 + r ^ 2) ^ 2) ≤ γ :=
    mul_le_mul_of_nonneg_left hfrac_ge hgain_pos.le
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq_lt_one : q < 1 := by dsimp only [q]; linarith
  refine ⟨hq_nn, hq_lt_one, ?_⟩
  rw [detuningUpdate_sub_eq_one_sub_mul hω.ne' κ αω Δω ΔωHat uFwd, abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ 1 - γ)]
  exact mul_le_mul_of_nonneg_right (by dsimp only [q]; linarith) (abs_nonneg _)

/-- **Global sub-bandwidth geometric convergence of `detuningTrajectory`**: for any
`0 < ωHalf`, `0 < κ`, `0 < αω`, nonzero forward drive `uFwd ≠ 0` satisfying step-size bound
`αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf`, and any true detuning `|Δω| < ωHalf` and initial estimate
`|ΔωHat₀| < ωHalf` inside the open cavity half-bandwidth, `detuningTrajectory` converges to `Δω`
as `k → ∞`. -/
theorem tendsto_detuningTrajectory {ωHalf κ αω Δω ΔωHat₀ : ℝ} {uFwd : Fin 2 → ℝ}
    (hω : 0 < ωHalf) (hκ : 0 < κ) (hα : 0 < αω) (hu : uFwd ≠ 0)
    (hstep : αω * κ * (uFwd ⬝ᵥ uFwd) ≤ ωHalf)
    (hΔω : |Δω| < ωHalf) (hΔωHat₀ : |ΔωHat₀| < ωHalf) :
    Tendsto (detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀) atTop (𝓝 Δω) := by
  set M := max |ΔωHat₀| |Δω|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hM_lt : M < ωHalf := max_lt hΔωHat₀ hΔω
  have hΔω_M : |Δω| ≤ M := le_max_right _ _
  have hinv : ∀ k : ℕ, |detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ k| ≤ M := fun k ↦ by
    induction k with
    | zero => rw [detuningTrajectory_zero]; exact le_max_left _ _
    | succ k ih =>
        rw [detuningTrajectory_succ]
        exact (abs_detuningUpdate_le_max hω hκ.le hα.le hstep hΔω (ih.trans_lt hM_lt)).trans
          (max_le ih hΔω_M)
  set r := M / ωHalf
  set q := 1 - (αω * κ * (uFwd ⬝ᵥ uFwd) / ωHalf) * ((1 - r ^ 2) / (1 + r ^ 2) ^ 2)
  obtain ⟨hq_nn, hq_lt_one, -⟩ :=
    abs_detuningUpdate_sub_le_contraction hω hκ hα hu hstep hM_nn hM_lt hΔω_M (le_max_left _ _)
  have hgeom : ∀ k : ℕ,
      |detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ k - Δω| ≤ q ^ k * |ΔωHat₀ - Δω| := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [detuningTrajectory_succ]
        have hstep_k :=
          (abs_detuningUpdate_sub_le_contraction hω hκ hα hu hstep hM_nn hM_lt hΔω_M (hinv k)).2.2
        exact hstep_k.trans
          ((mul_le_mul_of_nonneg_left ih hq_nn).trans_eq (by rw [pow_succ']; ring))
  have hpow_zero : Tendsto (fun k : ℕ ↦ q ^ k * |ΔωHat₀ - Δω|) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt_one).mul_const |ΔωHat₀ - Δω|
  have hsub_zero :
      Tendsto (fun k : ℕ ↦ detuningTrajectory κ ωHalf αω Δω uFwd ΔωHat₀ k - Δω) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hgeom k) hpow_zero
  simpa only [zero_add, sub_add_cancel] using hsub_zero.add_const Δω

/-- **Global sub-bandwidth convergence on LANSCE 805 MHz Table I–II parameters**: at
`lanscePortCoupling`, `lansceHalfBandwidth`, and `lansceAlphaOmega`, for any nonzero forward drive
`uFwd ≠ 0` with `uFwd ⬝ᵥ uFwd ≤ 750` (including normalized baseband drives `uFwd ⬝ᵥ uFwd ≤ 1`),
any `|Δω| < lansceHalfBandwidth`, and any `|ΔωHat₀| < lansceHalfBandwidth`, the repaired detuning
observer trajectory converges to `Δω`. -/
theorem detuningTrajectory_lansce_converges {Δω ΔωHat₀ : ℝ} {uFwd : Fin 2 → ℝ}
    (hu : uFwd ≠ 0) (hu_bound : uFwd ⬝ᵥ uFwd ≤ 750)
    (hΔω : |Δω| < lansceHalfBandwidth) (hΔωHat₀ : |ΔωHat₀| < lansceHalfBandwidth) :
    Tendsto
      (detuningTrajectory lanscePortCoupling lansceHalfBandwidth lansceAlphaOmega Δω uFwd ΔωHat₀)
      atTop (𝓝 Δω) := by
  refine tendsto_detuningTrajectory lansceHalfBandwidth_pos lanscePortCoupling_pos
    lansceAlphaOmega_pos hu ?_ hΔω hΔωHat₀
  rw [lansceAlphaOmega_def, lanscePortCoupling_def, lansceHalfBandwidth_eq]
  linarith [Real.pi_gt_three]

end Papers.arxiv_2604_00340
