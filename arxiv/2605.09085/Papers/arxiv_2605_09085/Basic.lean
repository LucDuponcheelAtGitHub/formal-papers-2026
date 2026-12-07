module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Zeng, Yixuan Jiang, Pipi Hu,
   Zuoqiang Shi, "Constant-Target Energy Matching: A Unified Framework for Continuous and
   Discrete Density Estimation", arXiv:2605.09085 (v1), https://arxiv.org/abs/2605.09085v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constant-Target Energy Matching: Core Definitions and Modified-Ratio Identity

This module establishes the foundational definitions and pointwise identities for Constant-Target
Energy Matching (CTEM) on a general measurable state space `(Z, ν)` with density `ρ : Z → ℝ` and
scalar energy potential `f : Z → ℝ`.

## Main declarations

- `Papers.arxiv_2605_09085.modifiedDensityRatio`: the bounded modified density ratio
  `r_ρ(z, z') = (ρ z - ρ z') / (ρ z + ρ z')`.
- `Papers.arxiv_2605_09085.modelTransform`: the antisymmetric hyperbolic-tangent model transform
  `T_f(z, z') = Real.tanh ((f z - f z') / 2)`.
- `Papers.arxiv_2605_09085.bounded_modified_ratio_identity`: the identity
  `Real.tanh ((Real.log (ρ z) - Real.log (ρ z')) / 2) = modifiedDensityRatio ρ z z'` for
  `0 < ρ z` and `0 < ρ z'`.
- `Papers.arxiv_2605_09085.oracleIntegrand`, `Papers.arxiv_2605_09085.sampleIntegrand`,
  `Papers.arxiv_2605_09085.oracleObjective`, and `Papers.arxiv_2605_09085.sampleObjective`:
  the density-weighted matching objective `J_ω(f)` and constant-target objective `L_ω(f)`.

## Source correspondence

- `ctem.tex`, `sec:preliminaries` (`eq:rho-def`, `eq:energy-target`): reference measure `ν`,
  density `ρ`, and scalar energy potential `f`.
- `ctem.tex`, `sec:method` (`eq:modified-density-ratio`, `lem:identity`, `eq:bounded-identity`):
  bounded modified density ratio and hyperbolic-tangent log-ratio identity.
- `ctem.tex`, `subsec:objective` (`eq:oracle`, `eq:sample-only`) and `app:proofs`
  (`eq:appendix-expand`): oracle matching objective, sample-only constant-target objective, and
  pointwise quadratic expansion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_09085

open MeasureTheory

section Pointwise

variable {Z : Type*}

/-- The bounded modified density ratio `(ρ z - ρ z') / (ρ z + ρ z')` between two states. -/
noncomputable def modifiedDensityRatio (ρ : Z → ℝ) (z z' : Z) : ℝ :=
  (ρ z - ρ z') / (ρ z + ρ z')

lemma modifiedDensityRatio_def (ρ : Z → ℝ) :
    modifiedDensityRatio ρ = fun z z' ↦ (ρ z - ρ z') / (ρ z + ρ z') := by
  unfold modifiedDensityRatio; rfl

@[simp]
lemma modifiedDensityRatio_apply (ρ : Z → ℝ) (z z' : Z) :
    modifiedDensityRatio ρ z z' = (ρ z - ρ z') / (ρ z + ρ z') := by
  unfold modifiedDensityRatio; rfl

/-- Exchanging arguments negates `modifiedDensityRatio`. -/
theorem modifiedDensityRatio_swap (ρ : Z → ℝ) (z z' : Z) :
    modifiedDensityRatio ρ z' z = -modifiedDensityRatio ρ z z' := by
  simp only [modifiedDensityRatio_apply, add_comm (ρ z'), ← neg_sub (ρ z) (ρ z'), neg_div]

theorem modifiedDensityRatio_self (ρ : Z → ℝ) (z : Z) :
    modifiedDensityRatio ρ z z = 0 := by
  simp [modifiedDensityRatio_apply]

/-- For non-negative densities, the modified density ratio lies in `[-1, 1]`. -/
theorem abs_modifiedDensityRatio_le_one {ρ : Z → ℝ} {z z' : Z}
    (hz : 0 ≤ ρ z) (hz' : 0 ≤ ρ z') :
    |modifiedDensityRatio ρ z z'| ≤ 1 := by
  rw [modifiedDensityRatio_apply, abs_div, abs_of_nonneg (add_nonneg hz hz')]
  by_cases hsum : ρ z + ρ z' = 0
  · simp [hsum]
  · have hpos : 0 < ρ z + ρ z' := lt_of_le_of_ne (add_nonneg hz hz') (Ne.symm hsum)
    rw [div_le_one hpos, abs_le]
    constructor <;> linarith

/-- Multiplying `modifiedDensityRatio ρ z z'` by `ρ z + ρ z'` recovers `ρ z - ρ z'` for
non-negative densities (including when both vanish). -/
theorem modifiedDensityRatio_mul_sum {ρ : Z → ℝ} {z z' : Z}
    (hz : 0 ≤ ρ z) (hz' : 0 ≤ ρ z') :
    modifiedDensityRatio ρ z z' * (ρ z + ρ z') = ρ z - ρ z' := by
  rw [modifiedDensityRatio_apply]
  by_cases hsum : ρ z + ρ z' = 0
  · have hz0 : ρ z = 0 := by linarith
    have hz'0 : ρ z' = 0 := by linarith
    simp [hz0, hz'0]
  · exact div_mul_cancel₀ _ hsum

/-- Clearing denominators in `(modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z')` for non-negative
densities. -/
theorem modifiedDensityRatio_sq_mul_sum {ρ : Z → ℝ} {z z' : Z}
    (hz : 0 ≤ ρ z) (hz' : 0 ≤ ρ z') :
    (modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') =
      (ρ z - ρ z') ^ 2 / (ρ z + ρ z') := by
  rw [modifiedDensityRatio_apply, div_pow, sq (ρ z + ρ z'), div_mul_eq_div_div]
  by_cases hsum : ρ z + ρ z' = 0
  · have hz0 : ρ z = 0 := by linarith
    have hz'0 : ρ z' = 0 := by linarith
    simp [hz0, hz'0]
  · exact div_mul_cancel₀ _ hsum

/-- The antisymmetric hyperbolic-tangent model transform `Real.tanh ((f z - f z') / 2)`. -/
noncomputable def modelTransform (f : Z → ℝ) (z z' : Z) : ℝ :=
  Real.tanh ((f z - f z') / 2)

lemma modelTransform_def (f : Z → ℝ) :
    modelTransform f = fun z z' ↦ Real.tanh ((f z - f z') / 2) := by
  unfold modelTransform; rfl

@[simp]
lemma modelTransform_apply (f : Z → ℝ) (z z' : Z) :
    modelTransform f z z' = Real.tanh ((f z - f z') / 2) := by
  unfold modelTransform; rfl

/-- The model transform `modelTransform f` is antisymmetric in `(z, z')`. -/
theorem modelTransform_swap (f : Z → ℝ) (z z' : Z) :
    modelTransform f z' z = -modelTransform f z z' := by
  simp only [modelTransform_apply]
  have h : (f z' - f z) / 2 = -((f z - f z') / 2) := by ring
  rw [h, Real.tanh_neg]

/-- The square of `modelTransform f` is symmetric in `(z, z')`. -/
theorem modelTransform_sq_swap (f : Z → ℝ) (z z' : Z) :
    (modelTransform f z' z) ^ 2 = (modelTransform f z z') ^ 2 := by
  rw [modelTransform_swap, neg_sq]

theorem modelTransform_self (f : Z → ℝ) (z : Z) :
    modelTransform f z z = 0 := by
  simp [modelTransform_apply]

/-- The model transform takes values in `(-1, 1)` and satisfies `|modelTransform f z z'| ≤ 1`. -/
theorem abs_modelTransform_le_one (f : Z → ℝ) (z z' : Z) :
    |modelTransform f z z'| ≤ 1 := by
  rw [modelTransform_apply, abs_le]
  have h1 := Real.tanh_lt_one ((f z - f z') / 2)
  have h2 : -1 < Real.tanh ((f z - f z') / 2) := by
    have := Real.tanh_lt_one (-((f z - f z') / 2))
    rw [Real.tanh_neg] at this
    linarith
  exact ⟨h2.le, h1.le⟩

/-- Equality of model transforms characterizes equality of energy differences. -/
theorem modelTransform_eq_iff (f : Z → ℝ) (z₁ z₂ w₁ w₂ : Z) :
    modelTransform f z₁ z₂ = modelTransform f w₁ w₂ ↔ f z₁ - f z₂ = f w₁ - f w₂ := by
  simp only [modelTransform_apply]
  constructor
  · intro h
    have hdiv := Real.tanh_injective h
    linarith
  · intro h
    rw [h]

/-- **Bounded modified-ratio identity**: for strictly positive densities `ρ z, ρ z' > 0`,
`Real.tanh ((Real.log (ρ z) - Real.log (ρ z')) / 2) = (ρ z - ρ z') / (ρ z + ρ z')`. -/
theorem bounded_modified_ratio_identity (ρ : Z → ℝ) (z z' : Z)
    (hz : 0 < ρ z) (hz' : 0 < ρ z') :
    Real.tanh ((Real.log (ρ z) - Real.log (ρ z')) / 2) = modifiedDensityRatio ρ z z' := by
  set a := Real.log (ρ z) - Real.log (ρ z')
  have hexp : Real.exp a = ρ z / ρ z' := by
    simp only [a, Real.exp_sub, Real.exp_log hz, Real.exp_log hz']
  have htanh : Real.tanh (a / 2) = (Real.exp a - 1) / (Real.exp a + 1) := by
    rw [Real.tanh_eq]
    have hpos : Real.exp (-(a / 2)) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp (a / 2) / Real.exp (-(a / 2)) = Real.exp a := by
      rw [← Real.exp_sub]
      congr 1
      ring
    calc
      (Real.exp (a / 2) - Real.exp (-(a / 2))) / (Real.exp (a / 2) + Real.exp (-(a / 2)))
        = ((Real.exp (a / 2) - Real.exp (-(a / 2))) / Real.exp (-(a / 2))) /
            ((Real.exp (a / 2) + Real.exp (-(a / 2))) / Real.exp (-(a / 2))) := by
          rw [div_div_div_cancel_right₀ hpos]
      _ = (Real.exp a - 1) / (Real.exp a + 1) := by
          rw [sub_div, add_div, div_self hpos, h1]
  rw [htanh, hexp, modifiedDensityRatio_apply]
  have hz'ne : ρ z' ≠ 0 := hz'.ne'
  calc
    (ρ z / ρ z' - 1) / (ρ z / ρ z' + 1)
      = ((ρ z / ρ z' - 1) * ρ z') / ((ρ z / ρ z' + 1) * ρ z') := by
        rw [mul_div_mul_right _ _ hz'ne]
    _ = (ρ z - ρ z') / (ρ z + ρ z') := by
        rw [sub_mul, add_mul, div_mul_cancel₀ _ hz'ne, one_mul]

/-- The model transform applied to `Real.log ∘ ρ` equals `modifiedDensityRatio ρ` wherever
`ρ z, ρ z' > 0`. -/
theorem modelTransform_log_eq_modifiedDensityRatio (ρ : Z → ℝ) (z z' : Z)
    (hz : 0 < ρ z) (hz' : 0 < ρ z') :
    modelTransform (fun x ↦ Real.log (ρ x)) z z' = modifiedDensityRatio ρ z z' :=
  bounded_modified_ratio_identity ρ z z' hz hz'

/-- For strictly positive densities, matching `modelTransform f` to `modifiedDensityRatio ρ` at a
pair `(z, z')` is equivalent to `f z - Real.log (ρ z) = f z' - Real.log (ρ z')`. -/
theorem modelTransform_eq_modifiedDensityRatio_iff (ρ f : Z → ℝ) (z z' : Z)
    (hz : 0 < ρ z) (hz' : 0 < ρ z') :
    modelTransform f z z' = modifiedDensityRatio ρ z z' ↔
      f z - Real.log (ρ z) = f z' - Real.log (ρ z') := by
  rw [← bounded_modified_ratio_identity ρ z z' hz hz', modelTransform_apply]
  constructor
  · intro h
    have hdiv := Real.tanh_injective h
    linarith
  · intro h
    congr 1
    linarith

/-- Pointwise squared residual `(modelTransform f z z' - 1) ^ 2` with constant target `1`. -/
noncomputable def ctemPointwiseLoss (f : Z → ℝ) (z z' : Z) : ℝ :=
  (modelTransform f z z' - 1) ^ 2

lemma ctemPointwiseLoss_def (f : Z → ℝ) :
    ctemPointwiseLoss f = fun z z' ↦ (modelTransform f z z' - 1) ^ 2 := by
  unfold ctemPointwiseLoss; rfl

@[simp]
lemma ctemPointwiseLoss_apply (f : Z → ℝ) (z z' : Z) :
    ctemPointwiseLoss f z z' = (modelTransform f z z' - 1) ^ 2 := by
  unfold ctemPointwiseLoss; rfl

theorem ctemPointwiseLoss_nonneg (f : Z → ℝ) (z z' : Z) :
    0 ≤ ctemPointwiseLoss f z z' :=
  sq_nonneg _

theorem ctemPointwiseLoss_le_four (f : Z → ℝ) (z z' : Z) :
    ctemPointwiseLoss f z z' ≤ 4 := by
  rw [ctemPointwiseLoss_apply]
  have h := abs_modelTransform_le_one f z z'
  rw [abs_le] at h
  nlinarith

/-- Pointwise integrand of the density-weighted matching objective `J_ω(f)`. -/
noncomputable def oracleIntegrand (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) (z z' : Z) : ℝ :=
  (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') * ω z z'

lemma oracleIntegrand_def (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    oracleIntegrand ρ ω f = fun z z' ↦
      (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') * ω z z' := by
  unfold oracleIntegrand; rfl

@[simp]
lemma oracleIntegrand_apply (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) (z z' : Z) :
    oracleIntegrand ρ ω f z z' =
      (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') * ω z z' := by
  unfold oracleIntegrand; rfl

theorem oracleIntegrand_nonneg {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') (hω : 0 ≤ ω z z') :
    0 ≤ oracleIntegrand ρ ω f z z' := by
  rw [oracleIntegrand_apply]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg hρz hρz')) hω

/-- Characterization of when the pointwise oracle integrand vanishes at a pair with positive
density and positive comparison weight. -/
theorem oracleIntegrand_eq_zero_iff {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 < ρ z) (hρz' : 0 < ρ z') (hω : 0 < ω z z') :
    oracleIntegrand ρ ω f z z' = 0 ↔ f z - Real.log (ρ z) = f z' - Real.log (ρ z') := by
  rw [oracleIntegrand_apply, mul_eq_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  have hsum : ρ z + ρ z' ≠ 0 := (add_pos hρz hρz').ne'
  have hωne : ω z z' ≠ 0 := hω.ne'
  simp only [hsum, hωne, or_false]
  exact modelTransform_eq_modifiedDensityRatio_iff ρ f z z' hρz hρz'

/-- Pointwise integrand of the sample-only constant-target objective `L_ω(f)`. -/
noncomputable def sampleIntegrand (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) (z z' : Z) : ℝ :=
  ctemPointwiseLoss f z z' * ω z z' * ρ z

lemma sampleIntegrand_def (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    sampleIntegrand ρ ω f = fun z z' ↦ ctemPointwiseLoss f z z' * ω z z' * ρ z := by
  unfold sampleIntegrand; rfl

@[simp]
lemma sampleIntegrand_apply (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) (z z' : Z) :
    sampleIntegrand ρ ω f z z' = ctemPointwiseLoss f z z' * ω z z' * ρ z := by
  unfold sampleIntegrand; rfl

theorem sampleIntegrand_nonneg {ρ : Z → ℝ} {ω : Z → Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 ≤ ρ z) (hω : 0 ≤ ω z z') :
    0 ≤ sampleIntegrand ρ ω f z z' := by
  rw [sampleIntegrand_apply]
  exact mul_nonneg (mul_nonneg (ctemPointwiseLoss_nonneg f z z') hω) hρz

/-- Pointwise model-independent residue integrand `((ρ z - ρ z') ^ 2 / (ρ z + ρ z')) * ω z z'`. -/
noncomputable def constResidueIntegrand (ρ : Z → ℝ) (ω : Z → Z → ℝ) (z z' : Z) : ℝ :=
  ((ρ z - ρ z') ^ 2 / (ρ z + ρ z')) * ω z z'

lemma constResidueIntegrand_def (ρ : Z → ℝ) (ω : Z → Z → ℝ) :
    constResidueIntegrand ρ ω = fun z z' ↦ ((ρ z - ρ z') ^ 2 / (ρ z + ρ z')) * ω z z' := by
  unfold constResidueIntegrand; rfl

@[simp]
lemma constResidueIntegrand_apply (ρ : Z → ℝ) (ω : Z → Z → ℝ) (z z' : Z) :
    constResidueIntegrand ρ ω z z' = ((ρ z - ρ z') ^ 2 / (ρ z + ρ z')) * ω z z' := by
  unfold constResidueIntegrand; rfl

theorem constResidueIntegrand_nonneg {ρ : Z → ℝ} {ω : Z → Z → ℝ} {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') (hω : 0 ≤ ω z z') :
    0 ≤ constResidueIntegrand ρ ω z z' := by
  rw [constResidueIntegrand_apply]
  exact mul_nonneg (div_nonneg (sq_nonneg _) (add_nonneg hρz hρz')) hω

theorem constResidueIntegrand_le {ρ : Z → ℝ} {ω : Z → Z → ℝ} {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') (hω : 0 ≤ ω z z') :
    constResidueIntegrand ρ ω z z' ≤ (ρ z + ρ z') * ω z z' := by
  rw [constResidueIntegrand_apply]
  apply mul_le_mul_of_nonneg_right _ hω
  by_cases hsum : ρ z + ρ z' = 0
  · simp [hsum]
  · have hpos : 0 < ρ z + ρ z' := lt_of_le_of_ne (add_nonneg hρz hρz') (Ne.symm hsum)
    rw [div_le_iff₀ hpos]
    nlinarith

/-- Pointwise algebraic expansion of `oracleIntegrand` into quadratic, linear, and constant
parts in `modelTransform f`. -/
theorem oracleIntegrand_expand {ρ : Z → ℝ} (ω : Z → Z → ℝ) (f : Z → ℝ) {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') :
    oracleIntegrand ρ ω f z z' =
      (modelTransform f z z') ^ 2 * (ρ z + ρ z') * ω z z' -
        2 * modelTransform f z z' * (ρ z - ρ z') * ω z z' +
        constResidueIntegrand ρ ω z z' := by
  have h1 := modifiedDensityRatio_mul_sum hρz hρz'
  have h2 := modifiedDensityRatio_sq_mul_sum hρz hρz'
  simp only [oracleIntegrand_apply, constResidueIntegrand_apply]
  calc
    (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') * ω z z'
      = ((modelTransform f z z') ^ 2 * (ρ z + ρ z') -
          2 * modelTransform f z z' * (modifiedDensityRatio ρ z z' * (ρ z + ρ z')) +
          (modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z')) * ω z z' := by ring
    _ = ((modelTransform f z z') ^ 2 * (ρ z + ρ z') -
          2 * modelTransform f z z' * (ρ z - ρ z') +
          (ρ z - ρ z') ^ 2 / (ρ z + ρ z')) * ω z z' := by rw [h1, h2]
    _ = (modelTransform f z z') ^ 2 * (ρ z + ρ z') * ω z z' -
          2 * modelTransform f z z' * (ρ z - ρ z') * ω z z' +
          (ρ z - ρ z') ^ 2 / (ρ z + ρ z') * ω z z' := by ring

/-- Pointwise integrand of the oracle objective without an explicit density weight factor,
`(modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z')`, for integration against
a general comparison measure on `Z × Z`. -/
noncomputable def oracleIntegrandOn (ρ : Z → ℝ) (f : Z → ℝ) (z z' : Z) : ℝ :=
  (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z')

lemma oracleIntegrandOn_def (ρ : Z → ℝ) (f : Z → ℝ) :
    oracleIntegrandOn ρ f = fun z z' ↦
      (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') := by
  unfold oracleIntegrandOn; rfl

@[simp]
lemma oracleIntegrandOn_apply (ρ : Z → ℝ) (f : Z → ℝ) (z z' : Z) :
    oracleIntegrandOn ρ f z z' =
      (modelTransform f z z' - modifiedDensityRatio ρ z z') ^ 2 * (ρ z + ρ z') := by
  unfold oracleIntegrandOn; rfl

theorem oracleIntegrandOn_nonneg {ρ : Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') :
    0 ≤ oracleIntegrandOn ρ f z z' := by
  rw [oracleIntegrandOn_apply]
  exact mul_nonneg (sq_nonneg _) (add_nonneg hρz hρz')

theorem oracleIntegrandOn_eq_zero_iff {ρ : Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 < ρ z) (hρz' : 0 < ρ z') :
    oracleIntegrandOn ρ f z z' = 0 ↔ f z - Real.log (ρ z) = f z' - Real.log (ρ z') := by
  have hsum : 0 < ρ z + ρ z' := add_pos hρz hρz'
  rw [oracleIntegrandOn_apply, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, or_iff_left hsum.ne']
  exact modelTransform_eq_modifiedDensityRatio_iff ρ f z z' hρz hρz'

/-- Pointwise integrand `ctemPointwiseLoss f z z' * ρ z` for the sample-only objective against a
general comparison measure on `Z × Z`. -/
noncomputable def sampleIntegrandOn (ρ : Z → ℝ) (f : Z → ℝ) (z z' : Z) : ℝ :=
  ctemPointwiseLoss f z z' * ρ z

lemma sampleIntegrandOn_def (ρ : Z → ℝ) (f : Z → ℝ) :
    sampleIntegrandOn ρ f = fun z z' ↦ ctemPointwiseLoss f z z' * ρ z := by
  unfold sampleIntegrandOn; rfl

@[simp]
lemma sampleIntegrandOn_apply (ρ : Z → ℝ) (f : Z → ℝ) (z z' : Z) :
    sampleIntegrandOn ρ f z z' = ctemPointwiseLoss f z z' * ρ z := by
  unfold sampleIntegrandOn; rfl

/-- Pointwise residue integrand `(ρ z - ρ z') ^ 2 / (ρ z + ρ z')` for a general comparison
measure on `Z × Z`. -/
noncomputable def constResidueIntegrandOn (ρ : Z → ℝ) (z z' : Z) : ℝ :=
  (ρ z - ρ z') ^ 2 / (ρ z + ρ z')

lemma constResidueIntegrandOn_def (ρ : Z → ℝ) :
    constResidueIntegrandOn ρ = fun z z' ↦ (ρ z - ρ z') ^ 2 / (ρ z + ρ z') := by
  unfold constResidueIntegrandOn; rfl

@[simp]
lemma constResidueIntegrandOn_apply (ρ : Z → ℝ) (z z' : Z) :
    constResidueIntegrandOn ρ z z' = (ρ z - ρ z') ^ 2 / (ρ z + ρ z') := by
  unfold constResidueIntegrandOn; rfl

theorem constResidueIntegrandOn_nonneg {ρ : Z → ℝ} {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') :
    0 ≤ constResidueIntegrandOn ρ z z' := by
  rw [constResidueIntegrandOn_apply]
  exact div_nonneg (sq_nonneg _) (add_nonneg hρz hρz')

theorem constResidueIntegrandOn_le {ρ : Z → ℝ} {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') :
    constResidueIntegrandOn ρ z z' ≤ ρ z + ρ z' := by
  rw [constResidueIntegrandOn_apply]
  rcases eq_or_lt_of_le (add_nonneg hρz hρz') with h0 | hpos
  · simp [← h0]
  · rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hρz hρz']

theorem oracleIntegrandOn_expand {ρ : Z → ℝ} (f : Z → ℝ) {z z' : Z}
    (hρz : 0 ≤ ρ z) (hρz' : 0 ≤ ρ z') :
    oracleIntegrandOn ρ f z z' =
      (modelTransform f z z') ^ 2 * (ρ z + ρ z') -
        2 * modelTransform f z z' * (ρ z - ρ z') +
        constResidueIntegrandOn ρ z z' := by
  have h := oracleIntegrand_expand (fun _ _ ↦ (1 : ℝ)) f hρz hρz'
  simpa [oracleIntegrand_apply, oracleIntegrandOn_apply,
    constResidueIntegrand_apply, constResidueIntegrandOn_apply] using h

end Pointwise

section Objectives

variable {Z : Type*} [MeasurableSpace Z]

/-- The density-weighted oracle matching objective `J_ω(f)` integrated against `ν.prod ν`. -/
noncomputable def oracleObjective (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, oracleIntegrand ρ ω f p.1 p.2 ∂(ν.prod ν)

lemma oracleObjective_def (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    oracleObjective ν ρ ω f = ∫ p : Z × Z, oracleIntegrand ρ ω f p.1 p.2 ∂(ν.prod ν) := by
  unfold oracleObjective; rfl

/-- The sample-only constant-target energy matching objective `L_ω(f)` integrated against
`ν.prod ν`. -/
noncomputable def sampleObjective (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, sampleIntegrand ρ ω f p.1 p.2 ∂(ν.prod ν)

lemma sampleObjective_def (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) (f : Z → ℝ) :
    sampleObjective ν ρ ω f = ∫ p : Z × Z, sampleIntegrand ρ ω f p.1 p.2 ∂(ν.prod ν) := by
  unfold sampleObjective; rfl

/-- The model-independent constant `C_ρ = ∬ ((ρ z - ρ z')^2 / (ρ z + ρ z')) ω(z, z') dν dν`. -/
noncomputable def oracleConstResidue (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) : ℝ :=
  ∫ p : Z × Z, constResidueIntegrand ρ ω p.1 p.2 ∂(ν.prod ν)

lemma oracleConstResidue_def (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) :
    oracleConstResidue ν ρ ω = ∫ p : Z × Z, constResidueIntegrand ρ ω p.1 p.2 ∂(ν.prod ν) := by
  unfold oracleConstResidue; rfl

/-- The affine offset `C_ρ' = C_ρ - 2 ∬ ρ(z) ω(z, z') dν dν` relating `J_ω(f)` and `2 L_ω(f)`. -/
noncomputable def oracleObjectiveShift (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) : ℝ :=
  oracleConstResidue ν ρ ω - 2 * ∫ p : Z × Z, ρ p.1 * ω p.1 p.2 ∂(ν.prod ν)

lemma oracleObjectiveShift_def (ν : Measure Z) (ρ : Z → ℝ) (ω : Z → Z → ℝ) :
    oracleObjectiveShift ν ρ ω =
      oracleConstResidue ν ρ ω - 2 * ∫ p : Z × Z, ρ p.1 * ω p.1 p.2 ∂(ν.prod ν) := by
  unfold oracleObjectiveShift; rfl

/-- Density-weighted oracle objective `J_Ω(f)` integrated against a general comparison measure
`Ω : Measure (Z × Z)` (covering singular comparison kernels such as spherical shifts). -/
noncomputable def oracleObjectiveOn (Ω : Measure (Z × Z)) (ρ : Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, oracleIntegrandOn ρ f p.1 p.2 ∂Ω

lemma oracleObjectiveOn_def (Ω : Measure (Z × Z)) (ρ : Z → ℝ) (f : Z → ℝ) :
    oracleObjectiveOn Ω ρ f = ∫ p : Z × Z, oracleIntegrandOn ρ f p.1 p.2 ∂Ω := by
  unfold oracleObjectiveOn; rfl

/-- Sample-only constant-target objective `L_Ω(f)` integrated against a general comparison measure
`Ω : Measure (Z × Z)`. -/
noncomputable def sampleObjectiveOn (Ω : Measure (Z × Z)) (ρ : Z → ℝ) (f : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, sampleIntegrandOn ρ f p.1 p.2 ∂Ω

lemma sampleObjectiveOn_def (Ω : Measure (Z × Z)) (ρ : Z → ℝ) (f : Z → ℝ) :
    sampleObjectiveOn Ω ρ f = ∫ p : Z × Z, sampleIntegrandOn ρ f p.1 p.2 ∂Ω := by
  unfold sampleObjectiveOn; rfl

/-- Model-independent constant `C_{ρ,Ω}` for a general comparison measure `Ω`. -/
noncomputable def oracleConstResidueOn (Ω : Measure (Z × Z)) (ρ : Z → ℝ) : ℝ :=
  ∫ p : Z × Z, constResidueIntegrandOn ρ p.1 p.2 ∂Ω

lemma oracleConstResidueOn_def (Ω : Measure (Z × Z)) (ρ : Z → ℝ) :
    oracleConstResidueOn Ω ρ = ∫ p : Z × Z, constResidueIntegrandOn ρ p.1 p.2 ∂Ω := by
  unfold oracleConstResidueOn; rfl

/-- Affine offset `C'_{ρ,Ω} = C_{ρ,Ω} - 2 ∫ ρ(z) dΩ(z, z')` relating `oracleObjectiveOn` and
`2 * sampleObjectiveOn`. -/
noncomputable def oracleObjectiveShiftOn (Ω : Measure (Z × Z)) (ρ : Z → ℝ) : ℝ :=
  oracleConstResidueOn Ω ρ - 2 * ∫ p : Z × Z, ρ p.1 ∂Ω

lemma oracleObjectiveShiftOn_def (Ω : Measure (Z × Z)) (ρ : Z → ℝ) :
    oracleObjectiveShiftOn Ω ρ =
      oracleConstResidueOn Ω ρ - 2 * ∫ p : Z × Z, ρ p.1 ∂Ω := by
  unfold oracleObjectiveShiftOn; rfl

end Objectives

end Papers.arxiv_2605_09085
