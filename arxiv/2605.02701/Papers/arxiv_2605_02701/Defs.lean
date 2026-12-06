module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Nobile, Philipp Grohs, "Robust and
   Fast Training via Per-Sample Clipping", arXiv:2605.02701, https://arxiv.org/abs/2605.02701.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Standing Assumptions, Per-Sample Clipping Definitions, and Descent Lemmas

This module defines the standing stochastic optimization assumptions (`Assumptions 2.1`), the
per-sample clipped gradient estimator `G(x_t, α, β)`, and the per-sample clipped SGD (`PS-Clip-SGD`)
iteration scheme from Nobile and Grohs (2026), together with the `L`-smooth quadratic upper bound,
the deterministic telescoping iterate bound (`Proposition B.3`), and single-sample clipped bias and
second-moment inequalities.

## Main declarations

- `OracleAssumptions`: standing assumptions (`Assumptions 2.1`) on the `L`-smooth objective `F`,
  lower bound `FStar`, and unbiased stochastic gradient oracle `gradF` with bounded `p`-th moment.
- `clipVec`, `psClipFactor`, `psClipEstimator`, `psClipSGDIterate`: per-sample clipping operator
  and `PS-Clip-SGD` recursion (`Equation (2)`).
- `smooth_quadratic_upper_bound`, `norm_gradient_sq_le_two_mul_smooth`: `L`-smooth descent and
  gradient-norm bounds.
- `sum_stepsize_norm_gradient_sq_le`: deterministic telescoping iterate bound (`Proposition B.3`).
- `norm_integral_clipVec_sub_le`, `integral_norm_clipVec_sq_le`: single-sample clipped bias and
  second-moment inequalities under `p`-th moment bounds.

## Source correspondence

- `neurips_2026.tex`:
  - `Assumptions 2.1`: `OracleAssumptions`.
  - `Equation (2)`: `psClipFactor`, `psClipEstimator`,
    `psClipSGDIterate`.
  - `Proposition B.3`:
    `sum_stepsize_norm_gradient_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_02701

/-! ### 1. Standing Assumptions (Assumptions 2.1) -/

/-- **Standing assumptions (Assumptions 2.1) for PS-Clip-SGD.** We assume access to an unbiased
stochastic gradient oracle `gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)` over a
sample distribution `𝒟` with finite `p`-th moment bounded by `σ ^ p` (`1 < p ≤ 2`, `0 < σ`), an
`L`-smooth objective `F : EuclideanSpace ℝ (Fin d) → ℝ` (`0 < L`), and a lower bound `FStar` on
`F`. -/
structure OracleAssumptions {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (𝒟 : Measure Ξ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (p σ L FStar : ℝ) : Prop where
  hp_gt : 1 < p
  hp_le : p ≤ 2
  hσ_pos : 0 < σ
  hL_pos : 0 < L
  hF_diff : Differentiable ℝ F
  hF_smooth : ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
    ‖gradient F x₁ - gradient F x₂‖ ≤ L * ‖x₁ - x₂‖
  hF_bdd : ∀ x : EuclideanSpace ℝ (Fin d), FStar ≤ F x
  hgrad_meas : Measurable (Function.uncurry gradF)
  hgrad_moment_int : ∀ x : EuclideanSpace ℝ (Fin d),
    Integrable (fun z ↦ ‖gradF x z‖ ^ p) 𝒟
  hgrad_unbiased : ∀ x : EuclideanSpace ℝ (Fin d),
    ∫ z, gradF x z ∂𝒟 = gradient F x
  hgrad_moment : ∀ x : EuclideanSpace ℝ (Fin d),
    ∫ z, ‖gradF x z‖ ^ p ∂𝒟 ≤ σ ^ p

/-- Initialization gap `Δ₁ := F(x₁) - F*` (`Assumptions 2.1`). -/
@[expose, nolint defsWithUnderscore]
def initGap {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (FStar : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  F x₁ - FStar

theorem initGap_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (FStar : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    initGap F FStar x₁ = F x₁ - FStar := rfl

theorem OracleAssumptions.initGap_nonneg {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (h : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (x₁ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ initGap F FStar x₁ :=
  sub_nonneg.mpr (h.hF_bdd x₁)

theorem OracleAssumptions.measurable_gradF_apply {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (h : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (gradF x) :=
  h.hgrad_meas.comp (measurable_const.prodMk measurable_id)

theorem OracleAssumptions.integrable_gradF {d : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar : ℝ} (h : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (gradF x) 𝒟 := by
  refine ((integrable_const (1 : ℝ)).add (h.hgrad_moment_int x)).mono'
    (h.measurable_gradF_apply x).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]
  have hp1 : 1 ≤ p := h.hp_gt.le
  rcases le_or_gt ‖gradF x z‖ 1 with hle | hgt
  · linarith [Real.rpow_nonneg (norm_nonneg (gradF x z)) p]
  · have hr : ‖gradF x z‖ ≤ ‖gradF x z‖ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le hgt.le hp1
    linarith

/-! ### 2. Per-Sample Clipping Operator and PS-Clip-SGD Recursion -/

/-- Euclidean ball projection / norm-clipping operator `min(1, R / ‖v‖) • v`. -/
@[expose, nolint defsWithUnderscore]
def clipVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (v : E) : E :=
  min 1 (R / ‖v‖) • v

theorem clipVec_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (v : E) :
    clipVec R v = min 1 (R / ‖v‖) • v := rfl

@[simp]
theorem clipVec_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) :
    clipVec R (0 : E) = 0 := by
  simp [clipVec]

theorem norm_clipVec_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) :
    ‖clipVec R v‖ ≤ R := by
  rw [clipVec, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg v)))]
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using hR
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc
      min 1 (R / ‖v‖) * ‖v‖ ≤ (R / ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hv_pos.le
      _ = R := div_mul_cancel₀ R hv_pos.ne'

theorem norm_clipVec_le_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) :
    ‖clipVec R v‖ ≤ ‖v‖ := by
  rw [clipVec, norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg hR (norm_nonneg v)))]
  calc
    min 1 (R / ‖v‖) * ‖v‖ ≤ 1 * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg v)
    _ = ‖v‖ := one_mul _

theorem clipVec_eq_self_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {v : E} (hv : ‖v‖ ≤ R) :
    clipVec R v = v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have h1 : 1 ≤ R / ‖v‖ := (one_le_div hv_pos).mpr hv
    simp [clipVec, min_eq_left h1]

theorem norm_clipVec_sub_self_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v : E) :
    ‖clipVec R v - v‖ ≤ if R < ‖v‖ then ‖v‖ else 0 := by
  split_ifs with hgt
  · have hv_pos : 0 < ‖v‖ := hR.trans_lt hgt
    have hlt1 : R / ‖v‖ < 1 := (div_lt_one hv_pos).mpr hgt
    have hnonneg : 0 ≤ R / ‖v‖ := div_nonneg hR hv_pos.le
    have hsub : clipVec R v - v = (R / ‖v‖ - 1) • v := by
      rw [clipVec, min_eq_right hlt1.le, sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonpos (sub_nonpos.mpr hlt1.le)]
    nlinarith [norm_nonneg v]
  · rw [clipVec_eq_self_of_norm_le (not_lt.mp hgt), sub_self, norm_zero]

theorem measurable_clipVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSMul₂ ℝ E] (R : ℝ) :
    Measurable (clipVec R : E → E) := by
  have h1 : Measurable (fun v : E ↦ min 1 (R / ‖v‖)) :=
    measurable_const.min (measurable_const.div measurable_norm)
  exact h1.smul measurable_id

/-- Per-sample clipping factor `γ_t^{(k)} = min(1, α (k + 1)^{1/β} / ‖v‖)` for 0-indexed sample
`k : ℕ` (`Equation (2)`). -/
@[expose, nolint defsWithUnderscore]
def psClipFactor {d : ℕ} (α β : ℝ) (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (α * ((k + 1 : ℝ) ^ (1 / β)) / ‖v‖)

theorem psClipFactor_smul_eq_clipVec {d : ℕ} (α β : ℝ) (k : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    psClipFactor α β k v • v = clipVec (α * ((k + 1 : ℝ) ^ (1 / β))) v := rfl

/-- Per-sample clipped gradient estimator `G(x, α, β) = (1 / n) ∑_{k=1}^n γ^{(k)} ∇f(x, ξ^{(k)})`
(`Equation (2)`). -/
@[expose, nolint defsWithUnderscore]
def psClipEstimator {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (samples : Fin n → Ξ) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, psClipFactor α β k.val (gradF x (samples k)) • gradF x (samples k)

theorem psClipEstimator_def {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (samples : Fin n → Ξ) :
    psClipEstimator gradF α β x samples =
      (n : ℝ)⁻¹ • ∑ k : Fin n, clipVec (α * ((k.val + 1 : ℝ) ^ (1 / β))) (gradF x (samples k)) :=
  rfl

/-- Iterates `x_t` of per-sample clipped SGD (`PS-Clip-SGD`, Section 3): `x_0 = x₁` and
`x_{t+1} = x_t - η_t G(x_t, α, β)`. -/
@[expose, nolint defsWithUnderscore]
def psClipSGDIterate {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (samples : ℕ → Fin n → Ξ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₁
  | t + 1 =>
    let xt := psClipSGDIterate gradF α β η x₁ samples t
    xt - η t • psClipEstimator gradF α β xt (samples t)

@[simp]
theorem psClipSGDIterate_zero {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (samples : ℕ → Fin n → Ξ) :
    psClipSGDIterate gradF α β η x₁ samples 0 = x₁ := rfl

@[simp]
theorem psClipSGDIterate_succ {d n : ℕ} {Ξ : Type*}
    (gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (α β : ℝ) (η : ℕ → ℝ) (x₁ : EuclideanSpace ℝ (Fin d))
    (samples : ℕ → Fin n → Ξ) (t : ℕ) :
    psClipSGDIterate gradF α β η x₁ samples (t + 1) =
      psClipSGDIterate gradF α β η x₁ samples t -
        η t • psClipEstimator gradF α β (psClipSGDIterate gradF α β η x₁ samples t) (samples t) :=
  rfl

/-! ### 3. `L`-Smooth Descent Lemma and Deterministic Iterate Bound (Proposition B.3) -/

/-- **Quadratic upper bound for `L`-smooth functions.** If `F : E → ℝ` is differentiable with
`L`-Lipschitz gradient, then `F y ≤ F x + ⟪gradient F x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem smooth_quadratic_upper_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {F : E → ℝ} {L : ℝ} (hdiff : Differentiable ℝ F)
    (hsmooth : ∀ x₁ x₂ : E, ‖gradient F x₁ - gradient F x₂‖ ≤ L * ‖x₁ - x₂‖)
    (x y : E) :
    F y ≤ F x + ⟪gradient F x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  let v : E := y - x
  let φ : ℝ → ℝ := fun t ↦
    F (x + t • v) - t * ⟪gradient F x, v⟫ - (L / 2) * t ^ 2 * ‖v‖ ^ 2
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradient F (x + t • v) - gradient F x, v⟫ - L * t * ‖v‖ ^ 2) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hF_at : HasFDerivAt F (innerSL ℝ (gradient F (x + t • v))) (x + t • v) :=
      (hdiff (x + t • v)).hasGradientAt.hasFDerivAt
    have hcomp : HasDerivAt (fun s : ℝ ↦ F (x + s • v))
        ⟪gradient F (x + t • v), v⟫ t := by
      have h0 : HasDerivAt (F ∘ fun s : ℝ ↦ x + s • v)
          ((innerSL ℝ (gradient F (x + t • v))) v) t :=
        HasFDerivAt.comp_hasDerivAt t hF_at hline
      simpa [Function.comp_def, innerSL_apply_apply] using h0
    have hlin2 : HasDerivAt (fun s : ℝ ↦ s * ⟪gradient F x, v⟫) ⟪gradient F x, v⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪gradient F x, v⟫
    have hquad : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact ((hp.const_mul (L / 2)).mul_const (‖v‖ ^ 2)).congr_deriv (by ring)
    exact ((hcomp.sub hlin2).sub hquad).congr_deriv
      (by rw [inner_sub_left])
  have hφ_anti : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · refine ((hdiff.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).sub
        (continuous_id.mul continuous_const)).sub
        ((continuous_const.mul (continuous_pow 2)).mul continuous_const) |>.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have hcs : ⟪gradient F (x + t • v) - gradient F x, v⟫ ≤
          ‖gradient F (x + t • v) - gradient F x‖ * ‖v‖ := real_inner_le_norm _ _
      have hlip : ‖gradient F (x + t • v) - gradient F x‖ ≤ L * ‖t • v‖ := by
        simpa [add_sub_cancel_left] using hsmooth (x + t • v) x
      have hnorm_tv : ‖t • v‖ = t * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
      have hprod : ‖gradient F (x + t • v) - gradient F x‖ * ‖v‖ ≤ L * t * ‖v‖ ^ 2 := by
        calc
          ‖gradient F (x + t • v) - gradient F x‖ * ‖v‖ ≤ (L * (t * ‖v‖)) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (hlip.trans_eq (by rw [hnorm_tv])) (norm_nonneg v)
          _ = L * t * ‖v‖ ^ 2 := by ring
      linarith
  have h10 : φ 1 ≤ φ 0 := hφ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp [φ, v] at h10
  simp only [one_smul, add_sub_cancel, one_mul, one_pow, mul_one, zero_smul, add_zero, zero_mul,
    zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h10
  linarith

/-- **Gradient norm bound for `L`-smooth functions bounded below by `FStar`.** -/
theorem norm_gradient_sq_le_two_mul_smooth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {L FStar : ℝ}
    (hL : 0 < L) (hdiff : Differentiable ℝ F)
    (hsmooth : ∀ x₁ x₂ : E, ‖gradient F x₁ - gradient F x₂‖ ≤ L * ‖x₁ - x₂‖)
    (hbdd : ∀ z : E, FStar ≤ F z) (x : E) :
    ‖gradient F x‖ ^ 2 ≤ 2 * L * (F x - FStar) := by
  let g : E := gradient F x
  let y : E := x - L⁻¹ • g
  have hquad := smooth_quadratic_upper_bound hdiff hsmooth x y
  have hy_sub : y - x = -(L⁻¹ • g) := by dsimp [y]; abel
  have hinner : ⟪g, y - x⟫ = -L⁻¹ * ‖g‖ ^ 2 := by
    rw [hy_sub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hnorm_sq : ‖y - x‖ ^ 2 = L⁻¹ ^ 2 * ‖g‖ ^ 2 := by
    rw [hy_sub, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le), mul_pow]
  have hFStar : FStar ≤ F y := hbdd y
  have hL_ne : L ≠ 0 := hL.ne'
  have hcomb : FStar ≤ F x - (2 * L)⁻¹ * ‖g‖ ^ 2 := by
    have h1 : F x + ⟪g, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 = F x - (2 * L)⁻¹ * ‖g‖ ^ 2 := by
      rw [hinner, hnorm_sq]
      field_simp
      ring
    linarith [show ⟪gradient F x, y - x⟫ = ⟪g, y - x⟫ from rfl]
  have h2L : 0 < 2 * L := by positivity
  have hmul : (2 * L) * FStar ≤ (2 * L) * (F x - (2 * L)⁻¹ * ‖g‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcomb h2L.le
  have hsimp : (2 * L) * (F x - (2 * L)⁻¹ * ‖g‖ ^ 2) = 2 * L * F x - ‖g‖ ^ 2 := by
    field_simp
  linarith

/-- **Deterministic telescoping iterate bound (`Proposition B.3`).** Under `Assumptions 2.1` and
step sizes `0 ≤ η t ≤ 1 / L`, the iterates `x_t` of
`PS-Clip-SGD` satisfy
`∑_{t < T} η t ‖∇F(x_t)‖^2 ≤ 2 Δ₁ + ∑_{t < T} η t ‖∇F(x_t) - G(x_t, α, β)‖^2`. -/
theorem sum_stepsize_norm_gradient_sq_le {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {𝒟 : Measure Ξ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {p σ L FStar α β : ℝ} (hass : OracleAssumptions 𝒟 F gradF p σ L FStar)
    (T : ℕ) {η : ℕ → ℝ} (hη_nonneg : ∀ t < T, 0 ≤ η t) (hη_le : ∀ t < T, η t ≤ 1 / L)
    (x₁ : EuclideanSpace ℝ (Fin d)) (samples : ℕ → Fin n → Ξ) :
    ∑ t ∈ Finset.range T, η t * ‖gradient F (psClipSGDIterate gradF α β η x₁ samples t)‖ ^ 2 ≤
      2 * initGap F FStar x₁ +
        ∑ t ∈ Finset.range T,
          η t * ‖gradient F (psClipSGDIterate gradF α β η x₁ samples t) -
            psClipEstimator gradF α β
              (psClipSGDIterate gradF α β η x₁ samples t) (samples t)‖ ^ 2 := by
  let x : ℕ → EuclideanSpace ℝ (Fin d) := psClipSGDIterate gradF α β η x₁ samples
  let G : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦ psClipEstimator gradF α β (x t) (samples t)
  have hstep : ∀ t < T,
      η t * ‖gradient F (x t)‖ ^ 2 ≤
        2 * (F (x t) - F (x (t + 1))) + η t * ‖gradient F (x t) - G t‖ ^ 2 := by
    intro t ht
    have hx_next : x (t + 1) - x t = -(η t • G t) := by
      dsimp [x, G, psClipSGDIterate]
      abel
    have hquad := smooth_quadratic_upper_bound hass.hF_diff hass.hF_smooth (x t) (x (t + 1))
    have hinner : ⟪gradient F (x t), x (t + 1) - x t⟫ = -η t * ⟪gradient F (x t), G t⟫ := by
      rw [hx_next, inner_neg_right, inner_smul_right]
      ring
    have hnorm : ‖x (t + 1) - x t‖ ^ 2 = η t ^ 2 * ‖G t‖ ^ 2 := by
      rw [hx_next, norm_neg, norm_smul, Real.norm_of_nonneg (hη_nonneg t ht), mul_pow]
    have hpol : 2 * ⟪gradient F (x t), G t⟫ =
        ‖gradient F (x t)‖ ^ 2 + ‖G t‖ ^ 2 - ‖gradient F (x t) - G t‖ ^ 2 := by
      have hsub := norm_sub_sq_real (gradient F (x t)) (G t)
      linarith
    have hLη : 0 ≤ η t * (1 - L * η t) * ‖G t‖ ^ 2 := by
      have h1 : L * η t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left (hη_le t ht) hass.hL_pos.le
        rwa [mul_one_div_cancel hass.hL_pos.ne'] at this
      exact mul_nonneg (mul_nonneg (hη_nonneg t ht) (sub_nonneg.mpr h1)) (sq_nonneg _)
    rw [hinner, hnorm] at hquad
    have h_alg : -η t * ⟪gradient F (x t), G t⟫ + L / 2 * (η t ^ 2 * ‖G t‖ ^ 2) =
        -(η t / 2) * (‖gradient F (x t)‖ ^ 2 - ‖gradient F (x t) - G t‖ ^ 2) -
          (1 / 2) * (η t * (1 - L * η t) * ‖G t‖ ^ 2) := by
      linear_combination -(η t / 2) * hpol
    have hF_diff : F (x (t + 1)) - F (x t) ≤
        -(η t / 2) * (‖gradient F (x t)‖ ^ 2 - ‖gradient F (x t) - G t‖ ^ 2) := by
      linarith
    linarith
  have hsum : ∑ t ∈ Finset.range T, η t * ‖gradient F (x t)‖ ^ 2 ≤
      ∑ t ∈ Finset.range T,
        (2 * (F (x t) - F (x (t + 1))) + η t * ‖gradient F (x t) - G t‖ ^ 2) :=
    Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  have htel : ∑ t ∈ Finset.range T, 2 * (F (x t) - F (x (t + 1))) = 2 * (F x₁ - F (x T)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun t ↦ F (x t)) T]
    rfl
  rw [Finset.sum_add_distrib, htel] at hsum
  have hFT : FStar ≤ F (x T) := hass.hF_bdd (x T)
  have hgap : F x₁ - F (x T) ≤ initGap F FStar x₁ := by
    rw [initGap_def]
    linarith
  exact hsum.trans (by linarith)

/-! ### 4. Single-Sample Clipped Bias and Second-Moment Bounds -/

/-- **Single-sample clipping bias bound.** If `Y : Ω → E` has `p`-th moment `∫ ω, ‖Y ω‖ ^ p ∂P ≤
σ ^ p` with `1 < p` and `0 < R`, then `‖(∫ ω, clipVec R (Y ω) ∂P) - ∫ ω, Y ω ∂P‖ ≤
σ ^ p * R ^ (1 - p)`. -/
theorem norm_integral_clipVec_sub_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSMul₂ ℝ E]
    {Y : Ω → E} (hY_meas : AEStronglyMeasurable Y P) {p σ R : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hY_int : Integrable (fun ω ↦ ‖Y ω‖ ^ p) P) (hY_mom : ∫ ω, ‖Y ω‖ ^ p ∂P ≤ σ ^ p) :
    ‖(∫ ω, clipVec R (Y ω) ∂P) - ∫ ω, Y ω ∂P‖ ≤ σ ^ p * R ^ (1 - p) := by
  have hY_boch : Integrable Y P := by
    refine ((integrable_const (1 : ℝ)).add hY_int).mono' hY_meas (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rcases le_or_gt ‖Y ω‖ 1 with hle | hgt
    · linarith [Real.rpow_nonneg (norm_nonneg (Y ω)) p]
    · have hr : ‖Y ω‖ ≤ ‖Y ω‖ ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le hgt.le hp.le
      linarith
  have hclip_boch : Integrable (fun ω ↦ clipVec R (Y ω)) P := by
    refine (integrable_const R).mono'
      ((measurable_clipVec R).comp_aemeasurable hY_meas.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ norm_clipVec_le hR.le (Y ω))
  rw [← integral_sub hclip_boch hY_boch]
  have hpt : ∀ ω, ‖clipVec R (Y ω) - Y ω‖ ≤ R ^ (1 - p) * ‖Y ω‖ ^ p := by
    intro ω
    have h1 := norm_clipVec_sub_self_le hR.le (Y ω)
    split_ifs at h1 with hgt
    · have h1p_nonpos : 1 - p ≤ 0 := by linarith
      have hrpow : ‖Y ω‖ ^ (1 - p) ≤ R ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos hR hgt.le h1p_nonpos
      have hdecomp : ‖Y ω‖ = ‖Y ω‖ ^ (1 - p) * ‖Y ω‖ ^ p := by
        rw [← Real.rpow_add (hR.trans hgt), sub_add_cancel, Real.rpow_one]
      calc
        ‖clipVec R (Y ω) - Y ω‖ ≤ ‖Y ω‖ := h1
        _ = ‖Y ω‖ ^ (1 - p) * ‖Y ω‖ ^ p := hdecomp
        _ ≤ R ^ (1 - p) * ‖Y ω‖ ^ p :=
          mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (norm_nonneg (Y ω)) p)
    · exact h1.trans (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg (norm_nonneg _) p))
  calc
    ‖∫ ω, (clipVec R (Y ω) - Y ω) ∂P‖ ≤ ∫ ω, ‖clipVec R (Y ω) - Y ω‖ ∂P :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, R ^ (1 - p) * ‖Y ω‖ ^ p ∂P :=
      integral_mono (hclip_boch.sub hY_boch).norm (hY_int.const_mul _) hpt
    _ = R ^ (1 - p) * ∫ ω, ‖Y ω‖ ^ p ∂P := integral_const_mul _ _
    _ ≤ R ^ (1 - p) * σ ^ p :=
      mul_le_mul_of_nonneg_left hY_mom (Real.rpow_nonneg hR.le _)
    _ = σ ^ p * R ^ (1 - p) := mul_comm _ _

/-- **Single-sample clipped second-moment bound.** If `Y : Ω → E` has `p`-th moment
`∫ ω, ‖Y ω‖ ^ p ∂P ≤ σ ^ p` with `1 < p ≤ 2` and `0 < R`, then
`∫ ω, ‖clipVec R (Y ω)‖ ^ 2 ∂P ≤ σ ^ p * R ^ (2 - p)`. -/
theorem integral_norm_clipVec_sq_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSMul₂ ℝ E]
    {Y : Ω → E} (hY_meas : AEStronglyMeasurable Y P) {p σ R : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hR : 0 < R) (hY_int : Integrable (fun ω ↦ ‖Y ω‖ ^ p) P) (hY_mom : ∫ ω, ‖Y ω‖ ^ p ∂P ≤ σ ^ p) :
    ∫ ω, ‖clipVec R (Y ω)‖ ^ 2 ∂P ≤ σ ^ p * R ^ (2 - p) := by
  have hclip_meas : AEStronglyMeasurable (fun ω ↦ ‖clipVec R (Y ω)‖ ^ 2) P :=
    (((measurable_clipVec R).comp_aemeasurable hY_meas.aemeasurable).norm.pow_const
      2).aestronglyMeasurable
  have hclip_int : Integrable (fun ω ↦ ‖clipVec R (Y ω)‖ ^ 2) P := by
    refine (integrable_const (R ^ 2)).mono' hclip_meas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_clipVec_le hR.le (Y ω)) 2
  have hpt : ∀ ω, ‖clipVec R (Y ω)‖ ^ 2 ≤ R ^ (2 - p) * ‖Y ω‖ ^ p := by
    intro ω
    have h2p : 0 ≤ 2 - p := by linarith
    have hp_pos : 0 < p := by linarith
    have hleR : ‖clipVec R (Y ω)‖ ^ (2 - p) ≤ R ^ (2 - p) :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_clipVec_le hR.le (Y ω)) h2p
    have hleY : ‖clipVec R (Y ω)‖ ^ p ≤ ‖Y ω‖ ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_clipVec_le_norm hR.le (Y ω)) hp_pos.le
    calc
      ‖clipVec R (Y ω)‖ ^ 2 = ‖clipVec R (Y ω)‖ ^ (2 : ℝ) := by norm_cast
      _ = ‖clipVec R (Y ω)‖ ^ (2 - p) * ‖clipVec R (Y ω)‖ ^ p := by
        rw [← Real.rpow_add' (norm_nonneg _) (by positivity), sub_add_cancel]
      _ ≤ R ^ (2 - p) * ‖Y ω‖ ^ p :=
        mul_le_mul hleR hleY (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg hR.le _)
  calc
    ∫ ω, ‖clipVec R (Y ω)‖ ^ 2 ∂P ≤ ∫ ω, R ^ (2 - p) * ‖Y ω‖ ^ p ∂P :=
      integral_mono hclip_int (hY_int.const_mul _) hpt
    _ = R ^ (2 - p) * ∫ ω, ‖Y ω‖ ^ p ∂P := integral_const_mul _ _
    _ ≤ R ^ (2 - p) * σ ^ p := mul_le_mul_of_nonneg_left hY_mom (Real.rpow_nonneg hR.le _)
    _ = σ ^ p * R ^ (2 - p) := mul_comm _ _

end Papers.arxiv_2605_02701

end

end
