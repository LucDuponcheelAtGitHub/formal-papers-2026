module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.PDE.AxisymmetricEuler

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Weighted Meridional Norms, Compensated Energies, and Stability Estimates

Weighted $L^2$ inner products and norms on the meridional half-plane
$\mathbb{D} = \{(r, z) \in \mathbb{R}^2 : r \ge 0\}$, three-component vector pairings for
scale-consistent vorticity-velocity perturbations, iterated meridional partial derivatives
$\partial_r^{q_r} \partial_z^{q_z}$, origin-compensated top-order weights
$\Phi_{i,k} = 1 + (r^2 + z^2)^k \Phi_i$, low-order, high-order, and full weighted energies
$\mathfrak{E}_0$, $\mathfrak{H}_k$, and $\mathfrak{E}_k$, two-radii weighted ball containment,
weight admissibility predicates with 2D singular power-law local integrability near the origin via
polar coordinates, PDE residual norms and their Cauchy–Schwarz pairing bound, and exponential
energy decay from linear differential energy inequalities.

## Main declarations

* `halfPlaneMeasure`, `meridionalRhoSq`, `weightedInner`, `weightedNormSq`, `weightedNorm`,
  `integrable_weightedInner`, `abs_weightedInner_le_mul_weightedNorm`, `vecWeightedInner`,
  `vecWeightedNormSq`, `vecWeightedNorm`, `abs_vecWeightedInner_le`: meridional half-plane measure,
  scalar and three-component weighted $L^2$ pairings, and Cauchy–Schwarz inequalities.
* `bivDeriv`, `scaleConsistentVec`, `compensatedWeight`, `one_le_compensatedWeight`,
  `weightedNormSq_one_le_compensatedWeight`, `weightedNorm_one_le_compensatedWeight`: iterated
  meridional derivatives, scale-consistent perturbations, and unit-floored compensated weights.
* `lowOrderEnergy`, `highOrderEnergy`, `fullEnergy`, `lowOrderEnergy_le_fullEnergy`,
  `highOrderEnergy_le_fullEnergy_div_sqrt`,
  `lowOrderEnergy_lt_and_highOrderEnergy_lt_of_fullEnergy_lt`: weighted energies and two-radii
  ball containment.
* `HasWeightCoercivityFloor`, `HasFarFieldVelocityGrowth`, `IsRadiallyEven`,
  `integrableOn_meridionalRhoSq_neg_rpow`, `integrableOn_of_le_const_mul_meridionalRhoSq_neg_rpow`,
  `smoothQuadraticWeight`, `singularOriginWeight`: weight admissibility, 2D near-origin power-law
  local integrability, and smooth/singular admissible weight witnesses.
* `residualLowConst`, `residualHighConst`, `residualTotalConst`,
  `abs_residual_pairing_le_residualTotalConst_mul_fullEnergy`,
  `energy_le_exp_neg_mul_of_half_deriv_sq_le`, `energy_le_exp_neg_mul_of_half_deriv_sq_le_Ici`:
  residual pairing bound and exponential differential energy decay.

## Source correspondence

* Source: Adarsh Ganeshram, Valentin Duruisseaux, and Anima Anandkumar, *Self-Similar Singularity
  of the Euler Equations on $\mathbb{R}^3$*, `arXiv:2609.10867v2` (`main_short_version.tex`
  lines 810–907; `main_supplemental.tex` Sections 3.3, 3.4.1, 3.6, and 3.7.2).
* `eq:low-order-weight-functions-main`, `eq:Phi-vector`, `eq:ns-weighted-inner`,
  `eq:Phi-vector-norm`, `eq:Phi-vector-inner` — `halfPlaneMeasure`, `weightedInner`,
  `weightedNorm`, `vecWeightedInner`, `vecWeightedNorm`, `abs_weightedInner_le_mul_weightedNorm`,
  `abs_vecWeightedInner_le`.
* `eq:ns-deltav-class`, `eq:high-linear-top-derivative-array-add`, `eq:ns-E0`,
  `eq:ns-compensated-weights-intro`, `eq:high-weight-unit-floor-main`, `eq:short_ns-Hk`,
  `eq:ns-Hk`, `eq:ns-Ek`, `eq:two-radii-containment`, `eq:two-radii-conclusion` — `bivDeriv`,
  `scaleConsistentVec`, `meridionalRhoSq`, `compensatedWeight`,
  `weightedNorm_one_le_compensatedWeight`, `lowOrderEnergy`, `highOrderEnergy`, `fullEnergy`,
  `lowOrderEnergy_lt_and_highOrderEnergy_lt_of_fullEnergy_lt`.
* `sec: Constraints on phi`, `eq:weight_coercivity`, `eq:origin-weight-power-model-revision`,
  `eq:delta-u-tail-growth-main` — `HasWeightCoercivityFloor`, `HasFarFieldVelocityGrowth`,
  `IsRadiallyEven`, `integrableOn_meridionalRhoSq_neg_rpow`,
  `integrableOn_of_le_const_mul_meridionalRhoSq_neg_rpow`, `smoothQuadraticWeight`,
  `singularOriginWeight`.
* `eq:ns-eps0`, `eq:ns-epsk`, `eq:ns-eps-total`, `eq:ns-res-pair`,
  `eq:semigroup_decay_intro_deltav`, `eq:energy_decay_intro_E0` — `residualLowConst`,
  `residualHighConst`, `residualTotalConst`,
  `abs_residual_pairing_le_residualTotalConst_mul_fullEnergy`,
  `energy_le_exp_neg_mul_of_half_deriv_sq_le`, `energy_le_exp_neg_mul_of_half_deriv_sq_le_Ici`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_10867

open Filter MeasureTheory Set TauCeti.PDE
open scoped ENNReal Real

/-! ### 1. Half-plane measure, squared radial distance, and weighted $L^2$ pairings -/

/-- Lebesgue measure restricted to the meridional half-plane $\mathbb{D} = \{q : 0 \le q_1\}$. -/
def halfPlaneMeasure : Measure (ℝ × ℝ) := volume.restrict {q : ℝ × ℝ | 0 ≤ q.1}
theorem halfPlaneMeasure_def : halfPlaneMeasure = volume.restrict {q : ℝ × ℝ | 0 ≤ q.1} := rfl

private lemma measurableSet_halfPlane : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
  measurableSet_le measurable_const measurable_fst

/-- Squared Euclidean distance $\rho(r, z) = r^2 + z^2$ to the origin on $\mathbb{R}^2$. -/
def meridionalRhoSq (q : ℝ × ℝ) : ℝ := q.1 ^ 2 + q.2 ^ 2
theorem meridionalRhoSq_def (q : ℝ × ℝ) : meridionalRhoSq q = q.1 ^ 2 + q.2 ^ 2 := rfl
@[simp, grind =] theorem meridionalRhoSq_apply (q : ℝ × ℝ) :
    meridionalRhoSq q = q.1 ^ 2 + q.2 ^ 2 := rfl

theorem meridionalRhoSq_nonneg (q : ℝ × ℝ) : 0 ≤ meridionalRhoSq q := by
  rw [meridionalRhoSq_apply]; positivity

theorem meridionalRhoSq_eq_zero_iff {q : ℝ × ℝ} : meridionalRhoSq q = 0 ↔ q = 0 := by
  rw [meridionalRhoSq_apply, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg q.1, sq_nonneg q.2],
    by nlinarith [sq_nonneg q.1, sq_nonneg q.2]⟩, fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

theorem meridionalRhoSq_pos_iff {q : ℝ × ℝ} : 0 < meridionalRhoSq q ↔ q ≠ 0 := by
  rw [ne_eq, ← meridionalRhoSq_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ (meridionalRhoSq_nonneg q).lt_of_ne' h⟩

/-- Scalar $\varphi$-weighted $L^2$ inner product $\int_{\mathbb{D}} f g \varphi\,dr\,dz$. -/
def weightedInner (φ f g : ℝ × ℝ → ℝ) : ℝ := ∫ q, f q * g q * φ q ∂halfPlaneMeasure
theorem weightedInner_def (φ f g : ℝ × ℝ → ℝ) :
    weightedInner φ f g = ∫ q, f q * g q * φ q ∂halfPlaneMeasure := rfl

/-- Squared scalar $\varphi$-weighted $L^2$ norm $\int_{\mathbb{D}} f^2 \varphi\,dr\,dz$. -/
def weightedNormSq (φ f : ℝ × ℝ → ℝ) : ℝ := ∫ q, f q ^ 2 * φ q ∂halfPlaneMeasure
theorem weightedNormSq_def (φ f : ℝ × ℝ → ℝ) :
    weightedNormSq φ f = ∫ q, f q ^ 2 * φ q ∂halfPlaneMeasure := rfl

/-- Scalar $\varphi$-weighted $L^2$ seminorm $\|f\|_\varphi = \sqrt{\|f\|_\varphi^2}$. -/
def weightedNorm (φ f : ℝ × ℝ → ℝ) : ℝ := Real.sqrt (weightedNormSq φ f)
theorem weightedNorm_def (φ f : ℝ × ℝ → ℝ) :
    weightedNorm φ f = Real.sqrt (weightedNormSq φ f) := rfl

theorem weightedInner_comm (φ f g : ℝ × ℝ → ℝ) : weightedInner φ f g = weightedInner φ g f := by
  simp only [weightedInner_def]; congr 1 with q; ring
theorem weightedInner_self_eq_weightedNormSq (φ f : ℝ × ℝ → ℝ) :
    weightedInner φ f f = weightedNormSq φ f := by
  simp only [weightedInner_def, weightedNormSq_def]; congr 1 with q; ring
@[simp, grind =] theorem weightedInner_zero_left (φ g : ℝ × ℝ → ℝ) : weightedInner φ 0 g = 0 := by
  simp [weightedInner_def]
@[simp, grind =] theorem weightedInner_zero_right (φ f : ℝ × ℝ → ℝ) : weightedInner φ f 0 = 0 := by
  simp [weightedInner_def]
@[simp, grind =] theorem weightedNormSq_zero (φ : ℝ × ℝ → ℝ) : weightedNormSq φ 0 = 0 := by
  simp [weightedNormSq_def]
@[simp, grind =] theorem weightedNorm_zero (φ : ℝ × ℝ → ℝ) : weightedNorm φ 0 = 0 := by
  simp [weightedNorm_def]

theorem weightedNormSq_nonneg {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ φ q) (f : ℝ × ℝ → ℝ) : 0 ≤ weightedNormSq φ f := by
  rw [weightedNormSq_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hφ] with q hq using mul_nonneg (sq_nonneg (f q)) hq
theorem weightedNorm_nonneg (φ f : ℝ × ℝ → ℝ) : 0 ≤ weightedNorm φ f := Real.sqrt_nonneg _
theorem weightedNorm_sq {φ : ℝ × ℝ → ℝ}
    (hφ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ φ q) (f : ℝ × ℝ → ℝ) :
    weightedNorm φ f ^ 2 = weightedNormSq φ f := Real.sq_sqrt (weightedNormSq_nonneg hφ f)

theorem weightedInner_add_left {φ f₁ f₂ g : ℝ × ℝ → ℝ}
    (h₁ : Integrable (fun q ↦ f₁ q * g q * φ q) halfPlaneMeasure)
    (h₂ : Integrable (fun q ↦ f₂ q * g q * φ q) halfPlaneMeasure) :
    weightedInner φ (f₁ + f₂) g = weightedInner φ f₁ g + weightedInner φ f₂ g := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, ← integral_add h₁ h₂]
  congr 1 with q; simp only [Pi.add_apply]; ring
theorem weightedInner_add_right {φ f g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : Integrable (fun q ↦ f q * g₁ q * φ q) halfPlaneMeasure)
    (h₂ : Integrable (fun q ↦ f q * g₂ q * φ q) halfPlaneMeasure) :
    weightedInner φ f (g₁ + g₂) = weightedInner φ f g₁ + weightedInner φ f g₂ := by
  rw [weightedInner_comm φ f (g₁ + g₂), weightedInner_add_left,
    weightedInner_comm φ g₁ f, weightedInner_comm φ g₂ f]
  · exact h₁.congr (Eventually.of_forall fun q ↦ by ring)
  · exact h₂.congr (Eventually.of_forall fun q ↦ by ring)
theorem weightedInner_sub_left {φ f₁ f₂ g : ℝ × ℝ → ℝ}
    (h₁ : Integrable (fun q ↦ f₁ q * g q * φ q) halfPlaneMeasure)
    (h₂ : Integrable (fun q ↦ f₂ q * g q * φ q) halfPlaneMeasure) :
    weightedInner φ (f₁ - f₂) g = weightedInner φ f₁ g - weightedInner φ f₂ g := by
  rw [weightedInner_def, weightedInner_def, weightedInner_def, ← integral_sub h₁ h₂]
  congr 1 with q; simp only [Pi.sub_apply]; ring
theorem weightedInner_sub_right {φ f g₁ g₂ : ℝ × ℝ → ℝ}
    (h₁ : Integrable (fun q ↦ f q * g₁ q * φ q) halfPlaneMeasure)
    (h₂ : Integrable (fun q ↦ f q * g₂ q * φ q) halfPlaneMeasure) :
    weightedInner φ f (g₁ - g₂) = weightedInner φ f g₁ - weightedInner φ f g₂ := by
  rw [weightedInner_comm φ f (g₁ - g₂), weightedInner_sub_left,
    weightedInner_comm φ g₁ f, weightedInner_comm φ g₂ f]
  · exact h₁.congr (Eventually.of_forall fun q ↦ by ring)
  · exact h₂.congr (Eventually.of_forall fun q ↦ by ring)
theorem weightedInner_smul_left (c : ℝ) (φ f g : ℝ × ℝ → ℝ) :
    weightedInner φ (c • f) g = c * weightedInner φ f g := by
  rw [weightedInner_def, weightedInner_def, ← integral_const_mul]
  congr 1 with q; simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem weightedInner_smul_right (c : ℝ) (φ f g : ℝ × ℝ → ℝ) :
    weightedInner φ f (c • g) = c * weightedInner φ f g := by
  rw [weightedInner_comm φ f (c • g), weightedInner_smul_left, weightedInner_comm]

private lemma abs_mul_weighted_le_param {t a b w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    |a * b * w| ≤ (t / 2) * (a ^ 2 * w) + (1 / (2 * t)) * (b ^ 2 * w) := by
  have habs : |a * b * w| = |a| * |b| * w := by rw [abs_mul, abs_mul, abs_of_nonneg hw]
  have hquad : 2 * t * (|a| * |b|) ≤ t ^ 2 * a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (t * |a| - |b|), sq_abs a, sq_abs b]
  have hmul := mul_le_mul_of_nonneg_right hquad hw
  have ht2 : 0 < 2 * t := by positivity
  rw [habs]
  calc |a| * |b| * w = 2 * t * (|a| * |b|) * w / (2 * t) := by field_simp [ht.ne']
    _ ≤ (t ^ 2 * a ^ 2 + b ^ 2) * w / (2 * t) := div_le_div_of_nonneg_right hmul ht2.le
    _ = (t / 2) * (a ^ 2 * w) + (1 / (2 * t)) * (b ^ 2 * w) := by field_simp [ht.ne']

/-- Integrability of $f g \varphi$ when $f, g$ are $\varphi$-weighted square-integrable and
$f \sqrt{\varphi}, g \sqrt{\varphi}$ are strongly measurable. -/
theorem integrable_weightedInner {φ f g : ℝ × ℝ → ℝ}
    (hφ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ φ q)
    (hf_meas : AEStronglyMeasurable (fun q ↦ f q * Real.sqrt (φ q)) halfPlaneMeasure)
    (hg_meas : AEStronglyMeasurable (fun q ↦ g q * Real.sqrt (φ q)) halfPlaneMeasure)
    (hf_int : Integrable (fun q ↦ f q ^ 2 * φ q) halfPlaneMeasure)
    (hg_int : Integrable (fun q ↦ g q ^ 2 * φ q) halfPlaneMeasure) :
    Integrable (fun q ↦ f q * g q * φ q) halfPlaneMeasure := by
  have hmeas : AEStronglyMeasurable (fun q ↦ f q * g q * φ q) halfPlaneMeasure := by
    refine (hf_meas.mul hg_meas).congr ?_
    filter_upwards [hφ] with q hq
    calc (f q * Real.sqrt (φ q)) * (g q * Real.sqrt (φ q))
        = f q * g q * (Real.sqrt (φ q) * Real.sqrt (φ q)) := by ring
      _ = f q * g q * φ q := by rw [Real.mul_self_sqrt hq]
  refine ((hf_int.const_mul (1 / 2 : ℝ)).add (hg_int.const_mul (1 / 2 : ℝ))).mono' hmeas ?_
  filter_upwards [hφ] with q hq
  rw [Real.norm_eq_abs]; simpa using abs_mul_weighted_le_param (a := f q) (b := g q) one_pos hq

/-- **Weighted Cauchy–Schwarz inequality**:
$|\langle f, g \rangle_\varphi| \le \|f\|_\varphi \|g\|_\varphi$. -/
theorem abs_weightedInner_le_mul_weightedNorm {φ f g : ℝ × ℝ → ℝ}
    (hφ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ φ q)
    (hf_meas : AEStronglyMeasurable (fun q ↦ f q * Real.sqrt (φ q)) halfPlaneMeasure)
    (hg_meas : AEStronglyMeasurable (fun q ↦ g q * Real.sqrt (φ q)) halfPlaneMeasure)
    (hf_int : Integrable (fun q ↦ f q ^ 2 * φ q) halfPlaneMeasure)
    (hg_int : Integrable (fun q ↦ g q ^ 2 * φ q) halfPlaneMeasure) :
    |weightedInner φ f g| ≤ weightedNorm φ f * weightedNorm φ g := by
  have hint := integrable_weightedInner hφ hf_meas hg_meas hf_int hg_int
  have hparam : ∀ t : ℝ, 0 < t → |weightedInner φ f g| ≤
      (t / 2) * weightedNormSq φ f + (1 / (2 * t)) * weightedNormSq φ g := by
    intro t ht
    have hdom_int := (hf_int.const_mul (t / 2)).add (hg_int.const_mul (1 / (2 * t)))
    have hmono : ∫ q, |f q * g q * φ q| ∂halfPlaneMeasure ≤
        ∫ q, ((t / 2) * (f q ^ 2 * φ q) + (1 / (2 * t)) * (g q ^ 2 * φ q)) ∂halfPlaneMeasure := by
      refine integral_mono_ae hint.abs hdom_int ?_
      filter_upwards [hφ] with q hq using abs_mul_weighted_le_param ht hq
    rw [integral_add (hf_int.const_mul _) (hg_int.const_mul _), integral_const_mul,
      integral_const_mul, ← weightedNormSq_def, ← weightedNormSq_def] at hmono
    exact abs_integral_le_integral_abs.trans hmono
  let A := weightedNorm φ f
  let B := weightedNorm φ g
  have hA_sq : A ^ 2 = weightedNormSq φ f := weightedNorm_sq hφ f
  have hB_sq : B ^ 2 = weightedNormSq φ g := weightedNorm_sq hφ g
  rcases eq_or_lt_of_le (show 0 ≤ A from weightedNorm_nonneg φ f) with hA0 | hA_pos
  · have hAsq0 : weightedNormSq φ f = 0 := by rw [← hA_sq, ← hA0]; ring
    change |weightedInner φ f g| ≤ A * B; rw [← hA0, zero_mul]
    by_contra! hpos
    rcases eq_or_lt_of_le (weightedNormSq_nonneg hφ g) with hBsq0 | hBsq_pos
    · have h1 := hparam 1 one_pos; rw [hAsq0, ← hBsq0] at h1; linarith
    · have h1 := hparam _ (div_pos hBsq_pos hpos)
      rw [hAsq0, mul_zero, zero_add] at h1
      have hsimpl : (1 / (2 * (weightedNormSq φ g / |weightedInner φ f g|))) *
          weightedNormSq φ g = |weightedInner φ f g| / 2 := by field_simp [hpos.ne', hBsq_pos.ne']
      linarith
  · rcases eq_or_lt_of_le (show 0 ≤ B from weightedNorm_nonneg φ g) with hB0 | hB_pos
    · have hBsq0 : weightedNormSq φ g = 0 := by rw [← hB_sq, ← hB0]; ring
      change |weightedInner φ f g| ≤ A * B; rw [← hB0, mul_zero]
      by_contra! hpos
      have hAsq_pos : 0 < weightedNormSq φ f := by rw [← hA_sq]; positivity
      have h1 := hparam _ (div_pos hpos hAsq_pos)
      rw [hBsq0, mul_zero, add_zero] at h1
      have hsimpl : (|weightedInner φ f g| / weightedNormSq φ f / 2) * weightedNormSq φ f =
          |weightedInner φ f g| / 2 := by field_simp [hAsq_pos.ne']
      linarith
    · refine (hparam (B / A) (div_pos hB_pos hA_pos)).trans_eq ?_
      change _ = A * B; rw [← hA_sq, ← hB_sq]; field_simp [hA_pos.ne', hB_pos.ne']; ring

/-- Three-component $\Phi$-weighted inner product
$\sum_{i=0}^2 \langle v_i, w_i \rangle_{\Phi_i}$. -/
def vecWeightedInner (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  ∑ i : Fin 3, weightedInner (Φ i) (v i) (w i)
theorem vecWeightedInner_def (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ v w = ∑ i : Fin 3, weightedInner (Φ i) (v i) (w i) := rfl

/-- Three-component squared $\Phi$-weighted norm $\sum_{i=0}^2 \|v_i\|_{\Phi_i}^2$. -/
def vecWeightedNormSq (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := ∑ i : Fin 3, weightedNormSq (Φ i) (v i)
theorem vecWeightedNormSq_def (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNormSq Φ v = ∑ i : Fin 3, weightedNormSq (Φ i) (v i) := rfl

/-- Three-component $\Phi$-weighted norm $\|v\|_\Phi = \sqrt{\|v\|_\Phi^2}$. -/
def vecWeightedNorm (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := Real.sqrt (vecWeightedNormSq Φ v)
theorem vecWeightedNorm_def (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNorm Φ v = Real.sqrt (vecWeightedNormSq Φ v) := rfl

theorem vecWeightedInner_eq_add (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ v w = weightedInner (Φ 0) (v 0) (w 0) +
      weightedInner (Φ 1) (v 1) (w 1) + weightedInner (Φ 2) (v 2) (w 2) := by
  rw [vecWeightedInner_def, Fin.sum_univ_three]
theorem vecWeightedNormSq_eq_add (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNormSq Φ v =
      weightedNormSq (Φ 0) (v 0) + weightedNormSq (Φ 1) (v 1) + weightedNormSq (Φ 2) (v 2) := by
  rw [vecWeightedNormSq_def, Fin.sum_univ_three]
theorem vecWeightedInner_comm (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ v w = vecWeightedInner Φ w v := by
  simp only [vecWeightedInner_def, weightedInner_comm]
theorem vecWeightedInner_self_eq_vecWeightedNormSq (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ v v = vecWeightedNormSq Φ v := by
  simp only [vecWeightedInner_def, vecWeightedNormSq_def, weightedInner_self_eq_weightedNormSq]
@[simp, grind =] theorem vecWeightedNormSq_zero (Φ : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNormSq Φ 0 = 0 := by simp [vecWeightedNormSq_def]
@[simp, grind =] theorem vecWeightedNorm_zero (Φ : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNorm Φ 0 = 0 := by simp [vecWeightedNorm_def]

theorem vecWeightedNormSq_nonneg {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    0 ≤ vecWeightedNormSq Φ v := Finset.sum_nonneg fun i _ ↦ weightedNormSq_nonneg (hΦ i) (v i)
theorem vecWeightedNorm_nonneg (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : 0 ≤ vecWeightedNorm Φ v :=
  Real.sqrt_nonneg _
theorem vecWeightedNorm_sq {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedNorm Φ v ^ 2 = vecWeightedNormSq Φ v := Real.sq_sqrt (vecWeightedNormSq_nonneg hΦ v)

theorem vecWeightedInner_add_left {Φ v₁ v₂ w : Fin 3 → (ℝ × ℝ → ℝ)}
    (h₁ : ∀ i, Integrable (fun q ↦ v₁ i q * w i q * Φ i q) halfPlaneMeasure)
    (h₂ : ∀ i, Integrable (fun q ↦ v₂ i q * w i q * Φ i q) halfPlaneMeasure) :
    vecWeightedInner Φ (v₁ + v₂) w = vecWeightedInner Φ v₁ w + vecWeightedInner Φ v₂ w := by
  simp only [vecWeightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ weightedInner_add_left (h₁ i) (h₂ i)
theorem vecWeightedInner_add_right {Φ v w₁ w₂ : Fin 3 → (ℝ × ℝ → ℝ)}
    (h₁ : ∀ i, Integrable (fun q ↦ v i q * w₁ i q * Φ i q) halfPlaneMeasure)
    (h₂ : ∀ i, Integrable (fun q ↦ v i q * w₂ i q * Φ i q) halfPlaneMeasure) :
    vecWeightedInner Φ v (w₁ + w₂) = vecWeightedInner Φ v w₁ + vecWeightedInner Φ v w₂ := by
  simp only [vecWeightedInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ weightedInner_add_right (h₁ i) (h₂ i)
theorem vecWeightedInner_sub_left {Φ v₁ v₂ w : Fin 3 → (ℝ × ℝ → ℝ)}
    (h₁ : ∀ i, Integrable (fun q ↦ v₁ i q * w i q * Φ i q) halfPlaneMeasure)
    (h₂ : ∀ i, Integrable (fun q ↦ v₂ i q * w i q * Φ i q) halfPlaneMeasure) :
    vecWeightedInner Φ (v₁ - v₂) w = vecWeightedInner Φ v₁ w - vecWeightedInner Φ v₂ w := by
  simp only [vecWeightedInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ weightedInner_sub_left (h₁ i) (h₂ i)
theorem vecWeightedInner_smul_left (c : ℝ) (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ (c • v) w = c * vecWeightedInner Φ v w := by
  simp only [vecWeightedInner_def, Pi.smul_apply, weightedInner_smul_left, ← Finset.mul_sum]
theorem vecWeightedInner_smul_right (c : ℝ) (Φ v w : Fin 3 → (ℝ × ℝ → ℝ)) :
    vecWeightedInner Φ v (c • w) = c * vecWeightedInner Φ v w := by
  simp only [vecWeightedInner_def, Pi.smul_apply, weightedInner_smul_right, ← Finset.mul_sum]

/-- **Three-component $\Phi$-weighted Cauchy–Schwarz inequality**:
$|\langle v, w \rangle_\Phi| \le \|v\|_\Phi \|w\|_\Phi$. -/
theorem abs_vecWeightedInner_le {Φ v w : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hv_meas : ∀ i, AEStronglyMeasurable (fun q ↦ v i q * Real.sqrt (Φ i q)) halfPlaneMeasure)
    (hw_meas : ∀ i, AEStronglyMeasurable (fun q ↦ w i q * Real.sqrt (Φ i q)) halfPlaneMeasure)
    (hv_int : ∀ i, Integrable (fun q ↦ v i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hw_int : ∀ i, Integrable (fun q ↦ w i q ^ 2 * Φ i q) halfPlaneMeasure) :
    |vecWeightedInner Φ v w| ≤ vecWeightedNorm Φ v * vecWeightedNorm Φ w := by
  calc |vecWeightedInner Φ v w|
      ≤ ∑ i : Fin 3, |weightedInner (Φ i) (v i) (w i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, weightedNorm (Φ i) (v i) * weightedNorm (Φ i) (w i) :=
        Finset.sum_le_sum fun i _ ↦
          abs_weightedInner_le_mul_weightedNorm (hΦ i) (hv_meas i) (hw_meas i) (hv_int i) (hw_int i)
    _ ≤ vecWeightedNorm Φ v * vecWeightedNorm Φ w :=
        Real.sum_sqrt_mul_sqrt_le Finset.univ
          (fun i ↦ weightedNormSq_nonneg (hΦ i) (v i)) (fun i ↦ weightedNormSq_nonneg (hΦ i) (w i))

/-! ### 2. Iterated bivariate derivatives, compensated weights, and weighted energies -/

/-- Iterated meridional partial derivative $\partial_r^{q_r} \partial_z^{q_z} f$. -/
def bivDeriv (qr qz : ℕ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := partialRho^[qr] (partialZ^[qz] f)
theorem bivDeriv_def (qr qz : ℕ) (f : ℝ × ℝ → ℝ) :
    bivDeriv qr qz f = partialRho^[qr] (partialZ^[qz] f) := rfl
@[simp, grind =] theorem bivDeriv_zero_zero (f : ℝ × ℝ → ℝ) : bivDeriv 0 0 f = f := rfl
@[simp, grind =] theorem bivDeriv_succ_left (qr qz : ℕ) (f : ℝ × ℝ → ℝ) :
    bivDeriv (qr + 1) qz f = partialRho (bivDeriv qr qz f) :=
  Function.iterate_succ_apply' partialRho qr (partialZ^[qz] f)
@[simp, grind =] theorem bivDeriv_zero_succ (qz : ℕ) (f : ℝ × ℝ → ℝ) :
    bivDeriv 0 (qz + 1) f = partialZ (bivDeriv 0 qz f) := by
  simp only [bivDeriv_def, Function.iterate_zero, id_eq, Function.iterate_succ_apply']

/-- Scale-consistent perturbation $(\delta\omega, \partial_r \delta u, \partial_z \delta u)$. -/
def scaleConsistentVec (δω δu : ℝ × ℝ → ℝ) : Fin 3 → (ℝ × ℝ → ℝ) :=
  ![δω, partialRho δu, partialZ δu]
theorem scaleConsistentVec_def (δω δu : ℝ × ℝ → ℝ) :
    scaleConsistentVec δω δu = ![δω, partialRho δu, partialZ δu] := rfl
@[simp, grind =] theorem scaleConsistentVec_zero (δω δu : ℝ × ℝ → ℝ) :
    scaleConsistentVec δω δu 0 = δω := rfl
@[simp, grind =] theorem scaleConsistentVec_one (δω δu : ℝ × ℝ → ℝ) :
    scaleConsistentVec δω δu 1 = partialRho δu := rfl
@[simp, grind =] theorem scaleConsistentVec_two (δω δu : ℝ × ℝ → ℝ) :
    scaleConsistentVec δω δu 2 = partialZ δu := rfl

/-- Compensated higher-order weight $\Phi_{i,k}(q) = 1 + (r^2 + z^2)^k \Phi_i(q)$. -/
def compensatedWeight (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (i : Fin 3) (q : ℝ × ℝ) : ℝ :=
  1 + meridionalRhoSq q ^ k * Φ i q
theorem compensatedWeight_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (i : Fin 3) (q : ℝ × ℝ) :
    compensatedWeight Φ k i q = 1 + meridionalRhoSq q ^ k * Φ i q := rfl
@[simp, grind =] theorem compensatedWeight_apply (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (i : Fin 3)
    (q : ℝ × ℝ) : compensatedWeight Φ k i q = 1 + meridionalRhoSq q ^ k * Φ i q := rfl

/-- Unit lower bound $\Phi_{i,k}(q) \ge 1$ whenever $\Phi_i(q) \ge 0$. -/
theorem one_le_compensatedWeight {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {i : Fin 3} {q : ℝ × ℝ}
    (hΦ : 0 ≤ Φ i q) : 1 ≤ compensatedWeight Φ k i q := by
  rw [compensatedWeight_apply]; linarith [mul_nonneg (pow_nonneg (meridionalRhoSq_nonneg q) k) hΦ]

theorem compensatedWeight_nonneg_ae {Φ : Fin 3 → (ℝ × ℝ → ℝ)} (k : ℕ) {i : Fin 3}
    (hΦ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) :
    ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ compensatedWeight Φ k i q := by
  filter_upwards [hΦ] with q hq using by linarith [one_le_compensatedWeight (k := k) hq]

/-- Unweighted $L^2(\mathbb{D})$ integrability from $\Phi_{i,k}$-weighted square integrability. -/
theorem integrable_sq_of_integrable_compensatedWeight {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {i : Fin 3} {f : ℝ × ℝ → ℝ} (hΦ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hf : AEStronglyMeasurable f halfPlaneMeasure)
    (hint : Integrable (fun q ↦ f q ^ 2 * compensatedWeight Φ k i q) halfPlaneMeasure) :
    Integrable (fun q ↦ f q ^ 2 * 1) halfPlaneMeasure := by
  refine hint.mono' ((hf.pow 2).mul aestronglyMeasurable_const) ?_
  filter_upwards [hΦ] with q hq
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (f q), one_le_compensatedWeight (k := k) hq]

/-- Unit-floor comparison $\|f\|_1^2 \le \|f\|_{\Phi_{i,k}}^2$ on the meridional half-plane. -/
theorem weightedNormSq_one_le_compensatedWeight {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {i : Fin 3}
    {f : ℝ × ℝ → ℝ} (hΦ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hint : Integrable (fun q ↦ f q ^ 2 * compensatedWeight Φ k i q) halfPlaneMeasure) :
    weightedNormSq (fun _ ↦ 1) f ≤ weightedNormSq (compensatedWeight Φ k i) f := by
  by_cases h1 : Integrable (fun q ↦ f q ^ 2 * 1) halfPlaneMeasure
  · refine integral_mono_ae h1 hint ?_
    filter_upwards [hΦ] with q hq
    nlinarith [sq_nonneg (f q), one_le_compensatedWeight (k := k) hq]
  · rw [weightedNormSq_def, integral_undef h1]
    exact weightedNormSq_nonneg (compensatedWeight_nonneg_ae k hΦ) f

/-- Unit-floor comparison $\|f\|_{L^2(\mathbb{D})} \le \|f\|_{\Phi_{i,k}}$ on $\mathbb{D}$. -/
theorem weightedNorm_one_le_compensatedWeight {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {i : Fin 3}
    {f : ℝ × ℝ → ℝ} (hΦ : ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hint : Integrable (fun q ↦ f q ^ 2 * compensatedWeight Φ k i q) halfPlaneMeasure) :
    weightedNorm (fun _ ↦ 1) f ≤ weightedNorm (compensatedWeight Φ k i) f :=
  Real.sqrt_le_sqrt (weightedNormSq_one_le_compensatedWeight hΦ hint)

/-- Squared low-order weighted energy $\mathfrak{E}_0(v)^2 = \|v\|_\Phi^2$. -/
def lowOrderEnergySq (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := vecWeightedNormSq Φ v
theorem lowOrderEnergySq_def (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    lowOrderEnergySq Φ v = vecWeightedNormSq Φ v := rfl

/-- Low-order weighted energy $\mathfrak{E}_0(v) = \sqrt{\mathfrak{E}_0(v)^2}$. -/
def lowOrderEnergy (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := Real.sqrt (lowOrderEnergySq Φ v)
theorem lowOrderEnergy_def (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    lowOrderEnergy Φ v = Real.sqrt (lowOrderEnergySq Φ v) := rfl
theorem lowOrderEnergy_eq_vecWeightedNorm (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) :
    lowOrderEnergy Φ v = vecWeightedNorm Φ v := rfl

/-- Squared high-order weighted energy
$\mathfrak{H}_k(v)^2 = \sum_{i=0}^2 \sum_{q=0}^k
\|\partial_r^q \partial_z^{k-q} v_i\|_{\Phi_{i,k}}^2$. -/
def highOrderEnergySq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
    weightedNormSq (compensatedWeight Φ k i) (bivDeriv q (k - q) (v i))
theorem highOrderEnergySq_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    highOrderEnergySq Φ k v = ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
      weightedNormSq (compensatedWeight Φ k i) (bivDeriv q (k - q) (v i)) := rfl

/-- High-order weighted energy $\mathfrak{H}_k(v) = \sqrt{\mathfrak{H}_k(v)^2}$. -/
def highOrderEnergy (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  Real.sqrt (highOrderEnergySq Φ k v)
theorem highOrderEnergy_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    highOrderEnergy Φ k v = Real.sqrt (highOrderEnergySq Φ k v) := rfl

/-- Squared full energy $\mathfrak{E}_k(v)^2 = \mathfrak{E}_0(v)^2 + \mu_k \mathfrak{H}_k(v)^2$. -/
def fullEnergySq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ) (v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  lowOrderEnergySq Φ v + μ_k * highOrderEnergySq Φ k v
theorem fullEnergySq_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    fullEnergySq Φ k μ_k v = lowOrderEnergySq Φ v + μ_k * highOrderEnergySq Φ k v := rfl

/-- Full weighted energy $\mathfrak{E}_k(v) = \sqrt{\mathfrak{E}_k(v)^2}$. -/
def fullEnergy (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ) (v : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  Real.sqrt (fullEnergySq Φ k μ_k v)
theorem fullEnergy_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : fullEnergy Φ k μ_k v = Real.sqrt (fullEnergySq Φ k μ_k v) := rfl

theorem lowOrderEnergySq_nonneg {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    0 ≤ lowOrderEnergySq Φ v := vecWeightedNormSq_nonneg hΦ v
theorem lowOrderEnergy_nonneg (Φ v : Fin 3 → (ℝ × ℝ → ℝ)) : 0 ≤ lowOrderEnergy Φ v :=
  Real.sqrt_nonneg _
theorem lowOrderEnergy_sq {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    lowOrderEnergy Φ v ^ 2 = lowOrderEnergySq Φ v := Real.sq_sqrt (lowOrderEnergySq_nonneg hΦ v)
theorem highOrderEnergySq_nonneg {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    0 ≤ highOrderEnergySq Φ k v :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun m _ ↦
    weightedNormSq_nonneg (compensatedWeight_nonneg_ae k (hΦ i)) (bivDeriv m (k - m) (v i))
theorem highOrderEnergy_nonneg (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    0 ≤ highOrderEnergy Φ k v := Real.sqrt_nonneg _
theorem highOrderEnergy_sq {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    highOrderEnergy Φ k v ^ 2 = highOrderEnergySq Φ k v :=
  Real.sq_sqrt (highOrderEnergySq_nonneg hΦ k v)
theorem fullEnergySq_nonneg {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 ≤ μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    0 ≤ fullEnergySq Φ k μ_k v :=
  add_nonneg (lowOrderEnergySq_nonneg hΦ v) (mul_nonneg hμ (highOrderEnergySq_nonneg hΦ k v))
theorem fullEnergy_nonneg (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) : 0 ≤ fullEnergy Φ k μ_k v := Real.sqrt_nonneg _

/-- Squaring `fullEnergy` recovers `fullEnergySq` for $\mu_k \ge 0$ and a.e.-nonnegative weights. -/
theorem fullEnergy_sq {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 ≤ μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    fullEnergy Φ k μ_k v ^ 2 = fullEnergySq Φ k μ_k v :=
  Real.sq_sqrt (fullEnergySq_nonneg hμ hΦ v)
theorem fullEnergy_sq_eq_add {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 ≤ μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    fullEnergy Φ k μ_k v ^ 2 = lowOrderEnergy Φ v ^ 2 + μ_k * highOrderEnergy Φ k v ^ 2 := by
  rw [fullEnergy_sq hμ hΦ, lowOrderEnergy_sq hΦ, highOrderEnergy_sq hΦ, fullEnergySq_def]

/-- Low-order energy is bounded by full energy when $\mu_k \ge 0$ and $\Phi_i \ge 0$ a.e. -/
theorem lowOrderEnergy_le_fullEnergy {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 ≤ μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    lowOrderEnergy Φ v ≤ fullEnergy Φ k μ_k v := by
  refine Real.sqrt_le_sqrt ?_
  rw [fullEnergySq_def]; linarith [mul_nonneg hμ (highOrderEnergySq_nonneg hΦ k v)]

/-- High-order energy bound $\mathfrak{H}_k(v) \le \mathfrak{E}_k(v) / \sqrt{\mu_k}$. -/
theorem highOrderEnergy_le_fullEnergy_div_sqrt {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 < μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (v : Fin 3 → (ℝ × ℝ → ℝ)) :
    highOrderEnergy Φ k v ≤ fullEnergy Φ k μ_k v / Real.sqrt μ_k := by
  rw [highOrderEnergy_def, fullEnergy_def, ← Real.sqrt_div (fullEnergySq_nonneg hμ.le hΦ v)]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ hμ, fullEnergySq_def, mul_comm]; linarith [lowOrderEnergySq_nonneg hΦ v]

/-- **Two-radii weighted ball containment**: if $\mu_k > 0$,
$\delta \le \min(\delta_0, \sqrt{\mu_k}\,\delta_k)$, and $\Phi_i \ge 0$ a.e., then
$\mathfrak{E}_k(v) < \delta$ implies $\mathfrak{E}_0(v) < \delta_0$ and
$\mathfrak{H}_k(v) < \delta_k$. -/
theorem lowOrderEnergy_lt_and_highOrderEnergy_lt_of_fullEnergy_lt
    {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k δ δ₀ δ_k : ℝ} {v : Fin 3 → (ℝ × ℝ → ℝ)}
    (hμ : 0 < μ_k) (hδ : δ ≤ min δ₀ (Real.sqrt μ_k * δ_k))
    (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q) (hv : fullEnergy Φ k μ_k v < δ) :
    lowOrderEnergy Φ v < δ₀ ∧ highOrderEnergy Φ k v < δ_k := by
  have hsqrt_pos : 0 < Real.sqrt μ_k := Real.sqrt_pos.mpr hμ
  refine ⟨(lowOrderEnergy_le_fullEnergy hμ.le hΦ v).trans_lt (hv.trans_le (le_min_iff.mp hδ).1), ?_⟩
  calc highOrderEnergy Φ k v
      ≤ fullEnergy Φ k μ_k v / Real.sqrt μ_k := highOrderEnergy_le_fullEnergy_div_sqrt hμ hΦ v
    _ < δ / Real.sqrt μ_k := div_lt_div_of_pos_right hv hsqrt_pos
    _ ≤ δ_k := (div_le_iff₀' hsqrt_pos).mpr (le_min_iff.mp hδ).2

/-! ### 3. Weight admissibility constraints and 2D near-origin power-law integrability -/

/-- Uniform positive coercivity floor $\Phi_i \ge C_{\mathrm{floor}} > 0$ a.e. on $\mathbb{D}$. -/
def HasWeightCoercivityFloor (C_floor : ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)) : Prop :=
  0 < C_floor ∧ ∀ i, ∀ᵐ q ∂halfPlaneMeasure, C_floor ≤ Φ i q
@[simp, grind =] theorem hasWeightCoercivityFloor_iff (C_floor : ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)) :
    HasWeightCoercivityFloor C_floor Φ ↔
      0 < C_floor ∧ ∀ i, ∀ᵐ q ∂halfPlaneMeasure, C_floor ≤ Φ i q := Iff.rfl

theorem HasWeightCoercivityFloor.ae_nonneg {C_floor : ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)}
    (h : HasWeightCoercivityFloor C_floor Φ) :
    ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q := fun i ↦ by
  filter_upwards [h.2 i] with q hq using by linarith [h.1]

/-- Coercivity lower bound $C_{\mathrm{floor}} \|f\|_1^2 \le \|f\|_{\Phi_i}^2$. -/
theorem HasWeightCoercivityFloor.mul_weightedNormSq_one_le {C_floor : ℝ}
    {Φ : Fin 3 → (ℝ × ℝ → ℝ)} (h : HasWeightCoercivityFloor C_floor Φ) (i : Fin 3)
    {f : ℝ × ℝ → ℝ} (hint : Integrable (fun q ↦ f q ^ 2 * Φ i q) halfPlaneMeasure) :
    C_floor * weightedNormSq (fun _ ↦ 1) f ≤ weightedNormSq (Φ i) f := by
  by_cases h1 : Integrable (fun q ↦ f q ^ 2 * 1) halfPlaneMeasure
  · rw [weightedNormSq_def, ← integral_const_mul]
    refine integral_mono_ae (h1.const_mul C_floor) hint ?_
    filter_upwards [h.2 i] with q hq using by nlinarith [sq_nonneg (f q)]
  · rw [weightedNormSq_def, integral_undef h1, mul_zero]
    exact weightedNormSq_nonneg (h.ae_nonneg i) f

/-- Far-field quadratic growth $\min(\Phi_1(q), \Phi_2(q)) \ge c_{\mathrm{growth}} \rho(q)$
for $q \in \mathbb{D}$ with $\rho(q) \ge \rho_{\mathrm{growth}} > 0$. -/
def HasFarFieldVelocityGrowth (ρ_growth c_growth : ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)) : Prop :=
  0 < ρ_growth ∧ 0 < c_growth ∧ ∀ q : ℝ × ℝ, 0 ≤ q.1 → ρ_growth ≤ meridionalRhoSq q →
    c_growth * meridionalRhoSq q ≤ min (Φ 1 q) (Φ 2 q)
@[simp, grind =] theorem hasFarFieldVelocityGrowth_iff (ρ_growth c_growth : ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) :
    HasFarFieldVelocityGrowth ρ_growth c_growth Φ ↔
      0 < ρ_growth ∧ 0 < c_growth ∧ ∀ q : ℝ × ℝ, 0 ≤ q.1 → ρ_growth ≤ meridionalRhoSq q →
        c_growth * meridionalRhoSq q ≤ min (Φ 1 q) (Φ 2 q) := Iff.rfl

/-- Evenness in the radial coordinate $r$: $f(-r, z) = f(r, z)$ for all $r, z \in \mathbb{R}$. -/
def IsRadiallyEven (f : ℝ × ℝ → ℝ) : Prop := ∀ r z : ℝ, f (-r, z) = f (r, z)
@[simp, grind =] theorem isRadiallyEven_iff (f : ℝ × ℝ → ℝ) :
    IsRadiallyEven f ↔ ∀ r z : ℝ, f (-r, z) = f (r, z) := Iff.rfl

theorem isRadiallyEven_meridionalRhoSq : IsRadiallyEven meridionalRhoSq := by
  intro r z; simp [meridionalRhoSq_apply]

private lemma meridionalRhoSq_polarCoord_symm (u : ℝ × ℝ) :
    meridionalRhoSq (polarCoord.symm u) = u.1 ^ 2 := by
  simp only [polarCoord_symm_apply, meridionalRhoSq_apply]
  calc (u.1 * Real.cos u.2) ^ 2 + (u.1 * Real.sin u.2) ^ 2
      = u.1 ^ 2 * (Real.cos u.2 ^ 2 + Real.sin u.2 ^ 2) := by ring
    _ = u.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- **Two-dimensional near-origin power-law local integrability** on the closed disk
$\{q \in \mathbb{R}^2 : r^2 + z^2 \le \rho_0\}$ for $p < 1$ and $\rho_0 > 0$. -/
theorem integrableOn_meridionalRhoSq_neg_rpow_disk {p ρ₀ : ℝ} (hp : p < 1) (hρ₀ : 0 < ρ₀) :
    IntegrableOn (fun q : ℝ × ℝ ↦ meridionalRhoSq q ^ (-p))
      {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀} volume := by
  set S : Set (ℝ × ℝ) := {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀}
  have hρ_meas : Measurable meridionalRhoSq :=
    (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
  have hS_meas : MeasurableSet S := measurableSet_le hρ_meas measurable_const
  refine ⟨(hρ_meas.pow_const (-p)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun q ↦
    Real.rpow_nonneg (meridionalRhoSq_nonneg q) (-p))]
  rw [← lintegral_indicator hS_meas, ← lintegral_comp_polarCoord_symm]
  set R := Real.sqrt ρ₀
  have hr_int : IntegrableOn (fun r : ℝ ↦ r ^ (1 - 2 * p)) (Ioc 0 R) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - 2 * p)).1
  have hr_lt : ∫⁻ r in Ioc 0 R, ENNReal.ofReal (r ^ (1 - 2 * p)) ∂volume < ⊤ := by
    refine (hasFiniteIntegral_iff_ofReal ?_).mp hr_int.2
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with r hr using
      Real.rpow_nonneg hr.1.le _
  have hrect_meas : MeasurableSet (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hrect_lt : ∫⁻ u in Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (u.1 ^ (1 - 2 * p)) ∂volume < ⊤ := by
    have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) =
        (volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) :=
      (Measure.prod_restrict (Ioc 0 R) (Ioo (-Real.pi) Real.pi)).symm
    have h1 := lintegral_prod_mul
      (μ := volume.restrict (Ioc 0 R)) (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      ((measurable_id.pow_const (1 - 2 * p)).ennreal_ofReal.aemeasurable)
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [id_eq, mul_one, setLIntegral_one] at h1
    rw [hprod_eq, h1]; exact ENNReal.mul_lt_top hr_lt measure_Ioo_lt_top
  rw [← lintegral_indicator hrect_meas] at hrect_lt
  have heq : ∫⁻ u in polarCoord.target,
      ENNReal.ofReal u.1 • S.indicator
        (fun q ↦ ENNReal.ofReal (meridionalRhoSq q ^ (-p))) (polarCoord.symm u) =
      ∫⁻ u, (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi).indicator
        (fun u : ℝ × ℝ ↦ ENNReal.ofReal (u.1 ^ (1 - 2 * p))) u := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ polarCoord.target
    · simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hu
      rw [indicator_of_mem (show u ∈ polarCoord.target from hu)]
      have hρ_symm := meridionalRhoSq_polarCoord_symm u
      have hmem_iff : polarCoord.symm u ∈ S ↔ u.1 ≤ R := by
        simp only [S, Set.mem_ofPred_eq, hρ_symm, R]
        exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h,
          fun h ↦ (pow_le_pow_left₀ hu.1.le h 2).trans_eq (Real.sq_sqrt hρ₀.le)⟩
      by_cases hur : u.1 ≤ R
      · have hu_rect : u ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hu.1, hur⟩, hu.2⟩
        rw [indicator_of_mem (hmem_iff.mpr hur), indicator_of_mem hu_rect, smul_eq_mul,
          ← ENNReal.ofReal_mul hu.1.le, hρ_symm]
        congr 1
        calc u.1 * (u.1 ^ 2) ^ (-p)
            = u.1 ^ (1 : ℝ) * (u.1 ^ (2 : ℝ)) ^ (-p) := by rw [Real.rpow_one, Real.rpow_two]
          _ = u.1 ^ (1 : ℝ) * u.1 ^ (2 * (-p)) := by rw [← Real.rpow_mul hu.1.le]
          _ = u.1 ^ (1 - 2 * p) := by rw [← Real.rpow_add hu.1]; ring_nf
      · have hu_nrect : u ∉ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hur h.1.2
        rw [indicator_of_notMem (mt hmem_iff.mp hur), indicator_of_notMem hu_nrect, smul_zero]
    · have hu_nrect : u ∉ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hu ⟨h.1.1, h.2⟩
      rw [indicator_of_notMem hu, indicator_of_notMem hu_nrect]
  exact heq ▸ hrect_lt

/-- **Two-dimensional near-origin power-law local integrability** on the meridional half-disk
$\{q \in \mathbb{R}^2 : 0 \le r \text{ and } r^2 + z^2 \le \rho_0\}$ for $p < 1$ and
$\rho_0 > 0$. -/
theorem integrableOn_meridionalRhoSq_neg_rpow {p ρ₀ : ℝ} (hp : p < 1) (hρ₀ : 0 < ρ₀) :
    IntegrableOn (fun q : ℝ × ℝ ↦ meridionalRhoSq q ^ (-p))
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ meridionalRhoSq q ≤ ρ₀} volume :=
  (integrableOn_meridionalRhoSq_neg_rpow_disk hp hρ₀).mono_set fun _ hq ↦ hq.2

/-- **Near-origin admissibility criterion**: any measurable nonnegative weight $\varphi$ bounded by
$C\,(r^2 + z^2)^{-p}$ ($p < 1$) on $0 < r^2 + z^2 \le \rho_0$ is locally integrable on
$\{q : r^2 + z^2 \le \rho_0\}$ with respect to `halfPlaneMeasure`. -/
theorem integrableOn_of_le_const_mul_meridionalRhoSq_neg_rpow
    {φ : ℝ × ℝ → ℝ} {C p ρ₀ : ℝ} (hp : p < 1) (hρ₀ : 0 < ρ₀)
    (hφ_meas : AEStronglyMeasurable φ halfPlaneMeasure)
    (hφ_nonneg : ∀ q : ℝ × ℝ, 0 ≤ q.1 → meridionalRhoSq q ≤ ρ₀ → 0 ≤ φ q)
    (hφ_bound : ∀ q : ℝ × ℝ, 0 ≤ q.1 → 0 < meridionalRhoSq q → meridionalRhoSq q ≤ ρ₀ →
      φ q ≤ C * meridionalRhoSq q ^ (-p)) :
    IntegrableOn φ {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀} halfPlaneMeasure := by
  have hρ_meas : Measurable meridionalRhoSq :=
    (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
  have hS_meas : MeasurableSet {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀} :=
    measurableSet_le hρ_meas measurable_const
  have hdom : IntegrableOn (fun q : ℝ × ℝ ↦ |C| * meridionalRhoSq q ^ (-p))
      {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀} halfPlaneMeasure := by
    rw [IntegrableOn, halfPlaneMeasure_def, Measure.restrict_restrict hS_meas]
    have hset : {q : ℝ × ℝ | meridionalRhoSq q ≤ ρ₀} ∩ {q : ℝ × ℝ | 0 ≤ q.1} =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ meridionalRhoSq q ≤ ρ₀} := by ext q; simp [and_comm]
    rw [hset]; exact (integrableOn_meridionalRhoSq_neg_rpow hp hρ₀).const_mul |C|
  have hzero_ae : ∀ᵐ q ∂halfPlaneMeasure, q ≠ 0 := by
    rw [ae_iff, halfPlaneMeasure_def, show {q : ℝ × ℝ | ¬q ≠ 0} = {0} by ext q; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton 0)) bot_le
  refine hdom.mono' hφ_meas.restrict ?_
  filter_upwards [ae_restrict_of_ae hzero_ae,
    ae_restrict_of_ae (self_mem_ae_restrict measurableSet_halfPlane),
    self_mem_ae_restrict hS_meas] with q hq_ne hq_r hq_rho
  rw [Real.norm_of_nonneg (hφ_nonneg q hq_r hq_rho)]
  have hρ_pos : 0 < meridionalRhoSq q := meridionalRhoSq_pos_iff.mpr hq_ne
  exact (hφ_bound q hq_r hρ_pos hq_rho).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hρ_pos.le _))

/-- Concrete smooth quadratic admissible weight $\Phi_i(r, z) = 1 + r^2 + z^2$. -/
def smoothQuadraticWeight : Fin 3 → (ℝ × ℝ → ℝ) := fun _ q ↦ 1 + meridionalRhoSq q
@[simp, grind =] theorem smoothQuadraticWeight_apply (i : Fin 3) (q : ℝ × ℝ) :
    smoothQuadraticWeight i q = 1 + meridionalRhoSq q := rfl

/-- `smoothQuadraticWeight` satisfies coercivity floor, far-field growth, and radial evenness. -/
theorem admissible_smoothQuadraticWeight :
    HasWeightCoercivityFloor 1 smoothQuadraticWeight ∧
      HasFarFieldVelocityGrowth 1 1 smoothQuadraticWeight ∧
      ∀ i, IsRadiallyEven (smoothQuadraticWeight i) := by
  refine ⟨⟨one_pos, fun _ ↦ Eventually.of_forall fun q ↦ ?_⟩,
    ⟨one_pos, one_pos, fun q _ _ ↦ ?_⟩, fun _ r z ↦ ?_⟩
  · simp only [smoothQuadraticWeight_apply]; linarith [meridionalRhoSq_nonneg q]
  · simp only [smoothQuadraticWeight_apply, min_self, one_mul]; linarith
  · simp [smoothQuadraticWeight_apply]

/-- Concrete singular near-origin admissible weight $1 + (r^2 + z^2)^{-1/2} + r^2 + z^2$. -/
def singularOriginWeight : Fin 3 → (ℝ × ℝ → ℝ) :=
  fun _ q ↦ 1 + meridionalRhoSq q ^ (-(1 / 2 : ℝ)) + meridionalRhoSq q
@[simp, grind =] theorem singularOriginWeight_apply (i : Fin 3) (q : ℝ × ℝ) :
    singularOriginWeight i q =
      1 + meridionalRhoSq q ^ (-(1 / 2 : ℝ)) + meridionalRhoSq q := rfl

/-- `singularOriginWeight` satisfies coercivity floor, far-field growth, radial evenness, and
near-origin local integrability simultaneously. -/
theorem admissible_singularOriginWeight :
    HasWeightCoercivityFloor 1 singularOriginWeight ∧
      HasFarFieldVelocityGrowth 1 1 singularOriginWeight ∧
      (∀ i, IsRadiallyEven (singularOriginWeight i)) ∧
      ∀ i, IntegrableOn (singularOriginWeight i)
        {q : ℝ × ℝ | meridionalRhoSq q ≤ 1} halfPlaneMeasure := by
  refine ⟨⟨one_pos, fun _ ↦ Eventually.of_forall fun q ↦ ?_⟩,
    ⟨one_pos, one_pos, fun q _ _ ↦ ?_⟩, fun _ r z ↦ ?_, fun i ↦ ?_⟩
  · simp only [singularOriginWeight_apply]
    linarith [Real.rpow_nonneg (meridionalRhoSq_nonneg q) (-(1 / 2 : ℝ)), meridionalRhoSq_nonneg q]
  · simp only [singularOriginWeight_apply, min_self, one_mul]
    linarith [Real.rpow_nonneg (meridionalRhoSq_nonneg q) (-(1 / 2 : ℝ))]
  · simp [singularOriginWeight_apply]
  · have hmeas_rho : Measurable meridionalRhoSq :=
      (measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)
    have hmeas : Measurable (singularOriginWeight i) :=
      (measurable_const.add (hmeas_rho.pow_const _)).add hmeas_rho
    refine integrableOn_of_le_const_mul_meridionalRhoSq_neg_rpow (C := 3) (p := 1 / 2)
      (by norm_num) one_pos hmeas.aestronglyMeasurable (fun q _ _ ↦ ?_) (fun q _ hpos hle ↦ ?_)
    · simp only [singularOriginWeight_apply]
      linarith [Real.rpow_nonneg (meridionalRhoSq_nonneg q) (-(1 / 2 : ℝ)),
        meridionalRhoSq_nonneg q]
    · simp only [singularOriginWeight_apply]
      have hge1 : 1 ≤ meridionalRhoSq q ^ (-(1 / 2 : ℝ)) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hpos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      linarith

/-! ### 4. PDE residual constants and the Cauchy–Schwarz residual pairing bound -/

/-- Squared low-order residual constant $\Lambda_{\mathcal{R},\Phi}^2 = \|\mathcal{R}\|_\Phi^2$. -/
def residualLowConstSq (Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := vecWeightedNormSq Φ R_vec
theorem residualLowConstSq_def (Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)) :
    residualLowConstSq Φ R_vec = vecWeightedNormSq Φ R_vec := rfl

/-- Low-order PDE residual constant $\Lambda_{\mathcal{R},\Phi} = \mathfrak{E}_0(\mathcal{R})$. -/
def residualLowConst (Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := lowOrderEnergy Φ R_vec
theorem residualLowConst_def (Φ R_vec : Fin 3 → (ℝ × ℝ → ℝ)) :
    residualLowConst Φ R_vec = lowOrderEnergy Φ R_vec := rfl

/-- Squared high-order residual $\Lambda_{D\mathcal{R}}^2 = \mathfrak{H}_k(\mathcal{R})^2$. -/
def residualHighConstSq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  highOrderEnergySq Φ k R_vec
theorem residualHighConstSq_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) :
    residualHighConstSq Φ k R_vec = highOrderEnergySq Φ k R_vec := rfl

/-- High-order PDE residual constant $\Lambda_{D\mathcal{R}} = \mathfrak{H}_k(\mathcal{R})$. -/
def residualHighConst (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ :=
  highOrderEnergy Φ k R_vec
theorem residualHighConst_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : residualHighConst Φ k R_vec = highOrderEnergy Φ k R_vec := rfl

/-- Squared total residual constant $\Lambda_{\mathcal{R}}^2 = \mathfrak{E}_k(\mathcal{R})^2$. -/
def residualTotalConstSq (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := fullEnergySq Φ k μ_k R_vec
theorem residualTotalConstSq_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) :
    residualTotalConstSq Φ k μ_k R_vec = fullEnergySq Φ k μ_k R_vec := rfl

/-- Total PDE residual constant $\Lambda_{\mathcal{R}} = \mathfrak{E}_k(\mathcal{R})$. -/
def residualTotalConst (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) : ℝ := fullEnergy Φ k μ_k R_vec
theorem residualTotalConst_def (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (μ_k : ℝ)
    (R_vec : Fin 3 → (ℝ × ℝ → ℝ)) :
    residualTotalConst Φ k μ_k R_vec = fullEnergy Φ k μ_k R_vec := rfl

/-- **Residual pairing Cauchy–Schwarz bound**: the combined low-order and $\mu_k$-weighted
top-order inner product of $\mathcal{R}$ against $v$ is bounded by
$\Lambda_{\mathcal{R}} \mathfrak{E}_k(v)$. -/
theorem abs_residual_pairing_le_residualTotalConst_mul_fullEnergy
    {Φ R_vec v : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {μ_k : ℝ}
    (hμ : 0 ≤ μ_k) (hΦ : ∀ i, ∀ᵐ q ∂halfPlaneMeasure, 0 ≤ Φ i q)
    (hR_meas : ∀ i, AEStronglyMeasurable (fun q ↦ R_vec i q * Real.sqrt (Φ i q)) halfPlaneMeasure)
    (hv_meas : ∀ i, AEStronglyMeasurable (fun q ↦ v i q * Real.sqrt (Φ i q)) halfPlaneMeasure)
    (hR_int : ∀ i, Integrable (fun q ↦ R_vec i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hv_int : ∀ i, Integrable (fun q ↦ v i q ^ 2 * Φ i q) halfPlaneMeasure)
    (hDR_meas : ∀ i, ∀ q ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun x ↦ bivDeriv q (k - q) (R_vec i) x * Real.sqrt (compensatedWeight Φ k i x))
      halfPlaneMeasure)
    (hDv_meas : ∀ i, ∀ q ∈ Finset.range (k + 1), AEStronglyMeasurable
      (fun x ↦ bivDeriv q (k - q) (v i) x * Real.sqrt (compensatedWeight Φ k i x))
      halfPlaneMeasure)
    (hDR_int : ∀ i, ∀ q ∈ Finset.range (k + 1), Integrable
      (fun x ↦ bivDeriv q (k - q) (R_vec i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure)
    (hDv_int : ∀ i, ∀ q ∈ Finset.range (k + 1), Integrable
      (fun x ↦ bivDeriv q (k - q) (v i) x ^ 2 * compensatedWeight Φ k i x) halfPlaneMeasure) :
    |vecWeightedInner Φ R_vec v +
      μ_k * ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
        weightedInner (compensatedWeight Φ k i)
          (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))| ≤
      residualTotalConst Φ k μ_k R_vec * fullEnergy Φ k μ_k v := by
  have hlow : |vecWeightedInner Φ R_vec v| ≤ residualLowConst Φ R_vec * lowOrderEnergy Φ v :=
    abs_vecWeightedInner_le hΦ hR_meas hv_meas hR_int hv_int
  have hhigh : |∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
        weightedInner (compensatedWeight Φ k i)
          (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))| ≤
      residualHighConst Φ k R_vec * highOrderEnergy Φ k v := by
    calc |∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
          weightedInner (compensatedWeight Φ k i)
            (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))|
        ≤ ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
            weightedNorm (compensatedWeight Φ k i) (bivDeriv q (k - q) (R_vec i)) *
              weightedNorm (compensatedWeight Φ k i) (bivDeriv q (k - q) (v i)) :=
          ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun q hq ↦
              abs_weightedInner_le_mul_weightedNorm (compensatedWeight_nonneg_ae k (hΦ i))
                (hDR_meas i q hq) (hDv_meas i q hq) (hDR_int i q hq) (hDv_int i q hq))
      _ = ∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (k + 1),
            weightedNorm (compensatedWeight Φ k p.1) (bivDeriv p.2 (k - p.2) (R_vec p.1)) *
              weightedNorm (compensatedWeight Φ k p.1) (bivDeriv p.2 (k - p.2) (v p.1)) := by
          rw [Finset.sum_product]
      _ ≤ Real.sqrt (∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (k + 1),
              weightedNormSq (compensatedWeight Φ k p.1) (bivDeriv p.2 (k - p.2) (R_vec p.1))) *
            Real.sqrt (∑ p ∈ (Finset.univ : Finset (Fin 3)) ×ˢ Finset.range (k + 1),
              weightedNormSq (compensatedWeight Φ k p.1) (bivDeriv p.2 (k - p.2) (v p.1))) :=
          Real.sum_sqrt_mul_sqrt_le _
            (fun p ↦ weightedNormSq_nonneg (compensatedWeight_nonneg_ae k (hΦ p.1)) _)
            (fun p ↦ weightedNormSq_nonneg (compensatedWeight_nonneg_ae k (hΦ p.1)) _)
      _ = residualHighConst Φ k R_vec * highOrderEnergy Φ k v := by
          simp only [residualHighConst_def, highOrderEnergy_def, highOrderEnergySq_def,
            Finset.sum_product]
  have hcomb : residualLowConst Φ R_vec * lowOrderEnergy Φ v +
      μ_k * (residualHighConst Φ k R_vec * highOrderEnergy Φ k v) ≤
      residualTotalConst Φ k μ_k R_vec * fullEnergy Φ k μ_k v := by
    let A₁ := residualLowConst Φ R_vec
    let B₁ := lowOrderEnergy Φ v
    let A₂ := residualHighConst Φ k R_vec
    let B₂ := highOrderEnergy Φ k v
    have hsq_le : (A₁ * B₁ + μ_k * (A₂ * B₂)) ^ 2 ≤
        fullEnergySq Φ k μ_k R_vec * fullEnergySq Φ k μ_k v := by
      have hA₁ : A₁ ^ 2 = lowOrderEnergySq Φ R_vec := lowOrderEnergy_sq hΦ R_vec
      have hB₁ : B₁ ^ 2 = lowOrderEnergySq Φ v := lowOrderEnergy_sq hΦ v
      have hA₂ : A₂ ^ 2 = highOrderEnergySq Φ k R_vec := highOrderEnergy_sq hΦ k R_vec
      have hB₂ : B₂ ^ 2 = highOrderEnergySq Φ k v := highOrderEnergy_sq hΦ k v
      rw [fullEnergySq_def, fullEnergySq_def, ← hA₁, ← hB₁, ← hA₂, ← hB₂]
      nlinarith [mul_nonneg hμ (sq_nonneg (A₁ * B₂ - A₂ * B₁))]
    rw [residualTotalConst_def, fullEnergy_def, fullEnergy_def,
      ← Real.sqrt_mul (fullEnergySq_nonneg hμ hΦ R_vec)]
    exact Real.le_sqrt_of_sq_le hsq_le
  calc |vecWeightedInner Φ R_vec v +
        μ_k * ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
          weightedInner (compensatedWeight Φ k i)
            (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))|
      ≤ |vecWeightedInner Φ R_vec v| +
          |μ_k * ∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
            weightedInner (compensatedWeight Φ k i)
              (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))| := abs_add_le _ _
    _ = |vecWeightedInner Φ R_vec v| +
          μ_k * |∑ i : Fin 3, ∑ q ∈ Finset.range (k + 1),
            weightedInner (compensatedWeight Φ k i)
              (bivDeriv q (k - q) (R_vec i)) (bivDeriv q (k - q) (v i))| := by
        rw [abs_mul, abs_of_nonneg hμ]
    _ ≤ residualLowConst Φ R_vec * lowOrderEnergy Φ v +
          μ_k * (residualHighConst Φ k R_vec * highOrderEnergy Φ k v) :=
        add_le_add hlow (mul_le_mul_of_nonneg_left hhigh hμ)
    _ ≤ residualTotalConst Φ k μ_k R_vec * fullEnergy Φ k μ_k v := hcomb

/-! ### 5. Exponential energy decay from linear differential inequalities -/

/-- **Exponential differential energy decay on $[0, T]$**: if $E(t) \ge 0$ on $[0, T]$,
$t \mapsto E(t)^2$ is continuous on $[0, T]$ and differentiable on $(0, T)$ with derivative
$F'(t)$ satisfying $\frac{1}{2} F'(t) \le -\gamma E(t)^2$, then
$E(t) \le e^{-\gamma t} E(0)$ for all $t \in [0, T]$. -/
theorem energy_le_exp_neg_mul_of_half_deriv_sq_le
    {E F' : ℝ → ℝ} {T γ : ℝ}
    (hE_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Icc 0 T))
    (hE_deriv : ∀ t ∈ Ioo 0 T, HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Icc 0 T) t)
    (hE_decay : ∀ t ∈ Ioo 0 T, (1 / 2 : ℝ) * F' t ≤ -γ * E t ^ 2) :
    ∀ t ∈ Icc 0 T, E t ≤ Real.exp (-γ * t) * E 0 := by
  intro t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  let G : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * E s ^ 2
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hE_cont
  have hG_anti : AntitoneOn G (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (f' := fun s ↦ Real.exp (2 * γ * s) * (2 * γ * 1) * E s ^ 2 + Real.exp (2 * γ * s) * F' s)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs ⊢
      have hexp : HasDerivWithinAt (fun u ↦ Real.exp (2 * γ * u))
          (Real.exp (2 * γ * s) * (2 * γ * 1)) (Ioo 0 T) s :=
        (((hasDerivAt_id s).const_mul (2 * γ)).exp).hasDerivWithinAt
      exact hexp.fun_mul ((hE_deriv s hs).mono Ioo_subset_Icc_self)
    · rw [interior_Icc] at hs
      nlinarith [hE_decay s hs, (Real.exp_pos (2 * γ * s)).le]
  have hGt_le : G t ≤ G 0 := hG_anti h0_mem ht ht.1
  dsimp only [G] at hGt_le
  rw [mul_zero, Real.exp_zero, one_mul] at hGt_le
  have hsq_le : E t ^ 2 ≤ (Real.exp (-γ * t) * E 0) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hGt_le (Real.exp_pos (-2 * γ * t)).le
    have h1 : Real.exp (-2 * γ * t) * (Real.exp (2 * γ * t) * E t ^ 2) = E t ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
    have h2 : Real.exp (-2 * γ * t) * E 0 ^ 2 = (Real.exp (-γ * t) * E 0) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have hEt_nn : 0 ≤ E t := hE_nonneg t ht
  have hrhs_nn : 0 ≤ Real.exp (-γ * t) * E 0 :=
    mul_nonneg (Real.exp_pos _).le (hE_nonneg 0 h0_mem)
  nlinarith [sq_nonneg (E t + Real.exp (-γ * t) * E 0)]

/-- **Exponential differential energy decay on $[0, \infty)$**: if $E(t) \ge 0$ for all $t \ge 0$,
$t \mapsto E(t)^2$ is continuous on $[0, \infty)$, and for all $t > 0$ its derivative $F'(t)$
satisfies $\frac{1}{2} F'(t) \le -\gamma E(t)^2$, then $E(t) \le e^{-\gamma t} E(0)$ for all
$t \ge 0$. -/
theorem energy_le_exp_neg_mul_of_half_deriv_sq_le_Ici
    {E F' : ℝ → ℝ} {γ : ℝ}
    (hE_nonneg : ∀ t ≥ 0, 0 ≤ E t)
    (hE_cont : ContinuousOn (fun t ↦ E t ^ 2) (Ici 0))
    (hE_deriv : ∀ t > 0, HasDerivWithinAt (fun s ↦ E s ^ 2) (F' t) (Ici 0) t)
    (hE_decay : ∀ t > 0, (1 / 2 : ℝ) * F' t ≤ -γ * E t ^ 2) :
    ∀ t ≥ 0, E t ≤ Real.exp (-γ * t) * E 0 := by
  intro t ht
  exact energy_le_exp_neg_mul_of_half_deriv_sq_le
    (fun s hs ↦ hE_nonneg s hs.1)
    (hE_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hE_deriv s hs.1).mono Icc_subset_Ici_self)
    (fun s hs ↦ hE_decay s hs.1)
    t ⟨ht, le_rfl⟩
end Papers.arxiv_2609_10867
end
