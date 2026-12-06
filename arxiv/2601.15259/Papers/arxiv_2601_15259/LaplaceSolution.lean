module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Papers.arxiv_2601_15259.LaplaceDuhamel

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Quotients $W_1, W_2$ and Explicit Laplace Transforms for the BGK Density Mode

Auxiliary complex functions $W_1, W_2$ and their entire-branch quotients $W_1^\pm, W_2^\pm$,
right-half-plane non-vanishing of the denominator $\mathrm{i}\beta - Z^+(\zeta)$ for
$\mathrm{Im}\,\zeta > \mathrm{Im}\,\hat{\zeta}_\beta$ (in particular $\mathrm{Im}\,\zeta \ge
\beta^{-1}$), and explicit one-sided Laplace transforms of $\hat{\rho}$, $s\tilde{\rho}(s) - A$,
and $\hat{\rho}'$ for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.bgkW1BranchPos`, `Papers.arxiv_2601_15259.bgkW2BranchPos`,
  `Papers.arxiv_2601_15259.bgkW1BranchNeg`, `Papers.arxiv_2601_15259.bgkW2BranchNeg`,
  `Papers.arxiv_2601_15259.bgkW1`, `Papers.arxiv_2601_15259.bgkW2`:
  frequency-space quotient functions $W_1, W_2$ and their branches $W_j^\pm$.
* `Papers.arxiv_2601_15259.plasmaDispersionRoot_im_lt_inv`,
  `Papers.arxiv_2601_15259.sub_plasmaDispersionBranchPos_ne_zero_of_im_gt`,
  `Papers.arxiv_2601_15259.sub_plasmaDispersionBranchPos_ne_zero_of_inv_le_im`:
  upper bound $\mathrm{Im}\,\hat{\zeta}_\beta < \beta^{-1}$ and denominator non-vanishing.
* `Papers.arxiv_2601_15259.oneSidedLaplace_bgkDensityMode`,
  `Papers.arxiv_2601_15259.mul_oneSidedLaplace_bgkDensityMode_sub`,
  `Papers.arxiv_2601_15259.oneSidedLaplace_deriv_bgkDensityMode`:
  explicit one-sided Laplace transforms of $\hat{\rho}$, $s\tilde{\rho}(s) - A$, and
  $\hat{\rho}'$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (`\label{maineqLaplace}`, lines 387--448).

## Formalization Notes

* **Laplace denominator argument (`arXiv:2601.15259v1`, Section 4.2, eq. 404)**: the denominator
  of eq. 404 writes an extra $\mathrm{i}$ inside
  $Z(\mathrm{i}(\tau s + 1)/(\mathrm{i}\tau|k_0|))$, whereas eq. 399, eq. 418, and eq. 446 give
  the true argument $\zeta = \mathrm{i}(\tau s + 1)/(\tau |k_0|)$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2601_15259

/-! ### 1. Spectral Quotients $W_1, W_2$, Branches $W_j^\pm$, and Denominator Non-Vanishing -/

/-- Upper-half-plane branch quotient
$W_1^+(\beta, \zeta) = \frac{\zeta Z^+(\zeta) + 1}{\mathrm{i}\beta - Z^+(\zeta)}$. -/
def bgkW1BranchPos (β : ℝ) (ζ : ℂ) : ℂ :=
  (ζ * plasmaDispersionBranchPos ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ)
theorem bgkW1BranchPos_def : bgkW1BranchPos = fun (β : ℝ) (ζ : ℂ) ↦
    (ζ * plasmaDispersionBranchPos ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ) :=
  (rfl)
theorem bgkW1BranchPos_apply (β : ℝ) (ζ : ℂ) :
    bgkW1BranchPos β ζ = (ζ * plasmaDispersionBranchPos ζ + 1) /
      (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ) := (rfl)

/-- Upper-half-plane branch quotient
$W_2^+(\beta, \zeta) = \frac{Z^+(\zeta)}{\mathrm{i}\beta - Z^+(\zeta)}$. -/
def bgkW2BranchPos (β : ℝ) (ζ : ℂ) : ℂ :=
  plasmaDispersionBranchPos ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ)
theorem bgkW2BranchPos_def : bgkW2BranchPos = fun (β : ℝ) (ζ : ℂ) ↦
    plasmaDispersionBranchPos ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ) := (rfl)
theorem bgkW2BranchPos_apply (β : ℝ) (ζ : ℂ) :
    bgkW2BranchPos β ζ =
      plasmaDispersionBranchPos ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ) := (rfl)

/-- Lower-half-plane branch quotient
$W_1^-(\beta, \zeta) = \frac{\zeta Z^-(\zeta) + 1}{\mathrm{i}\beta - Z^-(\zeta)}$. -/
def bgkW1BranchNeg (β : ℝ) (ζ : ℂ) : ℂ :=
  (ζ * plasmaDispersionBranchNeg ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ)
theorem bgkW1BranchNeg_def : bgkW1BranchNeg = fun (β : ℝ) (ζ : ℂ) ↦
    (ζ * plasmaDispersionBranchNeg ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ) :=
  (rfl)
theorem bgkW1BranchNeg_apply (β : ℝ) (ζ : ℂ) :
    bgkW1BranchNeg β ζ = (ζ * plasmaDispersionBranchNeg ζ + 1) /
      (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ) := (rfl)

/-- Lower-half-plane branch quotient
$W_2^-(\beta, \zeta) = \frac{Z^-(\zeta)}{\mathrm{i}\beta - Z^-(\zeta)}$. -/
def bgkW2BranchNeg (β : ℝ) (ζ : ℂ) : ℂ :=
  plasmaDispersionBranchNeg ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ)
theorem bgkW2BranchNeg_def : bgkW2BranchNeg = fun (β : ℝ) (ζ : ℂ) ↦
    plasmaDispersionBranchNeg ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ) := (rfl)
theorem bgkW2BranchNeg_apply (β : ℝ) (ζ : ℂ) :
    bgkW2BranchNeg β ζ =
      plasmaDispersionBranchNeg ζ / (Complex.I * (β : ℂ) - plasmaDispersionBranchNeg ζ) := (rfl)

/-- Principal quotient
$W_1(\beta, \zeta) = \frac{\zeta Z(\zeta) + 1}{\mathrm{i}\beta - Z(\zeta)}$. -/
def bgkW1 (β : ℝ) (ζ : ℂ) : ℂ :=
  (ζ * plasmaDispersion ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersion ζ)
theorem bgkW1_def : bgkW1 = fun (β : ℝ) (ζ : ℂ) ↦
    (ζ * plasmaDispersion ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersion ζ) := (rfl)
theorem bgkW1_apply (β : ℝ) (ζ : ℂ) :
    bgkW1 β ζ = (ζ * plasmaDispersion ζ + 1) / (Complex.I * (β : ℂ) - plasmaDispersion ζ) := (rfl)

/-- Principal quotient $W_2(\beta, \zeta) = \frac{Z(\zeta)}{\mathrm{i}\beta - Z(\zeta)}$. -/
def bgkW2 (β : ℝ) (ζ : ℂ) : ℂ :=
  plasmaDispersion ζ / (Complex.I * (β : ℂ) - plasmaDispersion ζ)
theorem bgkW2_def : bgkW2 = fun (β : ℝ) (ζ : ℂ) ↦
    plasmaDispersion ζ / (Complex.I * (β : ℂ) - plasmaDispersion ζ) := (rfl)
theorem bgkW2_apply (β : ℝ) (ζ : ℂ) :
    bgkW2 β ζ = plasmaDispersion ζ / (Complex.I * (β : ℂ) - plasmaDispersion ζ) := (rfl)

@[simp] theorem bgkW1_of_im_pos (β : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    bgkW1 β ζ = bgkW1BranchPos β ζ := by
  rw [bgkW1_apply, bgkW1BranchPos_apply, plasmaDispersion_of_im_pos hζ]

@[simp] theorem bgkW2_of_im_pos (β : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    bgkW2 β ζ = bgkW2BranchPos β ζ := by
  rw [bgkW2_apply, bgkW2BranchPos_apply, plasmaDispersion_of_im_pos hζ]

@[simp] theorem bgkW1_of_im_neg (β : ℝ) {ζ : ℂ} (hζ : ζ.im < 0) :
    bgkW1 β ζ = bgkW1BranchNeg β ζ := by
  rw [bgkW1_apply, bgkW1BranchNeg_apply, plasmaDispersion_of_im_neg hζ]

@[simp] theorem bgkW2_of_im_neg (β : ℝ) {ζ : ℂ} (hζ : ζ.im < 0) :
    bgkW2 β ζ = bgkW2BranchNeg β ζ := by
  rw [bgkW2_apply, bgkW2BranchNeg_apply, plasmaDispersion_of_im_neg hζ]

/-- For every $\beta > 0$, $\mathrm{Im}\,\hat{\zeta}_\beta < \beta^{-1}$. -/
theorem plasmaDispersionRoot_im_lt_inv {β : ℝ} (hβ : 0 < β) :
    (plasmaDispersionRoot β).im < β⁻¹ := by
  rw [plasmaDispersionRoot_im, neg_lt, lt_zetaImagCoord_iff hβ,
    plasmaDispersionImagAxis_eq_integral]
  let g : ℝ → ℝ := fun r ↦ Real.exp (-β⁻¹ * r)
  let f : ℝ → ℝ := fun r ↦ Real.exp (-β⁻¹ * r - r ^ 2 / 2)
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr hβ)) 0
  have hg_val : (∫ r in Ioi (0 : ℝ), g r) = β := by
    have hderiv : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ -β * Real.exp (-β⁻¹ * x)) (g r) r :=
      fun r _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -β⁻¹ * x) (-β⁻¹) r := by
          simpa using (hasDerivAt_id' r).const_mul (-β⁻¹)
        refine (h1.exp.const_mul (-β)).congr_deriv ?_
        dsimp only [g]; field_simp [hβ.ne']
    have htend : Tendsto (fun x : ℝ ↦ -β * Real.exp (-β⁻¹ * x)) atTop (𝓝 0) := by
      have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (inv_pos.mpr hβ)))
      simpa using h0.const_mul (-β)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg_int htend
    simpa using hval
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine hg_int.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [show 0 ≤ r ^ 2 / 2 by positivity])
  have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ), (g r - f r) := by
    have hnn : ∀ r : ℝ, 0 ≤ g r - f r := fun r ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (by
      have hsq : 0 ≤ r ^ 2 / 2 := by positivity
      linarith))
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ hnn r) (hg_int.sub hf_int)]
    have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r ↦ g r - f r) ∩ Ioi 0 := fun r hr ↦ by
      refine ⟨sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr ?_)), hr⟩
      have hsq : 0 < r ^ 2 / 2 := div_pos (sq_pos_of_pos hr) zero_lt_two
      linarith
    exact (by simp : (0 : ENNReal) < volume (Ioi (0 : ℝ))).trans_le (measure_mono hsub)
  rw [integral_sub hg_int hf_int, hg_val] at hdiff_pos
  linarith

/-- Non-vanishing of $\mathrm{i}\beta - Z^+(\zeta)$ above the root line
$\mathrm{Im}\,\zeta > \mathrm{Im}\,\hat{\zeta}_\beta$ for $\beta > 0$. -/
theorem sub_plasmaDispersionBranchPos_ne_zero_of_im_gt {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    (hζ : (plasmaDispersionRoot β).im < ζ.im) :
    Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 := by
  intro h0
  have heq : plasmaDispersionBranchPos ζ = Complex.I * (β : ℂ) := (sub_eq_zero.mp h0).symm
  have hroot := eq_plasmaDispersionRoot_of_im_ge hβ hζ.le heq
  rw [hroot] at hζ
  exact lt_irrefl _ hζ

/-- Non-vanishing of $\mathrm{i}\beta - Z^+(\zeta)$ on the closed half-plane
$\mathrm{Im}\,\zeta \ge \beta^{-1}$ for $\beta > 0$. -/
theorem sub_plasmaDispersionBranchPos_ne_zero_of_inv_le_im {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    (hζ : β⁻¹ ≤ ζ.im) :
    Complex.I * (β : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 :=
  sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ
    ((plasmaDispersionRoot_im_lt_inv hβ).trans_le hζ)

/-- Non-vanishing of $\mathrm{i}\beta - Z(\zeta)$ on $\mathrm{Im}\,\zeta \ge \beta^{-1}$ for
$\beta > 0$. -/
theorem sub_plasmaDispersion_ne_zero_of_inv_le_im {β : ℝ} (hβ : 0 < β) {ζ : ℂ}
    (hζ : β⁻¹ ≤ ζ.im) :
    Complex.I * (β : ℂ) - plasmaDispersion ζ ≠ 0 := by
  rw [plasmaDispersion_of_im_pos ((inv_pos.mpr hβ).trans_le hζ)]
  exact sub_plasmaDispersionBranchPos_ne_zero_of_inv_le_im hβ hζ

/-- Holomorphy of $W_1^+(\beta, \cdot)$ on
$\{\mathrm{Im}\,\zeta > \mathrm{Im}\,\hat{\zeta}_\beta\}$ for $\beta > 0$. -/
theorem differentiableOn_bgkW1BranchPos {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (bgkW1BranchPos β) {ζ : ℂ | (plasmaDispersionRoot β).im < ζ.im} :=
  fun ζ hζ ↦ (((differentiableAt_id.mul (differentiable_plasmaDispersionBranchPos ζ)).add
    (differentiableAt_const 1)).div
    ((differentiableAt_const (Complex.I * (β : ℂ))).sub
      (differentiable_plasmaDispersionBranchPos ζ))
    (sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ hζ)).differentiableWithinAt

/-- Holomorphy of $W_2^+(\beta, \cdot)$ on
$\{\mathrm{Im}\,\zeta > \mathrm{Im}\,\hat{\zeta}_\beta\}$ for $\beta > 0$. -/
theorem differentiableOn_bgkW2BranchPos {β : ℝ} (hβ : 0 < β) :
    DifferentiableOn ℂ (bgkW2BranchPos β) {ζ : ℂ | (plasmaDispersionRoot β).im < ζ.im} :=
  fun ζ hζ ↦ ((differentiable_plasmaDispersionBranchPos ζ).div
    ((differentiableAt_const (Complex.I * (β : ℂ))).sub
      (differentiable_plasmaDispersionBranchPos ζ))
    (sub_plasmaDispersionBranchPos_ne_zero_of_im_gt hβ hζ)).differentiableWithinAt

/-! ### 2. Explicit One-Sided Laplace Transforms of $\hat{\rho}$ and $\hat{\rho}'$ -/

theorem im_laplaceZeta {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) (s : ℂ) :
    (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)).im = (τ * r)⁻¹ + s.re / r := by
  have h1 : Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ) =
      (((-τ * s.im / (τ * r) : ℝ) : ℂ) +
        (((τ * s.re + 1) / (τ * r) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im]
  rw [h1, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  field_simp [hr.ne', hτ.ne']; ring

theorem inv_le_im_laplaceZeta {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {s : ℂ}
    (hs : 0 ≤ s.re) :
    (τ * r)⁻¹ ≤ (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)).im := by
  rw [im_laplaceZeta hr hτ s]
  linarith [div_nonneg hs hr.le]

/-- Integrability of $t \mapsto e^{-s t} \hat{\rho}(t)$ on $(0, \infty)$ for $\mathrm{Re}\,s > 0$,
$\tau > 0$. -/
theorem integrableOn_cexp_neg_mul_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ |A| * Real.exp (-s.re * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul |A|
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t)
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((continuousOn_bgkDensityMode A hτ r).mono Ioi_subset_Ici_self |>.aestronglyMeasurable
        measurableSet_Ioi)
  refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm |A|]
  have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
  rw [hre]
  exact mul_le_mul_of_nonneg_left (norm_bgkDensityMode_le A hτ r ht.le) (Real.exp_pos _).le

private lemma integral_cexp_neg_mul_volterra_base {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (s : ℂ) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
        (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) =
      plasmaDispersionBranchPos (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)) /
        (Complex.I * (r : ℂ)) := by
  let ζ : ℂ := Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
        (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ζ * ((r * t : ℝ) : ℂ) -
        ((r * t : ℝ) : ℂ) ^ 2 / 2) := funext fun t ↦ by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
    dsimp only [ζ]; push_cast
    have hI2 : Complex.I * (Complex.I * ((τ : ℂ) * s + 1)) = -((τ : ℂ) * s + 1) := by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
    calc -s * (t : ℂ) + (-(t : ℂ) / (τ : ℂ) - (r : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2)
        = (-((τ : ℂ) * s + 1) * (r : ℂ) * (t : ℂ)) / ((τ : ℂ) * (r : ℂ)) -
            ((r : ℂ) * (t : ℂ)) ^ 2 / 2 := by field_simp [hτ.ne', hr.ne']; ring
      _ = Complex.I * (Complex.I * ((τ : ℂ) * s + 1) / ((τ : ℂ) * (r : ℂ))) *
            ((r : ℂ) * (t : ℂ)) - ((r : ℂ) * (t : ℂ)) ^ 2 / 2 := by
          rw [← hI2]; ring
  rw [heq, MeasureTheory.integral_comp_mul_left_Ioi (fun w : ℝ ↦
    Complex.exp (Complex.I * ζ * (w : ℂ) - (w : ℂ) ^ 2 / 2)) 0 hr, mul_zero,
    Complex.real_smul]
  have hZ : (∫ w in Ioi (0 : ℝ), Complex.exp (Complex.I * ζ * (w : ℂ) - (w : ℂ) ^ 2 / 2)) =
      -Complex.I * plasmaDispersionBranchPos ζ := by
    rw [plasmaDispersionBranchPos_eq_I_mul_integral, ← mul_assoc, neg_mul, Complex.I_mul_I,
      neg_neg, one_mul]
  rw [hZ, Complex.ofReal_inv]
  have hdiv : ((r : ℂ)⁻¹) * (-Complex.I * plasmaDispersionBranchPos ζ) =
      plasmaDispersionBranchPos ζ / (Complex.I * (r : ℂ)) := by
    field_simp [hr.ne', Complex.I_ne_zero]
    rw [Complex.I_sq]; ring
  exact hdiv

/-- Explicit one-sided Laplace transform of `bgkDensityMode`:
$\mathcal{L}[\hat{\rho}](s) = A\tau\,W_2^+\bigl(\tau r, \mathrm{i}\frac{\tau s + 1}{\tau r}\bigr)$
for $r > 0$, $\tau > 0$, $\mathrm{Re}\,s > 0$. -/
theorem oneSidedLaplace_bgkDensityMode (A : ℝ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) {s : ℂ}
    (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace (bgkDensityMode A τ r) s =
      (A : ℂ) * (τ : ℂ) *
        bgkW2BranchPos (τ * r) (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)) := by
  rw [PaleyWiener.oneSidedLaplace_def]
  let ζ : ℂ := Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  let L : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  let H : ℝ → ℝ → ℂ := fun t u ↦ Complex.exp (-s * (t : ℂ)) *
    ((volterraDensityKernel τ r (t - u) : ℂ) * bgkDensityMode A τ r u)
  let G : ℝ × ℝ → ℂ := Set.indicator {p : ℝ × ℝ | p.2 < p.1} (fun p ↦ H p.1 p.2)
  have hmeas_ρ : AEStronglyMeasurable (bgkDensityMode A τ r) μ₀ :=
    ((continuousOn_bgkDensityMode A hτ r).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hG_meas : AEStronglyMeasurable G (μ₀.prod μ₀) := by
    have hH_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ H p.1 p.2) (μ₀.prod μ₀) := by
      have hrew : (fun p : ℝ × ℝ ↦ H p.1 p.2) = fun p ↦
          (Complex.exp (-s * (p.1 : ℂ)) * (volterraDensityKernel τ r (p.1 - p.2) : ℂ)) *
            bgkDensityMode A τ r p.2 := funext fun p ↦ by dsimp only [H]; ring
      rw [hrew]
      refine (Continuous.aestronglyMeasurable ?_).mul hmeas_ρ.comp_snd
      exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst))).mul (Complex.continuous_ofReal.comp
        ((continuous_volterraDensityKernel τ r).comp (continuous_fst.sub continuous_snd)))
    exact hH_meas.indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hG_int : Integrable G (μ₀.prod μ₀) := by
    have hhalf : -(s.re / 2) < 0 := by linarith
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (-(s.re / 2) * x)) μ₀ :=
      integrableOn_exp_mul_Ioi hhalf 0
    have hdom : Integrable (fun p : ℝ × ℝ ↦
        (τ⁻¹ * |A|) * (Real.exp (-(s.re / 2) * p.1) * Real.exp (-(s.re / 2) * p.2)))
        (μ₀.prod μ₀) :=
      (hexp_int.mul_prod hexp_int).const_mul (τ⁻¹ * |A|)
    refine hdom.mono' hG_meas ?_
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have hae2 : ∀ᵐ p : ℝ × ℝ ∂(μ₀.prod μ₀), 0 < p.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae1, hae2] with p hp1 hp2
    by_cases hlt : p.2 < p.1
    · rw [show G p = H p.1 p.2 from Set.indicator_of_mem hlt _]
      dsimp only [H]
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (volterraDensityKernel_nonneg hτ.le _ _)]
      have hre : (-s * (p.1 : ℂ)).re = -s.re * p.1 := by simp
      have hker : volterraDensityKernel τ r (p.1 - p.2) ≤ τ⁻¹ := by
        rw [volterraDensityKernel_apply]
        have h1 : 0 ≤ (p.1 - p.2) / τ := div_nonneg (sub_nonneg.mpr hlt.le) hτ.le
        have h2 : 0 ≤ r ^ 2 * (p.1 - p.2) ^ 2 / 2 := by positivity
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith))
      have hexp_le : Real.exp (-s.re * p.1) ≤
          Real.exp (-(s.re / 2) * p.1) * Real.exp (-(s.re / 2) * p.2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      rw [hre]
      calc Real.exp (-s.re * p.1) *
            (volterraDensityKernel τ r (p.1 - p.2) * ‖bgkDensityMode A τ r p.2‖)
          ≤ (Real.exp (-(s.re / 2) * p.1) * Real.exp (-(s.re / 2) * p.2)) * (τ⁻¹ * |A|) :=
            mul_le_mul hexp_le (mul_le_mul hker (norm_bgkDensityMode_le A hτ r hp2.le)
              (norm_nonneg _) (by positivity))
              (mul_nonneg (volterraDensityKernel_nonneg hτ.le _ _) (norm_nonneg _))
              (by positivity)
        _ = _ := by ring
    · rw [show G p = 0 from Set.indicator_of_notMem hlt _, norm_zero]
      positivity
  have h1_int : Integrable (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      ((A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ))) μ₀ := by
    have hdom : Integrable (fun t : ℝ ↦ |A| * Real.exp (-s.re * t)) μ₀ :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul |A|
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    have hexp : Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have h1 : 0 ≤ t / τ := div_nonneg ht.le hτ.le
      have h2 : 0 ≤ r ^ 2 * t ^ 2 / 2 := by positivity
      rw [neg_div]; linarith)
    rw [hre]
    calc Real.exp (-s.re * t) * (|A| * Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2))
        ≤ Real.exp (-s.re * t) * (|A| * 1) := by gcongr
      _ = |A| * Real.exp (-s.re * t) := by ring
  have h2_int : Integrable (fun t : ℝ ↦ ∫ u : ℝ, G (t, u) ∂μ₀) μ₀ := hG_int.integral_prod_left
  have hsplit_eq : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t =
        Complex.exp (-s * (t : ℂ)) *
          ((A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) +
          ∫ u : ℝ, G (t, u) ∂μ₀ := fun t ht ↦ by
    rw [bgkDensityMode_volterra_eq A hτ r ht.le, mul_add]; congr 1
    have hG_t : (fun u : ℝ ↦ G (t, u)) = Set.indicator (Iio t) (fun u ↦ H t u) := by
      ext u; rfl
    have hint_u : (∫ u : ℝ, G (t, u) ∂μ₀) = ∫ u in Ioo 0 t, H t u := by
      rw [hG_t, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
    rw [hint_u, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    dsimp only [H]; rw [intervalIntegral.integral_const_mul]
  have hL_eq : L = (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) *
      ((A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) ∂μ₀) +
      ∫ t : ℝ, (∫ u : ℝ, G (t, u) ∂μ₀) ∂μ₀ := by
    change ∫ t : ℝ, Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t ∂μ₀ = _
    rw [← integral_add h1_int h2_int]
    exact setIntegral_congr_fun measurableSet_Ioi hsplit_eq
  have hI1 : (∫ t : ℝ, Complex.exp (-s * (t : ℂ)) *
      ((A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) ∂μ₀) =
      (A : ℂ) * plasmaDispersionBranchPos ζ / (Complex.I * (r : ℂ)) := by
    have hrew : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
          ((A : ℂ) * (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ))) =
        fun t : ℝ ↦ (A : ℂ) * (Complex.exp (-s * (t : ℂ)) *
          (Real.exp (-t / τ - r ^ 2 * t ^ 2 / 2) : ℂ)) := funext fun t ↦ by ring
    change ∫ t in Ioi (0 : ℝ), _ = _
    rw [hrew, integral_const_mul, integral_cexp_neg_mul_volterra_base hτ hr s]; ring
  have hker_int : (∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) *
      (volterraDensityKernel τ r v : ℂ)) =
      plasmaDispersionBranchPos ζ / (Complex.I * ((τ * r : ℝ) : ℂ)) := by
    have hrew : (fun v : ℝ ↦ Complex.exp (-s * (v : ℂ)) * (volterraDensityKernel τ r v : ℂ)) =
        fun v : ℝ ↦ (τ : ℂ)⁻¹ * (Complex.exp (-s * (v : ℂ)) *
          (Real.exp (-v / τ - r ^ 2 * v ^ 2 / 2) : ℂ)) := funext fun v ↦ by
      rw [volterraDensityKernel_apply]; push_cast; ring
    rw [hrew, integral_const_mul, integral_cexp_neg_mul_volterra_base hτ hr s]
    dsimp only [ζ]; push_cast; field_simp [hτ.ne', hr.ne', Complex.I_ne_zero]
  have hI2 : (∫ t : ℝ, (∫ u : ℝ, G (t, u) ∂μ₀) ∂μ₀) =
      (plasmaDispersionBranchPos ζ / (Complex.I * ((τ * r : ℝ) : ℂ))) * L := by
    rw [← integral_prod _ hG_int, integral_prod_symm _ hG_int]
    have hinner : ∀ u ∈ Ioi (0 : ℝ), (∫ t : ℝ, G (t, u) ∂μ₀) =
        (plasmaDispersionBranchPos ζ / (Complex.I * ((τ * r : ℝ) : ℂ))) *
          (Complex.exp (-s * (u : ℂ)) * bgkDensityMode A τ r u) := fun u hu ↦ by
      have hG_u : (fun t : ℝ ↦ G (t, u)) = Set.indicator (Ioi u) (fun t ↦ H t u) := by
        ext t; rfl
      have h1 : (∫ t : ℝ, G (t, u) ∂μ₀) = ∫ t in Ioi u, H t u := by
        rw [hG_u, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hu.le]
      have h2 : (∫ t in Ioi u, H t u) = ∫ v in Ioi (0 : ℝ), H (v + u) u := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        have hind : (fun t : ℝ ↦ Set.indicator (Ioi u) (fun t ↦ H t u) t) =
            fun t : ℝ ↦ Set.indicator (Ioi 0) (fun v ↦ H (v + u) u) (t - u) := by
          ext t; by_cases ht : u < t
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (sub_pos.mpr ht), sub_add_cancel]
          · rw [Set.indicator_of_notMem ht,
              Set.indicator_of_notMem (mt sub_pos.mp ht)]
        rw [hind, integral_sub_right_eq_self]
      have h3 : (fun v : ℝ ↦ H (v + u) u) = fun v : ℝ ↦
          (Complex.exp (-s * (v : ℂ)) * (volterraDensityKernel τ r v : ℂ)) *
            (Complex.exp (-s * (u : ℂ)) * bgkDensityMode A τ r u) := funext fun v ↦ by
        dsimp only [H]
        rw [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
        ring
      rw [h1, h2, h3, integral_mul_const, hker_int]
    rw [setIntegral_congr_fun measurableSet_Ioi hinner]
    change ∫ u in Ioi (0 : ℝ), _ = _
    rw [integral_const_mul]
  rw [hI1, hI2] at hL_eq
  have hden : Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 :=
    sub_plasmaDispersionBranchPos_ne_zero_of_inv_le_im (mul_pos hτ hr)
      (inv_le_im_laplaceZeta hr hτ hs.le)
  have hden2 : Complex.I * ((τ * r : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hτ hr).ne')
  have hmul_eq : (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ) * L =
      (A : ℂ) * (τ : ℂ) * plasmaDispersionBranchPos ζ := by
    calc (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ) * L
        = (Complex.I * ((τ * r : ℝ) : ℂ)) *
            (L - (plasmaDispersionBranchPos ζ / (Complex.I * ((τ * r : ℝ) : ℂ))) * L) := by
          have hτr : ((τ * r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hτ hr).ne'
          field_simp [hden2, hτr]
      _ = (Complex.I * ((τ * r : ℝ) : ℂ)) *
            ((A : ℂ) * plasmaDispersionBranchPos ζ / (Complex.I * (r : ℂ))) := by
          congr 1; linear_combination hL_eq
      _ = (A : ℂ) * (τ : ℂ) * plasmaDispersionBranchPos ζ := by
          push_cast; field_simp [hr.ne', hτ.ne', Complex.I_ne_zero]
  change L = (A : ℂ) * (τ : ℂ) * bgkW2BranchPos (τ * r) ζ
  rw [bgkW2BranchPos_apply, mul_div_assoc', eq_div_iff hden]
  linear_combination hmul_eq

/-- Algebraic identity for $s \mathcal{L}[\hat{\rho}](s) - A$ in terms of $W_1^+$. -/
theorem mul_oneSidedLaplace_bgkDensityMode_sub (A : ℝ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {s : ℂ} (hs : 0 < s.re) :
    s * PaleyWiener.oneSidedLaplace (bgkDensityMode A τ r) s - (A : ℂ) =
      -(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) *
        bgkW1BranchPos (τ * r) (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)) := by
  let ζ : ℂ := Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)
  have hden : Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ ≠ 0 :=
    sub_plasmaDispersionBranchPos_ne_zero_of_inv_le_im (mul_pos hτ hr)
      (inv_le_im_laplaceZeta hr hτ hs.le)
  have hζ_id : Complex.I * (r : ℂ) * (τ : ℂ) * ζ = -((τ : ℂ) * s + 1) := by
    dsimp only [ζ]; push_cast; field_simp [hr.ne', hτ.ne']
    rw [Complex.I_sq]; ring
  rw [oneSidedLaplace_bgkDensityMode A hτ hr hs, bgkW2BranchPos_apply, bgkW1BranchPos_apply]
  change s * ((A : ℂ) * (τ : ℂ) * (plasmaDispersionBranchPos ζ /
      (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ))) - (A : ℂ) =
    -(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) *
      ((ζ * plasmaDispersionBranchPos ζ + 1) /
        (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ))
  field_simp [hden]
  calc (A : ℂ) * (s * (τ : ℂ) * plasmaDispersionBranchPos ζ -
        (Complex.I * ((τ * r : ℝ) : ℂ) - plasmaDispersionBranchPos ζ))
      = (A : ℂ) * (((τ : ℂ) * s + 1) * plasmaDispersionBranchPos ζ -
          Complex.I * (r : ℂ) * (τ : ℂ)) := by push_cast; ring
    _ = (A : ℂ) * (-(Complex.I * (r : ℂ) * (τ : ℂ) * ζ) * plasmaDispersionBranchPos ζ -
          Complex.I * (r : ℂ) * (τ : ℂ)) := by rw [hζ_id]; ring
    _ = -((A : ℂ) * (τ : ℂ) * Complex.I * (r : ℂ) *
          (plasmaDispersionBranchPos ζ * ζ + 1)) := by ring

/-- Integration by parts for the one-sided Laplace transform of $\hat{\rho}'$:
$\mathcal{L}[\hat{\rho}'](s) = s\mathcal{L}[\hat{\rho}](s) - A$ for $\tau > 0$,
$\mathrm{Re}\,s > 0$. -/
theorem oneSidedLaplace_deriv_bgkDensityMode (A : ℝ) {τ : ℝ} (hτ : 0 < τ) (r : ℝ) {s : ℂ}
    (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ deriv (bgkDensityMode A τ r) t) s =
      s * PaleyWiener.oneSidedLaplace (bgkDensityMode A τ r) s - (A : ℂ) := by
  rw [PaleyWiener.oneSidedLaplace_def, PaleyWiener.oneSidedLaplace_def]
  let f : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t
  let f' : ℝ → ℂ := fun t ↦ -s * Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t +
    Complex.exp (-s * (t : ℂ)) * deriv (bgkDensityMode A τ r) t
  have hf_cwa : ContinuousWithinAt f (Ici 0) 0 :=
    (Continuous.continuousWithinAt (by fun_prop)).mul
      (continuousOn_bgkDensityMode A hτ r 0 (Set.mem_Ici.mpr le_rfl))
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
    have he : HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * (x : ℂ)))
        (-s * Complex.exp (-s * (t : ℂ))) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
      exact hlin.cexp.congr_deriv (by ring)
    exact he.mul (hasDerivAt_bgkDensityMode_of_pos A hτ r ht)
  have h1_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      bgkDensityMode A τ r t) (Ioi 0) :=
    integrableOn_cexp_neg_mul_bgkDensityMode A hτ r hs
  have h2_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      deriv (bgkDensityMode A τ r) t) (Ioi 0) := by
    let C₀ : ℝ := (|r| * Real.sqrt (2 / Real.pi) + 2 * τ⁻¹) * |A|
    have hdom : IntegrableOn (fun t : ℝ ↦ C₀ * Real.exp (-s.re * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul C₀
    have hmeas : AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * deriv (bgkDensityMode A τ r) t)
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((continuousOn_deriv_bgkDensityMode_Ioi A hτ r).aestronglyMeasurable measurableSet_Ioi)
    refine hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    rw [norm_mul, Complex.norm_exp, mul_comm C₀]
    have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (norm_deriv_bgkDensityMode_le A hτ r ht.le)
      (Real.exp_pos _).le
  have hf'_int : IntegrableOn f' (Ioi 0) := by
    have hrew : f' = fun t : ℝ ↦ -s * (Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t) +
        Complex.exp (-s * (t : ℂ)) * deriv (bgkDensityMode A τ r) t := funext fun t ↦ by
      dsimp only [f']; ring
    rw [hrew]
    exact (h1_int.const_mul (-s)).add h2_int
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ |A| * Real.exp (-s.re * t) :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        dsimp only [f]; rw [norm_mul, Complex.norm_exp, mul_comm |A|]
        have hre : (-s * (t : ℂ)).re = -s.re * t := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_left (norm_bgkDensityMode_le A hτ r ht) (Real.exp_pos _).le
    have h0 : Tendsto (fun t : ℝ ↦ |A| * Real.exp (-s.re * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).const_mul |A|
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hf_cwa hf_deriv hf'_int hf_tend
  have hf0 : f 0 = (A : ℂ) := by simp [f]
  have hsplit : ∫ t in Ioi (0 : ℝ), f' t =
      -s * (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t) +
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * deriv (bgkDensityMode A τ r) t := by
    have hrew : f' = fun t : ℝ ↦ -s * (Complex.exp (-s * (t : ℂ)) * bgkDensityMode A τ r t) +
        Complex.exp (-s * (t : ℂ)) * deriv (bgkDensityMode A τ r) t := funext fun t ↦ by
      dsimp only [f']; ring
    rw [hrew, integral_add (h1_int.const_mul (-s)) h2_int, integral_const_mul]
  rw [hf0, zero_sub, hsplit] at hftc
  linear_combination hftc

/-- Explicit frequency-space formula for the Laplace transform of $\hat{\rho}'$:
$\mathcal{L}[\hat{\rho}'](s) = -A\mathrm{i} r\tau\,W_1^+\bigl(\tau r,
\mathrm{i}\frac{\tau s + 1}{\tau r}\bigr)$ for $r > 0$, $\tau > 0$, $\mathrm{Re}\,s > 0$. -/
theorem oneSidedLaplace_deriv_bgkDensityMode_eq_bgkW1 (A : ℝ) {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    {s : ℂ} (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ deriv (bgkDensityMode A τ r) t) s =
      -(A : ℂ) * Complex.I * (r : ℂ) * (τ : ℂ) *
        bgkW1BranchPos (τ * r) (Complex.I * ((τ : ℂ) * s + 1) / ((τ * r : ℝ) : ℂ)) :=
  (oneSidedLaplace_deriv_bgkDensityMode A hτ r hs).trans
    (mul_oneSidedLaplace_bgkDensityMode_sub A hτ hr hs)

end Papers.arxiv_2601_15259
end
end
