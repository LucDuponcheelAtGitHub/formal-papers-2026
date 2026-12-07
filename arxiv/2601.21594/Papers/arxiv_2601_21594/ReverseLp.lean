module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.OfNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reverse $L^p$ Inequalities, Reverse Clarkson/Hanner Estimates, and Power Bridges

This file develops the foundational $L^p$ analytic tools used throughout the formalization of
Aghajani–Kinnunen (*New inequalities related to sums of $L^p$ functions in connection with
Carbery's problems*, `arXiv:2601.21594`, 2026):

1. **Reverse Hölder inequality for $0 < p < 1$**: both in extended nonnegative (`ℝ≥0∞`) form on
   arbitrary measurable functions (`u, v : α → ℝ≥0∞` and nonnegative/positive `f, g : α → ℝ`
   without extra integrability assumptions on `f * g`), and in real Bochner (`ℝ`) form together
   with automatic integrability of `f ^ p`.
2. **Reverse Minkowski inequality for $0 < p < 1$**: in both `eLpNorm` and `lpNorm` forms for
   nonnegative measurable functions.
3. **Pointwise reverse Clarkson (`0 < q ≤ 2`) and unit-sphere Hanner inequalities** (`1 ≤ p ≤ 2`
   and `2 ≤ p`), both on `Lp` and on raw `MemLp` real-valued functions.
4. **Power, Hölder, and `lpNorm` bridges** for `1 < p` and `p / 2`: integrability and `MemLp`
   membership of `f * g ^ (p - 1)`, `f ^ (p - 1) * g`, `g ^ (p / (p - 1))`,
   `f * g ^ (1 / (p - 1))`, and `f * g`, together with exact `lpNorm` conversion identities and
   Hölder upper bounds.

## Main declarations

* `Papers.arxiv_2601_21594.lintegral_rpow_le_lintegral_mul_mul_lintegral_rpow_of_lt_one`,
  `Papers.arxiv_2601_21594.lintegral_ofReal_rpow_le_of_lt_one`,
  `Papers.arxiv_2601_21594.integrable_rpow_of_integrable_mul_of_lt_one`,
  `Papers.arxiv_2601_21594.integral_rpow_mul_integral_rpow_le_integral_mul`:
  reverse Hölder inequalities for `0 < p < 1` in `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2601_21594.eLpNorm_add_eLpNorm_le_eLpNorm_add`,
  `Papers.arxiv_2601_21594.lpNorm_add_lpNorm_le_lpNorm_add`:
  reverse Minkowski inequalities for `0 < p < 1`.
* `Papers.arxiv_2601_21594.norm_add_rpow_add_norm_sub_rpow_ge`,
  `Papers.arxiv_2601_21594.Lp.norm_add_rpow_add_norm_sub_rpow_ge`:
  pointwise (`0 < q ≤ 2`) and `L^p` (`1 ≤ p ≤ 2`) reverse Clarkson inequalities.
* `Papers.arxiv_2601_21594.Lp.norm_half_add_rpow_add_norm_half_sub_rpow_le`,
  `Papers.arxiv_2601_21594.Lp.one_le_norm_half_add_rpow_add_norm_half_sub_rpow`,
  `Papers.arxiv_2601_21594.lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow_le`,
  `Papers.arxiv_2601_21594.one_le_lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow`:
  unit-sphere Hanner inequalities for `2 ≤ p` and `1 ≤ p ≤ 2`.
* `Papers.arxiv_2601_21594.lpNorm_rpow_eq_integral_of_nonneg`,
  `Papers.arxiv_2601_21594.MemLp.rpow_sub_one`,
  `Papers.arxiv_2601_21594.MemLp.integrable_mul_rpow_sub_one`,
  `Papers.arxiv_2601_21594.MemLp.integrable_rpow_sub_one_mul`,
  `Papers.arxiv_2601_21594.MemLp.rpow_conj_sub_one`,
  `Papers.arxiv_2601_21594.MemLp.mul_rpow_inv_sub_one`,
  `Papers.arxiv_2601_21594.lpNorm_rpow_conj_sub_one`,
  `Papers.arxiv_2601_21594.lpNorm_mul_rpow_inv_sub_one_eq`,
  `Papers.arxiv_2601_21594.lpNorm_one_mul_rpow_sub_one_le`,
  `Papers.arxiv_2601_21594.MemLp.mul_half`, `Papers.arxiv_2601_21594.lpNorm_rpow_half_mul_le`,
  `Papers.arxiv_2601_21594.integral_mul_rpow_half_eq`:
  core `L^p` power, Hölder, and `lpNorm` bridges.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2601_21594

/-! ### Part 1: Reverse Hölder inequality for `0 < p < 1` -/

section ReverseHolder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Helper converting a nonnegative `a.e.` real integrand's `ENNReal.ofReal` integral to its
real Bochner integral. -/
private lemma integral_eq_toReal_lintegral_ofReal {h : α → ℝ}
    (hh_meas : AEStronglyMeasurable h μ) (hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x) :
    ∫ x, h x ∂μ = (∫⁻ x, ENNReal.ofReal (h x) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae hh_nn hh_meas

/-- Helper showing that `Integrable h μ` for `0 ≤ h` a.e. implies finite `∫⁻ ENNReal.ofReal h`. -/
private lemma lintegral_ofReal_ne_top_of_integrable {h : α → ℝ}
    (hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x) (hh_int : Integrable h μ) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≠ ⊤ := by
  refine ne_of_lt ?_
  calc
    ∫⁻ x, ENNReal.ofReal (h x) ∂μ
        = ∫⁻ x, ‖h x‖ₑ ∂μ := by
          refine lintegral_congr_ae (hh_nn.mono fun x hx ↦ ?_)
          exact (Real.eNorm_eq_ofReal hx).symm
    _ < ⊤ := hh_int.hasFiniteIntegral

/-- **Reverse Hölder inequality in `ℝ≥0∞` for `0 < r < 1`.** For measurable `u, v : α → ℝ≥0∞`
with `0 < v x < ⊤` almost everywhere and `q = r / (r - 1)`,
`(∫⁻ x, u x ^ r ∂μ) ^ (1 / r) ≤ (∫⁻ x, u x * v x ∂μ) * (∫⁻ x, v x ^ q ∂μ) ^ ((1 - r) / r)`. -/
theorem lintegral_rpow_le_lintegral_mul_mul_lintegral_rpow_of_lt_one {r q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hq : q = r / (r - 1)) {u v : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_top : ∀ᵐ x ∂μ, v x < ⊤) :
    (∫⁻ x, u x ^ r ∂μ) ^ (1 / r) ≤
      (∫⁻ x, u x * v x ∂μ) * (∫⁻ x, v x ^ q ∂μ) ^ ((1 - r) / r) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  have hconj : (1 / r).HolderConjugate (1 / (1 - r)) :=
    Real.holderConjugate_one_div hr0 h1r (add_sub_cancel r 1)
  let F : α → ℝ≥0∞ := fun x ↦ (u x * v x) ^ r
  let G : α → ℝ≥0∞ := fun x ↦ v x ^ (-r)
  have hF : AEMeasurable F μ := (hu.mul hv).pow_const r
  have hG : AEMeasurable G μ := hv.pow_const (-r)
  have h_ae : (fun x ↦ u x ^ r) =ᵐ[μ] (F * G) := by
    filter_upwards [hv_pos, hv_top] with x hx0 hxtop
    dsimp only [F, G, Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, mul_assoc,
      ← ENNReal.rpow_add r (-r) hx0.ne' hxtop.ne, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  have hF_pow : ∀ x, F x ^ (1 / r) = u x * v x := fun x ↦ by
    dsimp only [F]
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  have hexp_q : -r * (1 / (1 - r)) = q := by
    rw [hq]
    field_simp [h1r.ne', (sub_ne_zero.2 hr1.ne)]
    ring
  have hG_pow : ∀ x, G x ^ (1 / (1 - r)) = v x ^ q := fun x ↦ by
    dsimp only [G]
    rw [← ENNReal.rpow_mul, hexp_q]
  have h_base :
      ∫⁻ x, u x ^ r ∂μ ≤
        (∫⁻ x, u x * v x ∂μ) ^ r * (∫⁻ x, v x ^ q ∂μ) ^ (1 - r) := by
    calc
      ∫⁻ x, u x ^ r ∂μ = ∫⁻ x, (F * G) x ∂μ := lintegral_congr_ae h_ae
      _ ≤ (∫⁻ x, F x ^ (1 / r) ∂μ) ^ (1 / (1 / r)) *
            (∫⁻ x, G x ^ (1 / (1 - r)) ∂μ) ^ (1 / (1 / (1 - r))) := by
          simpa only [one_div] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hF hG
      _ = (∫⁻ x, u x * v x ∂μ) ^ r * (∫⁻ x, v x ^ q ∂μ) ^ (1 - r) := by
          simp_rw [hF_pow, hG_pow, one_div_one_div]
  calc
    (∫⁻ x, u x ^ r ∂μ) ^ (1 / r)
        ≤ ((∫⁻ x, u x * v x ∂μ) ^ r * (∫⁻ x, v x ^ q ∂μ) ^ (1 - r)) ^ (1 / r) :=
          ENNReal.rpow_le_rpow h_base (by positivity)
    _ = (∫⁻ x, u x * v x ∂μ) ^ (r * (1 / r)) *
          (∫⁻ x, v x ^ q ∂μ) ^ ((1 - r) * (1 / r)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
    _ = (∫⁻ x, u x * v x ∂μ) * (∫⁻ x, v x ^ q ∂μ) ^ ((1 - r) / r) := by
          rw [mul_one_div_cancel hr0.ne', ENNReal.rpow_one, mul_one_div]

/-- **Extended-valued reverse Hölder inequality for `0 < p < 1`.** For `f ≥ 0` a.e., `g > 0`
a.e., and `q = p / (p - 1)`,
`(∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) ≤`
`(∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) * (∫⁻ x, ENNReal.ofReal (g x ^ q) ∂μ) ^ ((1 - p) / p)`,
without requiring integrability of `f * g`. -/
theorem lintegral_ofReal_rpow_le_of_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ q) ∂μ) ^ ((1 - p) / p) := by
  have h := lintegral_rpow_le_lintegral_mul_mul_lintegral_rpow_of_lt_one hp0 hp1 hq
    (u := fun x ↦ ENNReal.ofReal (f x)) (v := fun x ↦ ENNReal.ofReal (g x))
    hf_meas.aemeasurable.ennreal_ofReal hg_meas.aemeasurable.ennreal_ofReal
    (hg_pos.mono fun _ hx ↦ ENNReal.ofReal_pos.2 hx)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
  have hfg_ae : (fun x ↦ ENNReal.ofReal (f x) * ENNReal.ofReal (g x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f x * g x) :=
    hf_nn.mono fun x hx ↦ (ENNReal.ofReal_mul hx).symm
  have hgq_ae : (fun x ↦ ENNReal.ofReal (g x) ^ q) =ᵐ[μ] fun x ↦ ENNReal.ofReal (g x ^ q) :=
    hg_pos.mono fun x hx ↦ ENNReal.ofReal_rpow_of_pos hx
  rwa [lintegral_congr_ae hfg_ae, lintegral_congr_ae hgq_ae] at h

/-- For `0 < p < 1` and `q = p / (p - 1)`, if `f ≥ 0` a.e. and `g > 0` a.e. are measurable with
`f * g ∈ L¹(μ)` and `g ^ q ∈ L¹(μ)`, then `f ^ p` is integrable. -/
theorem integrable_rpow_of_integrable_mul_of_lt_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hgq : Integrable (fun x ↦ g x ^ q) μ) :
    Integrable (fun x ↦ f x ^ p) μ := by
  have h_bound := lintegral_ofReal_rpow_le_of_lt_one hp0 hp1 hq hf_meas hg_meas hf_nn hg_pos
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf_nn, hg_pos] with x hfx hgx
    exact mul_nonneg hfx hgx.le
  have hgq_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ q := hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hfg_ne_top := lintegral_ofReal_ne_top_of_integrable hfg_nn hfg
  have hgq_ne_top := lintegral_ofReal_ne_top_of_integrable hgq_nn hgq
  have hrhs_ne_top : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) *
      (∫⁻ x, ENNReal.ofReal (g x ^ q) ∂μ) ^ ((1 - p) / p) < ⊤ :=
    ENNReal.mul_lt_top hfg_ne_top.lt_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (sub_pos.2 hp1).le hp0.le) hgq_ne_top)
  have hlhs_lt : (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) < ⊤ :=
    h_bound.trans_lt hrhs_ne_top
  have hfp_lt : ∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ < ⊤ := by
    by_contra hnot
    rw [not_lt, top_le_iff] at hnot
    rw [hnot, ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)] at hlhs_lt
    exact (lt_irrefl ⊤) hlhs_lt
  refine ⟨(hf_meas.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have h_eq : (fun x ↦ ‖f x ^ p‖ₑ) =ᵐ[μ] fun x ↦ ENNReal.ofReal (f x) ^ p := by
    filter_upwards [hf_nn] with x hx
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hx p), ← ENNReal.ofReal_rpow_of_nonneg hx hp0.le]
  rwa [lintegral_congr_ae h_eq]

/-- **Real-valued reverse Hölder inequality for `0 < p < 1`.** For `f ≥ 0` a.e., `g > 0` a.e.,
and `q = p / (p - 1)`, if `f * g ∈ L¹(μ)` and `g ^ q ∈ L¹(μ)`, then
`(∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) ≤ ∫ x, f x * g x ∂μ`. -/
theorem integral_rpow_mul_integral_rpow_le_integral_mul {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : q = p / (p - 1)) {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hg_meas : AEStronglyMeasurable g μ) (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hg_pos : ∀ᵐ x ∂μ, 0 < g x) (hfg : Integrable (fun x ↦ f x * g x) μ)
    (hgq : Integrable (fun x ↦ g x ^ q) μ) :
    (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q) ≤ ∫ x, f x * g x ∂μ := by
  have h1p : 0 < 1 - p := sub_pos.2 hp1
  have hq_neg : q < 0 := by
    rw [hq]
    exact div_neg_of_pos_of_neg hp0 (sub_neg.2 hp1)
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf_nn, hg_pos] with x hfx hgx
    exact mul_nonneg hfx hgx.le
  have hgq_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ q := hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  have hfp_nn : ∀ᵐ x ∂μ, 0 ≤ f x ^ p := hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hIg_nn : 0 ≤ ∫ x, g x ^ q ∂μ := integral_nonneg_of_ae hgq_nn
  rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
  · rw [← hIg0, Real.zero_rpow (one_div_ne_zero hq_neg.ne), mul_zero]
    exact integral_nonneg_of_ae hfg_nn
  · have hbound := lintegral_ofReal_rpow_le_of_lt_one hp0 hp1 hq hf_meas hg_meas hf_nn hg_pos
    have hfp_eq : (∫⁻ x, ENNReal.ofReal (f x) ^ p ∂μ) = ∫⁻ x, ENNReal.ofReal (f x ^ p) ∂μ :=
      lintegral_congr_ae (hf_nn.mono fun x hx ↦ ENNReal.ofReal_rpow_of_nonneg hx hp0.le)
    have hfg_ne_top := lintegral_ofReal_ne_top_of_integrable hfg_nn hfg
    have hgq_ne_top := lintegral_ofReal_ne_top_of_integrable hgq_nn hgq
    have hrhs_ne_top : (∫⁻ x, ENNReal.ofReal (f x * g x) ∂μ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ q) ∂μ) ^ ((1 - p) / p) ≠ ⊤ :=
      ENNReal.mul_ne_top hfg_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (div_nonneg h1p.le hp0.le) hgq_ne_top)
    have h_toReal := ENNReal.toReal_mono hrhs_ne_top hbound
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hfp_eq,
      ← integral_eq_toReal_lintegral_ofReal (hf_meas.aemeasurable.pow_const p).aestronglyMeasurable
        hfp_nn,
      ← integral_eq_toReal_lintegral_ofReal (hf_meas.fun_mul hg_meas) hfg_nn,
      ← integral_eq_toReal_lintegral_ofReal (hg_meas.aemeasurable.pow_const q).aestronglyMeasurable
        hgq_nn] at h_toReal
    have hexp : (1 - p) / p + 1 / q = 0 := by
      rw [hq]
      field_simp [hp0.ne', (sub_ne_zero.2 hp1.ne)]
      ring
    calc
      (∫ x, f x ^ p ∂μ) ^ (1 / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)
          ≤ ((∫ x, f x * g x ∂μ) * (∫ x, g x ^ q ∂μ) ^ ((1 - p) / p)) *
              (∫ x, g x ^ q ∂μ) ^ (1 / q) := by
            gcongr
      _ = (∫ x, f x * g x ∂μ) *
            ((∫ x, g x ^ q ∂μ) ^ ((1 - p) / p) * (∫ x, g x ^ q ∂μ) ^ (1 / q)) := by ring
      _ = ∫ x, f x * g x ∂μ := by
            rw [← Real.rpow_add hIg_pos, hexp, Real.rpow_zero, mul_one]

end ReverseHolder

/-! ### Part 2: Reverse Minkowski inequality for `0 < p < 1` -/

section ReverseMinkowski

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Helper expressing `eLpNorm u (ENNReal.ofReal p) μ` as `(∫⁻ ENNReal.ofReal (u x) ^ p) ^ (1/p)`
when `0 < p` and `0 ≤ u` almost everywhere. -/
private lemma eLpNorm_ofReal_eq_lintegral_of_nonneg {p : ℝ} (hp0 : 0 < p) {u : α → ℝ}
    (hu_meas : AEStronglyMeasurable u μ) (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) :
    eLpNorm u (ENNReal.ofReal p) μ = (∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ) ^ (1 / p) := by
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hu_meas,
    ENNReal.toReal_ofReal hp0.le]
  congr 1
  refine lintegral_congr_ae (hu_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.eNorm_eq_ofReal hx]

/-- Helper restricting `∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ` to `{x | 0 < f x + g x}` when
`0 ≤ u ≤ f + g` almost everywhere. -/
private lemma setLIntegral_ofReal_rpow_eq_of_le_add {f g u : α → ℝ} {p : ℝ} (hp0 : 0 < p)
    (hE : NullMeasurableSet {x | 0 < f x + g x} μ)
    (hu_nn : ∀ᵐ x ∂μ, 0 ≤ u x) (hu_le : ∀ᵐ x ∂μ, u x ≤ f x + g x) :
    ∫⁻ x in {x | 0 < f x + g x}, ENNReal.ofReal (u x) ^ p ∂μ =
      ∫⁻ x, ENNReal.ofReal (u x) ^ p ∂μ := by
  rw [← lintegral_add_compl₀ (fun x ↦ ENNReal.ofReal (u x) ^ p) hE]
  have hzero : ∫⁻ x in ({x | 0 < f x + g x} : Set α)ᶜ, ENNReal.ofReal (u x) ^ p ∂μ = 0 := by
    rw [← lintegral_zero (μ := μ.restrict ({x | 0 < f x + g x} : Set α)ᶜ)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem₀ hE.compl, ae_restrict_of_ae hu_nn,
      ae_restrict_of_ae hu_le] with x hxE hux hle
    have hnot : f x + g x ≤ 0 := not_lt.1 hxE
    have hu0 : u x = 0 := le_antisymm (hle.trans hnot) hux
    rw [hu0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp0]
  rw [hzero, add_zero]

/-- **Reverse Minkowski inequality in `eLpNorm` form for `0 < p < 1`.** For nonnegative
a.e. strongly measurable functions `f, g : α → ℝ`,
`eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ ≤`
`eLpNorm (f + g) (ENNReal.ofReal p) μ`. -/
theorem eLpNorm_add_eLpNorm_le_eLpNorm_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf_meas : AEStronglyMeasurable f μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ ≤
      eLpNorm (f + g) (ENNReal.ofReal p) μ := by
  let E : Set α := {x | 0 < f x + g x}
  let μE : Measure α := μ.restrict E
  have hfg_meas : AEStronglyMeasurable (f + g) μ := hf_meas.add hg_meas
  have hE : NullMeasurableSet E μ := hfg_meas.aemeasurable.nullMeasurable measurableSet_Ioi
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact add_nonneg hfx hgx
  have hf_le : ∀ᵐ x ∂μ, f x ≤ f x + g x := hg_nn.mono fun _ hx ↦ le_add_of_nonneg_right hx
  have hg_le : ∀ᵐ x ∂μ, g x ≤ f x + g x := hf_nn.mono fun _ hx ↦ le_add_of_nonneg_left hx
  let ψ : α → ℝ := fun x ↦ (f x + g x) ^ (p - 1)
  have hψ_meas : AEStronglyMeasurable ψ μE :=
    ((hfg_meas.restrict.aemeasurable.pow_const (p - 1))).aestronglyMeasurable
  have hE_ae : ∀ᵐ x ∂μE, 0 < f x + g x := ae_restrict_mem₀ hE
  have hψ_pos : ∀ᵐ x ∂μE, 0 < ψ x := hE_ae.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
  let q : ℝ := p / (p - 1)
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.2 hp1.ne
  have hψ_q : (fun x ↦ ENNReal.ofReal (ψ x ^ q)) =ᵐ[μE]
      fun x ↦ ENNReal.ofReal (f x + g x) ^ p := by
    filter_upwards [hE_ae] with x hx
    have hpow : ψ x ^ q = (f x + g x) ^ p := by
      dsimp only [ψ, q]
      rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hp1_ne]
    rw [hpow, ENNReal.ofReal_rpow_of_pos hx]
  let I : ℝ≥0∞ := ∫⁻ x in E, ENNReal.ofReal (f x + g x) ^ p ∂μ
  have hIf : (∫⁻ x in E, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x in E, ENNReal.ofReal (f x * ψ x) ∂μ) * I ^ ((1 - p) / p) := by
    have h := lintegral_ofReal_rpow_le_of_lt_one hp0 hp1 (q := q) rfl
      hf_meas.restrict hψ_meas (ae_restrict_of_ae hf_nn) hψ_pos
    rwa [lintegral_congr_ae hψ_q] at h
  have hIg : (∫⁻ x in E, ENNReal.ofReal (g x) ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ x in E, ENNReal.ofReal (g x * ψ x) ∂μ) * I ^ ((1 - p) / p) := by
    have h := lintegral_ofReal_rpow_le_of_lt_one hp0 hp1 (q := q) rfl
      hg_meas.restrict hψ_meas (ae_restrict_of_ae hg_nn) hψ_pos
    rwa [lintegral_congr_ae hψ_q] at h
  have hsum_int :
      (∫⁻ x in E, ENNReal.ofReal (f x * ψ x) ∂μ) +
        (∫⁻ x in E, ENNReal.ofReal (g x * ψ x) ∂μ) = I := by
    rw [← lintegral_add_left'
      ((hf_meas.restrict.fun_mul hψ_meas).aemeasurable.ennreal_ofReal)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_nn, ae_restrict_of_ae hg_nn, hE_ae] with x hfx hgx hx
    have hψx : 0 ≤ ψ x := Real.rpow_nonneg hx.le _
    rw [← ENNReal.ofReal_add (mul_nonneg hfx hψx) (mul_nonneg hgx hψx)]
    have h_eq : f x * ψ x + g x * ψ x = (f x + g x) ^ p := by
      dsimp only [ψ]
      calc
        f x * (f x + g x) ^ (p - 1) + g x * (f x + g x) ^ (p - 1)
            = (f x + g x) ^ (1 : ℝ) * (f x + g x) ^ (p - 1) := by rw [Real.rpow_one, add_mul]
        _ = (f x + g x) ^ (1 + (p - 1)) := (Real.rpow_add hx 1 (p - 1)).symm
        _ = (f x + g x) ^ p := by rw [add_sub_cancel]
    rw [h_eq, ENNReal.ofReal_rpow_of_pos hx]
  have hI_mul : I * I ^ ((1 - p) / p) = I ^ (1 / p) := by
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0, zero_mul, ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)]
    rcases eq_or_ne I ⊤ with hItop | hItop
    · have h1p : 0 < (1 - p) / p := div_pos (sub_pos.2 hp1) hp0
      rw [hItop, ENNReal.top_rpow_of_pos h1p, ENNReal.top_mul_top,
        ENNReal.top_rpow_of_pos (one_div_pos.2 hp0)]
    conv_lhs =>
      lhs
      rw [← ENNReal.rpow_one I]
    rw [← ENNReal.rpow_add _ _ hI0 hItop]
    congr 1
    field_simp [hp0.ne']
    ring
  rw [eLpNorm_ofReal_eq_lintegral_of_nonneg hp0 hf_meas hf_nn,
    eLpNorm_ofReal_eq_lintegral_of_nonneg hp0 hg_meas hg_nn,
    eLpNorm_ofReal_eq_lintegral_of_nonneg hp0 hfg_meas hfg_nn,
    ← setLIntegral_ofReal_rpow_eq_of_le_add hp0 hE hf_nn hf_le,
    ← setLIntegral_ofReal_rpow_eq_of_le_add hp0 hE hg_nn hg_le,
    ← setLIntegral_ofReal_rpow_eq_of_le_add hp0 hE hfg_nn (ae_of_all _ fun _ ↦ le_rfl)]
  calc
    (∫⁻ x in E, ENNReal.ofReal (f x) ^ p ∂μ) ^ (1 / p) +
        (∫⁻ x in E, ENNReal.ofReal (g x) ^ p ∂μ) ^ (1 / p)
        ≤ (∫⁻ x in E, ENNReal.ofReal (f x * ψ x) ∂μ) * I ^ ((1 - p) / p) +
            (∫⁻ x in E, ENNReal.ofReal (g x * ψ x) ∂μ) * I ^ ((1 - p) / p) :=
          add_le_add hIf hIg
    _ = ((∫⁻ x in E, ENNReal.ofReal (f x * ψ x) ∂μ) +
          (∫⁻ x in E, ENNReal.ofReal (g x * ψ x) ∂μ)) * I ^ ((1 - p) / p) :=
          (add_mul _ _ _).symm
    _ = I * I ^ ((1 - p) / p) := by rw [hsum_int]
    _ = I ^ (1 / p) := hI_mul

/-- **Reverse Minkowski inequality in `lpNorm` form for `0 < p < 1`.** For nonnegative functions
`f, g ∈ Lᵖ(μ)` (`0 < p < 1`), `f + g ∈ Lᵖ(μ)` (via `MemLp.add`) and
`lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ ≤`
`lpNorm (f + g) (ENNReal.ofReal p) μ`. -/
theorem lpNorm_add_lpNorm_le_lpNorm_add {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ ≤
      lpNorm (f + g) (ENNReal.ofReal p) μ := by
  have hfg : MemLp (f + g) (ENNReal.ofReal p) μ := hf.add hg
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono hfg.eLpNorm_ne_top
    (eLpNorm_add_eLpNorm_le_eLpNorm_add hp0 hp1 hf.aestronglyMeasurable hg.aestronglyMeasurable
      hf_nn hg_nn)

end ReverseMinkowski

/-! ### Part 3: Reverse Clarkson (`0 < q ≤ 2`) and unit-sphere Hanner inequalities -/

section ReverseClarksonAndHanner

/-- **The pointwise reverse Clarkson inequality.** For `0 < q ≤ 2` and vectors `a`, `b` of a
normed group satisfying the parallelogram identity,
`2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a + b‖ ^ q + ‖a - b‖ ^ q`. -/
theorem norm_add_rpow_add_norm_sub_rpow_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpaceable E] {q : ℝ} (hq0 : 0 < q) (hq2 : q ≤ 2) (a b : E) :
    2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q) ≤ ‖a + b‖ ^ q + ‖a - b‖ ^ q := by
  have hr0 : 0 < q / 2 := half_pos hq0
  have hr1 : q / 2 ≤ 1 := by linarith
  have hsq (x : E) : ‖x‖ ^ q = (‖x‖ ^ 2) ^ (q / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    congr 1
    ring
  have hmean (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      2 ^ (q / 2 - 1) * (s ^ (q / 2) + t ^ (q / 2)) ≤ (s + t) ^ (q / 2) := by
    lift s to NNReal using hs
    lift t to NNReal using ht
    have hinv : 1 ≤ (q / 2)⁻¹ := (one_le_inv₀ hr0).2 hr1
    have hnn := NNReal.rpow_add_le_mul_rpow_add_rpow (s ^ (q / 2)) (t ^ (q / 2)) hinv
    have hnn_pow := NNReal.rpow_le_rpow hnn hr0.le
    rw [← NNReal.rpow_mul, inv_mul_cancel₀ hr0.ne', NNReal.rpow_one, NNReal.mul_rpow,
      ← NNReal.rpow_mul, ← NNReal.rpow_mul, ← NNReal.rpow_mul, mul_inv_cancel₀ hr0.ne',
      NNReal.rpow_one, NNReal.rpow_one] at hnn_pow
    have hreal : (s : ℝ) ^ (q / 2) + (t : ℝ) ^ (q / 2) ≤
        2 ^ (((q / 2)⁻¹ - 1) * (q / 2)) * ((s : ℝ) + t) ^ (q / 2) := by
      exact_mod_cast hnn_pow
    have hexp : (q / 2 - 1) + ((q / 2)⁻¹ - 1) * (q / 2) = 0 := by
      field_simp [hr0.ne']
      ring
    calc
      (2 : ℝ) ^ (q / 2 - 1) * ((s : ℝ) ^ (q / 2) + (t : ℝ) ^ (q / 2))
          ≤ 2 ^ (q / 2 - 1) * (2 ^ (((q / 2)⁻¹ - 1) * (q / 2)) * ((s : ℝ) + t) ^ (q / 2)) := by
            gcongr
      _ = (2 ^ (q / 2 - 1) * 2 ^ (((q / 2)⁻¹ - 1) * (q / 2))) * ((s : ℝ) + t) ^ (q / 2) := by
            ring
      _ = ((s : ℝ) + t) ^ (q / 2) := by
            rw [← Real.rpow_add zero_lt_two, hexp, Real.rpow_zero, one_mul]
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    simpa only [sq] using InnerProductSpaceable.parallelogram_identity a b
  calc
    2 ^ (q - 1) * (‖a‖ ^ q + ‖b‖ ^ q)
        = 2 ^ (q / 2) * (2 ^ (q / 2 - 1) * ((‖a‖ ^ 2) ^ (q / 2) + (‖b‖ ^ 2) ^ (q / 2))) := by
          rw [← mul_assoc, ← Real.rpow_add zero_lt_two, hsq a, hsq b]
          ring_nf
    _ ≤ 2 ^ (q / 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ^ (q / 2) := by
          gcongr
          exact hmean _ _ (by positivity) (by positivity)
    _ = (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) ^ (q / 2) := by
          rw [← Real.mul_rpow zero_le_two (by positivity), ← hpar]
    _ ≤ (‖a + b‖ ^ 2) ^ (q / 2) + (‖a - b‖ ^ 2) ^ (q / 2) :=
          Real.rpow_add_le_add_rpow (by positivity) (by positivity) hr0.le hr1
    _ = ‖a + b‖ ^ q + ‖a - b‖ ^ q := by rw [← hsq, ← hsq]

namespace Lp

/-- **Reverse Clarkson inequality for `Lᵖ` (`1 ≤ p ≤ 2`).** When `E` satisfies the
parallelogram identity and `1 ≤ p ≤ 2`,
`2 ^ (p - 1) * (‖f‖ ^ p + ‖g‖ ^ p) ≤ ‖f + g‖ ^ p + ‖f - g‖ ^ p`. -/
theorem norm_add_rpow_add_norm_sub_rpow_ge {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [InnerProductSpaceable E] {p : ℝ}
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (f g : Lp E (ENNReal.ofReal p) μ) :
    2 ^ (p - 1) * (‖f‖ ^ p + ‖g‖ ^ p) ≤ ‖f + g‖ ^ p + ‖f - g‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hP_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hP_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hint (h : Lp E (ENNReal.ofReal p) μ) : Integrable (fun x ↦ ‖h x‖ ^ p) μ := by
    simpa only [hP_toReal] using (Lp.memLp h).integrable_norm_rpow hP0 hP_top
  have hnorm (h : Lp E (ENNReal.ofReal p) μ) : ‖h‖ ^ p = ∫ x, ‖h x‖ ^ p ∂μ := by
    simpa only [hP_toReal] using (Lp.integral_norm_rpow_eq_norm_rpow hP0 hP_top h).symm
  rw [hnorm f, hnorm g, hnorm (f + g), hnorm (f - g), ← integral_add (hint f) (hint g),
    ← integral_const_mul, ← integral_add (hint (f + g)) (hint (f - g))]
  refine integral_mono_ae (((hint f).add (hint g)).const_mul _) ((hint _).add (hint _)) ?_
  filter_upwards [Lp.coeFn_add f g, Lp.coeFn_sub f g] with x hadd hsub
  simpa only [hadd, hsub, Pi.add_apply, Pi.sub_apply] using
    Papers.arxiv_2601_21594.norm_add_rpow_add_norm_sub_rpow_ge hp0 hp2 (f x) (g x)

private lemma norm_half_rpow_add_norm_half_rpow {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} (hp1 : 1 ≤ p)
    (f g : Lp E (ENNReal.ofReal p) μ) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p + ‖(2 : ℝ)⁻¹ • (f - g)‖ ^ p =
      2 ^ (-p) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1⟩
  have hhalf (h : Lp E (ENNReal.ofReal p) μ) :
      ‖(2 : ℝ)⁻¹ • h‖ ^ p = 2 ^ (-p) * ‖h‖ ^ p := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Real.mul_rpow (by positivity)
      (norm_nonneg h), Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
  rw [hhalf (f + g), hhalf (f - g), ← mul_add]

/-- **Unit-sphere Hanner inequality for `2 ≤ p` on `Lp`.** For `‖f‖ = 1` and `‖g‖ = 1`,
`‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p + ‖(2 : ℝ)⁻¹ • (f - g)‖ ^ p ≤ 1`. -/
theorem norm_half_add_rpow_add_norm_half_sub_rpow_le {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpaceable E]
    {p : ℝ} (hp : 2 ≤ p) {f g : Lp E (ENNReal.ofReal p) μ}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p + ‖(2 : ℝ)⁻¹ • (f - g)‖ ^ p ≤ 1 := by
  have hp0 : 0 < p := by linarith
  have hP2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  have hclark := Lp.norm_add_rpow_add_norm_sub_rpow_le hP2 ENNReal.ofReal_ne_top f g
  rw [ENNReal.toReal_ofReal hp0.le, hf, hg, Real.one_rpow] at hclark
  have h2p : (2 : ℝ) ^ (p - 1) * (1 + 1) = 2 ^ p := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  rw [h2p] at hclark
  rw [norm_half_rpow_add_norm_half_rpow (by linarith) f g]
  calc
    2 ^ (-p) * (‖f + g‖ ^ p + ‖f - g‖ ^ p)
        ≤ 2 ^ (-p) * 2 ^ p := by gcongr
    _ = 1 := by rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]

/-- **Unit-sphere Hanner inequality for `1 ≤ p ≤ 2` on `Lp`.** For `‖f‖ = 1` and `‖g‖ = 1`,
`1 ≤ ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p + ‖(2 : ℝ)⁻¹ • (f - g)‖ ^ p`. -/
theorem one_le_norm_half_add_rpow_add_norm_half_sub_rpow {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpaceable E]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : Lp E (ENNReal.ofReal p) μ}
    (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) :
    1 ≤ ‖(2 : ℝ)⁻¹ • (f + g)‖ ^ p + ‖(2 : ℝ)⁻¹ • (f - g)‖ ^ p := by
  have hclark := Lp.norm_add_rpow_add_norm_sub_rpow_ge hp1 hp2 f g
  rw [hf, hg, Real.one_rpow] at hclark
  have h2p : (2 : ℝ) ^ (p - 1) * (1 + 1) = 2 ^ p := by
    rw [Real.rpow_sub_one two_ne_zero]
    ring
  rw [h2p] at hclark
  rw [norm_half_rpow_add_norm_half_rpow hp1 f g]
  calc
    (1 : ℝ) = 2 ^ (-p) * 2 ^ p := by
          rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    _ ≤ 2 ^ (-p) * (‖f + g‖ ^ p + ‖f - g‖ ^ p) := by gcongr

end Lp

/-- Helper relating `lpNorm ((f + g) / 2)` and `lpNorm ((f - g) / 2)` to `Lp` norms of
`(2 : ℝ)⁻¹ • (F ± G)`. -/
private lemma lpNorm_half_eq_norm_half_smul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ =
        ‖(2 : ℝ)⁻¹ • (hf.toLp f + hg.toLp g)‖ ∧
      lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ =
        ‖(2 : ℝ)⁻¹ • (hf.toLp f - hg.toLp g)‖ := by
  constructor
  · refine (Lp.norm_eq_lpNorm_of_ae_eq ?_).symm
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (hf.toLp f + hg.toLp g),
      Lp.coeFn_add (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.div_apply,
      Pi.ofNat_apply]
    ring
  · refine (Lp.norm_eq_lpNorm_of_ae_eq ?_).symm
    filter_upwards [Lp.coeFn_smul (2 : ℝ)⁻¹ (hf.toLp f - hg.toLp g),
      Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.div_apply,
      Pi.ofNat_apply]
    ring

/-- **Unit-sphere Hanner inequality for `2 ≤ p` on raw functions.** For `f, g ∈ Lᵖ(μ)` with
`lpNorm f (ENNReal.ofReal p) μ = 1` and `lpNorm g (ENNReal.ofReal p) μ = 1`,
`lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p + lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p ≤ 1`.
-/
theorem lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_norm : lpNorm f (ENNReal.ofReal p) μ = 1)
    (hg_norm : lpNorm g (ENNReal.ofReal p) μ = 1) :
    lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p +
      lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p ≤ 1 := by
  obtain ⟨hadd, hsub⟩ := lpNorm_half_eq_norm_half_smul hf hg
  rw [hadd, hsub]
  have hF : ‖hf.toLp f‖ = 1 := by simpa only [Lp.norm_toLp, toReal_eLpNorm] using hf_norm
  have hG : ‖hg.toLp g‖ = 1 := by simpa only [Lp.norm_toLp, toReal_eLpNorm] using hg_norm
  exact Lp.norm_half_add_rpow_add_norm_half_sub_rpow_le hp hF hG

/-- **Unit-sphere Hanner inequality for `1 ≤ p ≤ 2` on raw functions.** For `f, g ∈ Lᵖ(μ)` with
`lpNorm f (ENNReal.ofReal p) μ = 1` and `lpNorm g (ENNReal.ofReal p) μ = 1`,
`1 ≤ lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p +`
`lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p`. -/
theorem one_le_lpNorm_half_add_rpow_add_lpNorm_half_sub_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_norm : lpNorm f (ENNReal.ofReal p) μ = 1)
    (hg_norm : lpNorm g (ENNReal.ofReal p) μ = 1) :
    1 ≤ lpNorm ((f + g) / 2) (ENNReal.ofReal p) μ ^ p +
      lpNorm ((f - g) / 2) (ENNReal.ofReal p) μ ^ p := by
  obtain ⟨hadd, hsub⟩ := lpNorm_half_eq_norm_half_smul hf hg
  rw [hadd, hsub]
  have hF : ‖hf.toLp f‖ = 1 := by simpa only [Lp.norm_toLp, toReal_eLpNorm] using hf_norm
  have hG : ‖hg.toLp g‖ = 1 := by simpa only [Lp.norm_toLp, toReal_eLpNorm] using hg_norm
  exact Lp.one_le_norm_half_add_rpow_add_norm_half_sub_rpow hp1 hp2 hF hG

end ReverseClarksonAndHanner

/-! ### Part 4: Core `Lᵖ` power, Hölder, and `lpNorm` bridges -/

section LpBridges

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- For `0 < r` and nonnegative `f ∈ Lʳ(μ)`, `lpNorm f (ENNReal.ofReal r) μ ^ r = ∫ x, f x ^ r ∂μ`.
-/
theorem lpNorm_rpow_eq_integral_of_nonneg {r : ℝ} (hr : 0 < r) {f : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hf : MemLp f (ENNReal.ofReal r) μ) :
    lpNorm f (ENNReal.ofReal r) μ ^ r = ∫ x, f x ^ r ∂μ := by
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hr0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hr.le]
  have hint_nn : 0 ≤ ∫ x, ‖f x‖ ^ r ∂μ := integral_nonneg fun _ ↦ by positivity
  rw [← Real.rpow_mul hint_nn, inv_mul_cancel₀ hr.ne', Real.rpow_one]
  refine integral_congr_ae (hf_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg hx]

/-- For `1 < p` and nonnegative `g ∈ Lᵖ(μ)`, `g ^ (p - 1)` belongs to `L^q(μ)` for the conjugate
exponent `q = p / (p - 1)`. -/
theorem memLp_rpow_sub_one {p : ℝ} (hp : 1 < p) {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    MemLp (fun x ↦ g x ^ (p - 1)) (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hmem := hg.norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1] at hmem
  refine hmem.ae_eq (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg hx]

/-- For `1 < p`, `f ∈ Lᵖ(μ)`, and nonnegative `g ∈ Lᵖ(μ)`, `f * g ^ (p - 1)` is integrable. -/
theorem integrable_mul_rpow_sub_one {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    Integrable (fun x ↦ f x * g x ^ (p - 1)) μ := by
  have hconj : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  exact memLp_one_iff_integrable.1 (hf.fun_mul (memLp_rpow_sub_one hp hg hg_nn))

/-- For `1 < p`, nonnegative `f ∈ Lᵖ(μ)`, and `g ∈ Lᵖ(μ)`, `f ^ (p - 1) * g` is integrable. -/
theorem integrable_rpow_sub_one_mul {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Integrable (fun x ↦ f x ^ (p - 1) * g x) μ :=
  (integrable_mul_rpow_sub_one hp hg hf hf_nn).congr (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- For `1 < p` and nonnegative `g ∈ Lᵖ(μ)`, `g ^ (p / (p - 1))` belongs to `L^{p - 1}(μ)`. -/
theorem memLp_rpow_conj_sub_one {p : ℝ} (hp : 1 < p) {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    MemLp (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
  have hmem := hg.norm_rpow_div (ENNReal.ofReal (p / (p - 1)))
  rw [ENNReal.toReal_ofReal hq.le, ← ENNReal.ofReal_div_of_pos hq, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (zero_lt_one.trans hp).ne'] at hmem
  refine hmem.ae_eq (hg_nn.mono fun x hx ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg hx]

/-- For `1 < p` and nonnegative `f, g ∈ Lᵖ(μ)`, `f * g ^ (1 / (p - 1))` belongs to `L^{p - 1}(μ)`.
-/
theorem memLp_mul_rpow_inv_sub_one {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    MemLp (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * g x ^ (1 / (p - 1))) μ :=
    hf.aestronglyMeasurable.mul (hg.aemeasurable.pow_const _).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.2 hp1).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp1.le]
  refine (integrable_rpow_sub_one_mul hp hf hg hf_nn).congr ?_
  filter_upwards [hf_nn, hg_nn] with x hfx hgx
  have hg_inv_nn : 0 ≤ g x ^ (1 / (p - 1)) := Real.rpow_nonneg hgx _
  rw [Real.norm_of_nonneg (mul_nonneg hfx hg_inv_nn), Real.mul_rpow hfx hg_inv_nn,
    ← Real.rpow_mul hgx, one_div_mul_cancel hp1.ne', Real.rpow_one]

/-- For `1 < p`, nonnegative `g`, and `AEStronglyMeasurable g μ`,
`lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =`
`lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1))`. -/
theorem lpNorm_rpow_conj_sub_one {p : ℝ} (hp : 1 < p) {g : α → ℝ}
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) (hg_meas : AEStronglyMeasurable g μ) :
    lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      lpNorm g (ENNReal.ofReal p) μ ^ (p / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 0 < p / (p - 1) := div_pos (zero_lt_one.trans hp) hp1
  have h_ae : (fun x ↦ g x ^ (p / (p - 1))) =ᵐ[μ] fun x ↦ ‖g x‖ ^ (p / (p - 1)) :=
    hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
  rw [lpNorm_congr_ae h_ae, ← toReal_eLpNorm, eLpNorm_norm_rpow g hg_meas hq,
    ← ENNReal.ofReal_mul hp1.le, mul_div_cancel₀ _ hp1.ne', ← ENNReal.toReal_rpow, toReal_eLpNorm]

/-- For `1 < p` and nonnegative `f, g ∈ Lᵖ(μ)`,
`lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =`
`(∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1))`. -/
theorem lpNorm_mul_rpow_inv_sub_one_eq {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ =
      (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hmem := memLp_mul_rpow_inv_sub_one hp hf hg hf_nn hg_nn
  have hprod_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (1 / (p - 1)) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx (Real.rpow_nonneg hgx _)
  have hint_eq : ∫ x, (f x * g x ^ (1 / (p - 1))) ^ (p - 1) ∂μ =
      ∫ x, f x ^ (p - 1) * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    rw [Real.mul_rpow hfx (Real.rpow_nonneg hgx _), ← Real.rpow_mul hgx,
      one_div_mul_cancel hp1.ne', Real.rpow_one]
  calc
    lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ
        = (lpNorm (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ ^
            (p - 1)) ^ (1 / (p - 1)) := by
          rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp1.ne', Real.rpow_one]
    _ = (∫ x, (f x * g x ^ (1 / (p - 1))) ^ (p - 1) ∂μ) ^ (1 / (p - 1)) := by
          rw [lpNorm_rpow_eq_integral_of_nonneg hp1 hprod_nn hmem]
    _ = (∫ x, f x ^ (p - 1) * g x ∂μ) ^ (1 / (p - 1)) := by rw [hint_eq]

/-- Hölder's inequality for `f * g ^ (p - 1)`: for `1 < p` and nonnegative `f, g ∈ Lᵖ(μ)`,
`∫ x, f x * g x ^ (p - 1) ∂μ ≤`
`lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ ^ (p - 1)`. -/
theorem lpNorm_one_mul_rpow_sub_one_le {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x, f x * g x ^ (p - 1) ∂μ ≤
      lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  have hgp := memLp_rpow_sub_one hp hg hg_nn
  have hgp_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ (p - 1) := hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hgp_nn hf hgp
  have h_pow_eq : ∫ x, (g x ^ (p - 1)) ^ (p / (p - 1)) ∂μ = ∫ x, g x ^ p ∂μ := by
    refine integral_congr_ae (hg_nn.mono fun x hx ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul hx, hpq.sub_one_mul_conj]
  rw [← lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf, h_pow_eq,
    ← lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg] at hhold
  rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
    ← Real.rpow_mul lpNorm_nonneg, mul_one_div, hpq.div_conj_eq_sub_one] at hhold
  exact hhold

/-- For `0 < p` and `f, g ∈ Lᵖ(μ)`, the product `f * g` belongs to `L^{p/2}(μ)`. -/
theorem memLp_mul_half {p : ℝ} (hp : 0 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p)
      (ENNReal.ofReal (p / 2)) :=
    Real.HolderTriple.ennrealOfReal ⟨by field_simp; ring, hp, hp⟩
  exact hf.fun_mul hg

/-- Cauchy–Schwarz in `Lᵖ`: for `0 < p` and `f, g ∈ Lᵖ(μ)`,
`lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ≤`
`lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ`. -/
theorem lpNorm_rpow_half_mul_le {p : ℝ} (hp : 0 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ≤
      lpNorm f (ENNReal.ofReal p) μ * lpNorm g (ENNReal.ofReal p) μ := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal p)
      (ENNReal.ofReal (p / 2)) :=
    Real.HolderTriple.ennrealOfReal ⟨by field_simp; ring, hp, hp⟩
  have he := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ)
    (p := ENNReal.ofReal p) (q := ENNReal.ofReal p) (r := ENNReal.ofReal (p / 2))
    (fun a b : ℝ ↦ a * b) 1 continuous_mul hf.aestronglyMeasurable hg.aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by simp)
  simp only [ENNReal.coe_one, one_mul] at he
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) he

/-- For `0 < p` and nonnegative `f, g ∈ Lᵖ(μ)`,
`∫ x, (f x * g x) ^ (p / 2) ∂μ = lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2)`.
-/
theorem integral_mul_rpow_half_eq {p : ℝ} (hp : 0 < p) {f g : α → ℝ}
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x, (f x * g x) ^ (p / 2) ∂μ =
      lpNorm (fun x ↦ f x * g x) (ENNReal.ofReal (p / 2)) μ ^ (p / 2) := by
  have h_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx hgx
  exact (lpNorm_rpow_eq_integral_of_nonneg (half_pos hp) h_nn (memLp_mul_half hp hf hg)).symm

end LpBridges

end Papers.arxiv_2601_21594
