module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, "Ramp, Plateau, and Wormholes
   without Averaging, and Hyper-non-perturbative Structures in Gravity", arXiv:2608.02743 (v2),
   https://arxiv.org/abs/2608.02743. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# JT Gravity Double-Trumpet Amplitude and Regularized Baby-Universe Propagator

Formalization of Sections 4.3.2 and 4.4.1 (propagator part) of `arXiv:2608.02743v2`
(`erratic_draft_revised.tex`):

* JT double-trumpet wormhole amplitude `Z_DT(β₁, β₂)` (`eq 4.49`).
* Schwinger-parameter evaluation of the `s`-regularized propagator `g_DT^reg(s; a₁, a₂)` for
  `s ∈ (0, 1)` (`eq 4.50`, fn 15).
* Exact `s → 1⁻` pole and logarithmic expansion (`eq 4.50`, fn 15).
* Exact `s = 1` energy derivative of the propagator and matching derivative of `-log(√a₁ + √a₂)`.

## Source correspondence

* `erratic_draft_revised.tex`: `\label{dtr}`, `\label{jtgx}` (Sec. 4.3.2 &
  4.4.1, fn 15).
* Reference version: `arXiv:2608.02743v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_02743

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 4.3.2 & 4.4.1: JT Double Trumpet and Regularized Propagator -/

section JTDoubleTrumpet

/-- JT gravity double-trumpet wormhole amplitude `Z_DT(β₁, β₂) = √(β₁ β₂) / (2π (β₁ + β₂))`
(`eq 4.49`). -/
noncomputable def jtDoubleTrumpet (β₁ β₂ : ℝ) : ℝ :=
  Real.sqrt (β₁ * β₂) / (2 * Real.pi * (β₁ + β₂))

theorem jtDoubleTrumpet_def (β₁ β₂ : ℝ) :
    jtDoubleTrumpet β₁ β₂ = Real.sqrt (β₁ * β₂) / (2 * Real.pi * (β₁ + β₂)) := by rfl

@[simp]
theorem jtDoubleTrumpet_apply (β₁ β₂ : ℝ) :
    jtDoubleTrumpet β₁ β₂ = Real.sqrt (β₁ * β₂) / (2 * Real.pi * (β₁ + β₂)) := by rfl

/-- Regularized baby-universe propagator `g_DT^reg(s; a₁, a₂)` for `a₁, a₂ > 0` (`eq 4.50`,
fn 15). -/
noncomputable def jtPropReg (s a₁ a₂ : ℝ) : ℝ :=
  ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
    ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2) ^ s)) *
      Real.exp (-p.1 * a₁ - p.2 * a₂)

theorem jtPropReg_def (s a₁ a₂ : ℝ) :
    jtPropReg s a₁ a₂ = ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2) ^ s)) *
        Real.exp (-p.1 * a₁ - p.2 * a₂) := by rfl

private lemma integrableOn_rpow_mul_inv_sqrt {s a₁ a₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hbd : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * (Real.sqrt (a₁ * a₂))⁻¹) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : (-1 : ℝ) < s - 1)).1.mul_const _
    refine hbd.mono' ((by fun_prop : Measurable fun u : ℝ ↦
      u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    have hprod : a₁ * a₂ ≤ (a₁ + u) * (a₂ + u) :=
      mul_le_mul (by linarith) (by linarith) ha₂.le (by linarith)
    have hle : (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ ≤ (Real.sqrt (a₁ * a₂))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (mul_pos ha₁ ha₂)) (Real.sqrt_le_sqrt hprod)
    rw [div_eq_mul_inv,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (by positivity))]
    exact mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
  · have hbd : IntegrableOn (fun u : ℝ ↦ u ^ (s - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hbd.mono'
      ((by fun_prop : Measurable fun u : ℝ ↦
        u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 < u := hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hprod : u ^ 2 ≤ (a₁ + u) * (a₂ + u) := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) hu0.le (by linarith)
    have hle : (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ ≤ u⁻¹ := by
      calc (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹
          ≤ (Real.sqrt (u ^ 2))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (pow_pos hu0 2)) (Real.sqrt_le_sqrt hprod)
        _ = u⁻¹ := by rw [Real.sqrt_sq hu0.le]
    rw [div_eq_mul_inv,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (by positivity))]
    calc
      u ^ (s - 1) * (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ ≤ u ^ (s - 1) * u⁻¹ :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hu0.le _)
      _ = u ^ (s - 2) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
        ring_nf

private lemma integrableOn_rpow_mul_exp_neg_mul {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := a - 1) (b := r)
    (by linarith) one_pos hr
  simpa only [Real.rpow_one, neg_mul] using h

/-- Schwinger-parameter evaluation of `jtPropReg s a₁ a₂` for `a₁, a₂ > 0` and `s ∈ (0, 1)`
(`eq 4.50`). -/
theorem jtPropReg_eq {s a₁ a₂ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) /
        (2 * Real.pi * (p.1 + p.2) ^ s)) * Real.exp (-p.1 * a₁ - p.2 * a₂))
        (Ioi 0 ×ˢ Ioi 0) ∧
      jtPropReg s a₁ a₂ = (2 * Real.Gamma s)⁻¹ *
        ∫ u in Ioi 0, u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦
    (2 * Real.pi * Real.Gamma s)⁻¹ * u ^ (s - 1) *
      (p.1 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₁ + u) * p.1)) *
      (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₂ + u) * p.2))
  let F : ℝ × ℝ → ℝ := fun p ↦
    ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2) ^ s)) *
      Real.exp (-p.1 * a₁ - p.2 * a₂)
  have hGs : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs0
  have hμ_prod : volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = μ.prod μ := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hΦ_meas : AEMeasurable (fun x : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (Φ x.1 x.2))
      ((μ.prod μ).prod μ) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have h_inner_p : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ = ENNReal.ofReal (F p) := by
    rintro ⟨β₁, β₂⟩ ⟨hβ₁, hβ₂⟩
    have hβ₁p : 0 < β₁ := mem_Ioi.mp hβ₁
    have hβ₂p : 0 < β₂ := mem_Ioi.mp hβ₂
    let C : ℝ := (β₁ * β₂) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * Real.Gamma s) *
      Real.exp (-β₁ * a₁ - β₂ * a₂)
    have h_eq : ∀ u : ℝ, Φ (β₁, β₂) u = C * (u ^ (s - 1) * Real.exp (-((β₁ + β₂) * u))) := by
      intro u
      have hexp : Real.exp (-(a₁ + u) * β₁) * Real.exp (-(a₂ + u) * β₂) =
          Real.exp (-β₁ * a₁ - β₂ * a₂) * Real.exp (-((β₁ + β₂) * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      dsimp only [Φ, C]
      rw [Real.mul_rpow hβ₁p.le hβ₂p.le]
      calc
        (2 * Real.pi * Real.Gamma s)⁻¹ * u ^ (s - 1) *
            (β₁ ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₁ + u) * β₁)) *
            (β₂ ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₂ + u) * β₂))
          = (β₁ ^ (-(1 / 2 : ℝ)) * β₂ ^ (-(1 / 2 : ℝ))) / (2 * Real.pi * Real.Gamma s) *
              (Real.exp (-(a₁ + u) * β₁) * Real.exp (-(a₂ + u) * β₂)) * u ^ (s - 1) := by ring
        _ = _ := by rw [hexp]; ring
    have hint_u : IntegrableOn (fun u ↦ Φ (β₁, β₂) u) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul hs0 (add_pos hβ₁p hβ₂p)).const_mul C)
        (fun u _ ↦ (h_eq u).symm) measurableSet_Ioi
    have hnonneg_u : ∀ᵐ u ∂μ, 0 ≤ Φ (β₁, β₂) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      dsimp only [Φ]
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u]
    congr 1
    simp_rw [h_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hs0 (add_pos hβ₁p hβ₂p)]
    dsimp only [C, F]
    rw [Real.div_rpow zero_le_one (add_pos hβ₁p hβ₂p).le, Real.one_rpow]
    field_simp [hGs.ne', Real.pi_ne_zero]
  have h_inner_u : ∀ u ∈ Ioi (0 : ℝ),
      ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) =
        ENNReal.ofReal
          ((2 * Real.Gamma s)⁻¹ * (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)))) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    let c : ℝ := (2 * Real.pi * Real.Gamma s)⁻¹ * u ^ (s - 1)
    let g₁ : ℝ → ℝ := fun β₁ ↦ β₁ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((a₁ + u) * β₁))
    let g₂ : ℝ → ℝ := fun β₂ ↦ β₂ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((a₂ + u) * β₂))
    have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
    have hsplit : ∀ᵐ p ∂(μ.prod μ),
        ENNReal.ofReal (Φ p u) =
          ENNReal.ofReal c * (ENNReal.ofReal (g₁ p.1) * ENNReal.ofReal (g₂ p.2)) := by
      rw [← hμ_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hg1_nn : 0 ≤ g₁ p.1 := by dsimp only [g₁]; positivity
      have hg2_nn : 0 ≤ g₂ p.2 := by dsimp only [g₂]; positivity
      have hΦ_eq : Φ p u = c * (g₁ p.1 * g₂ p.2) := by
        dsimp only [Φ, c, g₁, g₂]
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        simp_rw [neg_mul]
        ring
      rw [hΦ_eq, ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_mul hg1_nn]
    have hg1_m : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (g₁ x)) μ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable g₁)).aemeasurable
    have hg2_m : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (g₂ x)) μ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable g₂)).aemeasurable
    rw [lintegral_congr_ae hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul hg1_m hg2_m]
    have hg1_int : IntegrableOn g₁ (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₁ hu0)
    have hg2_int : IntegrableOn g₂ (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₂ hu0)
    have hg1_nn : ∀ᵐ β₁ ∂μ, 0 ≤ g₁ β₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β₁ hβ₁
      have hβ₁p : 0 < β₁ := hβ₁
      dsimp only [g₁]; positivity
    have hg2_nn : ∀ᵐ β₂ ∂μ, 0 ≤ g₂ β₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β₂ hβ₂
      have hβ₂p : 0 < β₂ := hβ₂
      dsimp only [g₂]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg1_int hg1_nn,
      ← ofReal_integral_eq_lintegral_ofReal hg2_int hg2_nn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₁ hu0),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₂ hu0),
      Real.Gamma_one_half_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hc_nn]
    congr 1
    rw [Real.div_rpow zero_le_one (add_pos ha₁ hu0).le,
      Real.div_rpow zero_le_one (add_pos ha₂ hu0).le,
      Real.one_rpow]
    simp_rw [← Real.sqrt_eq_rpow]
    rw [Real.sqrt_mul (add_pos ha₁ hu0).le (a₂ + u)]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    dsimp only [c]
    field_simp [hGs.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr (add_pos ha₁ hu0)).ne',
      (Real.sqrt_pos.mpr (add_pos ha₂ hu0)).ne']
    nlinarith [hsq]
  have hton : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p) =
      ENNReal.ofReal ((2 * Real.Gamma s)⁻¹ *
        ∫ u in Ioi 0, u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))) := by
    have h1 : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal (F p) = ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ := by
      rw [← hμ_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      exact (h_inner_p p hp).symm
    have h2 : ∀ᵐ u ∂μ, ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) =
        ENNReal.ofReal
          ((2 * Real.Gamma s)⁻¹ * (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact h_inner_u u hu
    have hu_int : IntegrableOn
        (fun u ↦ (2 * Real.Gamma s)⁻¹ * (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)))) (Ioi 0) :=
      (integrableOn_rpow_mul_inv_sqrt hs0 hs1 ha₁ ha₂).const_mul _
    have hu_nn : ∀ᵐ u ∂μ,
        0 ≤ (2 * Real.Gamma s)⁻¹ * (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := mem_Ioi.mp hu
      positivity
    calc
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p)
        = ∫⁻ p, ENNReal.ofReal (F p) ∂(μ.prod μ) := by rw [hμ_prod]
      _ = ∫⁻ p, ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ ∂(μ.prod μ) := lintegral_congr_ae h1
      _ = ∫⁻ u, ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) ∂μ := lintegral_lintegral_swap hΦ_meas
      _ = ∫⁻ u, ENNReal.ofReal ((2 * Real.Gamma s)⁻¹ *
            (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)))) ∂μ := lintegral_congr_ae h2
      _ = ENNReal.ofReal (∫ u in Ioi 0, (2 * Real.Gamma s)⁻¹ *
            (u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)))) :=
          (ofReal_integral_eq_lintegral_ofReal hu_int hu_nn).symm
      _ = ENNReal.ofReal ((2 * Real.Gamma s)⁻¹ *
            ∫ u in Ioi 0, u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))) := by
          rw [integral_const_mul]
  have hF_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))] F := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    dsimp only [F]
    positivity
  have hF_int : IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    refine ⟨(by fun_prop : Measurable F).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal ‖F p‖ =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p) := by
      refine lintegral_congr_ae (hF_nn.mono fun p hp ↦ ?_)
      dsimp only at hp ⊢
      rw [Real.norm_of_nonneg hp]
    rw [hnorm, hton]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [jtPropReg_def, integral_eq_lintegral_of_nonneg_ae hF_nn hF_int.aestronglyMeasurable, hton,
    ENNReal.toReal_ofReal]
  refine mul_nonneg (inv_nonneg.mpr (by positivity))
    (setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_)
  have hu0 : 0 < u := mem_Ioi.mp hu
  positivity

private lemma hasDerivAt_two_mul_log_add_sqrt {a₁ a₂ u : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hu : 0 ≤ u) :
    HasDerivAt (fun t ↦ 2 * Real.log (Real.sqrt (a₁ + t) + Real.sqrt (a₂ + t)))
      ((Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹) u := by
  have h1 : HasDerivAt (fun t ↦ Real.sqrt (a₁ + t)) ((2 * Real.sqrt (a₁ + u))⁻¹) u := by
    simpa [one_div] using HasDerivAt.sqrt ((hasDerivAt_id u).const_add a₁)
      (by simp only [id_eq]; linarith)
  have h2 : HasDerivAt (fun t ↦ Real.sqrt (a₂ + t)) ((2 * Real.sqrt (a₂ + u))⁻¹) u := by
    simpa [one_div] using HasDerivAt.sqrt ((hasDerivAt_id u).const_add a₂)
      (by simp only [id_eq]; linarith)
  have hsum := h1.add h2
  have hpos : Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u) ≠ 0 := by positivity
  have hlog := (hsum.log hpos).const_mul 2
  refine hlog.congr_deriv ?_
  simp only [Pi.add_apply]
  rw [Real.sqrt_mul (by linarith)]
  have hs1 : Real.sqrt (a₁ + u) ≠ 0 := by positivity
  have hs2 : Real.sqrt (a₂ + u) ≠ 0 := by positivity
  field_simp [hs1, hs2, hpos]
  ring

private lemma integral_Ioc_inv_sqrt {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∫ u in Ioc (0 : ℝ) 1, (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ =
      2 * Real.log (Real.sqrt (a₁ + 1) + Real.sqrt (a₂ + 1)) -
        2 * Real.log (Real.sqrt a₁ + Real.sqrt a₂) := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have hint : IntervalIntegrable (fun u ↦ (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 < (a₁ + u) * (a₂ + u) := mul_pos (by linarith [hu.1]) (by linarith [hu.1])
    exact ((ContinuousAt.sqrt
      ((continuousAt_const.add continuousAt_id).mul
        (continuousAt_const.add continuousAt_id))).inv₀
      (Real.sqrt_pos.mpr hu0).ne').continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_two_mul_log_add_sqrt ha₁ ha₂
      (by rw [Set.uIcc_of_le zero_le_one] at hu; exact hu.1))
    hint
  simpa using h

private lemma jt_rem_bound {a₁ a₂ u : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hu : 1 < u) :
    ‖(Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ - u⁻¹‖ ≤ (a₁ + a₂ + a₁ * a₂) * u ^ (-2 : ℝ) := by
  have hu0 : 0 < u := zero_lt_one.trans hu
  have hprod : u ^ 2 ≤ (a₁ + u) * (a₂ + u) := by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) hu0.le (by linarith)
  have hsqrt_ge : u ≤ Real.sqrt ((a₁ + u) * (a₂ + u)) := Real.le_sqrt_of_sq_le hprod
  set S := Real.sqrt ((a₁ + u) * (a₂ + u))
  have hS_pos : 0 < S := lt_of_lt_of_le hu0 hsqrt_ge
  have hinv_le : S⁻¹ ≤ u⁻¹ := inv_anti₀ hu0 hsqrt_ge
  have hdiff_nn : 0 ≤ u⁻¹ - S⁻¹ := sub_nonneg.mpr hinv_le
  rw [norm_sub_rev, Real.norm_of_nonneg hdiff_nn]
  have hS_sq : S ^ 2 = (a₁ + u) * (a₂ + u) := Real.sq_sqrt (by positivity)
  have hdiff_id : u⁻¹ - S⁻¹ = ((a₁ + a₂) * u + a₁ * a₂) / (u * S * (S + u)) := by
    have hS0 : S ≠ 0 := hS_pos.ne'
    have hSu : S + u ≠ 0 := by positivity
    field_simp [hu0.ne', hS0, hSu]
    nlinarith [hS_sq]
  rw [hdiff_id]
  have hden : u ^ 3 ≤ u * S * (S + u) := by
    have h1 : u ^ 2 ≤ u * S := by rw [sq]; exact mul_le_mul_of_nonneg_left hsqrt_ge hu0.le
    have h2 : u ≤ S + u := le_add_of_nonneg_left hS_pos.le
    calc
      u ^ 3 = u ^ 2 * u := by ring
      _ ≤ (u * S) * (S + u) := mul_le_mul h1 h2 hu0.le (by positivity)
  have h12 : 0 ≤ a₁ * a₂ := mul_nonneg ha₁.le ha₂.le
  have hnum : (a₁ + a₂) * u + a₁ * a₂ ≤ (a₁ + a₂ + a₁ * a₂) * u := by nlinarith [h12]
  calc
    ((a₁ + a₂) * u + a₁ * a₂) / (u * S * (S + u))
      ≤ ((a₁ + a₂ + a₁ * a₂) * u) / u ^ 3 :=
        div_le_div₀ (by positivity) hnum (pow_pos hu0 3) hden
    _ = (a₁ + a₂ + a₁ * a₂) * u ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu0.le,
          Real.rpow_natCast]
        field_simp [hu0.ne']

private lemma integrableOn_jt_rem {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun u : ℝ ↦ (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ - u⁻¹) (Ioi 1) := by
  have hbd : IntegrableOn (fun u : ℝ ↦ (a₁ + a₂ + a₁ * a₂) * u ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul _
  refine hbd.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact jt_rem_bound ha₁ ha₂ hu

private lemma integral_Ioi_jt_rem {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    ∫ u in Ioi (1 : ℝ), ((Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ - u⁻¹) =
      2 * Real.log 2 - 2 * Real.log (Real.sqrt (a₁ + 1) + Real.sqrt (a₂ + 1)) := by
  let G : ℝ → ℝ := fun u ↦ 2 * Real.log (Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u)) - Real.log u
  have hderiv : ∀ u ∈ Ici (1 : ℝ),
      HasDerivAt G ((Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹ - u⁻¹) u := by
    intro u hu
    have hu1 : (1 : ℝ) ≤ u := hu
    exact (hasDerivAt_two_mul_log_add_sqrt ha₁ ha₂ (by linarith)).sub
      (Real.hasDerivAt_log (by linarith))
  have hG_eq : ∀ u ∈ Ioi (0 : ℝ),
      G u = 2 * Real.log (Real.sqrt (a₁ / u + 1) + Real.sqrt (a₂ / u + 1)) := by
    intro u hu
    have hu0 : 0 < u := hu
    have hlog : Real.log u = 2 * Real.log (Real.sqrt u) := by
      conv_lhs => rw [← Real.sq_sqrt hu0.le]
      rw [Real.log_pow]
      norm_num
    have hpos : Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u) ≠ 0 := by positivity
    have hs_pos : Real.sqrt u ≠ 0 := by positivity
    have hdiv1 : Real.sqrt (a₁ + u) / Real.sqrt u = Real.sqrt (a₁ / u + 1) := by
      rw [← Real.sqrt_div (by linarith), add_div, div_self hu0.ne']
    have hdiv2 : Real.sqrt (a₂ + u) / Real.sqrt u = Real.sqrt (a₂ / u + 1) := by
      rw [← Real.sqrt_div (by linarith), add_div, div_self hu0.ne']
    dsimp only [G]
    rw [hlog, ← mul_sub, ← Real.log_div hpos hs_pos, add_div, hdiv1, hdiv2]
  have hlim : Tendsto G atTop (𝓝 (2 * Real.log 2)) := by
    have hlim_aux : Tendsto (fun u : ℝ ↦
        2 * Real.log (Real.sqrt (a₁ / u + 1) + Real.sqrt (a₂ / u + 1))) atTop
        (𝓝 (2 * Real.log 2)) := by
      have ht1 : Tendsto (fun u : ℝ ↦ Real.sqrt (a₁ / u + 1)) atTop (𝓝 (Real.sqrt (0 + 1))) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).sqrt
      have ht2 : Tendsto (fun u : ℝ ↦ Real.sqrt (a₂ / u + 1)) atTop (𝓝 (Real.sqrt (0 + 1))) :=
        ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds).sqrt
      have ht := (ht1.add ht2).log (by norm_num)
      simpa [one_add_one_eq_two] using ht.const_mul 2
    refine hlim_aux.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact (hG_eq u hu).symm
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_jt_rem ha₁ ha₂) hlim
  simpa [G, Real.log_one, sub_zero] using hint

/-- Exact `s → 1⁻` pole and logarithmic expansion of `jtPropReg s a₁ a₂` (`eq 4.50` & fn 15):
`jtPropReg s a₁ a₂ - (2 * Γ(s) * (1 - s))⁻¹ → -log(√a₁ + √a₂) + log 2`. -/
theorem tendsto_jtPropReg_sub_pole {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun s : ℝ ↦ jtPropReg s a₁ a₂ - (2 * Real.Gamma s * (1 - s))⁻¹)
      (𝓝[<] 1) (𝓝 (-Real.log (Real.sqrt a₁ + Real.sqrt a₂) + Real.log 2)) := by
  let f : ℝ → ℝ := fun u ↦ (Real.sqrt ((a₁ + u) * (a₂ + u)))⁻¹
  let rem : ℝ → ℝ := fun u ↦ f u - u⁻¹
  let I₁ : ℝ → ℝ := fun s ↦ ∫ u in Ioc (0 : ℝ) 1, u ^ (s - 1) * f u
  let I₂ : ℝ → ℝ := fun s ↦ ∫ u in Ioi (1 : ℝ), u ^ (s - 1) * rem u
  have hIoc_lim : Tendsto I₁ (𝓝[<] 1) (𝓝 (∫ u in Ioc (0 : ℝ) 1, f u)) := by
    have hbd : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (a₁ * a₂))⁻¹) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))).1.mul_const _
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ u ^ (-(1 / 2 : ℝ)) * (Real.sqrt (a₁ * a₂))⁻¹) ?_ ?_ hbd ?_
    · filter_upwards with s
      exact (by fun_prop : Measurable fun u ↦ u ^ (s - 1) * f u).aestronglyMeasurable
    · have hs_mem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
          (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)
      filter_upwards [hs_mem] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hprod : a₁ * a₂ ≤ (a₁ + u) * (a₂ + u) :=
        mul_le_mul (by linarith) (by linarith) ha₂.le (by linarith)
      have hf_le : f u ≤ (Real.sqrt (a₁ * a₂))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (mul_pos ha₁ ha₂)) (Real.sqrt_le_sqrt hprod)
      have hrpow_le : u ^ (s - 1) ≤ u ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hu0 hu.2 (by linarith [hs.1])
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) (by positivity))]
      exact mul_le_mul hrpow_le hf_le (by positivity) (Real.rpow_nonneg hu0.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have hcont : Continuous fun s : ℝ ↦ u ^ (s - 1) * f u := by fun_prop (disch := positivity)
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hIoi_lim : Tendsto I₂ (𝓝[<] 1) (𝓝 (∫ u in Ioi (1 : ℝ), rem u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u ↦ ‖rem u‖) ?_ ?_ (integrableOn_jt_rem ha₁ ha₂).norm ?_
    · filter_upwards with s
      exact (by fun_prop : Measurable fun u ↦ u ^ (s - 1) * rem u).aestronglyMeasurable
    · have hs_mem : Ioo (1 / 2 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
          (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)
      filter_upwards [hs_mem] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hrpow_le : u ^ (s - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith [hs.2])
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hu1).le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) hrpow_le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := zero_lt_one.trans hu
      have hcont : Continuous fun s : ℝ ↦ u ^ (s - 1) * rem u := by fun_prop (disch := positivity)
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have hdecomp : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      jtPropReg s a₁ a₂ - (2 * Real.Gamma s * (1 - s))⁻¹ =
        (2 * Real.Gamma s)⁻¹ * (I₁ s + I₂ s) := by
    have hs_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
        (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)
    filter_upwards [hs_mem] with s hs
    have hsplit_int := (jtPropReg_eq hs.1 hs.2 ha₁ ha₂).2
    have hu_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioi 0) :=
      (integrableOn_rpow_mul_inv_sqrt hs.1 hs.2 ha₁ ha₂).congr_fun
        (fun _ _ ↦ by dsimp [f]; rw [div_eq_mul_inv]) measurableSet_Ioi
    have hIoc_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioc 0 1) :=
      hu_int.mono_set Ioc_subset_Ioi_self
    have hIoi_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioi 1) :=
      hu_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hs.2]) zero_lt_one
    have hIoi_rem_int : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1) * rem u) (Ioi 1) := by
      refine (integrableOn_jt_rem ha₁ ha₂).norm.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hu1).le _)]
      have hrpow_le : u ^ (s - 1) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hu1.le (by linarith [hs.2])
      exact mul_le_of_le_one_left (norm_nonneg _) hrpow_le
    have hIoi_eq : ∫ u in Ioi (1 : ℝ), u ^ (s - 1) * f u =
        I₂ s + (1 - s)⁻¹ := by
      have hfun : EqOn (fun u : ℝ ↦ u ^ (s - 1) * rem u + u ^ (s - 2))
          (fun u : ℝ ↦ u ^ (s - 1) * f u) (Ioi 1) := by
        intro u hu
        have hu0 : 0 < u := zero_lt_one.trans hu
        dsimp only [rem]
        rw [mul_sub, sub_add_eq_add_sub, ← Real.rpow_neg_one u, ← Real.rpow_add hu0]
        ring_nf
      have hrpow_val : -(1 : ℝ) ^ (s - 2 + 1) / (s - 2 + 1) = (1 - s)⁻¹ := by
        rw [Real.one_rpow]
        have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
        have h1s : s - 2 + 1 ≠ 0 := by linarith [hs.2]
        field_simp [hs1, h1s]
        linarith
      rw [← setIntegral_congr_fun measurableSet_Ioi hfun,
        integral_add hIoi_rem_int hrpow_int,
        integral_Ioi_rpow_of_lt (by linarith [hs.2]) zero_lt_one, hrpow_val]
    have hunion :
        ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * f u = I₁ s + ∫ u in Ioi (1 : ℝ), u ^ (s - 1) * f u := by
      rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi_int]
    have hfull : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * (f u) =
        I₁ s + I₂ s + (1 - s)⁻¹ := by
      rw [hunion, hIoi_eq]; ring
    have hfull' : ∫ u in Ioi (0 : ℝ), u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u)) =
        I₁ s + I₂ s + (1 - s)⁻¹ := by
      rw [show (∫ u in Ioi (0 : ℝ), u ^ (s - 1) / Real.sqrt ((a₁ + u) * (a₂ + u))) =
          ∫ u in Ioi (0 : ℝ), u ^ (s - 1) * f u from
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ div_eq_mul_inv _ _, hfull]
    rw [hsplit_int, hfull']
    have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs.1).ne'
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    field_simp [hGs, h1s]
    ring
  have hGamma : Tendsto (fun s : ℝ ↦ (2 * Real.Gamma s)⁻¹) (𝓝[<] 1) (𝓝 (2⁻¹)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (2 * Real.Gamma s)⁻¹) 1 := by
      have hdg := Real.differentiableAt_Gamma (s := (1 : ℝ)) (fun m ↦ by linarith)
      exact (hdg.continuousAt.const_mul 2).inv₀ (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_prod := hGamma.mul (hIoc_lim.add hIoi_lim)
  rw [integral_Ioc_inv_sqrt ha₁ ha₂, integral_Ioi_jt_rem ha₁ ha₂] at hlim_prod
  refine hlim_prod.congr' (hdecomp.mono fun _ h ↦ h.symm) |>.trans_eq ?_
  ext
  ring_nf

/-- Pole-subtracted `s → 1⁻` limit using `(2 * (1 - s))⁻¹` and Euler-Mascheroni / `deriv Gamma 1`
(`eq 4.50` & fn 15). -/
theorem tendsto_jtPropReg_sub_pure_pole {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Tendsto (fun s : ℝ ↦ jtPropReg s a₁ a₂ - (2 * (1 - s))⁻¹)
      (𝓝[<] 1) (𝓝 (-Real.log (Real.sqrt a₁ + Real.sqrt a₂) + Real.log 2 +
        deriv Real.Gamma 1 / 2)) := by
  have hslope : Tendsto (fun s : ℝ ↦ (Real.Gamma s - Real.Gamma 1) / (s - 1))
      (𝓝[<] 1) (𝓝 (deriv Real.Gamma 1)) := by
    have hd : HasDerivWithinAt Real.Gamma (deriv Real.Gamma 1) (Iio 1) 1 := by
      rw [Real.hasDerivAt_Gamma_one.deriv]
      exact Real.hasDerivAt_Gamma_one.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    have hsub : Iio (1 : ℝ) \ {1} = Iio 1 := sdiff_eq_self_iff_disjoint.mpr (by simp)
    rw [hsub] at hd
    exact hd.congr (fun s ↦ slope_def_field Real.Gamma 1 s)
  have hGamma : Tendsto (fun s : ℝ ↦ (2 * Real.Gamma s)⁻¹) (𝓝[<] 1) (𝓝 (2⁻¹)) := by
    have hc : ContinuousAt (fun s : ℝ ↦ (2 * Real.Gamma s)⁻¹) 1 :=
      ((Real.differentiableAt_Gamma (s := (1 : ℝ)) (fun m ↦ by linarith)).continuousAt.const_mul
        2).inv₀ (by simp)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun s : ℝ ↦ (2 * Real.Gamma s * (1 - s))⁻¹ - (2 * (1 - s))⁻¹)
      (𝓝[<] 1) (𝓝 (deriv Real.Gamma 1 / 2)) := by
    have heq : ∀ᶠ s in 𝓝[<] (1 : ℝ),
        (2 * Real.Gamma s * (1 - s))⁻¹ - (2 * (1 - s))⁻¹ =
          (2 * Real.Gamma s)⁻¹ * ((Real.Gamma s - Real.Gamma 1) / (s - 1)) := by
      have hs_mem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
          (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)
      filter_upwards [hs_mem] with s hs
      have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs.1).ne'
      have h1s : s - 1 ≠ 0 := by linarith [hs.2]
      have h1s' : 1 - s ≠ 0 := by linarith [hs.2]
      rw [Real.Gamma_one]
      field_simp [hGs, h1s, h1s']
      ring
    refine ((hGamma.mul hslope).congr' (heq.mono fun _ h ↦ h.symm)).trans_eq ?_
    ring_nf
  have hsum := (tendsto_jtPropReg_sub_pole ha₁ ha₂).add hdiff
  refine hsum.congr (fun s ↦ ?_)
  ring

private lemma hasDerivAt_jt_deriv_antideriv {a₁ a₂ u : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hu : 0 ≤ u) :
    HasDerivAt
      (fun t : ℝ ↦ -2 / (Real.sqrt (a₁ + t) * (Real.sqrt (a₁ + t) + Real.sqrt (a₂ + t))))
      ((Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) u := by
  have hx : HasDerivAt (fun t ↦ Real.sqrt (a₁ + t)) ((2 * Real.sqrt (a₁ + u))⁻¹) u := by
    simpa [one_div] using HasDerivAt.sqrt ((hasDerivAt_id u).const_add a₁)
      (by simp only [id_eq]; linarith)
  have hy : HasDerivAt (fun t ↦ Real.sqrt (a₂ + t)) ((2 * Real.sqrt (a₂ + u))⁻¹) u := by
    simpa [one_div] using HasDerivAt.sqrt ((hasDerivAt_id u).const_add a₂)
      (by simp only [id_eq]; linarith)
  have hden := hx.mul (hx.add hy)
  have hx0 : Real.sqrt (a₁ + u) ≠ 0 := by positivity
  have hy0 : Real.sqrt (a₂ + u) ≠ 0 := by positivity
  have hden0 : Real.sqrt (a₁ + u) * (Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u)) ≠ 0 := by positivity
  have hq := (hasDerivAt_const u (-2 : ℝ)).div hden hden0
  refine hq.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply]
  have hxsq : Real.sqrt (a₁ + u) ^ 2 = a₁ + u := Real.sq_sqrt (by linarith)
  have hysq : Real.sqrt (a₂ + u) ^ 2 = a₂ + u := Real.sq_sqrt (by linarith)
  field_simp [hx0, hy0, hden0]
  ring

/-- Exact `s = 1` energy derivative of the double-trumpet propagator (`eq 4.50`):
`∫∫ β₁ (β₁ β₂)^(-1/2) / (2π(β₁+β₂)) exp(-β₁ a₁ - β₂ a₂) = (2 √a₁ (√a₁ + √a₂))⁻¹`. -/
theorem jtProp_deriv_integral {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) /
        (2 * Real.pi * (p.1 + p.2))) * Real.exp (-p.1 * a₁ - p.2 * a₂))
        (Ioi 0 ×ˢ Ioi 0) ∧
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        p.1 * ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2))) *
          Real.exp (-p.1 * a₁ - p.2 * a₂) =
        (2 * Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂))⁻¹ := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let Φ : (ℝ × ℝ) → ℝ → ℝ := fun p u ↦
    (2 * Real.pi)⁻¹ * (p.1 ^ (1 / 2 : ℝ) * Real.exp (-(a₁ + u) * p.1)) *
      (p.2 ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₂ + u) * p.2))
  let F : ℝ × ℝ → ℝ := fun p ↦
    p.1 * ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2))) *
      Real.exp (-p.1 * a₁ - p.2 * a₂)
  have hμ_prod : volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) = μ.prod μ := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hΦ_meas : AEMeasurable (fun x : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (Φ x.1 x.2))
      ((μ.prod μ).prod μ) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).aemeasurable
  have h_inner_p : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
      ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ = ENNReal.ofReal (F p) := by
    rintro ⟨β₁, β₂⟩ ⟨hβ₁, hβ₂⟩
    have hβ₁p : 0 < β₁ := mem_Ioi.mp hβ₁
    have hβ₂p : 0 < β₂ := mem_Ioi.mp hβ₂
    let C : ℝ := β₁ * (β₁ * β₂) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi) *
      Real.exp (-β₁ * a₁ - β₂ * a₂)
    have h_eq : ∀ u : ℝ,
        Φ (β₁, β₂) u = C * ((u ^ ((1 : ℝ) - 1)) * Real.exp (-((β₁ + β₂) * u))) := by
      intro u
      have hb1_half : β₁ * β₁ ^ (-(1 / 2 : ℝ)) = β₁ ^ (1 / 2 : ℝ) := by
        conv_lhs => lhs; rw [← Real.rpow_one β₁]
        rw [← Real.rpow_add hβ₁p]
        norm_num
      have hexp : Real.exp (-(a₁ + u) * β₁) * Real.exp (-(a₂ + u) * β₂) =
          Real.exp (-β₁ * a₁ - β₂ * a₂) * Real.exp (-((β₁ + β₂) * u)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      dsimp only [Φ, C]
      rw [Real.mul_rpow hβ₁p.le hβ₂p.le, sub_self, Real.rpow_zero, one_mul]
      calc
        (2 * Real.pi)⁻¹ * (β₁ ^ (1 / 2 : ℝ) * Real.exp (-(a₁ + u) * β₁)) *
            (β₂ ^ (-(1 / 2 : ℝ)) * Real.exp (-(a₂ + u) * β₂))
          = (β₁ ^ (1 / 2 : ℝ) * β₂ ^ (-(1 / 2 : ℝ))) / (2 * Real.pi) *
              (Real.exp (-(a₁ + u) * β₁) * Real.exp (-(a₂ + u) * β₂)) := by ring
        _ = _ := by rw [← hb1_half, hexp]; ring
    have hint_u : IntegrableOn (fun u ↦ Φ (β₁, β₂) u) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_rpow_mul_exp_neg_mul one_pos (add_pos hβ₁p hβ₂p)).const_mul C)
        (fun u _ ↦ (h_eq u).symm) measurableSet_Ioi
    have hnonneg_u : ∀ᵐ u ∂μ, 0 ≤ Φ (β₁, β₂) u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      dsimp only [Φ]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u]
    congr 1
    simp_rw [h_eq, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos (add_pos hβ₁p hβ₂p),
      Real.Gamma_one, mul_one, Real.rpow_one]
    dsimp only [C, F]
    field_simp [Real.pi_ne_zero, (add_pos hβ₁p hβ₂p).ne']
  have hGamma32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hu_antideriv :
      IntegrableOn (fun u : ℝ ↦ (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) (Ioi 0) ∧
        ∫ u in Ioi (0 : ℝ), (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹ =
          2 / (Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂)) := by
    let H : ℝ → ℝ := fun u ↦ -2 / (Real.sqrt (a₁ + u) * (Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u)))
    have hlim : Tendsto H atTop (𝓝 0) := by
      have ht1 : Tendsto (fun u : ℝ ↦ Real.sqrt (a₁ + u)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)
      have ht2 : Tendsto (fun u : ℝ ↦ Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u)) atTop atTop :=
        tendsto_atTop_mono (fun u ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _)) ht1
      have hden : Tendsto (fun u : ℝ ↦ Real.sqrt (a₁ + u) *
          (Real.sqrt (a₁ + u) + Real.sqrt (a₂ + u))) atTop atTop := ht1.atTop_mul_atTop₀ ht2
      simpa [H, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hden).const_mul (-2 : ℝ)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg'
        (fun u hu ↦ hasDerivAt_jt_deriv_antideriv ha₁ ha₂ hu)
        (fun u hu ↦ by positivity) hlim, ?_⟩
    have hv := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun u hu ↦ hasDerivAt_jt_deriv_antideriv ha₁ ha₂ hu) (fun u hu ↦ by positivity) hlim
    simpa [H, zero_sub, neg_div, neg_neg] using hv
  have h_inner_u : ∀ u ∈ Ioi (0 : ℝ),
      ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) =
        ENNReal.ofReal (4⁻¹ * (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) := by
    intro u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    let g₁ : ℝ → ℝ := fun β₁ ↦ β₁ ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((a₁ + u) * β₁))
    let g₂ : ℝ → ℝ := fun β₂ ↦ β₂ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((a₂ + u) * β₂))
    have hsplit : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal (Φ p u) =
        ENNReal.ofReal (2 * Real.pi)⁻¹ * (ENNReal.ofReal (g₁ p.1) * ENNReal.ofReal (g₂ p.2)) := by
      rw [← hμ_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have hp1 : 0 < p.1 := hp.1
      have hp2 : 0 < p.2 := hp.2
      have hg1_nn : 0 ≤ g₁ p.1 := by dsimp only [g₁]; positivity
      have hg2_nn : 0 ≤ g₂ p.2 := by dsimp only [g₂]; positivity
      have hΦ_eq : Φ p u = (2 * Real.pi)⁻¹ * (g₁ p.1 * g₂ p.2) := by
        dsimp only [Φ, g₁, g₂]
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        simp_rw [neg_mul]
        ring
      rw [hΦ_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hg1_nn]
    have hg1_m : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (g₁ x)) μ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable g₁)).aemeasurable
    have hg2_m : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (g₂ x)) μ :=
      (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable g₂)).aemeasurable
    rw [lintegral_congr_ae hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_prod_mul hg1_m hg2_m]
    have hg1_int : IntegrableOn g₁ (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 3 / 2) (add_pos ha₁ hu0)
    have hg2_int : IntegrableOn g₂ (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₂ hu0)
    have hg1_nn : ∀ᵐ β₁ ∂μ, 0 ≤ g₁ β₁ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β₁ hβ₁
      have hβ₁p : 0 < β₁ := hβ₁
      dsimp only [g₁]; positivity
    have hg2_nn : ∀ᵐ β₂ ∂μ, 0 ≤ g₂ β₂ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with β₂ hβ₂
      have hβ₂p : 0 < β₂ := hβ₂
      dsimp only [g₂]; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hg1_int hg1_nn,
      ← ofReal_integral_eq_lintegral_ofReal hg2_int hg2_nn,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) (add_pos ha₁ hu0),
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) (add_pos ha₂ hu0),
      hGamma32, Real.Gamma_one_half_eq, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr1 : (1 / (a₁ + u)) ^ (3 / 2 : ℝ) = (Real.sqrt (a₁ + u) ^ 3)⁻¹ := by
      rw [one_div, Real.inv_rpow (add_pos ha₁ hu0).le,
        Real.rpow_div_two_eq_sqrt _ (add_pos ha₁ hu0).le]
      norm_num
    have hr2 : (1 / (a₂ + u)) ^ (1 / 2 : ℝ) = (Real.sqrt (a₂ + u))⁻¹ := by
      rw [one_div, Real.inv_rpow (add_pos ha₂ hu0).le, ← Real.sqrt_eq_rpow]
    rw [hr1, hr2]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hs1 : Real.sqrt (a₁ + u) ≠ 0 := by positivity
    have hs2 : Real.sqrt (a₂ + u) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hs1, hs2]
    nlinarith [hsq]
  have hton : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p) =
      ENNReal.ofReal ((2 * Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂))⁻¹) := by
    have h1 : ∀ᵐ p ∂(μ.prod μ), ENNReal.ofReal (F p) = ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ := by
      rw [← hμ_prod]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      exact (h_inner_p p hp).symm
    have h2 : ∀ᵐ u ∂μ, ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) =
        ENNReal.ofReal (4⁻¹ * (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact h_inner_u u hu
    have hu_nn : ∀ᵐ u ∂μ, 0 ≤ 4⁻¹ * (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _; positivity
    calc
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p)
        = ∫⁻ p, ENNReal.ofReal (F p) ∂(μ.prod μ) := by rw [hμ_prod]
      _ = ∫⁻ p, ∫⁻ u, ENNReal.ofReal (Φ p u) ∂μ ∂(μ.prod μ) := lintegral_congr_ae h1
      _ = ∫⁻ u, ∫⁻ p, ENNReal.ofReal (Φ p u) ∂(μ.prod μ) ∂μ := lintegral_lintegral_swap hΦ_meas
      _ = ∫⁻ u, ENNReal.ofReal (4⁻¹ * (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) ∂μ :=
          lintegral_congr_ae h2
      _ = ENNReal.ofReal (∫ u in Ioi 0, 4⁻¹ * (Real.sqrt (a₁ + u) ^ 3 * Real.sqrt (a₂ + u))⁻¹) :=
          (ofReal_integral_eq_lintegral_ofReal (hu_antideriv.1.const_mul _) hu_nn).symm
      _ = ENNReal.ofReal (4⁻¹ * (2 / (Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂)))) := by
          rw [integral_const_mul, hu_antideriv.2]
      _ = ENNReal.ofReal ((2 * Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂))⁻¹) := by
          congr 1; field_simp; ring
  have hF_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))] F := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have hp1 : 0 < p.1 := hp.1
    have hp2 : 0 < p.2 := hp.2
    dsimp only [F]; positivity
  have hF_int : IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    refine ⟨(by fun_prop : Measurable F).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal ‖F p‖ =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), ENNReal.ofReal (F p) := by
      refine lintegral_congr_ae (hF_nn.mono fun p hp ↦ ?_)
      dsimp only at hp ⊢
      rw [Real.norm_of_nonneg hp]
    rw [hnorm, hton]
    exact ENNReal.ofReal_lt_top
  refine ⟨hF_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hF_nn hF_int.aestronglyMeasurable, hton,
    ENNReal.toReal_ofReal (by positivity)]

/-- Derivative match `-∂_{a₁} (-log(√a₁ + √a₂)) = (2 √a₁ (√a₁ + √a₂))⁻¹` (`eq 4.50`). -/
theorem hasDerivAt_neg_log_sqrt_add {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    HasDerivAt (fun x : ℝ ↦ -Real.log (Real.sqrt x + Real.sqrt a₂))
      (-(2 * Real.sqrt a₁ * (Real.sqrt a₁ + Real.sqrt a₂))⁻¹) a₁ := by
  have hs := (HasDerivAt.sqrt (hasDerivAt_id a₁) ha₁.ne').add_const (Real.sqrt a₂)
  have hpos : Real.sqrt a₁ + Real.sqrt a₂ ≠ 0 := by positivity
  refine (hs.log hpos).neg.congr_deriv ?_
  simp only [id_eq, one_div]
  have hs1 : Real.sqrt a₁ ≠ 0 := by positivity
  field_simp [hs1, hpos]

end JTDoubleTrumpet

/-! ### Intended-Domain Non-Vacuity Checks -/

section NonVacuity

/-- Concrete regularized propagator expansion and `s = 1` derivative at `a₁ = 1`, `a₂ = 4`. -/
theorem witness_jtPropReg_one_four :
    Tendsto (fun s : ℝ ↦ jtPropReg s 1 4 - (2 * Real.Gamma s * (1 - s))⁻¹)
        (𝓝[<] 1) (𝓝 (-Real.log 3 + Real.log 2)) ∧
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        p.1 * ((p.1 * p.2) ^ (-(1 / 2 : ℝ)) / (2 * Real.pi * (p.1 + p.2))) *
          Real.exp (-p.1 * 1 - p.2 * 4) = (6 : ℝ)⁻¹ := by
  have h1 := tendsto_jtPropReg_sub_pole zero_lt_one (by norm_num : (0 : ℝ) < 4)
  have h2 := (jtProp_deriv_integral zero_lt_one (by norm_num : (0 : ℝ) < 4)).2
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_one, hsqrt4] at h1 h2
  rw [show (1 : ℝ) + 2 = 3 by norm_num] at h1
  rw [show (2 * (1 : ℝ) * (1 + 2))⁻¹ = (6 : ℝ)⁻¹ by norm_num] at h2
  exact ⟨h1, h2⟩

end NonVacuity

end Papers.arxiv_2608_02743
