module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, I. V. Korenev, "Quasi-local
   probability averaging in the context of cutoff regularization", arXiv:2603.28235 (v1),
   https://arxiv.org/abs/2603.28235. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2603_28235.BesselCutoff
public import Papers.arxiv_2603_28235.TwoDimHighMomentum

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Low-Momentum Bounds and Lemma 1 for Two-Dimensional Mixed Bessel Cutoff Regularization

Formalizes Steps 4–5 and Lemma 1 from Section 4.3 (
`35-eng.tex` lines 810–870, Eqs. (55), (54), Eq. (56),
Eq. (57)) of A. V. Ivanov and I. V. Korenev,
*Quasi-local probability averaging in the context of cutoff regularization*
(`arXiv:2603.28235v1`), under standard Lean axioms.

## Main declarations

* `lemma_1_step4`: uniform low-momentum bound `|υ̂(+∞, t) - κ_α υ̂(α, t)| ≤ V₂` on `[0, 1 / 2]`
  via Bessel's integral representation and the oscillatory Fresnel estimate (Eq. (55)).
* `lemma_1_step5`: low-momentum decay `|θ_{j,3}^α| ≤ Θ₃ ln(α) / √α` via integration by parts.
* `lemma_1_theta_bounds` (Lemma 1) and `tendsto_theta2D_atTop`: asymptotic bounds for
  `θ_{j,1}^α`, `θ_{j,2}^α`, `θ_{j,3}^α`, and `θ_j^α`, and vanishing of `θ_j^α` as `α → +∞`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter MeasureTheory Set Topology
open scoped Real

/-! ### 1. Step 4: low-momentum uniform bound via Fresnel integrals (Eq. (55)) -/

private lemma continuous_besselJ_zero_local : Continuous (Real.besselJ 0) := by
  simpa using Real.continuous_besselJ_natCast 0

private lemma continuous_besselJ_one_local : Continuous (Real.besselJ 1) := by
  simpa using Real.continuous_besselJ_natCast 1

private lemma integral_interval_swap_zero_pi {a R : ℝ} (hR : a ≤ R) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a R ×ˢ Icc (0 : ℝ) Real.pi)) :
    ∫ s in a..R, ∫ θ in (0 : ℝ)..Real.pi, f s θ =
      ∫ θ in Ioc (0 : ℝ) Real.pi, ∫ s in a..R, f s θ := by
  have hprod : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a R)).prod (volume.restrict (Ioc (0 : ℝ) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_of_le hR,
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      intervalIntegral.integral_of_le Real.pi_pos.le,
    MeasureTheory.integral_integral_swap hprod]
  exact setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦
    (intervalIntegral.integral_of_le hR).symm

private lemma sqrt_four_eq_two : √(4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

private lemma abs_integral_rpow_neg_half_mul_cos_add_le_const {c α R : ℝ}
    (hc : 1 / 2 ≤ c) (hα : 4 < α) (hR : α / 2 ≤ R) (φ : ℝ) :
    |∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)| ≤ 12 * √Real.pi := by
  rw [intervalIntegral_rpow_neg_half_mul_cos_add_eq (by linarith) (by linarith) hR φ,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : √(2 * Real.pi / c) ≤ 2 * √Real.pi := by
    calc √(2 * Real.pi / c) ≤ √(2 * Real.pi / (1 / 2)) := Real.sqrt_le_sqrt (by gcongr)
      _ = √(4 * Real.pi) := by congr 1; ring
      _ = 2 * √Real.pi := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
  have h1 : |Real.fresnelC (√(2 * R * c / Real.pi)) - Real.fresnelC (√(α * c / Real.pi))| ≤ 3 := by
    linarith [abs_sub (Real.fresnelC (√(2 * R * c / Real.pi)))
      (Real.fresnelC (√(α * c / Real.pi))),
      abs_fresnelC_le (√(2 * R * c / Real.pi)), abs_fresnelC_le (√(α * c / Real.pi))]
  have h2 : |Real.fresnelS (√(2 * R * c / Real.pi)) - Real.fresnelS (√(α * c / Real.pi))| ≤ 3 := by
    linarith [abs_sub (Real.fresnelS (√(2 * R * c / Real.pi)))
      (Real.fresnelS (√(α * c / Real.pi))),
      abs_fresnelS_le (√(2 * R * c / Real.pi)), abs_fresnelS_le (√(α * c / Real.pi))]
  have hcs : |Real.cos φ *
        (Real.fresnelC (√(2 * R * c / Real.pi)) - Real.fresnelC (√(α * c / Real.pi))) -
      Real.sin φ *
        (Real.fresnelS (√(2 * R * c / Real.pi)) - Real.fresnelS (√(α * c / Real.pi)))| ≤ 6 := by
    calc _ ≤ |Real.cos φ| *
            |Real.fresnelC (√(2 * R * c / Real.pi)) - Real.fresnelC (√(α * c / Real.pi))| +
          |Real.sin φ| *
            |Real.fresnelS (√(2 * R * c / Real.pi)) - Real.fresnelS (√(α * c / Real.pi))| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * 3 + 1 * 3 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = 6 := by norm_num
  calc √(2 * Real.pi / c) * _ ≤ (2 * √Real.pi) * 6 := by gcongr
    _ = 12 * √Real.pi := by ring

private lemma abs_integral_besselJ_zero_mul_cos_sub_le {t α R : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (hα : 4 < α) (hR : α / 2 ≤ R) :
    |∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.besselJ 0 (s * t) *
        Real.cos (s - 3 * Real.pi / 4)| ≤ 12 * √Real.pi := by
  have hα0 : 0 < α := by linarith
  have hrew_s : ∀ s ∈ uIcc (α / 2) R,
      s ^ (-(1 / 2 : ℝ)) * Real.besselJ 0 (s * t) * Real.cos (s - 3 * Real.pi / 4) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.pi⁻¹ *
          (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) *
            Real.cos (s - 3 * Real.pi / 4)) := fun s _ ↦ by
    rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, Real.besselJ_int_eq_integral]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    rw [show s ^ (-(1 / 2 : ℝ)) *
          (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (s * t * Real.sin θ)) *
          Real.cos (s - 3 * Real.pi / 4) =
        (Real.pi⁻¹ * s ^ (-(1 / 2 : ℝ)) * Real.cos (s - 3 * Real.pi / 4)) *
          ∫ θ in (0 : ℝ)..Real.pi, Real.cos (s * t * Real.sin θ) by ring,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hcont2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ Real.pi⁻¹ * (p.1 ^ (-(1 / 2 : ℝ)) * Real.cos (p.1 * t * Real.sin p.2) *
        Real.cos (p.1 - 3 * Real.pi / 4)))
      (Icc (α / 2) R ×ˢ Icc (0 : ℝ) Real.pi) :=
    ContinuousOn.const_mul (((continuousOn_fst.rpow_const
      fun p (hp : p ∈ Icc (α / 2) R ×ˢ Icc (0 : ℝ) Real.pi) ↦
        Or.inl ((half_pos hα0).trans_le hp.1.1).ne').mul (by fun_prop)).mul (by fun_prop)) _
  rw [intervalIntegral.integral_congr hrew_s, integral_interval_swap_zero_pi hR hcont2]
  have hθ_bd : ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
      |∫ s in (α / 2)..R, Real.pi⁻¹ * (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) *
        Real.cos (s - 3 * Real.pi / 4))| ≤ Real.pi⁻¹ * (12 * √Real.pi) := fun θ _ ↦ by
    rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    set c1 : ℝ := 1 - t * Real.sin θ
    set c2 : ℝ := 1 + t * Real.sin θ
    have hts : |t * Real.sin θ| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht0]
      nlinarith [Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
    have hc1_lo : 1 / 2 ≤ c1 := by dsimp [c1]; linarith [(abs_le.mp hts).2]
    have hc2_lo : 1 / 2 ≤ c2 := by dsimp [c2]; linarith [(abs_le.mp hts).1]
    have htrig : ∀ s : ℝ,
        s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) * Real.cos (s - 3 * Real.pi / 4) =
          -(1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + Real.pi / 4)) -
          (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + Real.pi / 4)) := fun s ↦ by
      have hcos := Real.two_mul_cos_mul_cos (s - 3 * Real.pi / 4) (s * t * Real.sin θ)
      rw [show s - 3 * Real.pi / 4 - s * t * Real.sin θ =
            (c1 * s + Real.pi / 4) - Real.pi by dsimp [c1]; ring,
          show s - 3 * Real.pi / 4 + s * t * Real.sin θ =
            (c2 * s + Real.pi / 4) - Real.pi by dsimp [c2]; ring,
          Real.cos_sub_pi, Real.cos_sub_pi] at hcos
      linear_combination (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) * hcos
    have hint_c : ∀ c : ℝ, IntervalIntegrable
        (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + Real.pi / 4)) volume (α / 2) R :=
      fun c ↦ by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)
    simp_rw [htrig]
    rw [intervalIntegral.integral_sub ((hint_c c1).const_mul _) ((hint_c c2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hb1 := abs_integral_rpow_neg_half_mul_cos_add_le_const hc1_lo hα hR (Real.pi / 4)
    have hb2 := abs_integral_rpow_neg_half_mul_cos_add_le_const hc2_lo hα hR (Real.pi / 4)
    have htri := abs_sub
      (-(1 / 2 : ℝ) * ∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + Real.pi / 4))
      ((1 / 2 : ℝ) * ∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + Real.pi / 4))
    rw [abs_mul, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
      show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
    linarith
  have hθ_int := norm_setIntegral_le_of_norm_le_const
    (s := Ioc (0 : ℝ) Real.pi)
    (C := Real.pi⁻¹ * (12 * √Real.pi))
    (hs := by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top)
    (fun θ hθ ↦ by rw [Real.norm_eq_abs]; exact hθ_bd θ hθ)
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero] at hθ_int
  calc |∫ θ in Ioc (0 : ℝ) Real.pi, ∫ s in (α / 2)..R, Real.pi⁻¹ *
          (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) *
            Real.cos (s - 3 * Real.pi / 4))|
      ≤ Real.pi⁻¹ * (12 * √Real.pi) * Real.pi := hθ_int
    _ = 12 * √Real.pi := by field_simp [Real.pi_ne_zero]

/-- **Step 4 of Lemma 1** (Eq. (55) uniform bound): there exist `N > 1` and `V₂ > 0` such that
`|υ̂(+∞, t) - κ_α υ̂(α, t)| ≤ V₂` for all `α > N` and all `t ∈ [0, 1 / 2]`. -/
theorem lemma_1_step4 :
    ∃ N > (1 : ℝ), ∃ V₂ > (0 : ℝ), ∀ α > N, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      |upsilonHatInf t - kappa2D α * upsilonHat α t| ≤ V₂ := by
  obtain ⟨N₁, _, C₁, hC₁, hH⟩ := exists_besselJ_asymptotic_zero_one
  set N : ℝ := max (2 * N₁) 4
  have hN : 1 < N := by linarith [le_max_right (2 * N₁) 4]
  set V₂ : ℝ := √(2 / Real.pi) * (12 * √Real.pi) + 2 * √2 * C₁
  refine ⟨N, hN, V₂, by positivity, fun α hα t ht ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have hα4 : 4 < α := by linarith [le_max_right (2 * N₁) 4]
  have hN₁_lt : N₁ < α / 2 := by linarith [le_max_left (2 * N₁) 4]
  have hfinite : ∀ R ≥ α / 2,
      |∫ s in (α / 2)..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s| ≤ V₂ := fun R hR ↦ by
    let m1 : ℝ → ℝ := fun s ↦ √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (s - 3 * Real.pi / 4))
    let r1 : ℝ → ℝ := fun s ↦ Real.besselJ 1 s - m1 s
    have hsplit : ∀ s : ℝ, Real.besselJ 0 (s * t) * Real.besselJ 1 s =
        √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.besselJ 0 (s * t) *
          Real.cos (s - 3 * Real.pi / 4)) + Real.besselJ 0 (s * t) * r1 s := fun s ↦ by
      dsimp [m1, r1]; ring
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.besselJ 0 (s * t) *
          Real.cos (s - 3 * Real.pi / 4))) volume (α / 2) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR]
      exact ContinuousOn.const_mul (((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α / 2) R) ↦
        Or.inl ((half_pos hα0).trans_le hs.1).ne').mul
        (continuous_besselJ_zero_local.comp (by fun_prop)).continuousOn).mul (by fun_prop)) _
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ Real.besselJ 0 (s * t) * r1 s) volume (α / 2) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR]
      have hm1c : ContinuousOn m1 (Icc (α / 2) R) :=
        ContinuousOn.const_mul ((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)) _
      exact (continuous_besselJ_zero_local.comp (by fun_prop)).continuousOn.mul
        (continuous_besselJ_one_local.continuousOn.sub hm1c)
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hb1 : |√(2 / Real.pi) * ∫ s in (α / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.besselJ 0 (s * t) *
          Real.cos (s - 3 * Real.pi / 4)| ≤ √(2 / Real.pi) * (12 * √Real.pi) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_besselJ_zero_mul_cos_sub_le ht.1 ht.2 hα4 hR) (Real.sqrt_nonneg _)
    have hb2 : |∫ s in (α / 2)..R, Real.besselJ 0 (s * t) * r1 s| ≤ 2 * √2 * C₁ := by
      have hr1_bd : ∀ s ∈ Icc (α / 2) R,
          |Real.besselJ 0 (s * t) * r1 s| ≤ C₁ * s ^ (-(3 / 2 : ℝ)) := fun s hs ↦ by
        have hs0 : 0 < s := (half_pos hα0).trans_le hs.1
        have h1 := (hH s (hN₁_lt.trans_le hs.1)).2.2
        have hm1_eq : m1 s = √(2 / (Real.pi * s)) * Real.cos (s - 3 * Real.pi / 4) := by
          dsimp [m1]; rw [show 2 / (Real.pi * s) = (2 / Real.pi) * s⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hs0.le,
            Real.sqrt_eq_rpow s]; ring
        rw [abs_mul]
        calc |Real.besselJ 0 (s * t)| * |r1 s|
            ≤ 1 * (C₁ * s ^ (-(3 / 2 : ℝ))) := by
              gcongr
              · simpa using Real.abs_besselJ_natCast_le_one 0 (s * t)
              · dsimp [r1]; rwa [hm1_eq]
          _ = C₁ * s ^ (-(3 / 2 : ℝ)) := one_mul _
      have hr32_int : IntervalIntegrable
          (fun s : ℝ ↦ C₁ * s ^ (-(3 / 2 : ℝ))) volume (α / 2) R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact ContinuousOn.const_mul (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne') C₁
      refine ((intervalIntegral.abs_integral_le_integral_abs hR).trans
        (intervalIntegral.integral_mono_on hR hint2.abs hr32_int hr1_bd)).trans ?_
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, fun h0 ↦ by
          rw [uIcc_of_le hR] at h0; linarith [h0.1]⟩)]
      have hR0 : 0 < R := (half_pos hα0).trans_le hR
      have hsub : (R ^ (-(3 / 2 : ℝ) + 1) - (α / 2) ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) ≤
          2 * (α / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
        have hRn : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR0.le _
        have hdiv : (R ^ (-(1 / 2 : ℝ)) - (α / 2) ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) =
            2 * (α / 2) ^ (-(1 / 2 : ℝ)) - 2 * R ^ (-(1 / 2 : ℝ)) := by ring
        linarith
      have hα_half : (α / 2) ^ (-(1 / 2 : ℝ)) ≤ √2 := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_div (by positivity), inv_div]
        have hsqα : (1 : ℝ) ≤ √α := Real.one_le_sqrt.mpr (by linarith)
        calc √2 / √α ≤ √2 / 1 := div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hsqα
          _ = √2 := div_one _
      calc C₁ * ((R ^ (-(3 / 2 : ℝ) + 1) - (α / 2) ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1))
          ≤ C₁ * (2 * (α / 2) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ ≤ C₁ * (2 * √2) := by gcongr
        _ = 2 * √2 * C₁ := by ring
    exact (abs_add_le _ _).trans (by dsimp [V₂]; linarith)
  exact abs_le.mpr (isClosed_Icc.mem_of_tendsto
    (tendsto_integral_besselJ_zero_mul_one_tail ht.1 hα0)
    ((eventually_ge_atTop (α / 2)).mono fun R hR ↦ abs_le.mp (hfinite R hR)))

/-! ### 2. Step 5: low-momentum region `t ∈ (0, 1/2]` and Lemma 1 -/

private lemma ibp_besselJ_zero_mul_one_tail {t α : ℝ} (ht : 0 < t) (ht1 : t < 1) (hα : 0 < α) :
    ∃ I_tail : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ s in (α / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s)
        atTop (𝓝 I_tail) ∧
      (1 - kappa2D α * upsilonHat α t) - Real.besselJ 0 (α / 2) =
        Real.besselJ 0 (α / 2) * (Real.besselJ 0 (α * t / 2) - 1) - t * I_tail := by
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ -Real.besselJ 0 (u * t) * Real.besselJ 0 u)
        (Real.besselJ 0 (s * t) * Real.besselJ 1 s +
          t * (Real.besselJ 1 (s * t) * Real.besselJ 0 s)) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ -Real.besselJ 0 (u * t))
        (t * Real.besselJ 1 (s * t)) s := by
      have hc := ((Real.hasDerivAt_besselJ_zero (s * t)).comp s
        (by simpa using (hasDerivAt_id s).mul_const t)).neg
      refine hc.congr_deriv ?_; ring
    refine (hd1.mul (Real.hasDerivAt_besselJ_zero s)).congr_deriv ?_; ring
  have hid : ∀ R : ℝ,
      ∫ s in (α / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s =
        t⁻¹ * (Real.besselJ 0 (α * t / 2) * Real.besselJ 0 (α / 2) -
          Real.besselJ 0 (R * t) * Real.besselJ 0 R -
          ∫ s in (α / 2)..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s) := fun R ↦ by
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ Real.besselJ 0 (s * t) * Real.besselJ 1 s) volume (α / 2) R :=
      ((continuous_besselJ_zero_local.comp (by fun_prop)).mul
        continuous_besselJ_one_local).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ t * (Real.besselJ 1 (s * t) * Real.besselJ 0 s)) volume (α / 2) R :=
      (((continuous_besselJ_one_local.comp (by fun_prop)).mul
        continuous_besselJ_zero_local).const_mul t).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hderiv s) (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      show α / 2 * t = α * t / 2 by ring] at hftc
    have hsolve : t * ∫ s in (α / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s =
        Real.besselJ 0 (α * t / 2) * Real.besselJ 0 (α / 2) -
          Real.besselJ 0 (R * t) * Real.besselJ 0 R -
          ∫ s in (α / 2)..R, Real.besselJ 0 (s * t) * Real.besselJ 1 s := by linarith
    calc ∫ s in (α / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s
        = t⁻¹ * (t * ∫ s in (α / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s) := by
          rw [inv_mul_cancel_left₀ ht.ne']
      _ = _ := by rw [hsolve]
  have hJ0_lim : Tendsto (Real.besselJ 0) atTop (𝓝 0) := by
    obtain ⟨C, _, hbd⟩ := Real.exists_abs_besselJ_le_rpow_neg_half_of_hankel (ν := 0) (by norm_num)
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs]; exact hbd x hx
  have hprod_lim : Tendsto (fun R : ℝ ↦ Real.besselJ 0 (R * t) * Real.besselJ 0 R)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.besselJ 0 (R * t)) atTop (𝓝 0) :=
      hJ0_lim.comp (tendsto_id.atTop_mul_const ht)
    simpa only [mul_zero] using h1.mul hJ0_lim
  have htail_lim := tendsto_integral_besselJ_zero_mul_one_tail ht.le hα
  rw [upsilonHatInf_of_lt_one ht1] at htail_lim
  refine ⟨t⁻¹ * (Real.besselJ 0 (α * t / 2) * Real.besselJ 0 (α / 2) - 0 -
      (1 - kappa2D α * upsilonHat α t)), ?_, ?_⟩
  · exact (((tendsto_const_nhds.sub hprod_lim).sub htail_lim).const_mul t⁻¹).congr
      fun R ↦ (hid R).symm
  · field_simp [ht.ne']; ring

private lemma integral_inv_mul_abs_besselJ_zero_sub_one_le {α : ℝ} (hα : 4 ≤ α) :
    ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1| ≤ 2 * Real.log α := by
  have hα0 : 0 < α := by linarith
  have hcomp := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1 / 2)
    (fun u : ℝ ↦ u⁻¹ * |Real.besselJ 0 u - 1|) (half_pos hα0).ne'
  simp only [smul_eq_mul, mul_zero, show α / 2 * (1 / 2) = α / 4 by ring] at hcomp
  have hrew : ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1| =
      ∫ u in (0 : ℝ)..(α / 4), u⁻¹ * |Real.besselJ 0 u - 1| := by
    have hfun : ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1| =
        (α / 2) * ∫ t in (0 : ℝ)..(1 / 2), ((α / 2) * t)⁻¹ *
          |Real.besselJ 0 ((α / 2) * t) - 1| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have : (α / 2) * (((α / 2) * t)⁻¹) = t⁻¹ := by field_simp [hα0.ne', ht0]
        calc t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|
            = ((α / 2) * ((α / 2) * t)⁻¹) * |Real.besselJ 0 ((α / 2) * t) - 1| := by
              rw [this]; ring_nf
          _ = (α / 2) * (((α / 2) * t)⁻¹ * |Real.besselJ 0 ((α / 2) * t) - 1|) := by ring
    rw [hfun, hcomp, ← mul_assoc, mul_inv_cancel₀ (half_pos hα0).ne', one_mul]
  rw [hrew]
  have hint_dom : IntervalIntegrable
      (fun u : ℝ ↦ u⁻¹ * |Real.besselJ 0 u - 1|) volume 0 (α / 4) := by
    refine ((intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
      ((measurable_inv.mul
        ((continuous_besselJ_zero_local.sub continuous_const).abs.measurable)).aestronglyMeasurable)
      ?_)
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
    rw [uIoc_of_le (by positivity)] at hu
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hu.1.le) (abs_nonneg _))]
    rcases le_or_gt 1 u with hu1 | hu1
    · have h2 : |Real.besselJ 0 u - 1| ≤ 2 := by
        linarith [abs_sub (Real.besselJ 0 u) 1,
          show |Real.besselJ 0 u| ≤ 1 by simpa using Real.abs_besselJ_natCast_le_one 0 u,
          show |(1 : ℝ)| = 1 by norm_num]
      have hinv1 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
      nlinarith [abs_nonneg (Real.besselJ 0 u - 1)]
    · calc u⁻¹ * |Real.besselJ 0 u - 1| ≤ u⁻¹ * |u| :=
            mul_le_mul_of_nonneg_left (abs_besselJ_zero_sub_one_le u) (inv_nonneg.mpr hu.1.le)
        _ = u⁻¹ * u := by rw [abs_of_pos hu.1]
        _ = 1 := inv_mul_cancel₀ hu.1.ne'
        _ ≤ 2 := by norm_num
  have h1_mem : (1 : ℝ) ∈ uIcc 0 (α / 4) := by
    rw [uIcc_of_le (by linarith)]; exact ⟨zero_le_one, by linarith⟩
  have hint_01 : IntervalIntegrable
      (fun u : ℝ ↦ u⁻¹ * |Real.besselJ 0 u - 1|) volume 0 1 :=
    hint_dom.mono_set (uIcc_subset_uIcc_left h1_mem)
  have hint_1α : IntervalIntegrable
      (fun u : ℝ ↦ u⁻¹ * |Real.besselJ 0 u - 1|) volume 1 (α / 4) :=
    hint_dom.mono_set (uIcc_subset_uIcc_right h1_mem)
  rw [← intervalIntegral.integral_add_adjacent_intervals (μ := volume) hint_01 hint_1α]
  have h01 : ∫ u in (0 : ℝ)..1, u⁻¹ * |Real.besselJ 0 u - 1| ≤ 1 := by
    refine (intervalIntegral.integral_mono_on zero_le_one hint_01
      (intervalIntegrable_const (c := (1 : ℝ))) fun u hu ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one])
    rcases hu.1.eq_or_lt with rfl | hu0
    · simp
    · calc u⁻¹ * |Real.besselJ 0 u - 1| ≤ u⁻¹ * |u| :=
            mul_le_mul_of_nonneg_left (abs_besselJ_zero_sub_one_le u) (inv_nonneg.mpr hu0.le)
        _ = u⁻¹ * u := by rw [abs_of_pos hu0]
        _ = 1 := inv_mul_cancel₀ hu0.ne'
  have h1α : ∫ u in (1 : ℝ)..(α / 4), u⁻¹ * |Real.besselJ 0 u - 1| ≤ 2 * Real.log (α / 4) := by
    have hinv : IntervalIntegrable (fun u : ℝ ↦ 2 * u⁻¹) volume 1 (α / 4) :=
      (ContinuousOn.const_mul (continuousOn_inv₀.mono fun u hu ↦ by
        rw [uIcc_of_le (by linarith)] at hu
        exact (zero_lt_one.trans_le hu.1).ne') 2).intervalIntegrable
    refine (intervalIntegral.integral_mono_on (by linarith) hint_1α hinv fun u hu ↦ ?_).trans_eq ?_
    · have h2 : |Real.besselJ 0 u - 1| ≤ 2 := by
        linarith [abs_sub (Real.besselJ 0 u) 1,
          show |Real.besselJ 0 u| ≤ 1 by simpa using Real.abs_besselJ_natCast_le_one 0 u,
          show |(1 : ℝ)| = 1 by norm_num]
      exact (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (by linarith [hu.1]))).trans_eq (by ring)
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
        div_one]
  have hlog_sub : 1 + 2 * Real.log (α / 4) ≤ 2 * Real.log α := by
    rw [Real.log_div hα0.ne' (by norm_num)]
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hlog4 : 1 ≤ Real.log 4 :=
      (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) he4
    linarith
  linarith

private lemma abs_integral_rpow_neg_half_mul_cos_add_le_inv_sqrt {c α' R : ℝ}
    (hc : 1 / 2 ≤ c) (h2pi : 2 * Real.pi < α') (hR : α' / 2 ≤ R) (φ : ℝ) :
    |∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)| ≤
      8 * √2 * Real.pi / √α' := by
  have hα0 : 0 < α' := lt_trans (by positivity) h2pi
  rw [intervalIntegral_rpow_neg_half_mul_cos_add_eq (by linarith) hα0 hR φ,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  set xR : ℝ := √(2 * R * c / Real.pi)
  set xα : ℝ := √(α' * c / Real.pi)
  have hxα_ge_one : 1 ≤ xα := by
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hxα_le_xR : xα ≤ xR := by
    apply Real.sqrt_le_sqrt
    gcongr
    linarith
  have hxR_ge_one : 1 ≤ xR := hxα_ge_one.trans hxα_le_xR
  have hxα_lo : √α' / √(2 * Real.pi) ≤ xα := by
    rw [← Real.sqrt_div (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    have h1 : α' ≤ 2 * (α' * c) := by nlinarith
    nlinarith [Real.pi_pos]
  have hinv_xα : 1 / xα ≤ √(2 * Real.pi) / √α' := by
    rw [div_le_div_iff₀ (zero_lt_one.trans_le hxα_ge_one) (Real.sqrt_pos.mpr hα0)]
    have hmul : √(2 * Real.pi) * (√α' / √(2 * Real.pi)) = √α' :=
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
    linarith [mul_le_mul_of_nonneg_left hxα_lo (Real.sqrt_nonneg (2 * Real.pi))]
  have hinv_xR : 1 / xR ≤ √(2 * Real.pi) / √α' :=
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hxα_ge_one) hxα_le_xR).trans hinv_xα
  have hC_diff : |Real.fresnelC xR - Real.fresnelC xα| ≤ 2 * √(2 * Real.pi) / √α' := by
    have htri := abs_sub_le (Real.fresnelC xR) (1 / 2) (Real.fresnelC xα)
    rw [abs_sub_comm (1 / 2) (Real.fresnelC xα)] at htri
    have h1 := (abs_fresnelC_sub_half_le hxR_ge_one).trans hinv_xR
    have h2 := (abs_fresnelC_sub_half_le hxα_ge_one).trans hinv_xα
    linarith [show √(2 * Real.pi) / √α' + √(2 * Real.pi) / √α' = 2 * √(2 * Real.pi) / √α' by ring]
  have hS_diff : |Real.fresnelS xR - Real.fresnelS xα| ≤ 2 * √(2 * Real.pi) / √α' := by
    have htri := abs_sub_le (Real.fresnelS xR) (1 / 2) (Real.fresnelS xα)
    rw [abs_sub_comm (1 / 2) (Real.fresnelS xα)] at htri
    have h1 := (abs_fresnelS_sub_half_le hxR_ge_one).trans hinv_xR
    have h2 := (abs_fresnelS_sub_half_le hxα_ge_one).trans hinv_xα
    linarith [show √(2 * Real.pi) / √α' + √(2 * Real.pi) / √α' = 2 * √(2 * Real.pi) / √α' by ring]
  have hcs : |Real.cos φ * (Real.fresnelC xR - Real.fresnelC xα) -
        Real.sin φ * (Real.fresnelS xR - Real.fresnelS xα)| ≤
      4 * √(2 * Real.pi) / √α' := by
    calc _ ≤ |Real.cos φ| * |Real.fresnelC xR - Real.fresnelC xα| +
          |Real.sin φ| * |Real.fresnelS xR - Real.fresnelS xα| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ 1 * (2 * √(2 * Real.pi) / √α') + 1 * (2 * √(2 * Real.pi) / √α') := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = 4 * √(2 * Real.pi) / √α' := by ring
  have hsq : √(2 * Real.pi / c) ≤ 2 * √Real.pi := by
    calc √(2 * Real.pi / c) ≤ √(2 * Real.pi / (1 / 2)) := Real.sqrt_le_sqrt (by gcongr)
      _ = √(4 * Real.pi) := by congr 1; ring
      _ = 2 * √Real.pi := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), sqrt_four_eq_two]
  calc √(2 * Real.pi / c) * _ ≤ (2 * √Real.pi) * (4 * √(2 * Real.pi) / √α') := by gcongr
    _ = 8 * (√Real.pi * √(2 * Real.pi)) / √α' := by ring
    _ = 8 * (√2 * (√Real.pi * √Real.pi)) / √α' := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ = 8 * √2 * Real.pi / √α' := by
        rw [Real.mul_self_sqrt Real.pi_pos.le]; ring

private lemma abs_ibp_tail_le :
    ∃ N₃ > (1 : ℝ), ∃ C_tail > (0 : ℝ), ∀ α' > N₃, ∀ t ∈ Ioc (0 : ℝ) (1 / 2), ∀ I_tail : ℝ,
      Tendsto (fun R : ℝ ↦ ∫ s in (α' / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s)
        atTop (𝓝 I_tail) →
      |I_tail| ≤ C_tail / √α' := by
  obtain ⟨N₁, _, C₁, hC₁, hH⟩ := exists_besselJ_asymptotic_zero_one
  set N₃ : ℝ := max (max (2 * N₁) 8) (2 * Real.pi)
  set C_tail : ℝ := √(2 / Real.pi) * (16 * √2 * Real.pi) + 2 * √2 * C₁
  have hN₃ : 1 < N₃ := by
    linarith [le_max_right (2 * N₁) 8, le_max_left (max (2 * N₁) 8) (2 * Real.pi)]
  refine ⟨N₃, hN₃, C_tail, by positivity, fun α' hα' t ht I_tail hlim ↦ ?_⟩
  have hα0 : 0 < α' := zero_lt_one.trans (hN₃.trans hα')
  have hN₁_lt : N₁ < α' / 2 := by
    linarith [le_max_left (2 * N₁) 8, le_max_left (max (2 * N₁) 8) (2 * Real.pi)]
  have h2pi_lt : 2 * Real.pi < α' := by
    linarith [le_max_right (max (2 * N₁) 8) (2 * Real.pi)]
  have hfinite : ∀ R ≥ α' / 2,
      |∫ s in (α' / 2)..R, Real.besselJ 1 (s * t) * Real.besselJ 0 s| ≤
        C_tail / √α' := fun R hR ↦ by
    let m0 : ℝ → ℝ := fun s ↦ √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (s - Real.pi / 4))
    let r0 : ℝ → ℝ := fun s ↦ Real.besselJ 0 s - m0 s
    have hsplit : ∀ s : ℝ, Real.besselJ 1 (s * t) * Real.besselJ 0 s =
        √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.besselJ 1 (s * t) *
          Real.cos (s - Real.pi / 4)) + Real.besselJ 1 (s * t) * r0 s := fun s ↦ by
      dsimp [m0, r0]; ring
    have hint1 : IntervalIntegrable
        (fun s : ℝ ↦ √(2 / Real.pi) * (s ^ (-(1 / 2 : ℝ)) * Real.besselJ 1 (s * t) *
          Real.cos (s - Real.pi / 4))) volume (α' / 2) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR]
      exact ContinuousOn.const_mul (((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
        Or.inl ((half_pos hα0).trans_le hs.1).ne').mul
        (continuous_besselJ_one_local.comp (by fun_prop)).continuousOn).mul (by fun_prop)) _
    have hint2 : IntervalIntegrable
        (fun s : ℝ ↦ Real.besselJ 1 (s * t) * r0 s) volume (α' / 2) R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR]
      have hm0c : ContinuousOn m0 (Icc (α' / 2) R) :=
        ContinuousOn.const_mul ((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)) _
      exact (continuous_besselJ_one_local.comp (by fun_prop)).continuousOn.mul
        (continuous_besselJ_zero_local.continuousOn.sub hm0c)
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hb2 : |∫ s in (α' / 2)..R, Real.besselJ 1 (s * t) * r0 s| ≤ 2 * √2 * C₁ / √α' := by
      have hr0_bd : ∀ s ∈ Icc (α' / 2) R,
          |Real.besselJ 1 (s * t) * r0 s| ≤ C₁ * s ^ (-(3 / 2 : ℝ)) := fun s hs ↦ by
        have hs0 : 0 < s := (half_pos hα0).trans_le hs.1
        have h1 := (hH s (hN₁_lt.trans_le hs.1)).2.1
        have hm0_eq : m0 s = √(2 / (Real.pi * s)) * Real.cos (s - Real.pi / 4) := by
          dsimp [m0]; rw [show 2 / (Real.pi * s) = (2 / Real.pi) * s⁻¹ by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.rpow_neg hs0.le,
            Real.sqrt_eq_rpow s]; ring
        rw [abs_mul]
        calc |Real.besselJ 1 (s * t)| * |r0 s|
            ≤ 1 * (C₁ * s ^ (-(3 / 2 : ℝ))) := by
              gcongr
              · simpa using Real.abs_besselJ_natCast_le_one 1 (s * t)
              · dsimp [r0]; rwa [hm0_eq]
          _ = C₁ * s ^ (-(3 / 2 : ℝ)) := one_mul _
      have hr32_int : IntervalIntegrable
          (fun s : ℝ ↦ C₁ * s ^ (-(3 / 2 : ℝ))) volume (α' / 2) R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact ContinuousOn.const_mul (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne') C₁
      refine ((intervalIntegral.abs_integral_le_integral_abs hR).trans
        (intervalIntegral.integral_mono_on hR hint2.abs hr32_int hr0_bd)).trans ?_
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, fun h0 ↦ by
          rw [uIcc_of_le hR] at h0; linarith [h0.1]⟩)]
      have hR0 : 0 < R := (half_pos hα0).trans_le hR
      have hsub : (R ^ (-(3 / 2 : ℝ) + 1) - (α' / 2) ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) ≤
          2 * (α' / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
        have hRn : 0 ≤ R ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hR0.le _
        have hdiv : (R ^ (-(1 / 2 : ℝ)) - (α' / 2) ^ (-(1 / 2 : ℝ))) / (-(1 / 2 : ℝ)) =
            2 * (α' / 2) ^ (-(1 / 2 : ℝ)) - 2 * R ^ (-(1 / 2 : ℝ)) := by ring
        linarith
      have hα_half : (α' / 2) ^ (-(1 / 2 : ℝ)) = √2 / √α' := by
        rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
          Real.sqrt_div (by positivity), inv_div]
      calc C₁ * ((R ^ (-(3 / 2 : ℝ) + 1) - (α' / 2) ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1))
          ≤ C₁ * (2 * (α' / 2) ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = C₁ * (2 * (√2 / √α')) := by rw [hα_half]
        _ = 2 * √2 * C₁ / √α' := by ring
    have hrew_s : ∀ s ∈ uIcc (α' / 2) R,
        s ^ (-(1 / 2 : ℝ)) * Real.besselJ 1 (s * t) * Real.cos (s - Real.pi / 4) =
          ∫ θ in (0 : ℝ)..Real.pi, Real.pi⁻¹ *
            (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ - θ) *
              Real.cos (s - Real.pi / 4)) := fun s _ ↦ by
      rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, Real.besselJ_int_eq_integral]
      simp only [Int.cast_one, one_mul]
      rw [show s ^ (-(1 / 2 : ℝ)) *
            (Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (s * t * Real.sin θ - θ)) *
            Real.cos (s - Real.pi / 4) =
          (Real.pi⁻¹ * s ^ (-(1 / 2 : ℝ)) * Real.cos (s - Real.pi / 4)) *
            ∫ θ in (0 : ℝ)..Real.pi, Real.cos (s * t * Real.sin θ - θ) by ring,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hcont2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ Real.pi⁻¹ * (p.1 ^ (-(1 / 2 : ℝ)) *
          Real.cos (p.1 * t * Real.sin p.2 - p.2) * Real.cos (p.1 - Real.pi / 4)))
        (Icc (α' / 2) R ×ˢ Icc (0 : ℝ) Real.pi) :=
      ContinuousOn.const_mul (((continuousOn_fst.rpow_const
        fun p (hp : p ∈ Icc (α' / 2) R ×ˢ Icc (0 : ℝ) Real.pi) ↦
          Or.inl ((half_pos hα0).trans_le hp.1.1).ne').mul (by fun_prop)).mul (by fun_prop)) _
    have hθ_bd : ∀ θ ∈ Ioc (0 : ℝ) Real.pi,
        |∫ s in (α' / 2)..R, Real.pi⁻¹ * (s ^ (-(1 / 2 : ℝ)) *
          Real.cos (s * t * Real.sin θ - θ) * Real.cos (s - Real.pi / 4))| ≤
          Real.pi⁻¹ * (16 * √2 * Real.pi / √α') := fun θ _ ↦ by
      rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      set c1 : ℝ := 1 - t * Real.sin θ
      set c2 : ℝ := 1 + t * Real.sin θ
      have hts : |t * Real.sin θ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos ht.1]
        nlinarith [ht.2, Real.abs_sin_le_one θ, abs_nonneg (Real.sin θ)]
      have hc1_lo : 1 / 2 ≤ c1 := by dsimp [c1]; linarith [(abs_le.mp hts).2]
      have hc2_lo : 1 / 2 ≤ c2 := by dsimp [c2]; linarith [(abs_le.mp hts).1]
      have hint_c : ∀ c : ℝ, ∀ φ : ℝ, IntervalIntegrable
          (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.cos (c * s + φ)) volume (α' / 2) R :=
        fun c φ ↦ by
          refine ContinuousOn.intervalIntegrable ?_
          rw [uIcc_of_le hR]
          exact (continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
            Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)
      have hcos_id : ∀ s : ℝ,
          s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4) =
            (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + (-Real.pi / 4))) +
            (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + (-Real.pi / 4))) := fun s ↦ by
        have hcos := Real.two_mul_cos_mul_cos (s - Real.pi / 4) (s * t * Real.sin θ)
        rw [show s - Real.pi / 4 - s * t * Real.sin θ = c1 * s + (-Real.pi / 4) by
              dsimp [c1]; ring,
            show s - Real.pi / 4 + s * t * Real.sin θ = c2 * s + (-Real.pi / 4) by
              dsimp [c2]; ring] at hcos
        linear_combination (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) * hcos
      have hsin_id : ∀ s : ℝ,
          s ^ (-(1 / 2 : ℝ)) * Real.sin (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4) =
            -(1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + Real.pi / 4)) +
            (1 / 2 : ℝ) * (s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + Real.pi / 4)) := fun s ↦ by
        have hsin := Real.two_mul_sin_mul_cos (s * t * Real.sin θ) (s - Real.pi / 4)
        have hs1 : Real.sin (s * t * Real.sin θ + (s - Real.pi / 4)) =
            -Real.cos (c2 * s + Real.pi / 4) := by
          rw [show s * t * Real.sin θ + (s - Real.pi / 4) =
                (c2 * s + Real.pi / 4) - Real.pi / 2 by dsimp [c2]; ring,
              Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        have hs2 : Real.sin (s * t * Real.sin θ - (s - Real.pi / 4)) =
            Real.cos (c1 * s + Real.pi / 4) := by
          rw [show s * t * Real.sin θ - (s - Real.pi / 4) =
                Real.pi / 2 - (c1 * s + Real.pi / 4) by dsimp [c1]; ring,
              Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
        rw [hs1, hs2] at hsin
        linear_combination (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ)) * hsin
      have hcos_bd : |∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) *
            Real.cos (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4)| ≤
          8 * √2 * Real.pi / √α' := by
        simp_rw [hcos_id]
        rw [intervalIntegral.integral_add ((hint_c c1 _).const_mul _) ((hint_c c2 _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have h1 := abs_integral_rpow_neg_half_mul_cos_add_le_inv_sqrt hc1_lo h2pi_lt hR
          (-Real.pi / 4)
        have h2 := abs_integral_rpow_neg_half_mul_cos_add_le_inv_sqrt hc2_lo h2pi_lt hR
          (-Real.pi / 4)
        have htri := abs_add_le
          ((1 / 2 : ℝ) *
            ∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + (-Real.pi / 4)))
          ((1 / 2 : ℝ) *
            ∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + (-Real.pi / 4)))
        rw [abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
        linarith
      have hsin_bd : |∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) *
            Real.sin (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4)| ≤
          8 * √2 * Real.pi / √α' := by
        simp_rw [hsin_id]
        rw [intervalIntegral.integral_add ((hint_c c2 _).const_mul _) ((hint_c c1 _).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have h1 := abs_integral_rpow_neg_half_mul_cos_add_le_inv_sqrt hc2_lo h2pi_lt hR
          (Real.pi / 4)
        have h2 := abs_integral_rpow_neg_half_mul_cos_add_le_inv_sqrt hc1_lo h2pi_lt hR
          (Real.pi / 4)
        have htri := abs_add_le
          (-(1 / 2 : ℝ) * ∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c2 * s + Real.pi / 4))
          ((1 / 2 : ℝ) * ∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) * Real.cos (c1 * s + Real.pi / 4))
        rw [abs_mul, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num,
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num] at htri
        linarith
      have hsplit_θ : ∀ s : ℝ,
          s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ - θ) * Real.cos (s - Real.pi / 4) =
            Real.cos θ * (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) *
              Real.cos (s - Real.pi / 4)) +
            Real.sin θ * (s ^ (-(1 / 2 : ℝ)) * Real.sin (s * t * Real.sin θ) *
              Real.cos (s - Real.pi / 4)) := fun s ↦ by
        rw [Real.cos_sub]; ring
      have hint_cos_s : IntervalIntegrable
          (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ) *
            Real.cos (s - Real.pi / 4)) volume (α' / 2) R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)).mul (by fun_prop)
      have hint_sin_s : IntervalIntegrable
          (fun s : ℝ ↦ s ^ (-(1 / 2 : ℝ)) * Real.sin (s * t * Real.sin θ) *
            Real.cos (s - Real.pi / 4)) volume (α' / 2) R := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hR]
        exact ((continuousOn_id.rpow_const fun s (hs : s ∈ Icc (α' / 2) R) ↦
          Or.inl ((half_pos hα0).trans_le hs.1).ne').mul (by fun_prop)).mul (by fun_prop)
      simp_rw [hsplit_θ]
      rw [intervalIntegral.integral_add (hint_cos_s.const_mul _) (hint_sin_s.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc |Real.cos θ| * |∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) *
              Real.cos (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4)| +
            |Real.sin θ| * |∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) *
              Real.sin (s * t * Real.sin θ) * Real.cos (s - Real.pi / 4)|
          ≤ 1 * (8 * √2 * Real.pi / √α') + 1 * (8 * √2 * Real.pi / √α') := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = 16 * √2 * Real.pi / √α' := by ring
    have hb1 : |√(2 / Real.pi) * ∫ s in (α' / 2)..R, s ^ (-(1 / 2 : ℝ)) *
          Real.besselJ 1 (s * t) * Real.cos (s - Real.pi / 4)| ≤
        √(2 / Real.pi) * (16 * √2 * Real.pi) / √α' := by
      rw [intervalIntegral.integral_congr hrew_s, integral_interval_swap_zero_pi hR hcont2,
        abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hθ_int := norm_setIntegral_le_of_norm_le_const
        (s := Ioc (0 : ℝ) Real.pi)
        (C := Real.pi⁻¹ * (16 * √2 * Real.pi / √α'))
        (hs := by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top)
        (fun θ hθ ↦ by rw [Real.norm_eq_abs]; exact hθ_bd θ hθ)
      rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero] at hθ_int
      calc √(2 / Real.pi) * |∫ θ in Ioc (0 : ℝ) Real.pi, ∫ s in (α' / 2)..R, Real.pi⁻¹ *
              (s ^ (-(1 / 2 : ℝ)) * Real.cos (s * t * Real.sin θ - θ) *
                Real.cos (s - Real.pi / 4))|
          ≤ √(2 / Real.pi) * (Real.pi⁻¹ * (16 * √2 * Real.pi / √α') * Real.pi) := by gcongr
        _ = √(2 / Real.pi) * (16 * √2 * Real.pi) / √α' := by
            field_simp [Real.pi_ne_zero]
    refine (abs_add_le _ _).trans ?_
    dsimp [C_tail]; rw [add_div]; linarith
  exact abs_le.mpr (isClosed_Icc.mem_of_tendsto hlim
    ((eventually_ge_atTop (α' / 2)).mono fun R hR ↦ abs_le.mp (hfinite R hR)))

/-- **Step 5 of Lemma 1**: `|θ_{j,3}^α| ≤ Θ₃ ln(α) / √α` for sufficiently large `α > N`. -/
theorem lemma_1_step5 {j : ℕ} (hj : 1 ≤ j) :
    ∃ N > (1 : ℝ), ∃ Θ₃ > (0 : ℝ), ∀ α > N, |theta2DPart3 j α| ≤ Θ₃ * Real.log α / √α := by
  obtain ⟨N₀, _, hκ_bd⟩ := half_le_kappa2D_of_large
  obtain ⟨N₄, _, V₂, hV₂, hstep4⟩ := lemma_1_step4
  obtain ⟨N₃, _, C_tail, hC_tail, htail_bd⟩ := abs_ibp_tail_le
  obtain ⟨N₁, _, _, _, hH⟩ := exists_besselJ_asymptotic_zero_one
  set N : ℝ := max (max N₀ N₄) (max (max N₃ (2 * N₁)) 4)
  have hN : 1 < N := by
    linarith [le_max_right (max N₃ (2 * N₁)) 4, le_max_right (max N₀ N₄) (max (max N₃ (2 * N₁)) 4)]
  set K₃ : ℝ := 2 ^ (2 * j + 2) * (V₂ + 1) ^ (2 * j) * (V₂ + 3)
  set Θ₃ : ℝ := 2 * Real.pi * K₃ * (2 * √2 + C_tail)
  refine ⟨N, hN, Θ₃, by positivity, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have hα4 : 4 < α := by
    linarith [le_max_right (max N₃ (2 * N₁)) 4, le_max_right (max N₀ N₄) (max (max N₃ (2 * N₁)) 4)]
  have hlog1 : 1 ≤ Real.log α := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) (he4.trans hα4.le)
  obtain ⟨hκ_lo, _⟩ := hκ_bd α (lt_of_le_of_lt ((le_max_left N₀ N₄).trans (le_max_left _ _)) hα)
  have hα_N₄ : N₄ < α := lt_of_le_of_lt ((le_max_right N₀ N₄).trans (le_max_left _ _)) hα
  have hα_N₃ : N₃ < α := lt_of_le_of_lt
    ((le_max_left N₃ (2 * N₁)).trans ((le_max_left _ 4).trans (le_max_right _ _))) hα
  have hN₁_lt : N₁ < α / 2 := by
    have : 2 * N₁ < α := lt_of_le_of_lt
      ((le_max_right N₃ (2 * N₁)).trans ((le_max_left _ 4).trans (le_max_right _ _))) hα
    linarith
  have hJ0_bd : |Real.besselJ 0 (α / 2)| ≤ √2 / √α := by
    refine (hH (α / 2) hN₁_lt).1.trans_eq ?_
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), inv_div]
  rw [theta2DPart3_def, abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  let f : ℝ → ℝ := fun t ↦ t⁻¹ * (upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j))
  have hf_int : IntervalIntegrable f volume 0 (1 / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
      ((integrableOn_theta2D_integrand hj hα0).mono_set Ioc_subset_Ioi_self)
  let dom : ℝ → ℝ := fun t ↦ K₃ *
    ((√2 / √α) * (t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) + C_tail / √α)
  have hbessel_int : IntervalIntegrable
      (fun t : ℝ ↦ t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) volume 0 (1 / 2) := by
    refine (intervalIntegrable_const (c := α / 2)).mono_fun'
      ((measurable_inv.mul ((continuous_besselJ_zero_local.comp
        (by fun_prop : Continuous fun t : ℝ ↦ α * t / 2)).sub
        continuous_const).abs.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le) (abs_nonneg _))]
    calc t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|
        ≤ t⁻¹ * |α * t / 2| :=
          mul_le_mul_of_nonneg_left (abs_besselJ_zero_sub_one_le (α * t / 2))
            (inv_nonneg.mpr ht.1.le)
      _ = t⁻¹ * (α * t / 2) := by rw [abs_of_pos (div_pos (mul_pos hα0 ht.1) two_pos)]
      _ = α / 2 := by field_simp [ht.1.ne']
  have hdom_int : IntervalIntegrable dom volume 0 (1 / 2) :=
    ((hbessel_int.const_mul (√2 / √α)).add
      (intervalIntegrable_const (c := C_tail / √α))).const_mul K₃
  have hpt : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), |f t| ≤ dom t := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    have hV := hstep4 α hα_N₄ t ⟨ht0.le, ht.2⟩
    rw [upsilonHatInf_of_lt_one (by linarith [ht.2])] at hV
    obtain ⟨I_tail, hlim, hid⟩ := ibp_besselJ_zero_mul_one_tail ht0 (by linarith [ht.2]) hα0
    have hI_bd := htail_bd α hα_N₃ t ht I_tail hlim
    have h1k : 1 - kappa2D α = Real.besselJ 0 (α / 2) := by rw [kappa2D_def]; ring
    have hdiff_eq : (1 - kappa2D α * upsilonHat α t) - (1 - kappa2D α) =
        Real.besselJ 0 (α / 2) * (Real.besselJ 0 (α * t / 2) - 1) - t * I_tail := by
      rw [h1k]; exact hid
    have hdiff_bd : t⁻¹ * |(1 - kappa2D α * upsilonHat α t) - (1 - kappa2D α)| ≤
        (√2 / √α) * (t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) + C_tail / √α := by
      rw [hdiff_eq]
      have htri := abs_sub
        (Real.besselJ 0 (α / 2) * (Real.besselJ 0 (α * t / 2) - 1)) (t * I_tail)
      rw [abs_mul, abs_mul, abs_of_pos ht0] at htri
      calc t⁻¹ * |Real.besselJ 0 (α / 2) * (Real.besselJ 0 (α * t / 2) - 1) - t * I_tail|
          ≤ t⁻¹ * (|Real.besselJ 0 (α / 2)| * |Real.besselJ 0 (α * t / 2) - 1| +
              t * |I_tail|) := by gcongr
        _ ≤ t⁻¹ * ((√2 / √α) * |Real.besselJ 0 (α * t / 2) - 1| + t * (C_tail / √α)) := by
            gcongr
        _ = (√2 / √α) * (t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) + C_tail / √α := by
            field_simp [ht0.ne']
    dsimp only [f, dom]
    rw [abs_mul, abs_of_pos (inv_pos.mpr ht0)]
    calc t⁻¹ * |upsilonHat α t ^ (2 * j + 2) - upsilonHat α t ^ (2 * j)|
        ≤ t⁻¹ * (K₃ * |(1 - kappa2D α * upsilonHat α t) - (1 - kappa2D α)|) :=
          mul_le_mul_of_nonneg_left
            (abs_pow_two_mul_add_two_sub_le_of_ibp (j := j) hκ_lo hV) (inv_nonneg.mpr ht0.le)
      _ = K₃ * (t⁻¹ * |(1 - kappa2D α * upsilonHat α t) - (1 - kappa2D α)|) := by ring
      _ ≤ K₃ * ((√2 / √α) * (t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) + C_tail / √α) := by
          gcongr
  have hint_le : |∫ t in (0 : ℝ)..(1 / 2), f t| ≤ K₃ * ((2 * √2 + C_tail) * Real.log α / √α) := by
    have hpt_Icc : ∀ t ∈ Icc (0 : ℝ) (1 / 2), |f t| ≤ dom t := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | ht0
      · dsimp only [f, dom]; simp only [inv_zero, zero_mul, abs_zero]
        exact mul_nonneg (by positivity) (by positivity)
      · exact hpt t ⟨ht0, ht.2⟩
    refine ((intervalIntegral.abs_integral_le_integral_abs
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      (intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
        hf_int.abs hdom_int hpt_Icc)).trans ?_
    dsimp only [dom]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hbessel_int.const_mul (√2 / √α))
        (intervalIntegrable_const (c := C_tail / √α)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlog_int := integral_inv_mul_abs_besselJ_zero_sub_one_le hα4.le
    have hhalf_le : (1 / 2 : ℝ) * (C_tail / √α) ≤ C_tail * Real.log α / √α := by
      calc (1 / 2 : ℝ) * (C_tail / √α) ≤ 1 * (C_tail / √α) := by gcongr; norm_num
        _ = C_tail * 1 / √α := by ring
        _ ≤ C_tail * Real.log α / √α := by gcongr
    have hinner : (√2 / √α * ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) +
        (1 / 2) * (C_tail / √α) ≤ (2 * √2 + C_tail) * Real.log α / √α := by
      calc (√2 / √α * ∫ t in (0 : ℝ)..(1 / 2), t⁻¹ * |Real.besselJ 0 (α * t / 2) - 1|) +
              (1 / 2) * (C_tail / √α)
          ≤ (√2 / √α) * (2 * Real.log α) + C_tail * Real.log α / √α := by gcongr
        _ = (2 * √2 + C_tail) * Real.log α / √α := by ring
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  calc 2 * Real.pi * |∫ t in (0 : ℝ)..(1 / 2), f t|
      ≤ 2 * Real.pi * (K₃ * ((2 * √2 + C_tail) * Real.log α / √α)) := by gcongr
    _ = Θ₃ * Real.log α / √α := by dsimp [Θ₃]; ring

/-- **Lemma 1**: for each fixed `j ≥ 1`, there exist `N > 1` and constants
`Θ_{j,1}, Θ_{j,2}, Θ_{j,3} > 0` such that for all `α > N`,
`|θ_{j,1}^α| ≤ Θ_{j,1} ln(α) / α`, `|θ_{j,2}^α| ≤ Θ_{j,2} / √α`,
`|θ_{j,3}^α| ≤ Θ_{j,3} ln(α) / √α`, and `|θ_j^α| ≤ (Θ_{j,1} + Θ_{j,2} + Θ_{j,3}) ln(α) / √α`. -/
theorem lemma_1_theta_bounds (j : ℕ) (hj : 1 ≤ j) :
    ∃ N > (1 : ℝ), ∃ Θ₁ > (0 : ℝ), ∃ Θ₂ > (0 : ℝ), ∃ Θ₃ > (0 : ℝ),
      ∀ α > N,
        |theta2DPart1 j α| ≤ Θ₁ * Real.log α / α ∧
        |theta2DPart2 j α| ≤ Θ₂ / √α ∧
        |theta2DPart3 j α| ≤ Θ₃ * Real.log α / √α ∧
        |theta2D j α| ≤ (Θ₁ + Θ₂ + Θ₃) * Real.log α / √α := by
  obtain ⟨N₁, hN₁, Θ₁, hΘ₁, hb1⟩ := lemma_1_step2 hj
  obtain ⟨N₂, hN₂, Θ₂, hΘ₂, hb2⟩ := lemma_1_step3 hj
  obtain ⟨N₃, hN₃, Θ₃, hΘ₃, hb3⟩ := lemma_1_step5 hj
  set N : ℝ := max (max N₁ N₂) (max N₃ 4)
  have hN : 1 < N := by linarith [le_max_right N₃ 4, le_max_right (max N₁ N₂) (max N₃ 4)]
  refine ⟨N, hN, Θ₁, hΘ₁, Θ₂, hΘ₂, Θ₃, hΘ₃, fun α hα ↦ ?_⟩
  have hα0 : 0 < α := zero_lt_one.trans (hN.trans hα)
  have hα4 : 4 < α := by linarith [le_max_right N₃ 4, le_max_right (max N₁ N₂) (max N₃ 4)]
  have h1 := hb1 α (lt_of_le_of_lt ((le_max_left N₁ N₂).trans (le_max_left _ _)) hα)
  have h2 := hb2 α (lt_of_le_of_lt ((le_max_right N₁ N₂).trans (le_max_left _ _)) hα)
  have h3 := hb3 α (lt_of_le_of_lt ((le_max_left N₃ 4).trans (le_max_right _ _)) hα)
  have hlog1 : 1 ≤ Real.log α := by
    have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    exact (Real.log_exp 1) ▸ Real.log_le_log (Real.exp_pos 1) (he4.trans hα4.le)
  have hsq_le : √α ≤ α := Real.sqrt_le_iff.mpr ⟨hα0.le, by nlinarith⟩
  have h1' : |theta2DPart1 j α| ≤ Θ₁ * Real.log α / √α :=
    h1.trans (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hα0) hsq_le)
  have h2' : |theta2DPart2 j α| ≤ Θ₂ * Real.log α / √α := by
    calc |theta2DPart2 j α| ≤ Θ₂ * 1 / √α := by simpa using h2
      _ ≤ Θ₂ * Real.log α / √α := by gcongr
  have hsum : |theta2D j α| ≤ (Θ₁ + Θ₂ + Θ₃) * Real.log α / √α := by
    rw [theta2D_eq_add hj hα0]
    have htri := (abs_add_le (theta2DPart1 j α + theta2DPart2 j α) (theta2DPart3 j α)).trans
      (add_le_add_left (abs_add_le (theta2DPart1 j α) (theta2DPart2 j α)) _)
    linarith [show (Θ₁ + Θ₂ + Θ₃) * Real.log α / √α =
      Θ₁ * Real.log α / √α + Θ₂ * Real.log α / √α + Θ₃ * Real.log α / √α by ring]
  exact ⟨h1, h2, h3, hsum⟩

/-- Vanishing of the two-dimensional renormalization functional `lim_{α → +∞} θ_j^α = 0` for every
`j ≥ 1`. -/
theorem tendsto_theta2D_atTop {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (theta2D j) atTop (𝓝 0) := by
  obtain ⟨N, _, Θ₁, hΘ₁, Θ₂, hΘ₂, Θ₃, hΘ₃, hbd⟩ := lemma_1_theta_bounds j hj
  have hlim : Tendsto (fun α : ℝ ↦ (Θ₁ + Θ₂ + Θ₃) * (Real.log α / √α)) atTop (𝓝 0) := by
    have hsqrt_top : Tendsto Real.sqrt atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨max 0 B ^ 2, fun x hx ↦
        (le_max_right 0 B).trans
          ((Real.le_sqrt (le_max_left 0 B) ((sq_nonneg _).trans hx)).mpr hx)⟩
    have h1 : Tendsto (fun u : ℝ ↦ 2 * (Real.log u / u)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
        simpa [pow_one, one_mul, add_zero] using
          Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa only [mul_zero] using h0.const_mul 2
    have h2 : Tendsto (fun α : ℝ ↦ Real.log α / √α) atTop (𝓝 0) :=
      (h1.comp hsqrt_top).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ by
        dsimp [Function.comp_def]
        have hsq : Real.log α = 2 * Real.log (√α) := by
          calc Real.log α = Real.log (√α ^ 2) := by rw [Real.sq_sqrt hα.le]
            _ = 2 * Real.log (√α) := by rw [Real.log_pow]; norm_num
        rw [hsq]; ring)
    simpa only [mul_zero] using h2.const_mul (Θ₁ + Θ₂ + Θ₃)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop N] with α hα
  rw [Real.norm_eq_abs]
  exact (hbd α hα).2.2.2.trans_eq (by ring)

end Papers.arxiv_2603_28235
