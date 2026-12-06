module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Plancherel
public import Papers.arxiv_2610_03568.NymanBeurlingModel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mellin Transform of Nyman–Beurling Step Functions and Plancherel Embedding

This module embeds `UnitL2 = L²((0, 1])` isometrically into $L^2((0, \infty); dt)$ (`embedUnitL2`)
so that the `mellinPlancherelₗᵢ` isometry onto $L^2(\mathbb{R}; \frac{dy}{2\pi})$ computes:
* `mellin_indicator_Ioc_nbFn`: $\mathcal{M}(\mathbf{1}_{(0,1]} \cdot \mathrm{nbFn}_k)(s) =
  -\frac{\zeta(s)}{s}(k^{-s} - k^{-1})$ for $\mathrm{Re}\,s > 0$ ($s \ne 1$, $k \ge 2$);
* `mellin_indicator_Ioc_neg_one`: $\mathcal{M}(-\mathbf{1}_{(0,1]})(s) = -1/s$ for
  $\mathrm{Re}\,s > 0$;
* `memLp_zetaDivId`: $\zeta(1/2 + i y) / (1/2 + i y) \in L^2(\mathbb{R}; \frac{dy}{2\pi})$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2610_03568

private lemma ofReal_one_div_nat_cpow {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    ((1 / (m : ℝ) : ℝ) : ℂ) ^ z = (m : ℂ) ^ (-z) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1m_ne : ((1 / (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    exact div_ne_zero one_ne_zero hm_ne
  rw [Complex.cpow_def_of_ne_zero h1m_ne, Complex.cpow_def_of_ne_zero hm_ne,
    ← Complex.ofReal_log (by positivity), one_div, Real.log_inv, Complex.ofReal_neg,
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hm_pos.le]; ring_nf

private lemma integrableOn_Ioi_cpow_neg_add_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) volume := by
  have hcont : ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun u hu ↦
    (Complex.continuousAt_ofReal_cpow_const u (-(s + 1))
      (Or.inr (zero_lt_one.trans hu).ne')).continuousWithinAt
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu)]; simp

private lemma integrableOn_Ioi_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ ((Int.fract (c * u) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) volume := by
  refine (integrableOn_Ioi_cpow_neg_add_one hs).norm.mono'
    ((by fun_prop : Measurable fun u : ℝ ↦ ((Int.fract (c * u) : ℝ) : ℂ)).aestronglyMeasurable.mul
      (integrableOn_Ioi_cpow_neg_add_one hs).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

private lemma integral_Ioi_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) =
      (s - 1)⁻¹ - riemannZeta s / s := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hint1 : ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-(s + 1)) = s⁻¹ := by
    have hderiv : ∀ u ∈ Set.Ici (1 : ℝ),
        HasDerivAt (fun x : ℝ ↦ -s⁻¹ * (x : ℂ) ^ (-s)) ((u : ℂ) ^ (-(s + 1))) u := fun u hu ↦ by
      have h1 := (Complex.hasStrictDerivAt_cpow_const (c := -s)
        (Or.inl (by exact_mod_cast zero_lt_one.trans_le hu : (0 : ℝ) < (u : ℂ).re))).hasDerivAt
      refine (h1.comp_ofReal.const_mul (-s⁻¹)).congr_deriv ?_
      rw [show -s - 1 = -(s + 1) by ring]; simp [hs_ne]
    have htend : Tendsto (fun x : ℝ ↦ -s⁻¹ * (x : ℂ) ^ (-s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ᶠ x : ℝ in atTop, ‖-s⁻¹ * (x : ℂ) ^ (-s)‖ = ‖s‖⁻¹ * x ^ (-s.re) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [norm_mul, norm_neg, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp
      rw [tendsto_congr' hnorm]; simpa using (tendsto_rpow_neg_atTop hs).const_mul ‖s‖⁻¹
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_cpow_neg_add_one hs) htend]
    simp
  have hint2 : IntegrableOn (fun u : ℝ ↦ ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) volume := by simpa only [one_mul] using integrableOn_Ioi_fract_mul_cpow hs 1
  have hsub : (∫ u in Set.Ioi (1 : ℝ), ((1 - Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) =
      s⁻¹ - ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    have heq : (fun u : ℝ ↦ ((1 - Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) =
        fun u : ℝ ↦ (u : ℂ) ^ (-(s + 1)) - ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
      ext u; push_cast; ring
    rw [heq, integral_sub (integrableOn_Ioi_cpow_neg_add_one hs) hint2, hint1]
  have hzeta := ExplicitPrimeAbundancy.riemannZeta_eq_inv_sub_one_add_integral hs hs1
  rw [hsub] at hzeta; exact mul_left_cancel₀ hs_ne (by rw [hzeta]; field_simp [hs_ne]; ring)

/-- Mellin transform of $\mathbf{1}_{(0,1]} \cdot \mathrm{nbFn}_k$ for $\mathrm{Re}\,s > 0$,
$s \ne 1$, and $k \ge 2$. -/
theorem mellin_indicator_Ioc_nbFn {k : ℕ} (hk : 2 ≤ k) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) s =
      -(riemannZeta s / s) * ((k : ℂ) ^ (-s) - (k : ℂ) ^ (-1 : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have himg1 : Inv.inv '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.ext fun t ↦ ⟨by rintro ⟨u, hu, rfl⟩; exact inv_pos.mpr hu,
      fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
  have hsub1 : mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) s =
      ∫ u in Set.Ioi (1 : ℝ),
        (((Int.fract ((k : ℝ)⁻¹ * u) - (k : ℝ)⁻¹ * Int.fract u : ℝ) : ℂ)) *
          (u : ℂ) ^ (-(s + 1)) := by
    rw [mellin, ← himg1, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u hu ↦ (hasDerivAt_inv (ne_of_gt hu)).hasDerivWithinAt) inv_injective.injOn,
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬u ≠ 1} = 0)] with u hu1
    by_cases hu0 : 0 < u
    · rw [Set.indicator_of_mem hu0]
      by_cases hgt1 : 1 < u
      · have huinv_mem : u⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hu0, inv_le_one_of_one_le₀ hgt1.le⟩
        rw [Set.indicator_of_mem huinv_mem, Set.indicator_of_mem hgt1,
          abs_neg, abs_of_pos (by positivity : 0 < (u ^ 2)⁻¹),
          smul_eq_mul, Complex.real_smul, nbFn_apply hk0]
        simp only [one_div, inv_inv]
        rw [show ((k : ℝ) * u⁻¹)⁻¹ = (k : ℝ)⁻¹ * u by field_simp [hk_pos.ne', hu0.ne']]
        have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
        have huinv_ne : ((u⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hu0.ne')
        have hpow : (((u ^ 2)⁻¹ : ℝ) : ℂ) * (((u⁻¹ : ℝ) : ℂ) ^ (s - 1)) = (u : ℂ) ^ (-(s + 1)) := by
          rw [Complex.cpow_def_of_ne_zero huinv_ne, Complex.cpow_def_of_ne_zero hu_ne,
            ← Complex.ofReal_log (inv_nonneg.mpr hu0.le), Real.log_inv, Complex.ofReal_neg,
            ← Complex.ofReal_log hu0.le, Complex.ofReal_inv, Complex.ofReal_pow]
          have hexp2 : ((u : ℂ) ^ 2)⁻¹ = Complex.exp (-(2 : ℂ) * ↑(Real.log u)) := by
            nth_rw 1 [← Complex.exp_log hu_ne]
            rw [← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_log hu0.le]; congr 1; ring
          rw [hexp2, ← Complex.exp_add]; congr 1; ring
        linear_combination (((Int.fract ((k : ℝ)⁻¹ * u) - (k : ℝ)⁻¹ * Int.fract u : ℝ) : ℂ)) * hpow
      · have huinv : u⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦
          not_lt.mpr h.2 ((one_lt_inv₀ hu0).mpr (lt_of_le_of_ne (not_lt.mp hgt1) hu1))
        rw [Set.indicator_of_notMem huinv, Set.indicator_of_notMem hgt1, smul_zero, smul_zero]
    · rw [Set.indicator_of_notMem hu0, Set.indicator_of_notMem (fun h ↦ hu0 (zero_lt_one.trans h))]
  have hint_fract : IntegrableOn (fun u : ℝ ↦ ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)))
      (Set.Ioi (1 : ℝ)) volume := by simpa only [one_mul] using integrableOn_Ioi_fract_mul_cpow hs 1
  have himg2 : (fun v : ℝ ↦ (k : ℝ) * v) '' Set.Ioi (1 / (k : ℝ)) = Set.Ioi (1 : ℝ) :=
    Set.ext fun u ↦ ⟨by
      rintro ⟨v, hv, rfl⟩
      exact (div_lt_iff₀' hk_pos).mp hv,
      fun hu ↦ ⟨u / (k : ℝ), (div_lt_div_iff_of_pos_right hk_pos).mpr hu,
        mul_div_cancel₀ u hk_pos.ne'⟩⟩
  have hscale : (∫ u in Set.Ioi (1 : ℝ),
      ((Int.fract ((k : ℝ)⁻¹ * u) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) =
      (k : ℂ) ^ (-s) * ∫ v in Set.Ioi (1 / (k : ℝ)),
        ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1)) := by
    rw [← himg2, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f := fun v : ℝ ↦ (k : ℝ) * v) (f' := fun _ ↦ (k : ℝ))
      (fun v _ ↦ (((hasDerivAt_id v).const_mul (k : ℝ)).congr_deriv (mul_one _)).hasDerivWithinAt)
      (mul_right_injective₀ hk_pos.ne').injOn, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := lt_trans (one_div_pos.mpr hk_pos) hv
    rw [abs_of_pos hk_pos, inv_mul_cancel_left₀ hk_pos.ne', Complex.real_smul,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hk_pos.le hv0.le, Complex.ofReal_natCast]
    have hk_pow : (k : ℂ) * (k : ℂ) ^ (-(s + 1)) = (k : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero hk_ne, Complex.cpow_def_of_ne_zero hk_ne]
      nth_rw 1 [← Complex.exp_log hk_ne]; rw [← Complex.exp_add]; congr 1; ring
    linear_combination (((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1))) * hk_pow
  have hae_v : ∀ᵐ v ∂volume.restrict (Set.Ioc (1 / (k : ℝ)) 1),
      ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1)) = (v : ℂ) ^ (-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (ae_iff.mpr (by simp : volume {v : ℝ | ¬v ≠ 1} = 0))] with v hv hv1
    have hv0 : 0 < v := lt_trans (one_div_pos.mpr hk_pos) hv.1
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
    have hfl : ⌊v⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hv0.le, lt_of_le_of_ne hv.2 hv1⟩
    rw [Int.fract, hfl, Int.cast_zero, sub_zero, Complex.cpow_def_of_ne_zero hv_ne,
      Complex.cpow_def_of_ne_zero hv_ne]
    nth_rw 1 [← Complex.exp_log hv_ne]; rw [← Complex.exp_add]; congr 1; ring
  have hint_low : IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1)))
      (Set.Ioc (1 / (k : ℝ)) 1) volume := by
    have hcont : ContinuousOn (fun v : ℝ ↦ (v : ℂ) ^ (-s)) (Set.Icc (1 / (k : ℝ)) 1) :=
      fun v hv ↦ (Complex.continuousAt_ofReal_cpow_const v (-s)
        (Or.inr (lt_of_lt_of_le (one_div_pos.mpr hk_pos) hv.1).ne')).continuousWithinAt
    exact (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr
      (hae_v.mono fun _ h ↦ h.symm)
  have h1k_lt : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast hk)
  have hunion : Set.Ioi (1 / (k : ℝ)) = Set.Ioc (1 / (k : ℝ)) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext v
    refine ⟨fun hv ↦ if hv1 : v ≤ 1 then Or.inl ⟨hv, hv1⟩ else Or.inr (not_le.mp hv1), ?_⟩
    rintro (⟨hv, _⟩ | hv)
    · exact hv
    · exact h1k_lt.trans hv
  have hint_low_val : ∫ v in Set.Ioc (1 / (k : ℝ)) 1,
      ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-(s + 1)) = (1 - (k : ℂ) ^ (s - 1)) / (1 - s) := by
    rw [integral_congr_ae hae_v, ← intervalIntegral.integral_of_le h1k_lt.le,
      integral_cpow (Or.inr ⟨fun h ↦ hs1 (by linear_combination -h), fun h0 ↦ by
        rw [Set.uIcc_of_le h1k_lt.le] at h0; linarith [h0.1, one_div_pos.mpr hk_pos]⟩),
      show -s + 1 = 1 - s by ring, Complex.ofReal_one, Complex.one_cpow,
      ofReal_one_div_nat_cpow (by omega : 1 ≤ k) (1 - s), show -(1 - s) = s - 1 by ring]
  have hsplit : (∫ u in Set.Ioi (1 : ℝ),
      (((Int.fract ((k : ℝ)⁻¹ * u) - (k : ℝ)⁻¹ * Int.fract u : ℝ) : ℂ)) * (u : ℂ) ^ (-(s + 1))) =
      (∫ u in Set.Ioi (1 : ℝ), ((Int.fract ((k : ℝ)⁻¹ * u) : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) -
        (k : ℂ) ^ (-1 : ℂ) *
          ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1)) := by
    have heq : (fun u : ℝ ↦ (((Int.fract ((k : ℝ)⁻¹ * u) - (k : ℝ)⁻¹ * Int.fract u : ℝ) : ℂ)) *
          (u : ℂ) ^ (-(s + 1))) = fun u : ℝ ↦ ((Int.fract ((k : ℝ)⁻¹ * u) : ℝ) : ℂ) *
          (u : ℂ) ^ (-(s + 1)) -
            (k : ℂ) ^ (-1 : ℂ) * (((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(s + 1))) := by
      ext u; push_cast; rw [Complex.cpow_neg_one]; ring
    rw [heq, integral_sub (integrableOn_Ioi_fract_mul_cpow hs (k : ℝ)⁻¹)
      (hint_fract.const_mul _), integral_const_mul]
  rw [hsub1, hsplit, hscale, hunion,
    MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioc _ _) (h2 : _ ∈ Set.Ioi _) ↦ not_lt.mpr h1.2 h2)
      measurableSet_Ioi hint_low hint_fract, hint_low_val, integral_Ioi_fract_mul_cpow hs hs1]
  have hk_pow2 : (k : ℂ) ^ (-s) * (k : ℂ) ^ (s - 1) = (k : ℂ) ^ (-1 : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hk_ne, Complex.cpow_def_of_ne_zero hk_ne,
      Complex.cpow_def_of_ne_zero hk_ne, ← Complex.exp_add]; congr 1; ring
  have h1 : (k : ℂ) ^ (-s) * ((1 - (k : ℂ) ^ (s - 1)) / (1 - s) + ((s - 1)⁻¹ - riemannZeta s / s)) -
      (k : ℂ) ^ (-1 : ℂ) * ((s - 1)⁻¹ - riemannZeta s / s) =
      ((k : ℂ) ^ (-s) - (k : ℂ) ^ (-s) * (k : ℂ) ^ (s - 1)) / (1 - s) +
        ((k : ℂ) ^ (-s) - (k : ℂ) ^ (-1 : ℂ)) * ((s - 1)⁻¹ - riemannZeta s / s) := by ring
  rw [h1, hk_pow2, show (1 : ℂ) - s = -(s - 1) by ring]
  field_simp [sub_ne_zero.mpr hs1, hs_ne]; ring

/-- Mellin transform of $-\mathbf{1}_{(0, 1]}$ is $-1 / s$ for $\mathrm{Re}\,s > 0$. -/
theorem mellin_indicator_Ioc_neg_one {s : ℂ} (hs : 0 < s.re) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))) s = -(1 / s) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  rw [mellin, ← MeasureTheory.integral_indicator measurableSet_Ioi]
  have heq : Set.indicator (Set.Ioi (0 : ℝ))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ)) t) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun t : ℝ ↦ -(t : ℂ) ^ (s - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht.1, Set.indicator_of_mem ht]
      simp
    · by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
        simp
      · rw [Set.indicator_of_notMem ht0, Set.indicator_of_notMem ht]
  rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.integral_neg,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl (by simp; linarith : -1 < (s - 1).re))]
  rw [show s - 1 + 1 = s by ring, Complex.ofReal_zero, Complex.zero_cpow hs_ne,
    Complex.ofReal_one, Complex.one_cpow, sub_zero, one_div]

/-- `mellinMeasure (1 / 2)` is Lebesgue measure restricted to `(0, ∞)`. -/
theorem mellinMeasure_half : mellinMeasure (1 / 2) = volume.restrict (Set.Ioi 0) := by
  rw [mellinMeasure_def]; norm_num [withDensity_one]

/-- Every element of `UnitL2` embeds by zero extension into `L²(mellinMeasure (1 / 2))`. -/
theorem memLp_embedUnitL2 (u : UnitL2) :
    MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (u : ℝ → ℂ)) 2 (mellinMeasure (1 / 2)) := by
  rw [mellinMeasure_half,
    memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
  exact Lp.memLp u

/-- Isometric extension-by-zero map from `UnitL2` to `L²(mellinMeasure (1 / 2))`. -/
def embedUnitL2 (u : UnitL2) : Lp ℂ 2 (mellinMeasure (1 / 2)) :=
  (memLp_embedUnitL2 u).toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (u : ℝ → ℂ))

/-- A.e. formula for `embedUnitL2 u` under `mellinMeasure (1 / 2)`. -/
theorem coeFn_embedUnitL2 (u : UnitL2) :
    (embedUnitL2 u : ℝ → ℂ) =ᵐ[mellinMeasure (1 / 2)]
      Set.indicator (Set.Ioc (0 : ℝ) 1) (u : ℝ → ℂ) :=
  (memLp_embedUnitL2 u).coeFn_toLp

/-- `embedUnitL2` preserves inner products. -/
theorem inner_embedUnitL2 (u v : UnitL2) : ⟪embedUnitL2 u, embedUnitL2 v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hae := (coeFn_embedUnitL2 u).and (coeFn_embedUnitL2 v)
  rw [integral_congr_ae (hae.mono fun t ⟨h1, h2⟩ ↦ by
    change ⟪(embedUnitL2 u : ℝ → ℂ) t, (embedUnitL2 v : ℝ → ℂ) t⟫_ℂ = _; rw [h1, h2])]
  rw [mellinMeasure_half]
  have hind : ∀ t : ℝ,
      ⟪Set.indicator (Set.Ioc 0 1) (u : ℝ → ℂ) t, Set.indicator (Set.Ioc 0 1) (v : ℝ → ℂ) t⟫_ℂ =
      Set.indicator (Set.Ioc 0 1) (fun s ↦ ⟪(u : ℝ → ℂ) s, (v : ℝ → ℂ) s⟫_ℂ) t := fun t ↦ by
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
  simp_rw [hind]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]

/-- `embedUnitL2` preserves norms. -/
theorem norm_embedUnitL2 (u : UnitL2) : ‖embedUnitL2 u‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← @inner_self_eq_norm_sq ℂ,
    ← @inner_self_eq_norm_sq ℂ, inner_embedUnitL2]

/-- `embedUnitL2` preserves addition. -/
theorem embedUnitL2_add (u v : UnitL2) :
    embedUnitL2 (u + v) = embedUnitL2 u + embedUnitL2 v := by
  apply Lp.ext
  have hae_add : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
      ((u + v : UnitL2) : ℝ → ℂ) t = (u : ℝ → ℂ) t + (v : ℝ → ℂ) t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (Lp.coeFn_add u v)
  have hle : mellinMeasure (1 / 2) ≤ volume := mellinMeasure_half ▸ Measure.restrict_le_self
  filter_upwards [coeFn_embedUnitL2 (u + v), coeFn_embedUnitL2 u, coeFn_embedUnitL2 v,
    Lp.coeFn_add (embedUnitL2 u) (embedUnitL2 v), ae_mono hle hae_add] with t htuv htu htv hsum hadd
  dsimp only [Pi.add_apply] at hsum
  rw [htuv, hsum, htu, htv]
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht]
    have h := hadd ht
    exact h
  · simp [ht]

/-- `embedUnitL2` preserves scalar multiplication. -/
theorem embedUnitL2_smul (c : ℂ) (u : UnitL2) :
    embedUnitL2 (c • u) = c • embedUnitL2 u := by
  apply Lp.ext
  have hae_smul : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
      ((c • u : UnitL2) : ℝ → ℂ) t = c * (u : ℝ → ℂ) t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (Lp.coeFn_smul c u)
  have hle : mellinMeasure (1 / 2) ≤ volume := mellinMeasure_half ▸ Measure.restrict_le_self
  filter_upwards [coeFn_embedUnitL2 (c • u), coeFn_embedUnitL2 u,
    Lp.coeFn_smul c (embedUnitL2 u), ae_mono hle hae_smul] with t htcu htu hsmul hcu
  dsimp only [Pi.smul_apply, smul_eq_mul] at hsmul
  rw [htcu, hsmul, htu]
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht]
    exact hcu ht
  · simp [ht]

/-- `Set.indicator (Set.Ioc 0 1) (nbFn k)` is `MellinConvergent` at `σ = 1 / 2`. -/
theorem mellinConvergent_indicator_Ioc_nbFn (k : ℕ) :
    MellinConvergent (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) ((1 / 2 : ℝ) : ℂ) := by
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ (2 : ℝ) * t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))).const_mul 2
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) • Set.indicator (Set.Ioc 0 1) (nbFn k) t)
      (volume.restrict (Set.Ioi 0)) :=
    (((Complex.continuous_ofReal.aemeasurable.pow_const _).aestronglyMeasurable).smul
      ((measurable_nbFn k).indicator measurableSet_Ioc).aestronglyMeasurable)
  refine (hint_rpow.integrable_indicator measurableSet_Ioc).integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht1, smul_eq_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    norm_num; nlinarith [norm_nbFn_le k t, Real.rpow_pos_of_pos ht (-(1 / 2 : ℝ))]
  · simp [ht1]

/-- `Set.indicator (Set.Ioc 0 1) (fun _ ↦ (-1 : ℂ))` is `MellinConvergent` at `σ = 1 / 2`. -/
theorem mellinConvergent_indicator_Ioc_neg_one :
    MellinConvergent (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))) ((1 / 2 : ℝ) : ℂ) := by
  have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2))
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - 1) •
        Set.indicator (Set.Ioc 0 1) (fun _ ↦ (-1 : ℂ)) t)
      (volume.restrict (Set.Ioi 0)) :=
    (((Complex.continuous_ofReal.aemeasurable.pow_const _).aestronglyMeasurable).smul
      (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
  refine (hint_rpow.integrable_indicator measurableSet_Ioc).integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  by_cases ht1 : t ∈ Set.Ioc (0 : ℝ) 1
  · simp only [Set.indicator_of_mem ht1, smul_eq_mul, norm_mul, norm_neg, norm_one, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    norm_num
  · simp [ht1]

/-- Identification of `embedUnitL2 (nbElem k)` as `toLp` of the explicit indicator function. -/
theorem embedUnitL2_nbElem_eq (k : ℕ) :
    ∃ hmem : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) 2 (mellinMeasure (1 / 2)),
      embedUnitL2 (nbElem k) = hmem.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) := by
  have hmem : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (nbFn k)) 2 (mellinMeasure (1 / 2)) := by
    rw [mellinMeasure_half,
      memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact memLp_nbFn k
  refine ⟨hmem, ?_⟩
  apply Lp.ext
  have hae_unit : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 → (nbElem k : ℝ → ℂ) t = nbFn k t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (coeFn_nbElem k)
  have hle : mellinMeasure (1 / 2) ≤ volume := mellinMeasure_half ▸ Measure.restrict_le_self
  filter_upwards [coeFn_embedUnitL2 (nbElem k), hmem.coeFn_toLp, ae_mono hle hae_unit] with
    t h1 h2 h3
  rw [h1, h2]
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp [ht, h3 ht]
  · simp [ht]

/-- Identification of `embedUnitL2 (stepBasis 0)` as `toLp` of `-1_{(0, 1]}`. -/
theorem embedUnitL2_stepBasis_zero_eq :
    ∃ hmem : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))) 2
        (mellinMeasure (1 / 2)),
      embedUnitL2 (stepBasis 0) =
        hmem.toLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))) := by
  have hmem : MemLp (Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (-1 : ℂ))) 2
      (mellinMeasure (1 / 2)) := by
    rw [mellinMeasure_half,
      memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    exact memLp_const _
  refine ⟨hmem, ?_⟩
  apply Lp.ext
  have hae_unit : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
      (stepBasis 0 : ℝ → ℂ) t = stepBasisFn 0 t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (coeFn_stepBasis 0)
  have hle : mellinMeasure (1 / 2) ≤ volume := mellinMeasure_half ▸ Measure.restrict_le_self
  filter_upwards [coeFn_embedUnitL2 (stepBasis 0), hmem.coeFn_toLp, ae_mono hle hae_unit] with
    t h1 h2 h3
  change (embedUnitL2 (stepBasis 0) : ℝ → ℂ) t = (hmem.toLp _ : ℝ → ℂ) t
  rw [h1, h2]
  by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
  · simp [ht, h3 ht]
  · simp [ht]

/-- The critical-line function $y \mapsto \zeta(1/2 + i y) / (1/2 + i y)$ belongs to
$L^2(\mathbb{R}; \frac{dy}{2\pi})$. -/
theorem memLp_zetaDivId :
    MemLp (fun y : ℝ ↦ riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
      (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) 2 mellinVerticalMeasure := by
  let s_y : ℝ → ℂ := fun y ↦ ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  let Z : ℝ → ℂ := fun y ↦ riemannZeta (s_y y) / s_y y
  let p₂ : ℝ → ℂ := fun y ↦ (2 : ℂ) ^ (-s_y y) - (2 : ℂ) ^ (-1 : ℂ)
  have hs_ne1 : ∀ y : ℝ, s_y y ≠ 1 := fun y h ↦ by have := congrArg Complex.re h; simp [s_y] at this
  have hZ_meas : Measurable Z := by
    have hs_cont : Continuous s_y := by fun_prop
    have hz_cont : Continuous fun y : ℝ ↦ riemannZeta (s_y y) :=
      continuous_iff_continuousAt.mpr fun y ↦
        (differentiableAt_riemannZeta (hs_ne1 y)).continuousAt.comp (hs_cont.continuousAt)
    exact hz_cont.measurable.div hs_cont.measurable
  have hc₂_pos : 0 < (2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2 := by
    have hsq : ((1 / 2 : ℝ)) ^ 2 < ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-1 / 2 : ℝ),
      sq_nonneg ((2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2)]
  have hp₂_low : ∀ y : ℝ, (2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2 ≤ ‖p₂ y‖ := fun y ↦ by
    have h2y : ‖(2 : ℂ) ^ (-s_y y)‖ = (2 : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp [s_y]; norm_num
    have h21 : ‖(2 : ℂ) ^ (-1 : ℂ)‖ = 1 / 2 := by norm_num [Complex.cpow_neg_one]
    calc (2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2 = ‖(2 : ℂ) ^ (-s_y y)‖ - ‖(2 : ℂ) ^ (-1 : ℂ)‖ := by
          rw [h2y, h21]
      _ ≤ ‖p₂ y‖ := norm_sub_norm_le _ _
  obtain ⟨hmem_2, _⟩ := embedUnitL2_nbElem_eq 2
  have hconv_2 := mellinConvergent_indicator_Ioc_nbFn 2
  refine ((Lp.memLp (MeasureTheory.mellinPlancherelₗᵢ ℂ (1 / 2) (hmem_2.toLp _))).const_smul
    (((2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2)⁻¹ : ℝ)).mono hZ_meas.aestronglyMeasurable ?_
  filter_upwards [coeFn_mellinPlancherelₗᵢ_toLp_mellinVerticalMeasure
    (σ := (1 / 2 : ℝ)) hconv_2 hmem_2] with y hy
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc₂_pos.le), hy,
    mellin_indicator_Ioc_nbFn le_rfl (by simp : (0 : ℝ) < ((1 / 2 : ℝ) : ℂ).re +
      (((y : ℂ) * I)).re) (hs_ne1 y), norm_mul, norm_neg, le_inv_mul_iff₀ hc₂_pos]
  have hs_cast : ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I = s_y y := rfl
  rw [hs_cast]
  calc ((2 : ℝ) ^ (-1 / 2 : ℝ) - 1 / 2) * ‖Z y‖ ≤ ‖p₂ y‖ * ‖Z y‖ := by gcongr; exact hp₂_low y
    _ = ‖Z y‖ * ‖p₂ y‖ := mul_comm _ _

end Papers.arxiv_2610_03568

end
