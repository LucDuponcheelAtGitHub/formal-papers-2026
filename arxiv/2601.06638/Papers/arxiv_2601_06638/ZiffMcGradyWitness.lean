module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06638.LogJumpTransport
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytical Self-Similar Fragmentation Witness (Ziff--McGrady 1985)

This module constructs an explicit, non-degenerate analytical solution of the fragmentation
population balance equation and its log-size jump master equation from Section 4 of
Juan J. Segura, *"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump Transport,
Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`), using the Ziff--McGrady
(1985) self-similar kernel `S(x) = x`, `B(z) = 2 z` on `(0, 1)`, and
`m(x, t) = (1 + t)^2 x \mathrm{e}^{-(1 + t) x}`.

## Main declarations

- `Papers.arxiv_2601_06638.ziffMcGradyProfile`, `Papers.arxiv_2601_06638.ziffMcGradyKernel`,
  and `Papers.arxiv_2601_06638.ziffMcGradySolution`: self-similar binary fragmentation kernel
  and exact time-dependent mass-density solution.
- `Papers.arxiv_2601_06638.totalMass_ziffMcGradySolution` and
  `Papers.arxiv_2601_06638.hasDerivAt_ziffMcGradySolution`: unit total mass and exact PDE
  satisfaction for all `x > 0`, `t > -1`.
- `Papers.arxiv_2601_06638.hasDerivAt_totalMass_ziffMcGradySolution_zero`,
  `Papers.arxiv_2601_06638.integral_logMasterRhs_ziffMcGrady_zero`, and
  `Papers.arxiv_2601_06638.hasDerivAt_integral_logMaster_ziffMcGrady_zero`: intended-domain
  non-vacuity witnesses verifying joint satisfiability of the Section 4 conservation theorems.

## Source correspondence

- Section 4 (, compiled `.tex` lines 136–213) and citation `\citep{Ziff1985}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set

/-! ### Non-vacuity witness: Ziff--McGrady (1985) analytical self-similar solution -/

/-- Self-similar binary random fragmentation daughter profile `B(z) = 2 z` on `(0, 1)` (zero
elsewhere) from the Ziff--McGrady (1985) analytical solution. -/
noncomputable def ziffMcGradyProfile (z : ℝ) : ℝ :=
  if 0 < z ∧ z < 1 then 2 * z else 0

theorem ziffMcGradyProfile_def :
    ziffMcGradyProfile = fun z ↦ if 0 < z ∧ z < 1 then 2 * z else 0 := by
  rfl

@[simp, grind =]
theorem ziffMcGradyProfile_apply (z : ℝ) :
    ziffMcGradyProfile z = if 0 < z ∧ z < 1 then 2 * z else 0 := by
  rfl

/-- Mass-weighted daughter kernel `b_m(x, y) = 2 x / y^2` for `0 < x < y` (zero elsewhere)
matching `selfSimilarMassKernel ziffMcGradyProfile` on `(0, \infty) \times (0, \infty)`. -/
noncomputable def ziffMcGradyKernel (x y : ℝ) : ℝ :=
  if 0 < x ∧ x < y then 2 * x / y ^ 2 else 0

theorem ziffMcGradyKernel_def :
    ziffMcGradyKernel = fun x y ↦ if 0 < x ∧ x < y then 2 * x / y ^ 2 else 0 := by
  rfl

@[simp, grind =]
theorem ziffMcGradyKernel_apply (x y : ℝ) :
    ziffMcGradyKernel x y = if 0 < x ∧ x < y then 2 * x / y ^ 2 else 0 := by
  rfl

/-- Analytical Ziff--McGrady (1985) mass-density solution
`m(x, t) = (1 + t)^2 x \mathrm{e}^{-(1 + t) x}` for `S(x) = x` and `b_m(x, y) = 2 x / y^2`. -/
noncomputable def ziffMcGradySolution (x t : ℝ) : ℝ :=
  (1 + t) ^ 2 * x * Real.exp (-(1 + t) * x)

theorem ziffMcGradySolution_def :
    ziffMcGradySolution = fun x t ↦ (1 + t) ^ 2 * x * Real.exp (-(1 + t) * x) := by
  rfl

@[simp, grind =]
theorem ziffMcGradySolution_apply (x t : ℝ) :
    ziffMcGradySolution x t = (1 + t) ^ 2 * x * Real.exp (-(1 + t) * x) := by
  rfl

/-- The Ziff--McGrady daughter profile `B(z) = 2 z` on `(0, 1)` satisfies `\int_0^1 B(z) dz = 1`. -/
theorem isNormalizedSelfSimilarProfile_ziffMcGradyProfile :
    IsNormalizedSelfSimilarProfile ziffMcGradyProfile := by
  have heq : EqOn ziffMcGradyProfile (fun z : ℝ ↦ 2 * z) (Ioo 0 1) := by
    intro z hz
    simp only [ziffMcGradyProfile_apply, hz.1, hz.2, and_self, ↓reduceIte]
  rw [isNormalizedSelfSimilarProfile_iff]
  refine ⟨?_, ?_⟩
  · have hcont : ContinuousOn (fun z : ℝ ↦ 2 * z) (Icc 0 1) :=
      continuousOn_const.mul continuousOn_id
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun z hz ↦ (heq hz).symm) measurableSet_Ioo
  · rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ z ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by
      intro z _
      simpa using hasDerivAt_pow 2 z
    have hint : IntervalIntegrable (fun z : ℝ ↦ 2 * z) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    norm_num

/-- On `(0, \infty) \times (0, \infty)`, `ziffMcGradyKernel` agrees identically with
`selfSimilarMassKernel ziffMcGradyProfile`. -/
theorem ziffMcGradyKernel_eq_selfSimilarMassKernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ziffMcGradyKernel x y = selfSimilarMassKernel ziffMcGradyProfile x y := by
  simp only [ziffMcGradyKernel_apply, selfSimilarMassKernel_apply, ziffMcGradyProfile_apply]
  by_cases hxy : x < y
  · have h1 : 0 < x / y := div_pos hx hy
    have h2 : x / y < 1 := (div_lt_one hy).mpr hxy
    simp only [hx, hxy, h1, h2, and_self, ↓reduceIte]
    field_simp [hy.ne']
  · have h2 : ¬ x / y < 1 := by
      rw [div_lt_one hy]
      exact hxy
    simp only [hxy, h2, and_false, ↓reduceIte, mul_zero]

/-- Support condition `b_m(x, y) = 0` for `y \le x`. -/
theorem ziffMcGradyKernel_eq_zero_of_le {x y : ℝ} (hxy : y ≤ x) :
    ziffMcGradyKernel x y = 0 := by
  simp only [ziffMcGradyKernel_apply, not_lt.mpr hxy, and_false, ↓reduceIte]

/-- Unit normalization `\int_0^y b_m(x, y) \mathrm{d}x = 1` of the Ziff--McGrady kernel. -/
theorem isNormalizedMassKernel_ziffMcGradyKernel :
    IsNormalizedMassKernel ziffMcGradyKernel := by
  have hss := isNormalizedMassKernel_selfSimilarMassKernel
    isNormalizedSelfSimilarProfile_ziffMcGradyProfile
  rw [isNormalizedMassKernel_iff] at hss ⊢
  intro y hy
  have heq : EqOn (fun x ↦ ziffMcGradyKernel x y)
      (fun x ↦ selfSimilarMassKernel ziffMcGradyProfile x y) (Ioo 0 y) :=
    fun x hx ↦ ziffMcGradyKernel_eq_selfSimilarMassKernel hx.1 hy
  obtain ⟨hint, hval⟩ := hss y hy
  exact ⟨hint.congr_fun (fun x hx ↦ (heq hx).symm) measurableSet_Ioo,
    (setIntegral_congr_fun measurableSet_Ioo heq).trans hval⟩

private lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-a * x)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (2 / a)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)]
  have hexp_le : (a / 2) * x ≤ Real.exp ((a / 2) * x) := by
    linarith [Real.add_one_le_exp ((a / 2) * x)]
  calc
    x * Real.exp (-a * x)
        = (2 / a) * ((a / 2) * x) * Real.exp (-a * x) := by field_simp [ha.ne']
    _ ≤ (2 / a) * Real.exp ((a / 2) * x) * Real.exp (-a * x) := by
      gcongr
    _ = (2 / a) * Real.exp (-(a / 2) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma integrableOn_sq_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-a * x)) (Ioi 0) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ (16 / a ^ 2) * Real.exp (-(a / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul (16 / a ^ 2)
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
  have hexp_le : (a / 4) * x ≤ Real.exp ((a / 4) * x) := by
    linarith [Real.add_one_le_exp ((a / 4) * x)]
  have hsq_le : ((a / 4) * x) ^ 2 ≤ Real.exp ((a / 2) * x) := by
    calc
      ((a / 4) * x) ^ 2 ≤ (Real.exp ((a / 4) * x)) ^ 2 := by
        gcongr
      _ = Real.exp ((a / 2) * x) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
  calc
    x ^ 2 * Real.exp (-a * x)
        = (16 / a ^ 2) * ((a / 4) * x) ^ 2 * Real.exp (-a * x) := by field_simp [ha.ne']; ring
    _ ≤ (16 / a ^ 2) * Real.exp ((a / 2) * x) * Real.exp (-a * x) := by
      gcongr
    _ = (16 / a ^ 2) * Real.exp (-(a / 2) * x) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

/-- Exact unit total mass `M(t) = \int_0^\infty m(x, t)\,\mathrm{d}x = 1` for all `t > -1`. -/
theorem totalMass_ziffMcGradySolution {t : ℝ} (ht : -1 < t) :
    totalMass (fun x ↦ ziffMcGradySolution x t) = 1 := by
  set a : ℝ := 1 + t
  have ha : 0 < a := by linarith
  have hfun : (fun x ↦ ziffMcGradySolution x t) = fun x ↦ a ^ 2 * (x * Real.exp (-a * x)) := by
    ext x
    simp only [ziffMcGradySolution_apply, a, mul_assoc]
  rw [totalMass_apply, hfun, integral_const_mul]
  let f : ℝ → ℝ := fun x ↦ -(x / a + 1 / a ^ 2) * Real.exp (-a * x)
  have hf_deriv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt f (x * Real.exp (-a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -(y / a + 1 / a ^ 2)) (-(1 / a)) x := by
      convert (((hasDerivAt_id' x).div_const a).add_const (1 / a ^ 2)).neg using 1
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (Real.exp (-a * x) * (-a)) x := by
      convert ((hasDerivAt_id' x).const_mul (-a)).exp using 1
      ring
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have hf_lim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have hax : Filter.Tendsto (fun x : ℝ ↦ a * x) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id
    have h1 : Filter.Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) Filter.atTop (nhds 0) := by
      have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hax).const_mul (1 / a)
      simp only [mul_zero] at h
      refine h.congr fun x ↦ ?_
      simp only [Function.comp_apply, pow_one]
      have hneg : -(a * x) = -a * x := by ring
      rw [hneg]
      field_simp [ha.ne']
    have h2 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    have h3 : Filter.Tendsto (fun x : ℝ ↦ -(1 / a) * (x * Real.exp (-a * x)) +
        -(1 / a ^ 2) * Real.exp (-a * x)) Filter.atTop (nhds 0) := by
      convert (h1.const_mul (-(1 / a))).add (h2.const_mul (-(1 / a ^ 2))) using 1
      simp
    refine h3.congr fun x ↦ ?_
    simp only [f]
    ring
  have hint : (∫ x in Ioi (0 : ℝ), x * Real.exp (-a * x)) = 1 / a ^ 2 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hf_deriv
      (integrableOn_mul_exp_neg_mul_Ioi ha) hf_lim
    simp only [f, zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at h
    exact h
  rw [hint]
  field_simp [ha.ne']

/-- Explicit evaluation of the mass-density PBE right-hand side on the Ziff--McGrady solution. -/
theorem massPbeRhs_ziffMcGradySolution {x t : ℝ} (hx : 0 < x) (ht : -1 < t) :
    massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
      (fun y ↦ ziffMcGradySolution y t) x =
      (2 * (1 + t) * x - (1 + t) ^ 2 * x ^ 2) * Real.exp (-(1 + t) * x) := by
  set a : ℝ := 1 + t
  have ha : 0 < a := by linarith
  simp only [massPbeRhs_apply, selfSimilarSelection_apply, ziffMcGradySolution_apply]
  have hx1 : (1 : ℝ) * x ^ (1 : ℝ) = x := by simp [Real.rpow_one]
  have hgain :
      (∫ y in Ioi x, ziffMcGradyKernel x y * (1 * y ^ (1 : ℝ)) *
          (a ^ 2 * y * Real.exp (-a * y))) =
        2 * a * x * Real.exp (-a * x) := by
    have hcongr :
        (∫ y in Ioi x, ziffMcGradyKernel x y * (1 * y ^ (1 : ℝ)) *
            (a ^ 2 * y * Real.exp (-a * y))) =
          ∫ y in Ioi x, (2 * x * a ^ 2) * Real.exp (-a * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hxy : x < y := hy
      have hy0 : 0 < y := hx.trans hxy
      simp only [ziffMcGradyKernel_apply, hx, hxy, and_self, ↓reduceIte, Real.rpow_one, one_mul]
      field_simp [hy0.ne']
    rw [hcongr, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha) x]
    field_simp [ha.ne']
  rw [hgain, hx1]
  ring

/-- The Ziff--McGrady density `m(x, t) = (1 + t)^2 x \mathrm{e}^{-(1 + t) x}` satisfies the
mass-density fragmentation PBE identically for all `x > 0` and `t > -1`. -/
theorem hasDerivAt_ziffMcGradySolution {x t : ℝ} (hx : 0 < x) (ht : -1 < t) :
    HasDerivAt (fun s ↦ ziffMcGradySolution x s)
      (massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
        (fun y ↦ ziffMcGradySolution y t) x) t := by
  rw [massPbeRhs_ziffMcGradySolution hx ht]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2 * x) (2 * (1 + t) * x) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
    convert (ha.pow 2).mul_const x using 1
    ring
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) * x))
      (Real.exp (-(1 + t) * x) * (-x)) t := by
    have hb : HasDerivAt (fun s : ℝ ↦ -(1 + s) * x) (-x) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add (1 : ℝ)
      convert (ha.neg).mul_const x using 1
      ring
    exact hb.exp
  convert h1.mul h2 using 1
  · ext s
    simp only [ziffMcGradySolution_apply, Pi.mul_apply]
  · ring

private lemma ziffMcGrady_rhs_bound {x s : ℝ} (hx : 0 < x) (hs : s ∈ Metric.ball (0 : ℝ) (1 / 2)) :
    ‖massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
        (fun y ↦ ziffMcGradySolution y s) x‖ ≤
      156 * Real.exp (-(1 / 4 : ℝ) * x) := by
  have habs : |s| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
  have hs_lo : -1 / 2 < s := by linarith [(abs_lt.mp habs).1]
  have hs_hi : s < 1 / 2 := (abs_lt.mp habs).2
  have ha_lo : (1 / 2 : ℝ) < 1 + s := by linarith
  have ha_hi : 1 + s < 3 / 2 := by linarith
  rw [massPbeRhs_ziffMcGradySolution hx (by linarith)]
  have hexp_le : Real.exp (-(1 + s) * x) ≤ Real.exp (-(1 / 2 : ℝ) * x) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hx_exp : x * Real.exp (-(1 / 2 : ℝ) * x) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * x) := by
    have h := Real.add_one_le_exp ((1 / 4 : ℝ) * x)
    calc
      x * Real.exp (-(1 / 2 : ℝ) * x)
          = 4 * ((1 / 4 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) := by ring
      _ ≤ 4 * Real.exp ((1 / 4 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) := by
        have h' : (1 / 4 : ℝ) * x ≤ Real.exp ((1 / 4 : ℝ) * x) := by linarith
        gcongr
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  have hx2_exp : x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x) ≤ 64 * Real.exp (-(1 / 4 : ℝ) * x) := by
    have h := Real.add_one_le_exp ((1 / 8 : ℝ) * x)
    have hnonneg : 0 ≤ (1 / 8 : ℝ) * x := by positivity
    have hsq : ((1 / 8 : ℝ) * x) ^ 2 ≤ Real.exp ((1 / 4 : ℝ) * x) := by
      calc
        ((1 / 8 : ℝ) * x) ^ 2 ≤ (Real.exp ((1 / 8 : ℝ) * x)) ^ 2 := by
          gcongr
          linarith
        _ = Real.exp ((1 / 4 : ℝ) * x) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
    calc
      x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x)
          = 64 * ((1 / 8 : ℝ) * x) ^ 2 * Real.exp (-(1 / 2 : ℝ) * x) := by ring
      _ ≤ 64 * Real.exp ((1 / 4 : ℝ) * x) * Real.exp (-(1 / 2 : ℝ) * x) := by gcongr
      _ = 64 * Real.exp (-(1 / 4 : ℝ) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
  calc
    ‖(2 * (1 + s) * x - (1 + s) ^ 2 * x ^ 2) * Real.exp (-(1 + s) * x)‖
        = |2 * (1 + s) * x - (1 + s) ^ 2 * x ^ 2| * Real.exp (-(1 + s) * x) := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ (2 * (1 + s) * x + (1 + s) ^ 2 * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x) := by
      have habs_sub : |2 * (1 + s) * x - (1 + s) ^ 2 * x ^ 2| ≤
          2 * (1 + s) * x + (1 + s) ^ 2 * x ^ 2 := by
        rw [abs_le]
        constructor <;> nlinarith
      gcongr
    _ ≤ (3 * x + (9 / 4 : ℝ) * x ^ 2) * Real.exp (-(1 / 2 : ℝ) * x) := by
      have hsq_s : (1 + s) ^ 2 ≤ 9 / 4 := by nlinarith
      have hterm2 : (1 + s) ^ 2 * x ^ 2 ≤ (9 / 4 : ℝ) * x ^ 2 :=
        mul_le_mul_of_nonneg_right hsq_s (sq_nonneg x)
      have hpoly : 2 * (1 + s) * x + (1 + s) ^ 2 * x ^ 2 ≤ 3 * x + (9 / 4 : ℝ) * x ^ 2 := by
        nlinarith
      gcongr
    _ = 3 * (x * Real.exp (-(1 / 2 : ℝ) * x)) +
          (9 / 4 : ℝ) * (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x)) := by ring
    _ ≤ 3 * (4 * Real.exp (-(1 / 4 : ℝ) * x)) +
          (9 / 4 : ℝ) * (64 * Real.exp (-(1 / 4 : ℝ) * x)) := by gcongr
    _ = 156 * Real.exp (-(1 / 4 : ℝ) * x) := by ring

/-- Non-vacuity witness for `hasDerivAt_totalMass_eq_zero`: the Ziff--McGrady analytical solution
satisfies all hypotheses of `hasDerivAt_totalMass_eq_zero` at `t = 0` with `ε = 1 / 2`. -/
theorem hasDerivAt_totalMass_ziffMcGradySolution_zero :
    HasDerivAt (fun s ↦ totalMass (fun x ↦ ziffMcGradySolution x s)) 0 0 := by
  have hm_meas : ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      AEStronglyMeasurable (fun x ↦ ziffMcGradySolution x s) (volume.restrict (Ioi 0)) := by
    intro s _
    exact Continuous.aestronglyMeasurable (by simp only [ziffMcGradySolution_def]; fun_prop)
  have hm_int : IntegrableOn (fun x ↦ ziffMcGradySolution x 0) (Ioi 0) := by
    have hfun : (fun x ↦ ziffMcGradySolution x 0) = fun x ↦ x * Real.exp (-(1 : ℝ) * x) := by
      ext x
      simp [ziffMcGradySolution_apply]
    rw [hfun]
    exact integrableOn_mul_exp_neg_mul_Ioi zero_lt_one
  have hloss : IntegrableOn
      (fun x ↦ selfSimilarSelection 1 1 x * ziffMcGradySolution x 0) (Ioi 0) := by
    refine (integrableOn_sq_mul_exp_neg_mul_Ioi zero_lt_one).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [selfSimilarSelection_apply, ziffMcGradySolution_apply, Real.rpow_one, add_zero]
    ring
  have hgain : Integrable
      (fun p : ℝ × ℝ ↦ ziffMcGradyKernel p.1 p.2 *
        selfSimilarSelection 1 1 p.2 * ziffMcGradySolution p.2 0)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ ziffMcGradyKernel p.1 p.2 *
          selfSimilarSelection 1 1 p.2 * ziffMcGradySolution p.2 0)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hset : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd)
      have hk_meas : Measurable (fun p : ℝ × ℝ ↦ ziffMcGradyKernel p.1 p.2) :=
        Measurable.ite hset (by fun_prop) measurable_const
      exact ((hk_meas.mul (by simp only [selfSimilarSelection_def]; fun_prop)).mul
        (by simp only [ziffMcGradySolution_def]; fun_prop)).aestronglyMeasurable
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have hdom : IntegrableOn (fun y : ℝ ↦ (2 * x) * Real.exp (-(1 : ℝ) * y)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul (2 * x)
      refine hdom.mono' ?_ ?_
      · have hset : MeasurableSet {y : ℝ | 0 < x ∧ x < y} :=
          (MeasurableSet.const _).inter (measurableSet_lt measurable_const measurable_id)
        have hk : Measurable (fun y : ℝ ↦ ziffMcGradyKernel x y) :=
          Measurable.ite hset (by fun_prop) measurable_const
        exact ((hk.mul (by simp only [selfSimilarSelection_def]; fun_prop)).mul
          (by simp only [ziffMcGradySolution_def]; fun_prop)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy
        by_cases hxy : x < y
        · simp only [ziffMcGradyKernel_apply, selfSimilarSelection_apply,
            ziffMcGradySolution_apply, hx0, hxy, and_self, ↓reduceIte, Real.rpow_one,
            add_zero, one_mul, one_pow]
          have hval : 2 * x / y ^ 2 * y * (y * Real.exp (-1 * y)) =
              2 * x * Real.exp (-(1 : ℝ) * y) := by
            field_simp [hy0.ne']
          rw [hval, Real.norm_of_nonneg (by positivity)]
        · simp only [ziffMcGradyKernel_apply, hxy, and_false, ↓reduceIte, zero_mul, norm_zero]
          positivity
    · have hint_x : IntegrableOn (fun x : ℝ ↦ 2 * (x * Real.exp (-(1 : ℝ) * x))) (Ioi 0) :=
        (integrableOn_mul_exp_neg_mul_Ioi zero_lt_one).const_mul 2
      refine hint_x.congr_fun ?_ measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := hx
      have hcut :
          (∫ y in Ioi (0 : ℝ), ‖ziffMcGradyKernel x y *
              selfSimilarSelection 1 1 y * ziffMcGradySolution y 0‖) =
            ∫ y in Ioi x, (2 * x) * Real.exp (-(1 : ℝ) * y) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        congr 1
        ext y
        by_cases hxy : x < y
        · have hy0 : 0 < y := hx0.trans hxy
          rw [indicator_of_mem (mem_Ioi.mpr hy0), indicator_of_mem (mem_Ioi.mpr hxy)]
          simp only [ziffMcGradyKernel_apply, selfSimilarSelection_apply,
            ziffMcGradySolution_apply, hx0, hxy, and_self, ↓reduceIte, Real.rpow_one,
            add_zero, one_mul, one_pow]
          have hval : 2 * x / y ^ 2 * y * (y * Real.exp (-1 * y)) =
              2 * x * Real.exp (-(1 : ℝ) * y) := by
            field_simp [hy0.ne']
          rw [hval, Real.norm_of_nonneg (by positivity)]
        · rw [indicator_of_notMem (show y ∉ Ioi x from hxy)]
          by_cases hy0 : y ∈ Ioi (0 : ℝ)
          · rw [indicator_of_mem hy0]
            simp only [ziffMcGradyKernel_apply, hxy, and_false, ↓reduceIte, zero_mul, norm_zero]
          · rw [indicator_of_notMem hy0]
      dsimp only
      rw [hcut, integral_const_mul, integral_exp_mul_Ioi (by norm_num) x]
      ring
  have hbound_int : IntegrableOn (fun x : ℝ ↦ 156 * Real.exp (-(1 / 4 : ℝ) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 156
  have hbound : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      ‖massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
          (fun y ↦ ziffMcGradySolution y s) x‖ ≤
        156 * Real.exp (-(1 / 4 : ℝ) * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    exact ziffMcGrady_rhs_bound hx hs
  have hpde : ∀ᵐ x ∂(volume.restrict (Ioi 0)), ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ ziffMcGradySolution x s)
        (massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
          (fun y ↦ ziffMcGradySolution y s) x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have habs : |s| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    exact hasDerivAt_ziffMcGradySolution hx (by linarith [(abs_lt.mp habs).1])
  exact hasDerivAt_totalMass_eq_zero (selfSimilarSelection 1 1) ziffMcGradyKernel
    ziffMcGradySolution (fun x ↦ 156 * Real.exp (-(1 / 4 : ℝ) * x)) 0 (by norm_num)
    isNormalizedMassKernel_ziffMcGradyKernel (fun _ _ h ↦ ziffMcGradyKernel_eq_zero_of_le h)
    hm_meas hm_int hloss hgain hbound_int hbound hpde

private lemma image_sizeFromLog_univ_local {x₀ : ℝ} (hx₀ : 0 < x₀) :
    sizeFromLog x₀ '' univ = Ioi 0 := by
  ext x
  simp only [mem_image, mem_univ, true_and, mem_Ioi]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact sizeFromLog_pos hx₀ ξ
  · intro hx
    exact ⟨logSizeCoord x₀ x, sizeFromLog_logSizeCoord hx₀ hx⟩

private lemma integrable_comp_sizeFromLog_one {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Integrable (fun ξ : ℝ ↦ Real.exp ξ * g (Real.exp ξ)) := by
  have hmono : MonotoneOn (sizeFromLog 1) univ := by
    intro a _ b _ hab
    simp only [sizeFromLog_apply, one_mul]
    exact Real.exp_le_exp.mpr hab
  have hderiv : ∀ ξ ∈ (univ : Set ℝ),
      HasDerivWithinAt (sizeFromLog 1) (sizeFromLog 1 ξ) univ ξ :=
    fun ξ _ ↦ (hasDerivAt_sizeFromLog 1 ξ).hasDerivWithinAt
  have himg := (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    MeasurableSet.univ hderiv hmono g).mp
  rw [image_sizeFromLog_univ_local zero_lt_one] at himg
  have h := himg hg
  rw [integrableOn_univ] at h
  refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [sizeFromLog_apply, one_mul, smul_eq_mul]

private lemma integrable_ziffMcGrady_logMaster_loss :
    Integrable (fun ξ : ℝ ↦
      logJumpRate 1 (selfSimilarSelection 1 1) ξ *
        logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) ξ) := by
  have h := integrable_comp_sizeFromLog_one (integrableOn_sq_mul_exp_neg_mul_Ioi zero_lt_one)
  refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [logJumpRate_apply, selfSimilarSelection_apply, logMassFractionDensity_apply,
    sizeFromLog_apply, ziffMcGradySolution_apply, Real.rpow_one, add_zero, one_mul, one_pow,
    div_one]
  ring

private lemma integrable_ziffMcGrady_logMaster_gain :
    Integrable (fun q : ℝ × ℝ ↦
        logJumpRate 1 (selfSimilarSelection 1 1) (q.1 + q.2) *
          logJumpKernel ziffMcGradyProfile q.2 *
          logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) (q.1 + q.2))
      (volume.prod (volume.restrict (Ioi 0))) := by
  set f : ℝ → ℝ := fun ξ ↦
    logJumpRate 1 (selfSimilarSelection 1 1) ξ *
      logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) ξ
  have hf_int : Integrable f := integrable_ziffMcGrady_logMaster_loss
  have hK_int : IntegrableOn (logJumpKernel ziffMcGradyProfile) (Ioi 0) :=
    (integrableOn_logJumpKernel_iff ziffMcGradyProfile).mpr
      ((isNormalizedSelfSimilarProfile_iff ziffMcGradyProfile).mp
        isNormalizedSelfSimilarProfile_ziffMcGradyProfile).1
  have hK_meas : Measurable (logJumpKernel ziffMcGradyProfile) := by
    have hB : Measurable ziffMcGradyProfile := by
      have hset : MeasurableSet {z : ℝ | 0 < z ∧ z < 1} :=
        (measurableSet_lt measurable_const measurable_id).inter
          (measurableSet_lt measurable_id measurable_const)
      exact Measurable.ite hset (by fun_prop) measurable_const
    rw [logJumpKernel_def]
    exact (Real.continuous_exp.comp continuous_neg).measurable.mul
      (hB.comp (Real.continuous_exp.comp continuous_neg).measurable)
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ × ℝ ↦
        logJumpRate 1 (selfSimilarSelection 1 1) (q.1 + q.2) *
          logJumpKernel ziffMcGradyProfile q.2 *
          logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) (q.1 + q.2))
      (volume.prod (volume.restrict (Ioi 0))) := by
    have hlam : Measurable (logJumpRate 1 (selfSimilarSelection 1 1)) := by
      rw [logJumpRate_def, selfSimilarSelection_def, sizeFromLog_def]
      fun_prop
    have hp : Measurable (logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0)) := by
      rw [logMassFractionDensity_def, sizeFromLog_def, ziffMcGradySolution_def]
      fun_prop
    exact (((hlam.comp measurable_add).mul (hK_meas.comp measurable_snd)).mul
      (hp.comp measurable_add)).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards with u
    have h1 : Integrable (fun ξ : ℝ ↦ logJumpKernel ziffMcGradyProfile u * f (ξ + u)) :=
      (hf_int.comp_add_right u).const_mul (logJumpKernel ziffMcGradyProfile u)
    refine h1.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [f]
    ring
  · have hconst : IntegrableOn
        (fun u : ℝ ↦ ‖logJumpKernel ziffMcGradyProfile u‖ * ∫ ξ : ℝ, ‖f ξ‖) (Ioi 0) :=
      hK_int.norm.mul_const _
    refine hconst.congr_fun ?_ measurableSet_Ioi
    intro u _
    have hrew :
        (fun ξ : ℝ ↦ ‖logJumpRate 1 (selfSimilarSelection 1 1) (ξ + u) *
            logJumpKernel ziffMcGradyProfile u *
            logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) (ξ + u)‖) =
          fun ξ : ℝ ↦ ‖logJumpKernel ziffMcGradyProfile u‖ * ‖f (ξ + u)‖ := by
      ext ξ
      simp only [f]
      rw [show logJumpRate 1 (selfSimilarSelection 1 1) (ξ + u) *
            logJumpKernel ziffMcGradyProfile u *
            logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) (ξ + u) =
          logJumpKernel ziffMcGradyProfile u *
            (logJumpRate 1 (selfSimilarSelection 1 1) (ξ + u) *
              logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) (ξ + u)) by ring,
        norm_mul]
    dsimp only
    rw [hrew, integral_const_mul, integral_add_right_eq_self (fun ξ ↦ ‖f ξ‖) u]

/-- Non-vacuity witness for `integral_logMasterRhs_eq_zero` on the Ziff--McGrady log-size
mass-fraction density at `t = 0` (`x_0 = 1`, `M = 1`). -/
theorem integral_logMasterRhs_ziffMcGrady_zero :
    (∫ ξ : ℝ, logMasterRhs (logJumpRate 1 (selfSimilarSelection 1 1))
      (logJumpKernel ziffMcGradyProfile)
      (logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0)) ξ) = 0 :=
  integral_logMasterRhs_eq_zero _ _ _
    (integral_logJumpKernel_eq_one isNormalizedSelfSimilarProfile_ziffMcGradyProfile)
    integrable_ziffMcGrady_logMaster_loss integrable_ziffMcGrady_logMaster_gain

/-- Non-vacuity witness for `hasDerivAt_integral_logMaster_eq_zero` on the Ziff--McGrady
log-size mass-fraction density at `t = 0` (`ε = 1 / 2`, `x_0 = 1`, `M = 1`). -/
theorem hasDerivAt_integral_logMaster_ziffMcGrady_zero :
    HasDerivAt (fun s ↦ ∫ ξ : ℝ,
      logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s) ξ) 0 0 := by
  have hrhs_eq : ∀ s ξ,
      massPbeRhs (selfSimilarSelection 1 1) (selfSimilarMassKernel ziffMcGradyProfile)
        (fun y ↦ ziffMcGradySolution y s) (sizeFromLog 1 ξ) =
      massPbeRhs (selfSimilarSelection 1 1) ziffMcGradyKernel
        (fun y ↦ ziffMcGradySolution y s) (sizeFromLog 1 ξ) := by
    intro s ξ
    simp only [massPbeRhs_apply]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hx : 0 < sizeFromLog 1 ξ := sizeFromLog_pos zero_lt_one ξ
    rw [ziffMcGradyKernel_eq_selfSimilarMassKernel hx (hx.trans hy)]
  have hp_meas : ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      AEStronglyMeasurable
        (fun ξ ↦ logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s) ξ) volume := by
    intro s _
    exact Continuous.aestronglyMeasurable (by
      rw [logMassFractionDensity_def, sizeFromLog_def, ziffMcGradySolution_def]
      fun_prop)
  have hp_int : Integrable
      (fun ξ ↦ logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y 0) ξ) := by
    have h := integrable_comp_sizeFromLog_one (integrableOn_mul_exp_neg_mul_Ioi zero_lt_one)
    refine h.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [logMassFractionDensity_apply, sizeFromLog_apply, ziffMcGradySolution_apply,
      add_zero, one_mul, one_pow, div_one]
    ring
  have hbound_int : Integrable
      (fun ξ : ℝ ↦ Real.exp ξ * (156 * Real.exp (-(1 / 4 : ℝ) * Real.exp ξ))) :=
    integrable_comp_sizeFromLog_one
      ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 156)
  have hbound : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      ‖logMasterRhs (logJumpRate 1 (selfSimilarSelection 1 1))
        (logJumpKernel ziffMcGradyProfile)
        (logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s)) ξ‖ ≤
        Real.exp ξ * (156 * Real.exp (-(1 / 4 : ℝ) * Real.exp ξ)) := by
    filter_upwards with ξ s hs
    rw [← logMasterRhs_eq_transformed_massPbeRhs zero_lt_one 1 _ _ _ ξ, hrhs_eq s ξ,
      div_one, sizeFromLog_apply, one_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos ξ).le,
      mul_comm]
    exact mul_le_mul_of_nonneg_left (ziffMcGrady_rhs_bound (Real.exp_pos ξ) hs)
      (Real.exp_pos ξ).le
  have hpde : ∀ᵐ ξ ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) (1 / 2),
      HasDerivAt (fun s ↦ logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s) ξ)
        (logMasterRhs (logJumpRate 1 (selfSimilarSelection 1 1))
          (logJumpKernel ziffMcGradyProfile)
          (logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s)) ξ) s := by
    filter_upwards with ξ s hs
    have habs : |s| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    refine hasDerivAt_logMassFractionDensity_eq_logMasterRhs zero_lt_one 1 _ _ _ ξ s ?_
    rw [hrhs_eq s ξ]
    exact hasDerivAt_ziffMcGradySolution (sizeFromLog_pos zero_lt_one ξ)
      (by linarith [(abs_lt.mp habs).1])
  exact hasDerivAt_integral_logMaster_eq_zero (logJumpRate 1 (selfSimilarSelection 1 1))
    (logJumpKernel ziffMcGradyProfile)
    (fun ξ s ↦ logMassFractionDensity 1 1 (fun y ↦ ziffMcGradySolution y s) ξ)
    (fun ξ ↦ Real.exp ξ * (156 * Real.exp (-(1 / 4 : ℝ) * Real.exp ξ)))
    0 (by norm_num)
    (integral_logJumpKernel_eq_one isNormalizedSelfSimilarProfile_ziffMcGradyProfile)
    hp_meas hp_int integrable_ziffMcGrady_logMaster_loss integrable_ziffMcGrady_logMaster_gain
    hbound_int hbound hpde

end Papers.arxiv_2601_06638
