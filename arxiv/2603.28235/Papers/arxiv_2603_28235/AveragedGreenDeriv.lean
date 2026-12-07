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

public import Papers.arxiv_2603_28235.AveragedGreenBasic
public import Papers.arxiv_2603_28235.SphereKernelProps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Quasi-Locally Averaged Fundamental Solution: Derivatives, Laplacian, and Corollary 1

Formalizes Points 3 and 4 of Theorem 2 (Eqs. (35),
Eq. (19), Eq. (36), Eq. (37), and the repaired Eq. (20)) and
Corollary 1 (Eq. (21)) from
`35-eng.tex` (`arXiv:2603.28235v1`).

All proofs in this module use only standard Lean axioms.

## Main declarations

* Theorem 2, Point 3 (Eq. (35), Eq. (19)): `differentiableAt_deformedGreenRadial`,
  `continuousOn_deriv_deformedGreenRadial`, `abs_deriv_deformedGreenRadial_le`,
  `deriv_deformedGreenRadial_zero`, `deriv_deformedGreenRadial_of_one_le`.
* Theorem 2, Point 4 (Eq. (36), Eq. (37), repaired Eq. (20)):
  `kernelAutoConv`, `kernelAutoConv_def`, `memLp_kernelOfWeight_norm`,
  `integral_sq_kernelOfWeight_norm`, `continuous_kernelAutoConv`, `kernelAutoConv_eq_of_norm_eq`,
  `kernelAutoConv_eq_zero_of_one_le`, `kernelAutoConv_zero`, `contDiff_deformedGreenRadial_two`,
  `negLaplacian_deformedGreen_eq_autoConv`, `continuous_negLaplacian_deformedGreen`,
  `negLaplacian_deformedGreen_zero`, `negLaplacian_deformedGreen_of_one_le`.
* Corollary 1 (Eq. (21)):
  `isNormalizedRadialWeight_shift_of_vanish_near_zero`, `cor_1_theorem_2_points_1_to_3`,
  `cor_1_origin_bounds`.

## Formalization notes

In `35-eng.tex` (`arXiv:2603.28235v1`), Eq. (20) (line 244) omits the spherical
area prefactor `S_{n-1}` present in Eq. (37) (line 244 vs. line 445). The exact value
`A_n(x) G_{n, ω}(0) = S_{n-1} ∫_0^{1/2} (s^{ν - (1 - δ_{1n})/2} w(s))^2 ds` is proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_28235

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal Real

/-! ### Part 1: Theorem 2, Point 3 (Eq. (35), Eq. (19)) -/

private lemma hnu_of_deriv_cond {n : ℕ} {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) : 0 < ν ∨ (n ≠ 2 ∧ ν = 0) := by
  rcases hν with ⟨_, hν⟩ | ⟨rfl, hν⟩
  · exact Or.inl (by linarith)
  · exact (lt_or_eq_of_le hν).imp id (fun h ↦ ⟨by decide, h.symm⟩)

private lemma sphereKernel_abs_left {n : ℕ} (hn : 1 ≤ n) (r s t : ℝ) :
    sphereKernel n |r| s t = sphereKernel n r s t := by
  rw [sphereKernel_def hn r s t, sphereDoubleAvg_eq_sphereKernel hn, norm_smul,
    norm_firstBasisVec, mul_one, Real.norm_eq_abs]

private lemma ae_prod_radialDomain_avoid_lines (r : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)),
      p.1 ≠ p.2 ∧ r ≠ |p.2 - p.1| ∧ r ≠ p.2 + p.1 := by
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  have hline : ∀ c a : ℝ, μ {p : ℝ × ℝ | p.2 = c * p.1 + a} = 0 := fun c a ↦ by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 = c * p.1 + a} :=
      measurableSet_eq_fun measurable_snd
        ((measurable_const.mul measurable_fst).add measurable_const)
    rw [Measure.prod_apply hm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun s ↦ ?_)
    change (volume.restrict radialDomain) (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 = c * p.1 + a}) = 0
    rw [show Prod.mk s ⁻¹' {p : ℝ × ℝ | p.2 = c * p.1 + a} = {c * s + a} from by ext t; simp,
      Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hline 1 0),
    measure_eq_zero_iff_ae_notMem.mp (hline 1 r),
    measure_eq_zero_iff_ae_notMem.mp (hline 1 (-r)),
    measure_eq_zero_iff_ae_notMem.mp (hline (-1) r)] with p h0 h1 h2 h3
  simp only [one_mul, add_zero, neg_one_mul] at h0 h1 h2 h3
  refine ⟨fun h ↦ h0 h.symm, fun habs ↦ ?_, fun hadd ↦ h3 (by linarith)⟩
  rcases le_or_gt 0 (p.2 - p.1) with hnn | hneg
  · rw [abs_of_nonneg hnn] at habs; exact h1 (by linarith)
  · rw [abs_of_neg hneg] at habs; exact h2 (by linarith)

private lemma sphereKernel_lipschitz_ge_two {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (u v : ℝ) :
    |sphereKernel n u s t - sphereKernel n v s t| ≤
      (derivBoundConst n * (t + s) ^ (1 - (n : ℝ)) / sphereArea n) * |u - v| := by
  have hn1 : 1 ≤ n := by omega
  set L : ℝ := derivBoundConst n * (t + s) ^ (1 - (n : ℝ)) / sphereArea n
  have hL_nn : 0 ≤ L := by
    have := one_le_derivBoundConst hn; have : 0 < t + s := by linarith
    have := sphereArea_pos n; positivity
  have hnonneg : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      |sphereKernel n b s t - sphereKernel n a s t| ≤ L * (b - a) := fun a b ha hab ↦ by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hmaps : MapsTo (fun r ↦ (r, s, t)) (Icc a b) nonnegTripleDomain := fun r hr ↦
        mem_nonnegTripleDomain.mpr ⟨le_trans ha hr.1, hs.le, ht.le, Or.inr (Or.inl hs.ne')⟩
      have hcont : ContinuousOn (fun r ↦ sphereKernel n r s t) (Icc a b) :=
        (continuousOn_sphereKernel hn1).comp (by fun_prop : Continuous _).continuousOn hmaps
      have hdiff : ∀ r ∈ Ioo a b, HasDerivAt (fun x ↦ sphereKernel n x s t)
          (deriv (fun x ↦ sphereKernel n x s t) r) r := fun r hr ↦ by
        have hr0 : 0 < r := lt_of_le_of_lt ha hr.1
        rw [deriv_sphereKernel_eq hn hs ht hr0]; exact hasDerivAt_sphereKernel hn hs ht hr0
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun r ↦ sphereKernel n r s t)
        (fun r ↦ deriv (fun x ↦ sphereKernel n x s t) r) hlt hcont hdiff
      have hba : 0 < b - a := sub_pos.mpr hlt
      have hbd := abs_deriv_sphereKernel_le_simple hn hs ht (lt_of_le_of_lt ha hc.1)
      rwa [hslope, abs_div, abs_of_pos hba, div_le_iff₀ hba] at hbd
  rw [← sphereKernel_abs_left hn1 u s t, ← sphereKernel_abs_left hn1 v s t]
  have hstep : |sphereKernel n |u| s t - sphereKernel n |v| s t| ≤ L * abs (|u| - |v|) := by
    rcases le_total |u| |v| with hle | hle
    · rw [abs_sub_comm (sphereKernel n |u| s t), abs_sub_comm |u|,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hnonneg |u| |v| (abs_nonneg u) hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hnonneg |v| |u| (abs_nonneg v) hle
  exact hstep.trans (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub u v) hL_nn)

private lemma sphereKernel_one_lipschitz {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u v : ℝ) :
    |sphereKernel 1 u s t - sphereKernel 1 v s t| ≤ (1 / 2 : ℝ) * |u - v| := by
  rw [← sphereKernel_abs_left le_rfl u s t, ← sphereKernel_abs_left le_rfl v s t,
    sphereKernel_one_eq (abs_nonneg u) hs ht, sphereKernel_one_eq (abs_nonneg v) hs ht]
  have h1 := (abs_max_sub_max_le_abs |u| |v| (t + s)).trans (abs_abs_sub_abs_le_abs_sub u v)
  have h2 := (abs_max_sub_max_le_abs |u| |v| |t - s|).trans (abs_abs_sub_abs_le_abs_sub u v)
  rw [show -(max |u| (t + s) + max |u| |t - s|) / 4 - -(max |v| (t + s) + max |v| |t - s|) / 4 =
      -((max |u| (t + s) - max |v| (t + s)) + (max |u| |t - s| - max |v| |t - s|)) / 4 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_add_le (max |u| (t + s) - max |v| (t + s)) (max |u| |t - s| - max |v| |t - s|)]

private lemma weight_rpow_sum_bound {n : ℕ} (hn : 2 ≤ n) {ν : ℝ} (hν : 1 / 2 ≤ ν) {w : ℝ → ℝ}
    {s t : ℝ} (hs : s ∈ radialDomain) (ht : t ∈ radialDomain) (hws : 0 ≤ w s) (hwt : 0 ≤ w t) :
    s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t *
        (derivBoundConst n * (t + s) ^ (1 - (n : ℝ)) / sphereArea n) ≤
      (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (derivBoundConst n / sphereArea n) * (w s * w t) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
  have hst_pos : 0 < s * t := mul_pos hs0 ht0
  have hadd_pos : 0 < t + s := by linarith
  have hexp_nn : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hpow1 : (s * t) ^ (((n : ℝ) - 1) / 2) ≤ ((t + s) ^ 2 / 2) ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow hst_pos.le (by nlinarith [sq_nonneg (t - s)]) hexp_nn
  have hpow2 : ((t + s) ^ 2 / 2) ^ (((n : ℝ) - 1) / 2) =
      (t + s) ^ ((n : ℝ) - 1) * (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) := by
    rw [Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (t + s) 2,
      ← Real.rpow_mul hadd_pos.le, show (2 : ℕ) * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 by
        norm_num; ring, div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(((n : ℝ) - 1) / 2) = (1 - (n : ℝ)) / 2 by ring]
  have hpow3 : (s * t) ^ (ν - 1 / 2) ≤ 1 :=
    Real.rpow_le_one hst_pos.le (by nlinarith) (by linarith)
  have hmain : (s * t) ^ ((n : ℝ) / 2 - 1 + ν) * (t + s) ^ (1 - (n : ℝ)) ≤
      (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) := by
    rw [show (s * t) ^ ((n : ℝ) / 2 - 1 + ν) =
        (s * t) ^ (((n : ℝ) - 1) / 2) * (s * t) ^ (ν - 1 / 2) by
          rw [← Real.rpow_add hst_pos]; congr 1; ring]
    calc (s * t) ^ (((n : ℝ) - 1) / 2) * (s * t) ^ (ν - 1 / 2) * (t + s) ^ (1 - (n : ℝ))
        ≤ (s * t) ^ (((n : ℝ) - 1) / 2) * 1 * (t + s) ^ (1 - (n : ℝ)) := by gcongr
      _ ≤ ((t + s) ^ ((n : ℝ) - 1) * (2 : ℝ) ^ ((1 - (n : ℝ)) / 2)) * (t + s) ^ (1 - (n : ℝ)) := by
          rw [mul_one, ← hpow2]; gcongr
      _ = (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) := by
          rw [mul_comm ((t + s) ^ ((n : ℝ) - 1)), mul_assoc, ← Real.rpow_add hadd_pos,
            show ((n : ℝ) - 1) + (1 - (n : ℝ)) = 0 by ring, Real.rpow_zero, mul_one]
  have hs' := pow_mul_kernelOfWeight_eq hn1 (ν := ν) (w := w) hs
  have ht' := pow_mul_kernelOfWeight_eq hn1 (ν := ν) (w := w) ht
  rw [kroneckerOne_of_ne_one (by omega), add_zero] at hs' ht'
  have heq : s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t =
      (s * t) ^ ((n : ℝ) / 2 - 1 + ν) * (w s * w t) := by
    rw [show s ^ (n - 1) * t ^ (n - 1) * kernelOfWeight n ν w s * kernelOfWeight n ν w t =
        (s ^ (n - 1) * kernelOfWeight n ν w s) * (t ^ (n - 1) * kernelOfWeight n ν w t) by ring,
      hs', ht', Real.mul_rpow hs0.le ht0.le]; ring
  have hC_nn : 0 ≤ derivBoundConst n / sphereArea n :=
    div_nonneg (by linarith [one_le_derivBoundConst hn]) (sphereArea_pos n).le
  have hmul := mul_le_mul_of_nonneg_right hmain (mul_nonneg hC_nn (mul_nonneg hws hwt))
  rw [heq]; convert hmul using 1 <;> ring

private lemma integrable_double_kernel_all {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
  have hν0 : 0 ≤ ν := hnu_nonneg hν
  obtain ⟨C, _, hC⟩ := prod_weight_mul_abs_G_max_le hn hν (w := w)
  have hpow_int := integrableOn_pow_mul_kernelOfWeight hn hν0 hw hw_nn
  have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (|r|, p.1, p.2)) (radialDomain ×ˢ radialDomain)
      nonnegTripleDomain := fun p hp ↦ mem_nonnegTripleDomain.mpr ⟨abs_nonneg r,
    (mem_radialDomain.mp hp.1).1.le, (mem_radialDomain.mp hp.2).1.le,
    Or.inr (Or.inl (mem_radialDomain.mp hp.1).1.ne')⟩
  have hmeas_k : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
    simp_rw [← sphereKernel_abs_left hn r]; rw [Measure.prod_restrict]
    exact ((continuousOn_sphereKernel hn).comp (by fun_prop : Continuous _).continuousOn hmaps
      ).aestronglyMeasurable (measurableSet_radialDomain.prod measurableSet_radialDomain)
  have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernel n r p.1 p.2)
      ((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
    rw [show (fun p : ℝ × ℝ ↦ p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
          kernelOfWeight n ν w p.2 * sphereKernel n r p.1 p.2) =
        fun p ↦ ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
          (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n r p.1 p.2 from
      funext fun _ ↦ by ring]
    exact ((hpow_int.aestronglyMeasurable.comp_fst).mul
      (hpow_int.aestronglyMeasurable.comp_snd)).mul hmeas_k
  refine ((hw.mul_prod hw).const_mul (C + |fundamentalSolution n (|r| + 1)|)).mono' hmeas_f ?_
  filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
  have hb1 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 hs hws
  have hb2 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 ht hwt
  rw [← sphereKernel_abs_left hn r,
    show p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
      sphereKernel n |r| p.1 p.2 = ((p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) *
      (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2)) * sphereKernel n |r| p.1 p.2 by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hb1.1 hb2.1)]
  have h1 := mul_le_mul_of_nonneg_left (sphereKernel_abs_bound hn (abs_nonneg r) hs ht)
    (mul_nonneg hb1.1 hb2.1)
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hb1.2 hb2.2 hb2.1 hws)
    (abs_nonneg (fundamentalSolution n (|r| + 1)))
  linarith [hC p.1 hs p.2 ht hws hwt]

private lemma deformedGreenRadial_eq_prod_all {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : 0 < ν ∨ (n ≠ 2 ∧ ν = 0)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) (r : ℝ) :
    deformedGreenRadial n (kernelOfWeight n ν w) r =
      (sphereArea n) ^ 2 *
        ∫ p : ℝ × ℝ,
          p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
            sphereKernel n r p.1 p.2
          ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)) := by
  have heven : deformedGreenRadial n (kernelOfWeight n ν w) r =
      deformedGreenRadial n (kernelOfWeight n ν w) |r| := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg hr, deformedGreenRadial_even hn hν hw hw_nn]
  rw [heven, deformedGreenRadial_eq_double_integral hn hν hw hw_nn (abs_nonneg r),
    intervalIntegral_half_eq_radialDomain]
  simp_rw [intervalIntegral_half_eq_radialDomain, sphereKernel_abs_left hn r]
  rw [← integral_prod _ (integrable_double_kernel_all hn hν hw hw_nn r)]

private def sphereKernelDerivAny (n : ℕ) (r s t : ℝ) : ℝ :=
  if r = 0 then 0
  else if n = 1 then
    if r < |t - s| then 0 else if r < t + s then -(1 / 4 : ℝ) else -(1 / 2 : ℝ)
  else sphereKernelDerivExpr n r s t

private lemma hasDerivAt_sphereKernel_ae {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)),
      HasDerivAt (fun u ↦ sphereKernel n u p.1 p.2) (sphereKernelDerivAny n r p.1 p.2) r := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_radialDomain),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_radialDomain),
    ae_prod_radialDomain_avoid_lines r] with p hs ht ⟨hne, habs, hadd⟩
  obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [sphereKernelDerivAny, ↓reduceIte]
    exact hasDerivAt_sphereKernel_zero_of_ne hn hs0.le ht0.le hne
  · simp only [sphereKernelDerivAny, hr_pos.ne', ↓reduceIte]
    by_cases hn1 : n = 1
    · subst hn1; simp only [↓reduceIte]
      by_cases h1 : r < |p.2 - p.1|
      · simp only [h1, ↓reduceIte]; exact hasDerivAt_sphereKernel_one_lt hs0.le ht0.le hr_pos h1
      · simp only [h1, ↓reduceIte]
        have hlo : |p.2 - p.1| < r := lt_of_le_of_ne (not_lt.mp h1) habs.symm
        by_cases h2 : r < p.2 + p.1
        · simp only [h2, ↓reduceIte]; exact hasDerivAt_sphereKernel_one_mid hs0.le ht0.le hlo h2
        · simp only [h2, ↓reduceIte]
          exact hasDerivAt_sphereKernel_one_gt hs0.le ht0.le
            (lt_of_le_of_ne (not_lt.mp h2) hadd.symm)
    · simp only [hn1, ↓reduceIte]; exact hasDerivAt_sphereKernel (by omega) hs0 ht0 hr_pos

private lemma norm_mul_sphereKernelDerivAny_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain)),
      ‖p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
          sphereKernelDerivAny n r p.1 p.2‖ ≤
        (if n = 1 then (1 / 2 : ℝ)
          else (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (derivBoundConst n / sphereArea n)) *
          (w p.1 * w p.2) := by
  have hν0 : 0 ≤ ν := hnu_nonneg (hnu_of_deriv_cond hν)
  filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩
  obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
  have hb1 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 hs hws
  have hb2 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 ht hwt
  have hprod : p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 =
      (p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) * (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2) := by
    ring
  have ha_nn : 0 ≤ p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 *
      kernelOfWeight n ν w p.2 := hprod ▸ mul_nonneg hb1.1 hb2.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
  rcases hν with ⟨hn2, hν2⟩ | ⟨rfl, _⟩
  · have hne1 : n ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    have hD_le : |sphereKernelDerivAny n r p.1 p.2| ≤
        derivBoundConst n * (p.2 + p.1) ^ (1 - (n : ℝ)) / sphereArea n := by
      rcases eq_or_lt_of_le hr with rfl | hr_pos
      · simp only [sphereKernelDerivAny, ↓reduceIte, abs_zero]
        have := one_le_derivBoundConst hn2; have := sphereArea_pos n
        have : 0 < p.2 + p.1 := by linarith
        positivity
      · simp only [sphereKernelDerivAny, hr_pos.ne', hne1, ↓reduceIte]
        rw [← deriv_sphereKernel_eq hn2 hs0 ht0 hr_pos]
        exact abs_deriv_sphereKernel_le_simple hn2 hs0 ht0 hr_pos
    exact (mul_le_mul_of_nonneg_left hD_le ha_nn).trans
      (weight_rpow_sum_bound hn2 hν2 hs ht hws hwt)
  · simp only [↓reduceIte]
    have hD_le : |sphereKernelDerivAny 1 r p.1 p.2| ≤ 1 / 2 := by
      simp only [sphereKernelDerivAny, ↓reduceIte]; split_ifs <;> norm_num
    have ha_le : p.1 ^ (1 - 1) * p.2 ^ (1 - 1) * kernelOfWeight 1 ν w p.1 *
        kernelOfWeight 1 ν w p.2 ≤ w p.1 * w p.2 :=
      hprod ▸ mul_le_mul hb1.2 hb2.2 hb2.1 hws
    linarith [mul_le_mul ha_le hD_le (abs_nonneg _) (mul_nonneg hws hwt)]

private lemma hasDerivAt_deformedGreenRadial_aux {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IntegrableOn w radialDomain volume)
    (hw_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w t) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (deformedGreenRadial n (kernelOfWeight n ν w))
      ((sphereArea n) ^ 2 *
        ∫ p : ℝ × ℝ,
          p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
            sphereKernelDerivAny n r p.1 p.2
          ∂((volume.restrict radialDomain).prod (volume.restrict radialDomain))) r := by
  have hν_disj := hnu_of_deriv_cond hν
  have hν0 : 0 ≤ ν := hnu_nonneg hν_disj
  set ω := kernelOfWeight n ν w
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  set a : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (n - 1) * p.2 ^ (n - 1) * ω p.1 * ω p.2
  set C : ℝ := if n = 1 then 1 / 2 else (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) *
    (derivBoundConst n / sphereArea n)
  have hbound_lip : ∀ᵐ p : ℝ × ℝ ∂μ, ∀ u v : ℝ,
      ‖a p * (sphereKernel n u p.1 p.2 - sphereKernel n v p.1 p.2)‖ ≤
        (C * (w p.1 * w p.2)) * |u - v| := by
    filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, hws, hwt⟩ u v
    obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
    have hb1 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 hs hws
    have hb2 := pow_mul_kernelOfWeight_bound hn (ν := ν) hν0 ht hwt
    have ha_nn : 0 ≤ a p := by
      rw [show a p = (p.1 ^ (n - 1) * ω p.1) * (p.2 ^ (n - 1) * ω p.2) by dsimp only [a]; ring]
      exact mul_nonneg hb1.1 hb2.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha_nn]
    rcases hν with ⟨hn2, hν2⟩ | ⟨rfl, _⟩
    · dsimp only [C]; simp only [show n ≠ 1 by omega, ↓reduceIte]
      calc a p * |sphereKernel n u p.1 p.2 - sphereKernel n v p.1 p.2|
          ≤ a p * ((derivBoundConst n * (p.2 + p.1) ^ (1 - (n : ℝ)) / sphereArea n) * |u - v|) :=
            mul_le_mul_of_nonneg_left (sphereKernel_lipschitz_ge_two hn2 hs0 ht0 u v) ha_nn
        _ = (a p * (derivBoundConst n * (p.2 + p.1) ^ (1 - (n : ℝ)) / sphereArea n)) * |u - v| := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (weight_rpow_sum_bound hn2 hν2 hs ht hws hwt) (abs_nonneg _)
    · dsimp only [C]; simp only [↓reduceIte]
      have ha_le : a p ≤ w p.1 * w p.2 := by
        rw [show a p = (p.1 ^ (1 - 1) * ω p.1) * (p.2 ^ (1 - 1) * ω p.2) by dsimp only [a]; ring]
        exact mul_le_mul hb1.2 hb2.2 hb2.1 hws
      have hlip := sphereKernel_one_lipschitz hs0.le ht0.le u v
      nlinarith [abs_nonneg (u - v)]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : ∀ h : ℝ, h ≠ 0 →
      h⁻¹ • (deformedGreenRadial n ω (r + h) - deformedGreenRadial n ω r) =
        (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
          h⁻¹ • (a p * (sphereKernel n (r + h) p.1 p.2 - sphereKernel n r p.1 p.2)) ∂μ := by
    intro h _
    rw [deformedGreenRadial_eq_prod_all hn hν_disj hw hw_nn (r + h),
      deformedGreenRadial_eq_prod_all hn hν_disj hw hw_nn r,
      ← mul_sub, ← integral_sub (integrable_double_kernel_all hn hν_disj hw hw_nn (r + h))
        (integrable_double_kernel_all hn hν_disj hw hw_nn r),
      smul_eq_mul, ← mul_left_comm, ← integral_const_mul]
    congr 2; ext p; dsimp only [a, ω]; simp only [smul_eq_mul]; ring
  have htend : Tendsto (fun h : ℝ ↦ (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ,
        h⁻¹ • (a p * (sphereKernel n (r + h) p.1 p.2 - sphereKernel n r p.1 p.2)) ∂μ)
      (𝓝[≠] 0)
      (𝓝 ((sphereArea n) ^ 2 * ∫ p : ℝ × ℝ, a p * sphereKernelDerivAny n r p.1 p.2 ∂μ)) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ C * (w p.1 * w p.2)) ?_ ?_ ((hw.mul_prod hw).const_mul C) ?_)
    · filter_upwards [self_mem_nhdsWithin] with h _
      have hint := (integrable_double_kernel_all hn hν_disj hw hw_nn (r + h)).sub
        (integrable_double_kernel_all hn hν_disj hw hw_nn r)
      refine (hint.const_mul h⁻¹).aestronglyMeasurable.congr (Eventually.of_forall fun p ↦ ?_)
      dsimp only [a, ω, Pi.sub_apply]; simp only [smul_eq_mul]; ring
    · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      filter_upwards [hbound_lip] with p hlip
      rw [norm_smul, norm_inv, Real.norm_eq_abs]
      have hsub := hlip (r + h) r; rw [add_sub_cancel_left] at hsub
      calc |h|⁻¹ * ‖a p * (sphereKernel n (r + h) p.1 p.2 - sphereKernel n r p.1 p.2)‖
          ≤ |h|⁻¹ * ((C * (w p.1 * w p.2)) * |h|) :=
            mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr (abs_nonneg h))
        _ = C * (w p.1 * w p.2) := by
            rw [mul_comm (C * _), ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
    · filter_upwards [hasDerivAt_sphereKernel_ae hn hr] with p hp
      exact ((hasDerivAt_iff_tendsto_slope_zero.mp hp).const_mul (a p)).congr'
        (Eventually.of_forall fun h ↦ by simp only [smul_eq_mul]; ring)
  exact htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h hh; exact (hslope_eq h hh).symm)

/-- **Theorem 2, Point 3 (differentiability)**: for `n ≥ 2` with `ν ≥ 1/2` (or `n = 1` with
`ν ≥ 0`), `G_{n, ω}` is differentiable at every `r ≥ 0`. -/
theorem differentiableAt_deformedGreenRadial {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 0 ≤ r) :
    DifferentiableAt ℝ (deformedGreenRadial n (kernelOfWeight n ν w)) r := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  exact (hasDerivAt_deformedGreenRadial_aux hn hν hw_int hw_nn hr).differentiableAt

/-- **Theorem 2, Point 3 (uniform derivative bound Eq. (35))**: for `n ≥ 2`, `ν ≥ 1/2`,
a normalized radial weight `w`, and `r ≥ 0`,
`|∂_r G_{n, ω}(r)| ≤ 2^((1 - n) / 2) C_n S_{n - 1} (∫_0^{1/2} w(t) dt)^2`. -/
theorem abs_deriv_deformedGreenRadial_le {n : ℕ} (hn : 2 ≤ n) {ν : ℝ} (hν : 1 / 2 ≤ ν)
    {w : ℝ → ℝ} (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 0 ≤ r) :
    |deriv (deformedGreenRadial n (kernelOfWeight n ν w)) r| ≤
      (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * derivBoundConst n * sphereArea n *
        (∫ t in radialDomain, w t) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hne1 : n ≠ 1 := by omega
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  rw [(hasDerivAt_deformedGreenRadial_aux hn1 (Or.inl ⟨hn, hν⟩) hw_int hw_nn hr).deriv,
    abs_mul, abs_of_nonneg (sq_nonneg (sphereArea n))]
  have hpt := norm_mul_sphereKernelDerivAny_le hn1 (Or.inl ⟨hn, hν⟩) hw_nn hr
  simp only [hne1, ↓reduceIte] at hpt
  have hint_le : |∫ p : ℝ × ℝ,
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernelDerivAny n r p.1 p.2 ∂μ| ≤
      (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (derivBoundConst n / sphereArea n) *
        (∫ t in radialDomain, w t) ^ 2 := by
    have h := norm_integral_le_of_norm_le ((hw_int.mul_prod hw_int).const_mul _) hpt
    rwa [integral_const_mul, integral_prod_mul, ← sq] at h
  calc (sphereArea n) ^ 2 * |∫ p : ℝ × ℝ,
        p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
          sphereKernelDerivAny n r p.1 p.2 ∂μ|
      ≤ (sphereArea n) ^ 2 * ((2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (derivBoundConst n / sphereArea n) *
          (∫ t in radialDomain, w t) ^ 2) := mul_le_mul_of_nonneg_left hint_le (sq_nonneg _)
    _ = (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * derivBoundConst n * sphereArea n *
          (∫ t in radialDomain, w t) ^ 2 := by field_simp [sphereArea_ne_zero n]

/-- **Theorem 2, Point 3 (continuity of `∂_r G_{n, ω}`)**: `deriv (deformedGreenRadial n ω)` is
continuous on `[0, ∞)`. -/
theorem continuousOn_deriv_deformedGreenRadial {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    ContinuousOn (deriv (deformedGreenRadial n (kernelOfWeight n ν w))) (Ici 0) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  have hν0 : 0 ≤ ν := hnu_nonneg (hnu_of_deriv_cond hν)
  set ω := kernelOfWeight n ν w
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  set a : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ (n - 1) * p.2 ^ (n - 1) * ω p.1 * ω p.2
  set C : ℝ := if n = 1 then 1 / 2 else (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) *
    (derivBoundConst n / sphereArea n)
  have hpow_int := integrableOn_pow_mul_kernelOfWeight hn hν0 hw_int hw_nn
  have ha_aem : AEStronglyMeasurable a μ := by
    rw [show a = fun p ↦ (p.1 ^ (n - 1) * ω p.1) * (p.2 ^ (n - 1) * ω p.2) from
      funext fun _ ↦ by dsimp only [a]; ring]
    exact hpow_int.aestronglyMeasurable.comp_fst.mul hpow_int.aestronglyMeasurable.comp_snd
  intro r₀ hr₀
  have htend : Tendsto
      (fun r : ℝ ↦ (sphereArea n) ^ 2 * ∫ p : ℝ × ℝ, a p * sphereKernelDerivAny n r p.1 p.2 ∂μ)
      (𝓝[Ici 0] r₀)
      (𝓝 ((sphereArea n) ^ 2 * ∫ p : ℝ × ℝ, a p * sphereKernelDerivAny n r₀ p.1 p.2 ∂μ)) := by
    refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ C * (w p.1 * w p.2)) ?_ ?_ ((hw_int.mul_prod hw_int).const_mul C) ?_)
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 ≤ r)
      have hmk : ∀ u : ℝ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sphereKernel n u p.1 p.2) μ :=
        fun u ↦ by
          have hmaps : MapsTo (fun p : ℝ × ℝ ↦ (|u|, p.1, p.2)) (radialDomain ×ˢ radialDomain)
              nonnegTripleDomain := fun p hp ↦ mem_nonnegTripleDomain.mpr ⟨abs_nonneg u,
            (mem_radialDomain.mp hp.1).1.le, (mem_radialDomain.mp hp.2).1.le,
            Or.inr (Or.inl (mem_radialDomain.mp hp.1).1.ne')⟩
          simp_rw [← sphereKernel_abs_left hn u]; dsimp only [μ]; rw [Measure.prod_restrict]
          exact ((continuousOn_sphereKernel hn).comp (by fun_prop : Continuous _).continuousOn
            hmaps).aestronglyMeasurable (measurableSet_radialDomain.prod measurableSet_radialDomain)
      have hD_aem : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ sphereKernelDerivAny n r p.1 p.2) μ := by
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (fun k : ℕ ↦ ((hmk (r + ((k : ℝ) + 1)⁻¹)).sub (hmk r)).const_smul (((k : ℝ) + 1)⁻¹)⁻¹) ?_
        filter_upwards [hasDerivAt_sphereKernel_ae hn hr] with p hp
        exact (hasDerivAt_iff_tendsto_slope_zero.mp hp).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            (Eventually.of_forall fun k ↦ inv_ne_zero (by positivity)))
      exact ha_aem.mul hD_aem
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 ≤ r)
      exact norm_mul_sphereKernelDerivAny_le hn hν hw_nn hr
    · filter_upwards [ae_prod_radialDomain hw_nn, ae_prod_radialDomain_avoid_lines r₀]
        with p ⟨hs, ht, _, _⟩ ⟨hne, habs, hadd⟩
      obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, _⟩ := mem_radialDomain.mp ht
      refine tendsto_const_nhds.mul ?_
      rcases hν with ⟨hn2, _⟩ | ⟨rfl, _⟩
      · have hne1 : n ≠ 1 := by omega
        have heq_r : ∀ r : ℝ, 0 ≤ r →
            deriv (fun u ↦ sphereKernel n u p.1 p.2) r = sphereKernelDerivAny n r p.1 p.2 :=
          fun r hr ↦ by
            rcases eq_or_lt_of_le hr with rfl | hrp
            · simpa [sphereKernelDerivAny] using
                deriv_sphereKernel_zero_eq_zero_of_ne hn hs0.le ht0.le hne
            · simpa [sphereKernelDerivAny, hrp.ne', hne1] using
                deriv_sphereKernel_eq hn2 hs0 ht0 hrp
        have hc := continuousOn_deriv_sphereKernel_of_ne hn2 hs0 ht0 hne r₀ hr₀
        rw [ContinuousWithinAt, heq_r r₀ hr₀] at hc
        exact hc.congr' (by filter_upwards [self_mem_nhdsWithin] with r hr; exact heq_r r hr)
      · have hev : ∀ᶠ r in 𝓝[Ici 0] r₀,
            sphereKernelDerivAny 1 r p.1 p.2 = sphereKernelDerivAny 1 r₀ p.1 p.2 := by
          rcases eq_or_lt_of_le hr₀ with rfl | hr0_pos
          · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
              (isOpen_Iio.mem_nhds (abs_pos.mpr (sub_ne_zero.mpr hne.symm)))]
              with r _ (hlt : r < |p.2 - p.1|)
            by_cases hr0 : r = 0 <;> simp [sphereKernelDerivAny, hr0, hlt]
          · by_cases h1 : r₀ < |p.2 - p.1|
            · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hr0_pos, h1⟩)]
                with r ⟨hrp, hlt⟩
              simp [sphereKernelDerivAny, hrp.ne', hr0_pos.ne', hlt, h1]
            · have hlo : |p.2 - p.1| < r₀ := lt_of_le_of_ne (not_lt.mp h1) habs.symm
              by_cases h2 : r₀ < p.2 + p.1
              · filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨max_lt hr0_pos hlo, h2⟩)]
                  with r ⟨hrm, hlt⟩
                simp [sphereKernelDerivAny, (lt_of_le_of_lt (le_max_left _ _) hrm).ne', hr0_pos.ne',
                  not_lt_of_gt (lt_of_le_of_lt (le_max_right _ _) hrm), h1, hlt, h2]
              · have hgt2 : p.2 + p.1 < r₀ := lt_of_le_of_ne (not_lt.mp h2) hadd.symm
                filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (max_lt hr0_pos hgt2))]
                  with r hrm
                have hgt' : p.2 + p.1 < r := lt_of_le_of_lt (le_max_right _ _) hrm
                have hgt1 : |p.2 - p.1| < r := by
                  have : |p.2 - p.1| ≤ p.2 + p.1 := by rw [abs_le]; constructor <;> linarith
                  linarith
                simp [sphereKernelDerivAny, (lt_of_le_of_lt (le_max_left _ _) hrm).ne', hr0_pos.ne',
                  not_lt_of_gt hgt1, h1, not_lt_of_gt hgt', h2]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [ContinuousWithinAt, (hasDerivAt_deformedGreenRadial_aux hn hν hw_int hw_nn hr₀).deriv]
  exact htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ((hasDerivAt_deformedGreenRadial_aux hn hν hw_int hw_nn hr).deriv).symm)

/-- **Theorem 2, Point 3 (Eq. (19) at `r = 0`)**: `∂_r G_{n, ω}(0) = 0`. -/
theorem deriv_deformedGreenRadial_zero {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) :
    deriv (deformedGreenRadial n (kernelOfWeight n ν w)) 0 = 0 := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  rw [(hasDerivAt_deformedGreenRadial_aux hn hν hw_int hw_nn le_rfl).deriv]
  simp [sphereKernelDerivAny]

/-- **Theorem 2, Point 3 (Eq. (19) for `r ≥ 1`)**: for `r ≥ 1`,
`∂_r G_{n, ω}(r) = -(r^(1 - n) / S_{n - 1})`. -/
theorem deriv_deformedGreenRadial_of_one_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {r : ℝ} (hr : 1 ≤ r) :
    deriv (deformedGreenRadial n (kernelOfWeight n ν w)) r =
      -(r ^ (1 - (n : ℝ)) / sphereArea n) := by
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  have hr0 : 0 < r := by linarith
  rw [(hasDerivAt_deformedGreenRadial_aux hn hν hw_int hw_nn hr0.le).deriv]
  set μ := (volume.restrict radialDomain).prod (volume.restrict radialDomain)
  have hcongr : (fun p : ℝ × ℝ ↦
      p.1 ^ (n - 1) * p.2 ^ (n - 1) * kernelOfWeight n ν w p.1 * kernelOfWeight n ν w p.2 *
        sphereKernelDerivAny n r p.1 p.2) =ᵐ[μ]
      fun p : ℝ × ℝ ↦
        (p.1 ^ (n - 1) * kernelOfWeight n ν w p.1) * (p.2 ^ (n - 1) * kernelOfWeight n ν w p.2) *
          (-(r ^ (1 - (n : ℝ)) / sphereArea n)) := by
    filter_upwards [ae_prod_radialDomain hw_nn] with p ⟨hs, ht, _, _⟩
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs; obtain ⟨ht0, ht2⟩ := mem_radialDomain.mp ht
    have hgt : p.2 + p.1 < r := by linarith
    have habs : |p.2 - p.1| ≤ p.2 + p.1 := by rw [abs_le]; constructor <;> linarith
    have hD : sphereKernelDerivAny n r p.1 p.2 = -(r ^ (1 - (n : ℝ)) / sphereArea n) := by
      simp only [sphereKernelDerivAny, hr0.ne', ↓reduceIte]
      by_cases hn1 : n = 1
      · subst hn1
        simp only [show ¬ r < |p.2 - p.1| by linarith, show ¬ r < p.2 + p.1 by linarith,
          ↓reduceIte, sphereArea_one, Nat.cast_one, sub_self, Real.rpow_zero]
      · simp only [hn1, ↓reduceIte, sphereKernelDerivExpr_def,
          show ¬ r < |p.2 - p.1| by linarith, show ¬ r ≤ p.2 + p.1 by linarith, mul_one]
    rw [hD]; ring
  rw [integral_congr_ae hcongr, sphereArea_sq_mul_prod_weight hnorm]

/-! ### Part 2: Theorem 2, Point 4 (Eq. (36), Eq. (37), repaired Eq. (20))
-/

/-- Autoconvolution of the radial kernel `ω`: `(ω * ω)(x) = ∫_{ℝⁿ} ω(‖x - y‖) ω(‖y‖) dy`. -/
def kernelAutoConv (n : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), ω ‖x - y‖ * ω ‖y‖

/-- Defining equation for `kernelAutoConv`. -/
theorem kernelAutoConv_def (n : ℕ) (ω : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    kernelAutoConv n ω x = ∫ y : EuclideanSpace ℝ (Fin n), ω ‖x - y‖ * ω ‖y‖ := by
  rw [kernelAutoConv]

private lemma radial_sq_kernelOfWeight_eq {n : ℕ} (hn : 1 ≤ n) {ν : ℝ} {w : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ radialDomain) :
    s ^ (n - 1) * (kernelOfWeight n ν w s) ^ 2 =
      (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2 := by
  obtain ⟨hs0, _⟩ := mem_radialDomain.mp hs
  rw [kernelOfWeight_of_mem hs, mul_pow, mul_pow, ← mul_assoc,
    ← Real.rpow_natCast s (n - 1), ← Real.rpow_natCast (s ^ _), ← Real.rpow_natCast (s ^ _),
    ← Real.rpow_mul hs0.le, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0]
  congr 2; rw [Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat]; ring

private lemma integrable_sq_kernelOfWeight_norm {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (kernelOfWeight n ν w ‖y‖) ^ 2) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hα : 0 ≤ ν - (1 - kroneckerOne n) / 2 := by
    rcases hν with ⟨hn2, hν2⟩ | ⟨rfl, hν1⟩
    · rw [kroneckerOne_of_ne_one (by omega)]; linarith
    · rw [kroneckerOne_one]; linarith
  have hrad_int : IntegrableOn (fun s : ℝ ↦ s ^ (n - 1) * (kernelOfWeight n ν w s) ^ 2)
      radialDomain volume := by
    have hsq_w : IntegrableOn (fun s : ℝ ↦ (w s) ^ 2) radialDomain volume := hw2.integrable_sq
    have hae_eq : (fun s : ℝ ↦ s ^ (n - 1) * (kernelOfWeight n ν w s) ^ 2)
        =ᵐ[volume.restrict radialDomain]
        fun s : ℝ ↦ (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2 :=
      (ae_restrict_mem measurableSet_radialDomain).mono fun _ hs ↦ radial_sq_kernelOfWeight_eq hn hs
    have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2)
        (volume.restrict radialDomain) :=
      (((measurable_id.pow_const _).aestronglyMeasurable).mul hw2.aestronglyMeasurable).pow 2
    refine (hsq_w.mono' hmeas ?_).congr hae_eq.symm
    filter_upwards [ae_restrict_mem measurableSet_radialDomain] with s hs
    obtain ⟨hs0, hs2⟩ := mem_radialDomain.mp hs
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have h1 := Real.rpow_le_one hs0.le (by linarith) hα
    have hnn := Real.rpow_nonneg hs0.le (ν - (1 - kroneckerOne n) / 2)
    have hsq : (s ^ (ν - (1 - kroneckerOne n) / 2)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (w s)]
  have hsub := (TauCeti.integrableOn_fun_norm_sub_addHaar
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (f := fun s ↦ (kernelOfWeight n ν w s) ^ 2) (c := 0) (r := 1 / 2)).mpr
  simp only [sub_zero, finrank_euclideanSpace_fin, smul_eq_mul, ← radialDomain_eq_Ioo] at hsub
  refine ((hsub hrad_int).integrable_indicator measurableSet_ball).congr
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)
  · exact Set.indicator_of_mem hy _
  · rw [Set.indicator_of_notMem hy]; dsimp only
    rw [kernelOfWeight_of_notMem fun hm ↦ hy (mem_ball_zero_iff.mpr (mem_radialDomain.mp hm).2),
      zero_pow (by decide)]

/-- `L²` membership of `y ↦ ω(‖y‖)` on `ℝⁿ`. -/
theorem memLp_kernelOfWeight_norm {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) ↦ kernelOfWeight n ν w ‖y‖) 2 volume := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  exact (memLp_two_iff_integrable_sq
    (integrable_kernelOfWeight_norm hn (hnu_nonneg (hnu_of_deriv_cond hν)) hw_int hw_nn
      ).aestronglyMeasurable).mpr (integrable_sq_kernelOfWeight_norm hn hν hw2)

/-- **Theorem 2, Point 4 (Eq. (37))**: `L²` norm identity
`∫_{ℝⁿ} ω(‖y‖)^2 dy = S_{n - 1} ∫_0^{1/2} (s^{ν - (1 - δ_{1n}) / 2} w(s))^2 ds`. -/
theorem integral_sq_kernelOfWeight_norm {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    ∫ y : EuclideanSpace ℝ (Fin n), (kernelOfWeight n ν w ‖y‖) ^ 2 =
      sphereArea n * ∫ s in radialDomain,
        (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2 := by
  rw [integral_radial_eq_sphereArea_mul_radialDomain hn
    (f := fun s ↦ (kernelOfWeight n ν w s) ^ 2) (integrable_sq_kernelOfWeight_norm hn hν hw2)
    (fun t ht ↦ by rw [kernelOfWeight_of_notMem ht, zero_pow (by decide)])]
  exact congrArg _ (setIntegral_congr_fun measurableSet_radialDomain
    fun _ hs ↦ radial_sq_kernelOfWeight_eq hn hs)

/-- Continuity of the autoconvolution `kernelAutoConv n ω` on `ℝⁿ`. -/
theorem continuous_kernelAutoConv {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    Continuous (kernelAutoConv n (kernelOfWeight n ν w)) := by
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ kernelOfWeight n ν w ‖y‖
  have hg : MemLp g 2 volume := memLp_kernelOfWeight_norm hn hν hw hw2
  have hmp_sub : ∀ x : EuclideanSpace ℝ (Fin n),
      MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ x - y) volume volume := fun x ↦ by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x).comp
        (Measure.measurePreserving_neg volume)
  have hshift_mem : ∀ x, MemLp (fun y ↦ g (x - y)) 2 volume :=
    fun x ↦ hg.comp_measurePreserving (hmp_sub x)
  have hint_prod : ∀ z, Integrable (fun y ↦ g (z - y) * g y) volume :=
    fun z ↦ (hshift_mem z).integrable_mul hg
  have hLp_eq : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f 2 volume →
      (∫ y, |f y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = (eLpNorm f 2 volume).toReal := fun f hf ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    have hsq_aem : AEStronglyMeasurable (fun y ↦ |f y| ^ (2 : ℝ)) volume := by
      simpa only [Real.rpow_two, sq_abs] using hf.integrable_sq.aestronglyMeasurable
    rw [← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (abs_nonneg _) _) hsq_aem]
    congr 2; refine lintegral_congr fun y ↦ ?_
    simp [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)]
  have htend_real : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
      (eLpNorm (fun u ↦ g (u + h) - g u) 2 volume).toReal * (eLpNorm g 2 volume).toReal)
      (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
        (eLpNorm (fun u ↦ g (u + h) - g u) 2 volume).toReal) (𝓝 0) (𝓝 0) := by
      have hc := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp
        (hg.tendsto_eLpNorm_comp_add_sub (by norm_num) (by norm_num))
      simpa only [Function.comp_def, ENNReal.toReal_zero] using hc
    simpa using h0.mul_const (eLpNorm g 2 volume).toReal
  rw [continuous_iff_continuousAt]
  intro x
  have hdiff_le : ∀ h : EuclideanSpace ℝ (Fin n),
      ‖kernelAutoConv n (kernelOfWeight n ν w) (x + h) -
        kernelAutoConv n (kernelOfWeight n ν w) x‖ ≤
        (eLpNorm (fun u ↦ g (u + h) - g u) 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
    intro h
    rw [kernelAutoConv_def, kernelAutoConv_def]
    change ‖(∫ y, g (x + h - y) * g y) - ∫ y, g (x - y) * g y‖ ≤ _
    rw [← integral_sub (hint_prod (x + h)) (hint_prod x),
      show (fun y ↦ g (x + h - y) * g y - g (x - y) * g y) =
        fun y ↦ (g (x + h - y) - g (x - y)) * g y from funext fun _ ↦ by ring]
    have hd_mem : MemLp (fun y ↦ g (x + h - y) - g (x - y)) 2 volume :=
      (hshift_mem (x + h)).sub (hshift_mem x)
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
      (by constructor <;> norm_num)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun y ↦ |g (x + h - y) - g (x - y)|)
        2 volume from hd_mem.abs))
      (by simpa only [ENNReal.ofReal_ofNat] using (show MemLp (fun y ↦ |g y|) 2 volume from hg.abs))
    have hnorm_eq : eLpNorm (fun y ↦ g (x + h - y) - g (x - y)) 2 volume =
        eLpNorm (fun u ↦ g (u + h) - g u) 2 volume := by
      have htr : MemLp (fun u ↦ g (u + h) - g u) 2 volume :=
        (hg.comp_measurePreserving (measurePreserving_add_right volume h)).sub hg
      simpa [Function.comp_def, sub_add_eq_add_sub] using
        eLpNorm_comp_measurePreserving htr.aestronglyMeasurable (hmp_sub x)
    calc ‖∫ y, (g (x + h - y) - g (x - y)) * g y‖
        ≤ ∫ y, ‖(g (x + h - y) - g (x - y)) * g y‖ := norm_integral_le_integral_norm _
      _ = ∫ y, |g (x + h - y) - g (x - y)| * |g y| := by simp [Real.norm_eq_abs]
      _ ≤ (∫ y, |g (x + h - y) - g (x - y)| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
            (∫ y, |g y| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := hholder
      _ = (eLpNorm (fun u ↦ g (u + h) - g u) 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
          rw [hLp_eq _ hd_mem, hLp_eq _ hg, hnorm_eq]
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  have hsub_t : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ y - x) (𝓝 x) (𝓝 0) := by
    simpa [sub_self] using (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ y - x
      ).tendsto x
  exact squeeze_zero_norm (fun y ↦ by simpa [add_sub_cancel] using hdiff_le (y - x))
    (htend_real.comp hsub_t)

/-- Rotational invariance of `kernelAutoConv`. -/
theorem kernelAutoConv_eq_of_norm_eq {n : ℕ} (ω : ℝ → ℝ)
    {x y : EuclideanSpace ℝ (Fin n)} (h : ‖x‖ = ‖y‖) :
    kernelAutoConv n ω x = kernelAutoConv n ω y := by
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hTx : T x = y := Submodule.reflection_sub h
  rw [kernelAutoConv_def, kernelAutoConv_def,
    ← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
      (fun z ↦ ω ‖y - z‖ * ω ‖z‖)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [← hTx, ← map_sub, T.norm_map, T.norm_map]

/-- Support property of `kernelAutoConv`: `(ω * ω)(x) = 0` for `‖x‖ ≥ 1`. -/
theorem kernelAutoConv_eq_zero_of_one_le {n : ℕ} {ν : ℝ} {w : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    kernelAutoConv n (kernelOfWeight n ν w) x = 0 := by
  rw [kernelAutoConv_def]
  have h0 : ∀ y : EuclideanSpace ℝ (Fin n),
      kernelOfWeight n ν w ‖x - y‖ * kernelOfWeight n ν w ‖y‖ = 0 := fun y ↦ by
    by_cases hy : ‖y‖ < 1 / 2
    · have hxy : 1 / 2 ≤ ‖x - y‖ := by
        have htri := norm_add_le (x - y) y; rw [sub_add_cancel] at htri; linarith
      rw [kernelOfWeight_of_notMem (fun hm ↦ not_lt_of_ge hxy (mem_radialDomain.mp hm).2), zero_mul]
    · rw [kernelOfWeight_of_notMem (fun hm ↦ hy (mem_radialDomain.mp hm).2), mul_zero]
  simp [h0]

/-- Value of `kernelAutoConv` at the origin. -/
theorem kernelAutoConv_zero {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    kernelAutoConv n (kernelOfWeight n ν w) 0 =
      sphereArea n * ∫ s in radialDomain,
        (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2 := by
  rw [kernelAutoConv_def]; simp_rw [zero_sub, norm_neg, ← sq]
  exact integral_sq_kernelOfWeight_norm hn hν hw2

private lemma measurePreserving_shear_sub {n : ℕ} :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (p.1, p.2 - p.1))
      (volume.prod volume) (volume.prod volume) := by
  refine ⟨by fun_prop, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply (hs.preimage (by fun_prop)), Measure.prod_apply hs]
  refine lintegral_congr fun y ↦ ?_
  change volume ((fun u : EuclideanSpace ℝ (Fin n) ↦ u - y) ⁻¹' (Prod.mk y ⁻¹' s)) =
    volume (Prod.mk y ⁻¹' s)
  exact (measurePreserving_sub_right volume y).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

private lemma deformedGreen_eq_conv_autoConv {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦
        fundamentalSolution n ‖x + u‖ * kernelAutoConv n (kernelOfWeight n ν w) u) ∧
      deformedGreen n (kernelOfWeight n ν w) x =
        ∫ u : EuclideanSpace ℝ (Fin n),
          fundamentalSolution n ‖x + u‖ * kernelAutoConv n (kernelOfWeight n ν w) u := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set ω := kernelOfWeight n ν w
  let e : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ᵐ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun p ↦ (p.1, p.2 + p.1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp,
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst),
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
  have hshear : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fundamentalSolution n ‖x + p.2‖ * ω ‖p.1‖ * ω ‖p.2 - p.1‖) (volume.prod volume) := by
    refine (((measurePreserving_shear_sub (n := n)).integrable_comp_emb e.measurableEmbedding
      (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        fundamentalSolution n ‖x + p.1 + p.2‖ * ω ‖p.1‖ * ω ‖p.2‖)).mpr
      (integrable_deformedGreen_prod hn (hnu_of_deriv_cond hν) hw_int hw_nn x)).congr
      (Eventually.of_forall fun ⟨y, u⟩ ↦ ?_)
    change fundamentalSolution n ‖x + y + (u - y)‖ * ω ‖y‖ * ω ‖u - y‖ = _
    rw [show x + y + (u - y) = x + u by abel]
  have heq_inner : ∀ u : EuclideanSpace ℝ (Fin n),
      (∫ y : EuclideanSpace ℝ (Fin n), fundamentalSolution n ‖x + u‖ * ω ‖y‖ * ω ‖u - y‖) =
        fundamentalSolution n ‖x + u‖ * kernelAutoConv n ω u := fun u ↦ by
    rw [kernelAutoConv_def, ← integral_const_mul]; congr 1; ext y; ring
  refine ⟨by simpa only [heq_inner] using hshear.integral_prod_right, ?_⟩
  rw [deformedGreen_def]
  have htrans : ∀ y : EuclideanSpace ℝ (Fin n),
      (∫ z : EuclideanSpace ℝ (Fin n), fundamentalSolution n ‖x + y + z‖ * ω ‖y‖ * ω ‖z‖) =
        ∫ u : EuclideanSpace ℝ (Fin n), fundamentalSolution n ‖x + u‖ * ω ‖y‖ * ω ‖u - y‖ :=
    fun y ↦ by
      rw [← integral_sub_right_eq_self
        (fun z : EuclideanSpace ℝ (Fin n) ↦ fundamentalSolution n ‖x + y + z‖ * ω ‖y‖ * ω ‖z‖) y]
      congr 1; ext u; rw [show x + y + (u - y) = x + u by abel]
  simp_rw [htrans]
  rw [← integral_prod _ hshear, integral_prod_symm _ hshear]
  exact integral_congr_ae (Eventually.of_forall heq_inner)

private lemma deformedGreenRadial_eq_shell_split {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain))
    {R r : ℝ} (hR : 1 ≤ R) (hr0 : 0 < r) (hrR : r < R) :
    deformedGreenRadial n (kernelOfWeight n ν w) r =
      sphereArea n *
        (fundamentalSolution n r *
            (∫ s in (0 : ℝ)..r, s ^ (n - 1) *
              kernelAutoConv n (kernelOfWeight n ν w) (s • firstBasisVec n hn)) +
          ∫ s in r..R, s ^ (n - 1) *
            kernelAutoConv n (kernelOfWeight n ν w) (s • firstBasisVec n hn) *
            fundamentalSolution n s) := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  set ω := kernelOfWeight n ν w
  set F := kernelAutoConv n ω
  set Frad : ℝ → ℝ := fun s ↦ F (s • firstBasisVec n hn)
  have hF_rad : ∀ u : EuclideanSpace ℝ (Fin n), F u = Frad ‖u‖ := fun u ↦
    kernelAutoConv_eq_of_norm_eq ω (by
      rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (norm_nonneg u)])
  have hFrad_zero : ∀ s : ℝ, 1 ≤ s → Frad s = 0 := fun s hs ↦
    kernelAutoConv_eq_zero_of_one_le (by
      rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (by linarith)]; exact hs)
  have hFrad_cont : Continuous Frad :=
    (continuous_kernelAutoConv hn hν hw hw2).comp (continuous_id.smul continuous_const)
  set x : EuclideanSpace ℝ (Fin n) := r • firstBasisVec n hn
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg hr0.le]
  obtain ⟨hint_u, hconv⟩ := deformedGreen_eq_conv_autoConv hn hν hw x
  rw [deformedGreenRadial_def hn, hconv,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint_u, finrank_euclideanSpace_fin]
  have htoS : (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ENNReal.ofReal (sphereArea n) • uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
    rw [uniformSphereMeasure_def, smul_smul, TauCeti.toSphere_volume_apply_univ,
      finrank_euclideanSpace_fin, ← sphereArea_eq_gamma hn,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sphereArea_pos n)).ne' ENNReal.ofReal_ne_top,
      one_smul]
  have hinner : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (n - 1) • ∫ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          fundamentalSolution n ‖x + s • (v : EuclideanSpace ℝ (Fin n))‖ *
            F (s • (v : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        sphereArea n * (s ^ (n - 1) * Frad s * fundamentalSolution n (max r s)) := fun s hs ↦ by
    have hs0 : 0 < s := mem_Ioi.mp hs
    have hFv : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        F (s • (v : EuclideanSpace ℝ (Fin n))) = Frad s := fun v ↦ by
      rw [hF_rad, norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg hs0.le]
    simp_rw [hFv, integral_mul_const, htoS, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (sphereArea_pos n).le,
      integral_fundamentalSolution_sphere_eq hn x hs0.le (Or.inr hs0), hx_norm]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  have hIoi_eq : ∫ s in Ioi (0 : ℝ), s ^ (n - 1) * Frad s * fundamentalSolution n (max r s) =
      ∫ s in (0 : ℝ)..R, s ^ (n - 1) * Frad s * fundamentalSolution n (max r s) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ R),
      ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hmem : s ∈ Ioc (0 : ℝ) R
    · rw [Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hpos : s ∈ Ioi (0 : ℝ)
      · have hgt : R < s := by
          simp only [mem_Ioc, not_and_or, not_le] at hmem
          exact hmem.resolve_left (not_not.mpr (mem_Ioi.mp hpos))
        rw [Set.indicator_of_mem hpos, hFrad_zero s (by linarith), mul_zero, zero_mul]
      · rw [Set.indicator_of_notMem hpos]
  rw [hIoi_eq]
  have hint1 : IntervalIntegrable
      (fun s ↦ s ^ (n - 1) * Frad s * fundamentalSolution n (max r s)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le]
    exact ((((continuous_pow (n - 1)).mul hFrad_cont).mul
        (continuous_const (y := fundamentalSolution n r))).intervalIntegrable 0 r
      ).1.congr_fun (fun s hs ↦ by simp [max_eq_left hs.2]) measurableSet_Ioc
  have hint2 : IntervalIntegrable
      (fun s ↦ s ^ (n - 1) * Frad s * fundamentalSolution n (max r s)) volume r R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrR.le]
    have hc : ContinuousOn (fun s ↦ s ^ (n - 1) * Frad s * fundamentalSolution n s) (uIcc r R) :=
      uIcc_of_le hrR.le ▸ (((continuous_pow (n - 1)).mul hFrad_cont).continuousOn).mul
        ((continuousOn_fundamentalSolution hn).mono fun s hs ↦ lt_of_lt_of_le hr0 hs.1)
    exact hc.intervalIntegrable.1.congr_fun (fun s hs ↦ by simp [max_eq_right hs.1.le])
      measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hr0.le] at hs; rw [max_eq_left hs.2]; ring)
  · exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
      rw [uIoc_of_le hrR.le] at hs; rw [max_eq_right hs.1.le])

private lemma integral_pow_mul_radial_scale {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {u : ℝ} (hu : u ≠ 0) :
    ∫ s in (0 : ℝ)..u, s ^ (n - 1) * f s = u ^ n * ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * f (u * τ) := by
  have hsub := intervalIntegral.integral_comp_mul_left (fun s ↦ s ^ (n - 1) * f s)
    (a := (0 : ℝ)) (b := 1) hu
  rw [mul_zero, mul_one, smul_eq_mul] at hsub
  have heq : ∫ τ in (0 : ℝ)..1, (u * τ) ^ (n - 1) * f (u * τ) =
      u ^ (n - 1) * ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * f (u * τ) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext τ; rw [mul_pow]; ring
  rw [heq] at hsub
  have hpow : u * u ^ (n - 1) = u ^ n := by
    cases n with | zero => omega | succ k => simp [pow_succ']
  have hmul := congrArg (u * ·) hsub
  rw [← mul_assoc u u⁻¹, mul_inv_cancel₀ hu, one_mul] at hmul
  rw [← hmul, ← mul_assoc, hpow]

private lemma integral_pow_mul_zero {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) :
    ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * f (0 * τ) = f 0 / (n : ℝ) := by
  simp_rw [zero_mul]
  rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (by omega), sub_zero,
    one_pow, Nat.cast_sub hn, Nat.cast_one]; ring

private lemma continuous_scaled_integral {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun r : ℝ ↦ ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * f (r * τ)) := by
  have hcont2 : Continuous (fun p : ℝ × ℝ ↦ p.2 ^ (n - 1) * f (p.1 * p.2)) :=
    (continuous_snd.pow (n - 1)).mul (hf.comp (continuous_fst.mul continuous_snd))
  rw [continuous_iff_continuousAt]
  intro r₀
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (r₀ - 1) (r₀ + 1) ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hcont2.continuousOn
  have ht : Tendsto (fun r ↦ ∫ τ in Ioc (0 : ℝ) 1, τ ^ (n - 1) * f (r * τ)) (𝓝 r₀)
      (𝓝 (∫ τ in Ioc (0 : ℝ) 1, τ ^ (n - 1) * f (r₀ * τ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      (Eventually.of_forall fun r ↦
        ((continuous_pow (n - 1)).mul (hf.comp (continuous_const.mul continuous_id))
          ).aestronglyMeasurable)
      ?_ (integrableOn_const (by simp))
      (Eventually.of_forall fun τ ↦
        tendsto_const_nhds.mul ((hf.tendsto (r₀ * τ)).comp (tendsto_id.mul tendsto_const_nhds)))
    filter_upwards [Icc_mem_nhds (sub_one_lt r₀) (lt_add_one r₀)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hM (r, τ) ⟨hr, hτ.1.le, hτ.2⟩
  rw [ContinuousAt]
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht

private lemma deriv_deformedGreenRadial_eq_scaled_integral {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain))
    (r : ℝ) :
    deriv (deformedGreenRadial n (kernelOfWeight n ν w)) r =
      -r * ∫ τ in (0 : ℝ)..1,
        τ ^ (n - 1) * kernelAutoConv n (kernelOfWeight n ν w) ((r * τ) • firstBasisVec n hn) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set ω := kernelOfWeight n ν w
  set Frad : ℝ → ℝ := fun s ↦ kernelAutoConv n ω (s • firstBasisVec n hn)
  have hFrad_cont : Continuous Frad :=
    (continuous_kernelAutoConv hn hν hw hw2).comp (continuous_id.smul continuous_const)
  have hFrad_even : ∀ s : ℝ, Frad (-s) = Frad s := fun s ↦
    kernelAutoConv_eq_of_norm_eq ω (by rw [norm_smul, norm_smul, norm_neg])
  have hpos : ∀ u : ℝ, 0 < u →
      deriv (deformedGreenRadial n ω) u =
        -u * ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Frad (u * τ) := fun u hu ↦ by
    set R : ℝ := max u 1 + 1
    have hR1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_right u 1]
    have huR : u < R := by dsimp only [R]; linarith [le_max_left u 1]
    have hev : deformedGreenRadial n ω =ᶠ[𝓝 u] fun t ↦
        sphereArea n *
          (fundamentalSolution n t * (∫ s in (0 : ℝ)..t, s ^ (n - 1) * Frad s) +
            ∫ s in t..R, s ^ (n - 1) * Frad s * fundamentalSolution n s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu, huR⟩] with t ⟨ht0, htR⟩
      exact deformedGreenRadial_eq_shell_split hn hν hw hw2 hR1 ht0 htR
    have hd1 : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ (n - 1) * Frad s)
        (u ^ (n - 1) * Frad u) u :=
      intervalIntegral.integral_hasDerivAt_right
        (((continuous_pow (n - 1)).mul hFrad_cont).intervalIntegrable 0 u)
        (((continuous_pow (n - 1)).mul hFrad_cont).stronglyMeasurableAtFilter volume (𝓝 u))
        (((continuous_pow (n - 1)).mul hFrad_cont).continuousAt)
    have hd2 : HasDerivAt (fun t ↦ ∫ s in t..R, s ^ (n - 1) * Frad s * fundamentalSolution n s)
        (-(u ^ (n - 1) * Frad u * fundamentalSolution n u)) u := by
      have hcont_Ioi : ContinuousOn (fun s ↦ s ^ (n - 1) * Frad s * fundamentalSolution n s)
          (Ioi 0) := (((continuous_pow (n - 1)).mul hFrad_cont).continuousOn).mul
        (continuousOn_fundamentalSolution hn)
      have hint_uR : IntervalIntegrable
          (fun s ↦ s ^ (n - 1) * Frad s * fundamentalSolution n s) volume u R :=
        (hcont_Ioi.mono fun s hs ↦ by
          rw [uIcc_of_le huR.le] at hs; exact lt_of_lt_of_le hu hs.1).intervalIntegrable
      have hsymm := (intervalIntegral.integral_hasDerivAt_right hint_uR.symm
        (hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi u hu)
        (hcont_Ioi.continuousAt (isOpen_Ioi.mem_nhds hu))).neg
      exact hsymm.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.neg_apply]; exact intervalIntegral.integral_symm R t)
    rw [((((hasDerivAt_fundamentalSolution hn hu).mul hd1).add hd2).const_mul (sphereArea n)
        |>.congr_of_eventuallyEq hev).deriv]
    have hcancel : sphereArea n *
        (-(u ^ (1 - (n : ℝ)) / sphereArea n) * (∫ s in (0 : ℝ)..u, s ^ (n - 1) * Frad s) +
          fundamentalSolution n u * (u ^ (n - 1) * Frad u) +
          -(u ^ (n - 1) * Frad u * fundamentalSolution n u)) =
        -(u ^ (1 - (n : ℝ))) * (∫ s in (0 : ℝ)..u, s ^ (n - 1) * Frad s) := by
      field_simp [sphereArea_ne_zero n]; ring
    rw [hcancel, integral_pow_mul_radial_scale hn Frad hu.ne', ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast u n, neg_mul, ← Real.rpow_add hu,
      show 1 - (n : ℝ) + (n : ℝ) = 1 by ring, Real.rpow_one]
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hpos_neg : 0 < -r := neg_pos.mpr hr_neg
    have hd_neg : HasDerivAt (deformedGreenRadial n ω)
        (-deriv (deformedGreenRadial n ω) (-r)) r := by
      have hcomp := (differentiableAt_deformedGreenRadial hn hν hw hpos_neg.le).hasDerivAt.comp
        r (hasDerivAt_neg r)
      simpa [mul_neg_one] using hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦
          (deformedGreenRadial_even hn (hnu_of_deriv_cond hν) hw_int hw_nn t).symm)
    rw [hd_neg.deriv, hpos (-r) hpos_neg]
    simp_rw [show ∀ τ : ℝ, Frad (-r * τ) = Frad (r * τ) from fun τ ↦ by rw [neg_mul, hFrad_even]]
    ring
  · rw [deriv_deformedGreenRadial_zero hn hν hw]; simp
  · exact hpos r hr_pos

private lemma hasDerivAt_deriv_deformedGreenRadial_pos {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (deriv (deformedGreenRadial n (kernelOfWeight n ν w)))
      (((n : ℝ) - 1) *
          (∫ τ in (0 : ℝ)..1, τ ^ (n - 1) *
            kernelAutoConv n (kernelOfWeight n ν w) ((r * τ) • firstBasisVec n hn)) -
        kernelAutoConv n (kernelOfWeight n ν w) (r • firstBasisVec n hn)) r := by
  set ω := kernelOfWeight n ν w
  set Frad : ℝ → ℝ := fun s ↦ kernelAutoConv n ω (s • firstBasisVec n hn)
  have hFrad_cont : Continuous Frad :=
    (continuous_kernelAutoConv hn hν hw hw2).comp (continuous_id.smul continuous_const)
  have hev : deriv (deformedGreenRadial n ω) =ᶠ[𝓝 r]
      fun t ↦ -(t ^ (1 - (n : ℝ))) * ∫ s in (0 : ℝ)..t, s ^ (n - 1) * Frad s := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t (ht : 0 < t)
    rw [deriv_deformedGreenRadial_eq_scaled_integral hn hν hw hw2 t,
      integral_pow_mul_radial_scale hn Frad ht.ne', ← mul_assoc]
    congr 1
    rw [neg_mul, ← Real.rpow_natCast t n, ← Real.rpow_add ht,
      show 1 - (n : ℝ) + (n : ℝ) = 1 by ring, Real.rpow_one]
  have hd_pow : HasDerivAt (fun t : ℝ ↦ -(t ^ (1 - (n : ℝ))))
      (-((1 - (n : ℝ)) * r ^ (1 - (n : ℝ) - 1))) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).neg
  have hd_int : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, s ^ (n - 1) * Frad s)
      (r ^ (n - 1) * Frad r) r :=
    intervalIntegral.integral_hasDerivAt_right
      (((continuous_pow (n - 1)).mul hFrad_cont).intervalIntegrable 0 r)
      (((continuous_pow (n - 1)).mul hFrad_cont).stronglyMeasurableAtFilter volume (𝓝 r))
      (((continuous_pow (n - 1)).mul hFrad_cont).continuousAt)
  convert (hd_pow.mul hd_int).congr_of_eventuallyEq hev using 1
  rw [integral_pow_mul_radial_scale hn Frad hr.ne']
  have h1 : r ^ (1 - (n : ℝ) - 1) * r ^ n = 1 := by
    rw [← Real.rpow_natCast r n, ← Real.rpow_add hr,
      show 1 - (n : ℝ) - 1 + (n : ℝ) = 0 by ring, Real.rpow_zero]
  have h2 : r ^ (1 - (n : ℝ)) * r ^ (n - 1) = 1 := by
    rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hr, Nat.cast_sub hn, Nat.cast_one,
      show 1 - (n : ℝ) + ((n : ℝ) - 1) = 0 by ring, Real.rpow_zero]
  linear_combination
    (1 - (n : ℝ)) * (∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Frad (r * τ)) * h1 + Frad r * h2

/-- **Theorem 2, Point 4 (`C²` regularity of radial profile)**: when `w ∈ L²(0, 1/2)` and
`ν ≥ 1/2` (for `n ≥ 2`) or `ν ≥ 0` (for `n = 1`), `deformedGreenRadial n ω` is `C²` on `ℝ`. -/
theorem contDiff_deformedGreenRadial_two {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    ContDiff ℝ 2 (deformedGreenRadial n (kernelOfWeight n ν w)) := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set ω := kernelOfWeight n ν w; set G := deformedGreenRadial n ω
  set Frad : ℝ → ℝ := fun s ↦ kernelAutoConv n ω (s • firstBasisVec n hn)
  have hFrad_cont : Continuous Frad :=
    (continuous_kernelAutoConv hn hν hw hw2).comp (continuous_id.smul continuous_const)
  have hFrad_even : ∀ s : ℝ, Frad (-s) = Frad s := fun s ↦
    kernelAutoConv_eq_of_norm_eq ω (by rw [norm_smul, norm_smul, norm_neg])
  have hG_diff : Differentiable ℝ G := fun r ↦ by
    rcases le_or_gt 0 r with hr | hr
    · exact differentiableAt_deformedGreenRadial hn hν hw hr
    · exact ((differentiableAt_deformedGreenRadial hn hν hw (neg_nonneg.mpr hr.le)).comp
        r differentiableAt_id.neg).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
          (deformedGreenRadial_even hn (hnu_of_deriv_cond hν) hw_int hw_nn t).symm)
  set I : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Frad (r * τ)
  have hI_cont : Continuous I := continuous_scaled_integral hFrad_cont
  have hG'_eq : ∀ r : ℝ, deriv G r = -r * I r :=
    deriv_deformedGreenRadial_eq_scaled_integral hn hν hw hw2
  set ψ : ℝ → ℝ := fun r ↦ ((n : ℝ) - 1) * I r - Frad r
  have hG''_all : ∀ r : ℝ, HasDerivAt (deriv G) (ψ r) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · have hI_ev : ∀ t : ℝ, I (-t) = I t := fun t ↦ by
        dsimp only [I]; congr 1; ext τ; rw [neg_mul, hFrad_even]
      have hG'_odd : ∀ t : ℝ, deriv G (-t) = -deriv G t := fun t ↦ by
        rw [hG'_eq (-t), hG'_eq t, hI_ev t]; ring
      have hcomp := ((hasDerivAt_deriv_deformedGreenRadial_pos hn hν hw hw2
        (neg_pos.mpr hr_neg)).comp r (hasDerivAt_neg r)).neg
      rw [mul_neg_one, neg_neg] at hcomp
      change HasDerivAt (-deriv G ∘ Neg.neg) (ψ (-r)) r at hcomp
      rw [show ψ (-r) = ψ r by dsimp only [ψ]; rw [hI_ev r, hFrad_even]] at hcomp
      exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        dsimp only [Pi.neg_apply, Function.comp_apply]; rw [hG'_odd, neg_neg])
    · rw [hasDerivAt_iff_tendsto_slope_zero, show ψ 0 = -I 0 by
        dsimp only [ψ]; rw [show I 0 = Frad 0 / (n : ℝ) from integral_pow_mul_zero hn Frad]
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        field_simp [hn0]; ring]
      refine ((hI_cont.tendsto 0).neg.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [zero_add, hG'_eq h, hG'_eq 0, neg_zero, zero_mul, sub_zero, smul_eq_mul]
      field_simp [hh]
    · exact hasDerivAt_deriv_deformedGreenRadial_pos hn hν hw hw2 hr_pos
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hG_diff, by simp, ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hG''_all r).differentiableAt, ?_⟩
  rw [show deriv (deriv G) = ψ from funext fun r ↦ (hG''_all r).deriv]
  exact (continuous_const.mul hI_cont).sub hFrad_cont

/-- **Theorem 2, Point 4 (Eq. (36))**: for `w ∈ L²(0, 1/2)` and `ν ≥ 1/2` (for `n ≥ 2`)
or `ν ≥ 0` (for `n = 1`), `A_n(x) G_{n, ω}(x) = ∫_{ℝⁿ} ω(‖x - y‖) ω(‖y‖) dy` for every `x ∈ ℝⁿ`.
-/
theorem negLaplacian_deformedGreen_eq_autoConv {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain))
    (x : EuclideanSpace ℝ (Fin n)) :
    negLaplacian (deformedGreen n (kernelOfWeight n ν w)) x =
      kernelAutoConv n (kernelOfWeight n ν w) x := by
  obtain ⟨hw_int, hw_nn, _⟩ := isNormalizedRadialWeight_iff.mp hw
  set ω := kernelOfWeight n ν w; set G := deformedGreenRadial n ω
  set Frad : ℝ → ℝ := fun s ↦ kernelAutoConv n ω (s • firstBasisVec n hn)
  have hG_eq : deformedGreen n ω = fun y ↦ G ‖y‖ :=
    funext fun y ↦ deformedGreen_eq_radial hn (hnu_of_deriv_cond hν) hw_int hw_nn y
  have hF_rad : kernelAutoConv n ω x = Frad ‖x‖ := kernelAutoConv_eq_of_norm_eq ω
    (by rw [norm_smul, norm_firstBasisVec, mul_one, Real.norm_of_nonneg (norm_nonneg x)])
  set I : ℝ → ℝ := fun r ↦ ∫ τ in (0 : ℝ)..1, τ ^ (n - 1) * Frad (r * τ)
  have hI_cont : Continuous I := continuous_scaled_integral
    ((continuous_kernelAutoConv hn hν hw hw2).comp (continuous_id.smul continuous_const))
  have hG'_eq : ∀ r : ℝ, deriv G r = -r * I r :=
    deriv_deformedGreenRadial_eq_scaled_integral hn hν hw hw2
  rw [negLaplacian_def, hG_eq]
  by_cases hx : x = 0
  · subst hx
    have hfderiv_all : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ G ‖y‖) =
        fun y ↦ (-I ‖y‖) • (innerSL ℝ y) := by
      ext1 y
      by_cases hy : y = 0
      · subst hy
        have hhd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ G ‖z‖)
            (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) 0 := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero]
          have hd0 : HasDerivAt G 0 0 := by
            convert (differentiableAt_deformedGreenRadial hn hν hw le_rfl).hasDerivAt
            exact (deriv_deformedGreenRadial_zero hn hν hw).symm
          have hnt : Tendsto (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) (𝓝 0) (𝓝 0) := by
            simpa using continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin n))
          simpa [Asymptotics.isLittleO_iff] using (hasDerivAt_iff_isLittleO.mp hd0).comp_tendsto hnt
        simp [hhd0.fderiv]
      · have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ G ‖z‖)
            ((deriv G ‖y‖) • (‖y‖⁻¹ • innerSL ℝ y)) y :=
          (differentiableAt_deformedGreenRadial hn hν hw (norm_nonneg y)
            ).hasDerivAt.comp_hasFDerivAt y (TauCeti.hasFDerivAt_norm_of_ne hy)
        rw [hcomp.fderiv, hG'_eq ‖y‖, smul_smul]; congr 1; field_simp [norm_ne_zero_iff.mpr hy]
    have hsecond : HasFDerivAt (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ G ‖y‖))
        ((-I 0) • (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 0 := by
      rw [hfderiv_all, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
        (hI_cont.comp (continuous_norm (E := EuclideanSpace ℝ (Fin n)))).continuousAt c hc
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with y hy
      have hdist : |(-I ‖y‖) - (-I 0)| < c := by
        have h1 : |I ‖y‖ - I 0| < c := by
          simpa [Real.dist_eq, norm_zero] using hball (Metric.mem_ball.mp hy)
        rwa [show (-I ‖y‖) - (-I 0) = -(I ‖y‖ - I 0) by ring, abs_neg]
      simp only [zero_add, map_zero, smul_zero, sub_zero, FunLike.coe_smul, Pi.smul_apply]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hle_in : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) y‖ ≤ ‖y‖ := by simp
      nlinarith [norm_nonneg y, abs_nonneg ((-I ‖y‖) - (-I 0))]
    rw [TauCeti.laplacian_eq_traceL, hsecond.fderiv, map_smul, TauCeti.traceL_apply]
    have hsum : ∑ i, (innerSL ℝ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i) = (n : ℝ) := by
      simp [innerSL_apply_apply,
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))).orthonormal.norm_eq_one]
    rw [hsum, smul_eq_mul, show I 0 = Frad 0 / (n : ℝ) from integral_pow_mul_zero hn Frad,
      hF_rad, norm_zero]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp [hn0]
  · have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlap := ((contDiff_deformedGreenRadial_two hn hν hw hw2).contDiffAt (x := ‖x‖)
      ).laplacian_comp_norm hx
    rw [finrank_euclideanSpace_fin,
      (hasDerivAt_deriv_deformedGreenRadial_pos hn hν hw hw2 hr_pos).deriv, hG'_eq ‖x‖] at hlap
    rw [hlap, hF_rad]; field_simp [hr_pos.ne']; ring

/-- **Theorem 2, Point 4 (continuity of `A_n G_{n, ω}`)**: `negLaplacian (deformedGreen n ω)` is
continuous on `ℝⁿ`. -/
theorem continuous_negLaplacian_deformedGreen {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    Continuous (negLaplacian (deformedGreen n (kernelOfWeight n ν w))) := by
  rw [show negLaplacian (deformedGreen n (kernelOfWeight n ν w)) =
      kernelAutoConv n (kernelOfWeight n ν w) from
    funext (negLaplacian_deformedGreen_eq_autoConv hn hν hw hw2)]
  exact continuous_kernelAutoConv hn hν hw hw2

/-- **Theorem 2, Point 4 (repaired Eq. (20) at `x = 0`)**:
`A_n G_{n, ω}(0) = S_{n - 1} ∫_0^{1/2} (s^{ν - (1 - δ_{1n}) / 2} w(s))^2 ds`. -/
theorem negLaplacian_deformedGreen_zero {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain)) :
    negLaplacian (deformedGreen n (kernelOfWeight n ν w)) 0 =
      sphereArea n * ∫ s in radialDomain,
        (s ^ (ν - (1 - kroneckerOne n) / 2) * w s) ^ 2 := by
  rw [negLaplacian_deformedGreen_eq_autoConv hn hν hw hw2 0]
  exact kernelAutoConv_zero hn hν hw2

/-- **Theorem 2, Point 4 (Eq. (20) for `‖x‖ ≥ 1`)**: for `‖x‖ ≥ 1`,
`A_n G_{n, ω}(x) = 0`. -/
theorem negLaplacian_deformedGreen_of_one_le {n : ℕ} (hn : 1 ≤ n) {ν : ℝ}
    (hν : (2 ≤ n ∧ 1 / 2 ≤ ν) ∨ (n = 1 ∧ 0 ≤ ν)) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) (hw2 : MemLp w 2 (volume.restrict radialDomain))
    {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    negLaplacian (deformedGreen n (kernelOfWeight n ν w)) x = 0 := by
  rw [negLaplacian_deformedGreen_eq_autoConv hn hν hw hw2 x]
  exact kernelAutoConv_eq_zero_of_one_le hx

/-! ### Part 3: Corollary 1 (Eq. (21)) -/

private lemma ae_comp_norm_of_ae_eq {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ f ‖y‖) =ᵐ[volume]
      fun y : EuclideanSpace ℝ (Fin n) ↦ g ‖y‖ := by
  let _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨S, hsub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hpre_null : (volume : Measure (EuclideanSpace ℝ (Fin n))) {y | ‖y‖ ∈ S} = 0 := by
    have hmeas_pre : MeasurableSet {y : EuclideanSpace ℝ (Fin n) | ‖y‖ ∈ S} :=
      hS_meas.preimage continuous_norm.measurable
    rw [← lintegral_indicator_one hmeas_pre,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
        (f := ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ ∈ S}).indicator 1)
        (measurable_const.indicator hmeas_pre)]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun v ↦ ?_)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hS_null),
      ae_restrict_mem measurableSet_Ioi] with s hs hs0
    have h0 : ({y : EuclideanSpace ℝ (Fin n) | ‖y‖ ∈ S}).indicator
        (1 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (s • (v : EuclideanSpace ℝ (Fin n))) = 0 :=
      Set.indicator_of_notMem (by
        change ‖s • (v : EuclideanSpace ℝ (Fin n))‖ ∉ S
        rw [norm_smul, norm_eq_of_mem_sphere v, mul_one, Real.norm_of_nonneg (mem_Ioi.mp hs0).le]
        exact hs) _
    rw [h0, mul_zero]; rfl
  rw [Filter.EventuallyEq, ae_iff]
  exact measure_mono_null (fun y hy ↦ hsub hy) hpre_null

/-- Exponent-shift reduction for Corollary 1: if `w ∈ L_{1,+}(0, 1/2)` vanishes
a.e. on `(0, ε)`, then shifting `ν` to `ν' = max ν 1` with `w'(t) = 1_{t ≥ ε} t^{ν - ν'} w(t)`
produces a normalized radial weight with a.e.-equal kernel `ω` and identical `G_{n, ω}` and
`G_{n, ω}(r)`. -/
theorem isNormalizedRadialWeight_shift_of_vanish_near_zero {n : ℕ} (hn : 1 ≤ n) (ν : ℝ)
    {w : ℝ → ℝ} (hw : IsNormalizedRadialWeight n ν w) {ε : ℝ} (hε0 : 0 < ε)
    (hsupp : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), w t = 0) :
    let ν' : ℝ := max ν 1
    let w' : ℝ → ℝ := fun t ↦ if ε ≤ t then t ^ (ν - ν') * w t else 0
    IsNormalizedRadialWeight n ν' w' ∧
      kernelOfWeight n ν w =ᵐ[volume] kernelOfWeight n ν' w' ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        deformedGreen n (kernelOfWeight n ν w) x =
          deformedGreen n (kernelOfWeight n ν' w') x) ∧
      (∀ r : ℝ,
        deformedGreenRadial n (kernelOfWeight n ν w) r =
          deformedGreenRadial n (kernelOfWeight n ν' w') r) := by
  obtain ⟨hw_int, hw_nn, hnorm⟩ := isNormalizedRadialWeight_iff.mp hw
  dsimp only
  set ν' : ℝ := max ν 1
  set w' : ℝ → ℝ := fun t ↦ if ε ≤ t then t ^ (ν - ν') * w t else 0
  have hdiff_le : ν - ν' ≤ 0 := sub_nonpos.mpr (le_max_left ν 1)
  have hw'_int : IntegrableOn w' radialDomain volume := by
    have hmeas : AEStronglyMeasurable w' (volume.restrict radialDomain) := by
      have hm1 : Measurable (fun t : ℝ ↦ if ε ≤ t then t ^ (ν - ν') else 0) :=
        Measurable.ite measurableSet_Ici (measurable_id.pow_const _) measurable_const
      refine (hm1.aestronglyMeasurable.mul hw_int.aestronglyMeasurable).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply, w']; split_ifs <;> ring)
    refine (hw_int.norm.const_mul (ε ^ (ν - ν'))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_radialDomain] with t ht
    dsimp only [w']; split_ifs with hle
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (mem_radialDomain.mp ht).1.le _)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hε0 hle hdiff_le) (abs_nonneg _)
    · rw [norm_zero]; exact mul_nonneg (Real.rpow_nonneg hε0.le _) (norm_nonneg _)
  have hw'_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ w' t := by
    filter_upwards [ae_restrict_mem measurableSet_radialDomain, hw_nn] with t ht hwt
    dsimp only [w']; split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (mem_radialDomain.mp ht).1.le _) hwt
    · exact le_rfl
  have hker_ae : kernelOfWeight n ν w =ᵐ[volume] kernelOfWeight n ν' w' := by
    have hnull : volume {t : ℝ | t ∈ Ioo 0 ε ∧ w t ≠ 0} = 0 := by
      have h1 := ae_iff.mp hsupp; rw [Measure.restrict_apply' measurableSet_Ioo] at h1
      rwa [Set.inter_comm] at h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
    by_cases hmem : t ∈ radialDomain
    · obtain ⟨ht0, _⟩ := mem_radialDomain.mp hmem
      rw [kernelOfWeight_of_mem hmem, kernelOfWeight_of_mem hmem]
      dsimp only [w']
      by_cases hle : ε ≤ t
      · simp only [hle, ↓reduceIte]; rw [← mul_assoc, ← Real.rpow_add ht0]; congr 2; ring
      · simp only [hle, ↓reduceIte, mul_zero]
        have hwt0 : w t = 0 := by by_contra hne; exact ht ⟨⟨ht0, lt_of_not_ge hle⟩, hne⟩
        rw [hwt0, mul_zero]
    · rw [kernelOfWeight_of_notMem hmem, kernelOfWeight_of_notMem hmem]
  have hnorm' : sphereArea n *
      ∫ t in radialDomain, t ^ (n - 1) * kernelOfWeight n ν' w' t = 1 := by
    rw [← hnorm]; congr 1
    exact (integral_congr_ae ((ae_restrict_of_ae hker_ae).mono fun t ht ↦ by rw [ht])).symm
  have hG_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      deformedGreen n (kernelOfWeight n ν w) x =
        deformedGreen n (kernelOfWeight n ν' w') x := fun x ↦ by
    have hae_n := ae_comp_norm_of_ae_eq hn hker_ae
    rw [deformedGreen_def, deformedGreen_def]
    refine integral_congr_ae (hae_n.mono fun y hy ↦ integral_congr_ae (hae_n.mono fun z hz ↦ ?_))
    dsimp only at hy hz ⊢; rw [hy, hz]
  refine ⟨isNormalizedRadialWeight_iff.mpr ⟨hw'_int, hw'_nn, hnorm'⟩, hker_ae, hG_eq, fun r ↦ ?_⟩
  rw [deformedGreenRadial_def hn, deformedGreenRadial_def hn, hG_eq]

/-- **Corollary 1 (Theorem 2 Points 1–3 for arbitrary `ν ∈ ℝ`)**:
if `w ∈ L_{1,+}(0, 1/2)` vanishes a.e. on `(0, ε)` for some `ε > 0`, then Points 1–3 of
Theorem 2 hold for every `ν ∈ ℝ`. -/
theorem cor_1_theorem_2_points_1_to_3 {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {ε : ℝ} (hε0 : 0 < ε)
    (hsupp : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), w t = 0) :
    let ω := kernelOfWeight n ν w
    ContinuousOn (deformedGreenRadial n ω) (Ici 0) ∧
      AntitoneOn (deformedGreenRadial n ω) (Ici 0) ∧
      deformedGreenRadial n ω 0 = greenZeroVal1 n ω ∧
      deformedGreenRadial n ω 0 = greenZeroVal2 n ω ∧
      ContinuousOn (deriv (deformedGreenRadial n ω)) (Ici 0) ∧
      deriv (deformedGreenRadial n ω) 0 = 0 ∧
      (∀ r, 1 ≤ r → deriv (deformedGreenRadial n ω) r = -(r ^ (1 - (n : ℝ)) / sphereArea n)) ∧
      (3 ≤ n → ∀ r, 0 ≤ r → 0 < deformedGreenRadial n ω r) := by
  obtain ⟨hw', hker_ae, _, hrad_eq⟩ :=
    isNormalizedRadialWeight_shift_of_vanish_near_zero hn ν hw hε0 hsupp
  set ν' : ℝ := max ν 1
  set w' : ℝ → ℝ := fun t ↦ if ε ≤ t then t ^ (ν - ν') * w t else 0
  have hν'_pos : 0 < ν' := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  have hν'_cond : (2 ≤ n ∧ 1 / 2 ≤ ν') ∨ (n = 1 ∧ 0 ≤ ν') := by
    by_cases hn1 : n = 1
    · exact Or.inr ⟨hn1, hν'_pos.le⟩
    · exact Or.inl ⟨by omega, le_trans (by norm_num) (le_max_right ν 1)⟩
  have hinner_eq : ∀ s : ℝ,
      ∫ t in (0 : ℝ)..s, t ^ (n - 1) * kernelOfWeight n ν w t =
        ∫ t in (0 : ℝ)..s, t ^ (n - 1) * kernelOfWeight n ν' w' t := fun s ↦
    intervalIntegral.integral_congr_ae (hker_ae.mono fun t ht _ ↦ by rw [ht])
  have hI1_eq : greenZeroVal1 n (kernelOfWeight n ν w) =
      greenZeroVal1 n (kernelOfWeight n ν' w') := by
    rw [greenZeroVal1_def, greenZeroVal1_def]; congr 1
    exact intervalIntegral.integral_congr_ae (hker_ae.mono fun s hs _ ↦ by rw [hs, hinner_eq s])
  have hI2_eq : greenZeroVal2 n (kernelOfWeight n ν w) =
      greenZeroVal2 n (kernelOfWeight n ν' w') := by
    rw [greenZeroVal2_def, greenZeroVal2_def]; congr 2
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [hinner_eq s]
  dsimp only
  rw [funext hrad_eq, hI1_eq, hI2_eq]
  exact ⟨continuousOn_deformedGreenRadial hn (Or.inl hν'_pos) hw',
    antitoneOn_deformedGreenRadial hn (Or.inl hν'_pos) hw',
    deformedGreenRadial_zero_eq_greenZeroVal1 hn (Or.inl hν'_pos) hw',
    deformedGreenRadial_zero_eq_greenZeroVal2 hn (Or.inl hν'_pos) hw',
    continuousOn_deriv_deformedGreenRadial hn hν'_cond hw',
    deriv_deformedGreenRadial_zero hn hν'_cond hw',
    fun r hr ↦ deriv_deformedGreenRadial_of_one_le hn hν'_cond hw' hr,
    fun hn3 r hr ↦ deformedGreenRadial_pos hn3 hν'_pos.le hw' hr⟩

/-- **Corollary 1 (origin estimate Eq. (21))**: if `w ∈ L_{1,+}(0, 1/2)` vanishes a.e.
on `(0, ε)` for some `0 < ε < 1/2`, then `G_n(1/2) ≤ G_{n, ω}(0) ≤ G_n(ε)` for all `ν ∈ ℝ`. -/
theorem cor_1_origin_bounds {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) {w : ℝ → ℝ}
    (hw : IsNormalizedRadialWeight n ν w) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hsupp : ∀ᵐ t ∂volume.restrict (Ioo 0 ε), w t = 0) :
    fundamentalSolution n (1 / 2) ≤ deformedGreenRadial n (kernelOfWeight n ν w) 0 ∧
      deformedGreenRadial n (kernelOfWeight n ν w) 0 ≤ fundamentalSolution n ε := by
  obtain ⟨hw', _, _, hrad_eq⟩ :=
    isNormalizedRadialWeight_shift_of_vanish_near_zero hn ν hw hε0 hsupp
  set ν' : ℝ := max ν 1
  set w' : ℝ → ℝ := fun t ↦ if ε ≤ t then t ^ (ν - ν') * w t else 0
  have hν'_pos : 0 < ν' := lt_of_lt_of_le zero_lt_one (le_max_right ν 1)
  obtain ⟨hw'_int, hw'_nn, hnorm'⟩ := isNormalizedRadialWeight_iff.mp hw'
  set ω' := kernelOfWeight n ν' w'
  refine ⟨hrad_eq 0 ▸ fundamentalSolution_half_le_deformedGreenRadial_zero hn (Or.inl hν'_pos) hw',
    ?_⟩
  rw [hrad_eq 0, deformedGreenRadial_zero_eq_greenZeroVal2 hn (Or.inl hν'_pos) hw',
    greenZeroVal2_def]
  have hρ_int := integrableOn_pow_mul_kernelOfWeight hn hν'_pos.le hw'_int hw'_nn
  have hρ_nn : ∀ᵐ t ∂volume.restrict radialDomain, 0 ≤ t ^ (n - 1) * ω' t := by
    filter_upwards [ae_restrict_mem measurableSet_radialDomain, hw'_nn] with t ht hwt
    exact (pow_mul_kernelOfWeight_bound hn (ν := ν') hν'_pos.le ht hwt).1
  have hvanish : ∀ s ∈ Ioc (0 : ℝ) ε, ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t = 0 := fun s hs ↦ by
    rw [intervalIntegral.integral_of_le hs.1.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hmem : t ∈ radialDomain :=
      mem_radialDomain.mpr ⟨ht.1, lt_trans (lt_of_lt_of_le ht.2 hs.2) hε1⟩
    simp only [ω', kernelOfWeight_of_mem hmem, w', not_le_of_gt (lt_of_lt_of_le ht.2 hs.2),
      ↓reduceIte, mul_zero]
  have hcont_pow : ContinuousOn (fun s : ℝ ↦ s ^ (1 - (n : ℝ))) (Icc ε (1 / 2)) := fun s hs ↦
    (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le hε0 hs.1).ne')).continuousWithinAt
  have hint_hi : IntervalIntegrable
      (fun s ↦ s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t) ^ 2)
      volume ε (1 / 2) := by
    have hint_Icc : IntervalIntegrable (fun t ↦ t ^ (n - 1) * ω' t) volume 0 (1 / 2) := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num), ← radialDomain_eq_Ioo]
    have hcont_int : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t)
        (Icc ε (1 / 2)) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_Icc left_mem_uIcc).mono
        fun s hs ↦ (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm ▸
          ⟨le_trans hε0.le hs.1, hs.2⟩
    exact (uIcc_of_le hε1.le ▸ hcont_pow.mul (hcont_int.pow 2)).intervalIntegrable
  have hlow0 : ∀ s ∈ Ioc (0 : ℝ) ε,
      s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t) ^ 2 = 0 := fun s hs ↦ by
    rw [hvanish s hs, zero_pow (by decide), mul_zero]
  have hint_low : IntervalIntegrable
      (fun s ↦ s ^ (1 - (n : ℝ)) * (∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t) ^ 2) volume 0 ε := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε0.le]
    exact (integrableOn_const (C := (0 : ℝ)) (hs := by simp)).congr_fun
      (fun s hs ↦ (hlow0 s hs).symm) measurableSet_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_low hint_hi,
    intervalIntegral.integral_of_le hε0.le, setIntegral_eq_zero_of_forall_eq_zero hlow0, zero_add]
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ s ^ (1 - (n : ℝ)) * (sphereArea n)⁻¹ ^ 2)
      volume ε (1 / 2) :=
    ((uIcc_of_le hε1.le ▸ hcont_pow).mul continuousOn_const).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hε1.le hint_hi hint_rhs fun s hs ↦ by
    have hsub : Ioo 0 s ⊆ radialDomain := fun t ht ↦
      mem_radialDomain.mpr ⟨ht.1, lt_of_lt_of_le ht.2 hs.2⟩
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t := by
      rw [intervalIntegral.integral_of_le (le_trans hε0.le hs.1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hsub hρ_nn)
    have hle : ∫ t in (0 : ℝ)..s, t ^ (n - 1) * ω' t ≤ (sphereArea n)⁻¹ := by
      rw [intervalIntegral.integral_of_le (le_trans hε0.le hs.1),
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have htot := eq_inv_of_mul_eq_one_right hnorm'
      linarith [setIntegral_mono_set hρ_int hρ_nn hsub.eventuallySubset]
    exact mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [inv_nonneg.mpr (sphereArea_pos n).le]) hle)
      (Real.rpow_nonneg (le_trans hε0.le hs.1) _)
  have hmul := mul_le_mul_of_nonneg_left hmono (sphereArea_pos n).le
  rw [intervalIntegral.integral_mul_const] at hmul
  rw [show sphereArea n * ((∫ s in ε..(1 / 2), s ^ (1 - (n : ℝ))) * (sphereArea n)⁻¹ ^ 2) =
      (sphereArea n)⁻¹ * ∫ s in ε..(1 / 2), s ^ (1 - (n : ℝ)) by
        field_simp [sphereArea_ne_zero n],
    ← fundamentalSolution_sub_eq_integral hn hε0 hε1.le] at hmul
  linarith

end Papers.arxiv_2603_28235
