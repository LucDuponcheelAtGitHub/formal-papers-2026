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

import PaperLib.Analysis.Contour.SemicircularResidue
import TauCeti.Analysis.Contour.JordanLemma
import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Paley--Wiener Bromwich Inversion and Exponential Pole Contour Helpers

Contour-shift lemma from $\mathrm{Re}\,s = 1$ to $\mathrm{Re}\,s = 0$ for one-sided Laplace
transforms of bounded continuous functions (`tendsto_verticalSegment_zero_of_oneSidedLaplace`),
together with the explicit $(s + 1)^{-1}$ residue evaluation via Jordan's lemma for Section 4.2
of `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.tendsto_verticalSegment_zero_of_oneSidedLaplace`:
  Fourier inversion shifted from $\mathrm{Re}\,s = 1$ to $\mathrm{Re}\,s = 0$.
* `Papers.arxiv_2601_15259.oneSidedLaplace_cexp_neg`,
  `Papers.arxiv_2601_15259.tendsto_verticalSegment_cexp_neg_div_add_one`:
  one-sided Laplace transform and semicircular Bromwich evaluation of $A e^{-t}$.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 4.2
  (`\label{Laplace1}`, lines 423--443).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped FourierTransform Interval

namespace Papers.arxiv_2601_15259

private lemma tendsto_horiz_rect_zero {L : ℂ → ℂ} {C t : ℝ} (ht : 0 ≤ t)
    {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hL_decay : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖L s‖ ≤ C * (1 + s.im ^ 2)⁻¹) :
    Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ x in (0 : ℝ)..1,
        Complex.exp (((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I) * (t : ℂ)) *
          L ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have h0 : Tendsto (fun S : ℝ ↦ (2 * Real.pi)⁻¹ * (Real.exp t * (C * (1 + S ^ 2)⁻¹)))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun S : ℝ ↦ 1 + S ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun S ↦ le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using ((tendsto_inv_atTop_zero.comp hsq).const_mul C).const_mul
      (Real.exp t) |>.const_mul (2 * Real.pi)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards with S
  have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [norm_mul, norm_inv, h2pi]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hbd : ∀ x ∈ Ι (0 : ℝ) 1,
      ‖Complex.exp (((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I) * (t : ℂ)) *
        L ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I)‖ ≤
      Real.exp t * (C * (1 + S ^ 2)⁻¹) := fun x hx ↦ by
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul, Complex.norm_exp]
    have hre : (((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I) * (t : ℂ)).re = x * t := by simp
    have hexp : Real.exp (x * t) ≤ Real.exp t := Real.exp_le_exp.mpr (by nlinarith [hx.2])
    have hre_z : ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I).re = x := by simp
    have hL_bd := hL_decay ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I)
      (by rw [hre_z]; exact hx.1.le) (by rw [hre_z]; exact hx.2)
    have him : ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I).im ^ 2 = S ^ 2 := by
      rw [show ((x : ℂ) + (σ : ℂ) * (S : ℂ) * Complex.I).im = σ * S by simp,
        mul_pow, hσ, one_mul]
    rw [hre]; rw [him] at hL_bd
    exact mul_le_mul hexp hL_bd (norm_nonneg _) (Real.exp_pos _).le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Vertical-line Bromwich inversion on $\mathrm{Re}\,s = 0$ by Fourier inversion at
$\mathrm{Re}\,s = 1$ and Cauchy rectangle shifting. -/
theorem tendsto_verticalSegment_zero_of_oneSidedLaplace {h : ℝ → ℂ} {L : ℂ → ℂ}
    (h_cont : ContinuousOn h (Ioi 0)) (h_bd : ∃ M : ℝ, ∀ t : ℝ, 0 < t → ‖h t‖ ≤ M)
    (hL_diff : DifferentiableOn ℂ L {s : ℂ | 0 ≤ s.re})
    (hL_eq : ∀ s : ℂ, 0 < s.re → L s = PaleyWiener.oneSidedLaplace h s)
    (hL_decay : ∃ C : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖L s‖ ≤ C * (1 + s.im ^ 2)⁻¹)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        L ((y : ℂ) * Complex.I) * Complex.I) atTop (𝓝 (h t)) := by
  obtain ⟨M₀, hM₀⟩ := h_bd
  obtain ⟨C₀, hC₀⟩ := hL_decay
  let M : ℝ := max M₀ 0
  let C : ℝ := max C₀ 0
  let f : ℝ → ℂ := Set.indicator (Ioi 0) (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * h u)
  have hf_int : Integrable f := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul M).mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (h_cont.aestronglyMeasurable measurableSet_Ioi)
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm M]
      simpa using mul_le_mul_of_nonneg_left ((hM₀ u hu).trans (le_max_left _ _))
        (Real.exp_pos _).le
  have hf_cont : ContinuousAt f t := by
    have hcont_g : ContinuousAt (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * h u) t :=
      ((Continuous.continuousWithinAt (by fun_prop)).mul (h_cont t ht)).continuousAt
        (Ioi_mem_nhds ht)
    exact hcont_g.congr (eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦
      (Set.indicator_of_mem hu (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * h u)).symm)
  have hFf_eq : ∀ ω : ℝ, 𝓕 f ω = L (1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I) := fun ω ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 : (fun u : ℝ ↦ Complex.exp (((-2 * Real.pi * u * ω : ℝ) : ℂ) * Complex.I) • f u) =
        Set.indicator (Ioi 0) (fun u : ℝ ↦
          Complex.exp (-(1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I) * (u : ℂ)) * h u) := by
      ext u; by_cases hu : u ∈ Ioi (0 : ℝ)
      · simp only [f, Set.indicator_of_mem hu, smul_eq_mul]
        rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2; push_cast; ring
      · simp [f, Set.indicator_of_notMem hu]
    rw [h1, integral_indicator measurableSet_Ioi, ← PaleyWiener.oneSidedLaplace_def,
      ← hL_eq _ (by simp)]
  have hFf_int : Integrable (𝓕 f) := by
    let c₀ : ℝ := min 1 ((2 * Real.pi) ^ 2)
    have hc₀ : 0 < c₀ := lt_min one_pos (sq_pos_of_pos Real.two_pi_pos)
    have hmeas : AEStronglyMeasurable (𝓕 f) volume := by
      rw [funext hFf_eq]
      refine (hL_diff.continuousOn.comp_continuous (by fun_prop) fun ω ↦ ?_).aestronglyMeasurable
      simp
    refine ((integrable_inv_one_add_sq).const_mul (C * c₀⁻¹)).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [hFf_eq]
    have hbd := (hC₀ (1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I) (by simp) (by simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (by positivity))
    have him_eq : (1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I).im = 2 * Real.pi * ω := by simp
    rw [him_eq] at hbd
    have hlow : c₀ * (1 + ω ^ 2) ≤ 1 + (2 * Real.pi * ω) ^ 2 := by
      rw [mul_add, mul_one, mul_pow]
      exact add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ω))
    refine hbd.trans ?_
    calc C * (1 + (2 * Real.pi * ω) ^ 2)⁻¹
        ≤ C * (c₀ * (1 + ω ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hlow) (le_max_right C₀ 0)
      _ = C * c₀⁻¹ * (1 + ω ^ 2)⁻¹ := by rw [mul_inv]; ring
  have hinv := hf_int.fourierInv_fourier_eq hFf_int hf_cont
  rw [Real.fourierInv_eq'] at hinv
  have hint_t : Integrable (fun ω : ℝ ↦
      Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) • 𝓕 f ω) := by
    refine hFf_int.norm.mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by
        fun_prop : Continuous fun ω : ℝ ↦
          Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I))).smul hFf_int.1
    · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hlim_ω : Tendsto (fun S : ℝ ↦ ∫ ω in (-S / (2 * Real.pi))..(S / (2 * Real.pi)),
      Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) *
        L (1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 ((Real.exp (-t) : ℂ) * h t)) := by
    have ht1 := intervalIntegral_tendsto_integral hint_t
      ((tendsto_neg_atTop_atBot).atBot_div_const Real.two_pi_pos)
      (tendsto_id.atTop_div_const Real.two_pi_pos)
    have hval : (∫ ω : ℝ, Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) • 𝓕 f ω) =
        (Real.exp (-t) : ℂ) * h t := by
      have heq :
          (fun ω : ℝ ↦ Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) • 𝓕 f ω) =
          fun ω : ℝ ↦
            Complex.exp (((2 * Real.pi * inner ℝ ω t : ℝ) : ℂ) * Complex.I) • 𝓕 f ω := by
        ext ω; congr 3; push_cast; simp; ring
      rw [heq, hinv]; simp [f, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    rw [hval] at ht1
    refine ht1.congr fun S ↦ intervalIntegral.integral_congr fun ω _ ↦ ?_
    rw [smul_eq_mul, hFf_eq]
  have hlim_re1 : Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-S)..S, Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) *
        L (1 + (y : ℂ) * Complex.I) * Complex.I) atTop (𝓝 (h t)) := by
    have hmul := hlim_ω.const_mul (Real.exp t : ℂ)
    have hlim_rhs : (Real.exp t : ℂ) * ((Real.exp (-t) : ℂ) * h t) = h t := by
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        Complex.ofReal_one, one_mul]
    rw [hlim_rhs] at hmul
    refine hmul.congr fun S ↦ ?_
    have hsub := intervalIntegral.integral_comp_div
      (f := fun ω : ℝ ↦ Complex.exp (((2 * Real.pi * ω * t : ℝ) : ℂ) * Complex.I) *
        L (1 + ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I))
      (a := -S) (b := S) (c := 2 * Real.pi) Real.two_pi_pos.ne'
    rw [Complex.real_smul] at hsub
    have hrew : (∫ y in (-S)..S,
          Complex.exp (((2 * Real.pi * (y / (2 * Real.pi)) * t : ℝ) : ℂ) * Complex.I) *
            L (1 + ((2 * Real.pi * (y / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)) =
        (Real.exp t : ℂ)⁻¹ * ∫ y in (-S)..S,
          Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) * L (1 + (y : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have h2pi : 2 * Real.pi * (y / (2 * Real.pi)) = y :=
        mul_div_cancel₀ y Real.two_pi_pos.ne'
      rw [h2pi, ← mul_assoc, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew] at hsub
    have h2pi_r : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    have hexp_ne : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
    set J : ℂ := ∫ y in (-S)..S,
      Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) * L (1 + (y : ℂ) * Complex.I)
    calc (Real.exp t : ℂ) * ∫ ω in (-S / (2 * Real.pi))..(S / (2 * Real.pi)), _
        = (Real.exp t : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp t : ℂ)⁻¹ * J)) := by
          congr 1; rw [eq_inv_mul_iff_mul_eq₀ h2pi_r]; exact hsub.symm
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (J * Complex.I) := by
          push_cast; field_simp [h2pi_c, hexp_ne, Complex.I_ne_zero]
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∫ y in (-S)..S, Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) *
              L (1 + (y : ℂ) * Complex.I) * Complex.I := by
          rw [← intervalIntegral.integral_mul_const]
  let F : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * L s
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 ≤ s.re} :=
    (Differentiable.cexp (differentiable_id.mul_const (t : ℂ))).differentiableOn.mul hL_diff
  have hC_decay : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖L s‖ ≤ C * (1 + s.im ^ 2)⁻¹ :=
    fun s hs0 hs1 ↦ (hC₀ s hs0 hs1).trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0)
      (by positivity))
  have hbot : Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ x in (0 : ℝ)..1, F ((x : ℂ) + (-(S : ℂ)) * Complex.I)) atTop (𝓝 0) := by
    simpa [F] using tendsto_horiz_rect_zero ht.le (σ := -1) (by norm_num) hC_decay
  have htop : Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ x in (0 : ℝ)..1, F ((x : ℂ) + (S : ℂ) * Complex.I)) atTop (𝓝 0) := by
    simpa [F] using tendsto_horiz_rect_zero ht.le (σ := 1) (by norm_num) hC_decay
  have hshift := hlim_re1.add (hbot.sub htop)
  rw [sub_self, add_zero] at hshift
  refine hshift.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with S _
  let z : ℂ := -(S : ℂ) * Complex.I
  let w : ℂ := (1 : ℂ) + (S : ℂ) * Complex.I
  have hsub : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆ {s : ℂ | 0 ≤ s.re} := by
    intro s hs
    have hzr : z.re = 0 := by simp [z]
    have hwr : w.re = 1 := by simp [w]
    rw [hzr, hwr, uIcc_of_le zero_le_one] at hs
    exact hs.1.1
  have hrect :=
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hF_diff.mono hsub)
  have hzr : z.re = 0 := by simp [z]
  have hwr : w.re = 1 := by simp [w]
  have hzi : z.im = -S := by simp [z]
  have hwi : w.im = S := by simp [w]
  rw [hzr, hwr, hzi, hwi] at hrect
  simp only [smul_eq_mul, Complex.ofReal_neg] at hrect
  have hleft : (∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        L ((y : ℂ) * Complex.I) * Complex.I) =
      (∫ y in (-S)..S, Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) *
        L (1 + (y : ℂ) * Complex.I) * Complex.I) +
      ((∫ x in (0 : ℝ)..1, F ((x : ℂ) + (-(S : ℂ)) * Complex.I)) -
        ∫ x in (0 : ℝ)..1, F ((x : ℂ) + (S : ℂ) * Complex.I)) := by
    have heq1 : (∫ y in (-S)..S, F ((0 : ℝ) + (y : ℂ) * Complex.I)) * Complex.I =
        ∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
          L ((y : ℂ) * Complex.I) * Complex.I := by
      rw [← intervalIntegral.integral_mul_const]; simp [F]
    have heq2 : (∫ y in (-S)..S, F ((1 : ℝ) + (y : ℂ) * Complex.I)) * Complex.I =
        ∫ y in (-S)..S, Complex.exp ((1 + (y : ℂ) * Complex.I) * (t : ℂ)) *
          L (1 + (y : ℂ) * Complex.I) * Complex.I := by
      rw [← intervalIntegral.integral_mul_const]; simp [F]
    rw [← heq1, ← heq2]
    linear_combination -hrect
  rw [hleft]; ring

/-- One-sided Laplace transform of $t \mapsto A e^{-t}$ for $\mathrm{Re}\,s > 0$. -/
theorem oneSidedLaplace_cexp_neg (A : ℝ) {s : ℂ} (hs : 0 < s.re) :
    PaleyWiener.oneSidedLaplace (fun t : ℝ ↦ (A : ℂ) * Complex.exp (-(t : ℂ))) s =
      (A : ℂ) / (s + 1) := by
  rw [PaleyWiener.oneSidedLaplace_def]
  have hs1 : s + 1 ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  let F : ℝ → ℂ := fun t ↦ -((A : ℂ) / (s + 1)) * Complex.exp (-(s + 1) * (t : ℂ))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F
      (Complex.exp (-s * (t : ℂ)) * ((A : ℂ) * Complex.exp (-(t : ℂ)))) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(s + 1) * (x : ℂ)) (-(s + 1)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-(s + 1))
    refine (hlin.cexp.const_mul (-((A : ℂ) / (s + 1)))).congr_deriv ?_
    have hexp : Complex.exp (-(s + 1) * (t : ℂ)) =
        Complex.exp (-s * (t : ℂ)) * Complex.exp (-(t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; field_simp [hs1]
  have hint : IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * ((A : ℂ) * Complex.exp (-(t : ℂ)))) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ |A| * Real.exp (-(s.re + 1) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(s.re + 1) < 0) 0).const_mul |A|
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
      Complex.norm_exp, mul_left_comm (Real.exp (-s * (t : ℂ)).re) |A| _,
      ← Real.exp_add]
    have hre : (-s * (t : ℂ)).re + (-(t : ℂ)).re = -(s.re + 1) * t := by simp; ring
    rw [hre]
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun t : ℝ ↦ (|A| / ‖s + 1‖) * Real.exp (-(s.re + 1) * t))
        atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith))).const_mul (|A| / ‖s + 1‖)
    refine h0.congr fun t ↦ ?_
    dsimp only [F]; rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    congr 2; simp
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [show F 0 = -((A : ℂ) / (s + 1)) by simp [F], zero_sub, neg_neg] at hval
  exact hval

/-- Semicircular residue + Jordan's lemma Bromwich integral for $A / (s + 1)$ ($t > 0$). -/
theorem tendsto_verticalSegment_cexp_neg_div_add_one (A : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∫ y in (-S)..S, Complex.exp ((y : ℂ) * Complex.I * (t : ℂ)) *
        ((A : ℂ) / ((y : ℂ) * Complex.I + 1)) * Complex.I)
      atTop (𝓝 ((A : ℂ) * (Real.exp (-t) : ℂ))) := by
  let f : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * ((A : ℂ) / (s + 1))
  have hres : ∀ S : ℝ, 1 < S →
      TauCeti.Contour.verticalSegmentIntegral 0 S f +
        TauCeti.Contour.leftSemicircleIntegral 0 S f =
      2 * (Real.pi : ℂ) * Complex.I * ((A : ℂ) * (Real.exp (-t) : ℂ)) := fun S hS ↦ by
    have hSpos : 0 < S := by linarith
    have hmem : (-1 : ℂ) ∈ TauCeti.Contour.openLeftHalfDisc 0 S := by
      rw [TauCeti.Contour.mem_openLeftHalfDisc]; simp [hS]
    have hdiff : DifferentiableOn ℂ f (univ \ (({(-1 : ℂ)} : Finset ℂ) : Set ℂ)) := by
      intro s hs
      have hs1 : s + 1 ≠ 0 := fun h0 ↦ hs.2 (by simpa using eq_neg_of_add_eq_zero_left h0)
      exact ((DifferentiableAt.cexp
        (differentiableAt_id.mul (differentiableAt_const (t : ℂ)))).mul
        ((differentiableAt_const (A : ℂ)).div (differentiableAt_id.add (differentiableAt_const 1))
          hs1)).differentiableWithinAt
    have hmero : ∀ p ∈ ({(-1 : ℂ)} : Finset ℂ), MeromorphicAt f p := fun p hp ↦ by
      rw [Finset.mem_singleton.mp hp]
      have hf_eq : f = fun s ↦ (Complex.exp (s * (t : ℂ)) * (A : ℂ)) * (s - (-1))⁻¹ :=
        funext fun s ↦ by dsimp only [f]; rw [sub_neg_eq_add, div_eq_mul_inv]; ring
      rw [hf_eq]; fun_prop
    have hres_val : TauCeti.Contour.residue f (-1) = (A : ℂ) * (Real.exp (-t) : ℂ) := by
      have hf_eq : f = fun s ↦ (Complex.exp (s * (t : ℂ)) * (A : ℂ)) / (s - (-1)) ^ (0 + 1) :=
        funext fun s ↦ by dsimp only [f]; rw [pow_one, sub_neg_eq_add]; ring
      rw [hf_eq, TauCeti.Contour.residue_div_sub_pow_of_analyticAt (by fun_prop) 0]
      simp [Complex.ofReal_exp]; ring
    simpa [hres_val] using TauCeti.Contour.leftSemicircular_contour_residue_theorem hSpos
      isOpen_univ (subset_univ _) (S := {(-1 : ℂ)}) (fun p hp ↦ by
        rwa [Finset.mem_singleton.mp hp]) hdiff hmero
  have harc : Tendsto (fun S : ℝ ↦ TauCeti.Contour.leftSemicircleIntegral 0 S f)
      atTop (𝓝 0) := by
    have hjor := TauCeti.Contour.tendsto_integral_semicircle_exp_mul_nhds_zero
      (f := fun z : ℂ ↦ (A : ℂ) * Complex.I / (Complex.I * z + 1)) (l := atTop)
      (M := fun R : ℝ ↦ 2 * |A| / R) ht (eventually_ge_atTop (0 : ℝ)) ?_ ?_
    · refine hjor.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with S _
      rw [TauCeti.Contour.leftSemicircleIntegral_apply]
      have hshift := intervalIntegral.integral_comp_add_right
        (f := fun θ : ℝ ↦ f ((S : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          ((S : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (a := 0) (b := Real.pi) (Real.pi / 2)
      rw [zero_add, show Real.pi + Real.pi / 2 = 3 * Real.pi / 2 by ring] at hshift
      simp only [Complex.ofReal_zero, zero_add]
      rw [← hshift]
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      have hexp_pi : Complex.exp (((α + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.I * Complex.exp ((α : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]; ring
      have hc : (S : ℂ) * (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) =
          Complex.I * circleMap 0 S α := by
        simp [circleMap]; ring
      have hd : (S : ℂ) * Complex.I * (Complex.I * Complex.exp ((α : ℂ) * Complex.I)) =
          Complex.I * deriv (circleMap 0 S) α := by
        rw [deriv_circleMap]; simp [circleMap]; ring
      dsimp only [f]
      rw [hexp_pi, hc, hd, smul_eq_mul]
      ring
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR θ _
      have hR_ne : R ≠ 0 := by linarith
      have hnorm_c : ‖Complex.I * circleMap 0 R θ‖ = R := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_circleMap_zero, abs_of_pos (by linarith)]
      have hden_ge : R / 2 ≤ ‖Complex.I * circleMap 0 R θ + 1‖ := by
        have := norm_sub_norm_le (Complex.I * circleMap 0 R θ) (-1)
        rw [sub_neg_eq_add, norm_neg, norm_one, hnorm_c] at this
        linarith
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
        div_le_iff₀ (by linarith)]
      calc |A| ≤ (2 * |A| / R) * (R / 2) := le_of_eq (by field_simp [hR_ne])
        _ ≤ (2 * |A| / R) * ‖Complex.I * circleMap 0 R θ + 1‖ := by gcongr
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (2 * |A|))
  have hlim_seg : Tendsto (fun S : ℝ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      TauCeti.Contour.verticalSegmentIntegral 0 S f)
      atTop (𝓝 ((A : ℂ) * (Real.exp (-t) : ℂ))) := by
    have h0 := (harc.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹).neg
    have hc : Tendsto (fun _ : ℝ ↦ (A : ℂ) * (Real.exp (-t) : ℂ)) atTop
        (𝓝 ((A : ℂ) * (Real.exp (-t) : ℂ))) := tendsto_const_nhds
    have hadd : Tendsto (fun S : ℝ ↦ (A : ℂ) * (Real.exp (-t) : ℂ) -
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * TauCeti.Contour.leftSemicircleIntegral 0 S f)
        atTop (𝓝 ((A : ℂ) * (Real.exp (-t) : ℂ))) := by
      simpa using hc.add h0
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with S hS
    have hr := hres S hS
    calc (A : ℂ) * (Real.exp (-t) : ℂ) -
          (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * TauCeti.Contour.leftSemicircleIntegral 0 S f
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (2 * (Real.pi : ℂ) * Complex.I * ((A : ℂ) * (Real.exp (-t) : ℂ)) -
              TauCeti.Contour.leftSemicircleIntegral 0 S f) := by
          field_simp [Complex.two_pi_I_ne_zero]
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * TauCeti.Contour.verticalSegmentIntegral 0 S f := by
          rw [← hr]; ring
  refine hlim_seg.congr fun S ↦ ?_
  rw [TauCeti.Contour.verticalSegmentIntegral_apply]
  congr 1
  exact intervalIntegral.integral_congr fun y _ ↦ by simp [f]

end Papers.arxiv_2601_15259
end
end
