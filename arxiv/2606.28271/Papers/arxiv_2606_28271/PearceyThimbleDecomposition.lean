module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.ThimbleFlow
public import Papers.arxiv_2606_28271.SouthEastRule
public import Papers.arxiv_2606_28271.PearceyAndAiryExamples

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Exact 1D Picard--Lefschetz Thimble Decomposition for Pearcey $(0, 1)$

This module proves unconditionally from the Cauchy--Riemann gradient-flow ODE `IsIntegralCurveOn`
that for the Pearcey integral $\Psi_{\pi / 2}(0, 1; k)$ at the Euclidean Wick-rotation angle
$\theta = \pi / 2$, the steepest descent thimble $\mathcal{J}_0(\pi / 2)$ of the real saddle
$u_0 = -(1 / 4)^{1 / 3}$ coincides identically with $\mathbb{R} \subset \mathbb{C}$, while all
remaining thimbles and dual thimbles satisfy exact real-locus intersection formulas.

## Main declarations

- `Papers.arxiv_2606_28271.pearceyZeroOne_real_strictGlobalMin`
- `Papers.arxiv_2606_28271.pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus`
- `Papers.arxiv_2606_28271.pearceyZeroOne_steepestDescent_pi_div_two_eq_realLocus`
- `Papers.arxiv_2606_28271.southEastRule_pearceyZeroOne_unconditional`
-/

public section

namespace Papers.arxiv_2606_28271

open Filter MeasureTheory Set WithLp
open scoped Topology

noncomputable section

private lemma pearceyZeroOne_contDiff : ContDiff ℂ 2 (pearceyCatastrophe 0 1) := by
  let proj : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  have hfn : pearceyCatastrophe 0 1 = fun p ↦ (proj p) ^ 4 + proj p := by
    ext p; simp [pearceyCatastrophe_apply, proj]
  rw [hfn]
  exact (proj.contDiff.pow 4).add proj.contDiff

private lemma pearceyZeroOne_isSchwarzSymmetric : IsSchwarzSymmetric (pearceyCatastrophe 0 1) :=
  fun z ↦ by simp [pearceyCatastrophe_apply, conjSpace_apply]

private lemma pearceyZeroOne_real_cubed_eq :
    4 * (-((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ))) ^ 3 + 1 = 0 := by
  have hpow : (((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ)) ^ 3) = (4 : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hneg : (-((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ))) ^ 3 = -(((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ)) ^ 3) := by ring
  rw [hneg, hpow]
  norm_num

private lemma pearceyZeroOneSaddle_one_not_mem_realLocus :
    pearceyZeroOneSaddle 1 ∉ realLocus 1 := by
  intro h
  rcases mem_realLocus_iff.mp h with ⟨x, hx⟩
  have h0 := congrArg (fun p : EuclideanSpace ℂ (Fin 1) ↦ (p 0).im) hx
  rw [realToComplex_apply, pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_one,
    Complex.ofReal_im] at h0
  let a : ℝ := (4 : ℝ)⁻¹ ^ (1 / 3 : ℝ)
  change (0 : ℝ) = ((a : ℂ) * ((1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2))).im at h0
  have hre : (a : ℂ) * ((1 / 2 : ℂ) - Complex.I * ((Real.sqrt 3 : ℂ) / 2)) =
      ((a / 2 : ℝ) : ℂ) - ((a * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hre, Complex.sub_im, Complex.ofReal_im, zero_sub, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h0
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  have ha_pos : 0 < a := by positivity
  nlinarith

private lemma pearceyZeroOneSaddle_two_not_mem_realLocus :
    pearceyZeroOneSaddle 2 ∉ realLocus 1 := by
  intro h
  rcases mem_realLocus_iff.mp h with ⟨x, hx⟩
  have h0 := congrArg (fun p : EuclideanSpace ℂ (Fin 1) ↦ (p 0).im) hx
  rw [realToComplex_apply, pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_two,
    Complex.ofReal_im] at h0
  let a : ℝ := (4 : ℝ)⁻¹ ^ (1 / 3 : ℝ)
  change (0 : ℝ) = ((a : ℂ) * ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2))).im at h0
  have hre : (a : ℂ) * ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt 3 : ℂ) / 2)) =
      ((a / 2 : ℝ) : ℂ) + ((a * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hre, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at h0
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := div_pos (Real.sqrt_pos.mpr (by norm_num)) two_pos
  have ha_pos : 0 < a := by positivity
  nlinarith

private lemma continuous_realToComplex_toLp :
    Continuous (fun r : ℝ ↦ realToComplex 1 (toLp 2 ![r])) := by
  have hfun : (fun r : ℝ ↦ realToComplex 1 (toLp 2 ![r])) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (complexBasisVec 1 0)) := by
    ext r i
    rw [Subsingleton.elim i 0]
    simp [complexBasisVec_apply, realToComplex_apply]
  rw [hfun]
  exact ContinuousLinearMap.continuous _

private lemma complex_pow_four_val (u v : ℝ) :
    ((u : ℂ) + (v : ℂ) * Complex.I) ^ 4 =
      ((u ^ 4 - 6 * u ^ 2 * v ^ 2 + v ^ 4 : ℝ) : ℂ) +
        ((4 * u ^ 3 * v - 4 * u * v ^ 3 : ℝ) : ℂ) * Complex.I := by
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hi4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring
  push_cast
  calc ((u : ℂ) + (v : ℂ) * Complex.I) ^ 4
      = (u : ℂ) ^ 4 + 4 * (u : ℂ) ^ 3 * (v : ℂ) * Complex.I +
          6 * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 * Complex.I ^ 2 +
          4 * (u : ℂ) * (v : ℂ) ^ 3 * Complex.I ^ 3 + (v : ℂ) ^ 4 * Complex.I ^ 4 := by ring
    _ = ((u : ℂ) ^ 4 - 6 * (u : ℂ) ^ 2 * (v : ℂ) ^ 2 + (v : ℂ) ^ 4) +
          (4 * (u : ℂ) ^ 3 * (v : ℂ) - 4 * (u : ℂ) * (v : ℂ) ^ 3) * Complex.I := by
        rw [Complex.I_sq, hi3, hi4]; ring

/-- For the real saddle $u_0 = -(1/4)^{1/3}$ of Pearcey $(0, 1)$, $u_0$ is the strict global
minimizer of $\mathrm{Re}(f(x)) = x^4 + x$ along $\mathbb{R}$. -/
theorem pearceyZeroOne_real_strictGlobalMin :
    ∀ x : EuclideanSpace ℝ (Fin 1), realToComplex 1 x ≠ pearceyZeroOneSaddle 0 →
      (pearceyCatastrophe 0 1 (pearceyZeroOneSaddle 0)).re <
        (pearceyCatastrophe 0 1 (realToComplex 1 x)).re := by
  intro x hx
  let x₀ : ℝ := -((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ))
  have hx₀_cubed : 4 * x₀ ^ 3 + 1 = 0 := pearceyZeroOne_real_cubed_eq
  have hne : x 0 ≠ x₀ := by
    intro heq
    apply hx
    ext i
    rw [Subsingleton.elim i 0]
    simpa [pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero, x₀] using
      congrArg ((↑) : ℝ → ℂ) heq
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0] at hx₀_cubed
    norm_num at hx₀_cubed
  have hdiff : (pearceyCatastrophe 0 1 (realToComplex 1 x)).re -
      (pearceyCatastrophe 0 1 (pearceyZeroOneSaddle 0)).re =
      (x 0 - x₀) ^ 2 * ((x 0 + x₀) ^ 2 + 2 * x₀ ^ 2) := by
    have hl : (pearceyCatastrophe 0 1 (realToComplex 1 x)).re = (x 0) ^ 4 + x 0 := by
      simp only [pearceyCatastrophe_apply, realToComplex_apply]
      norm_cast
      ring
    have hr : (pearceyCatastrophe 0 1 (pearceyZeroOneSaddle 0)).re = x₀ ^ 4 + x₀ := by
      simp only [pearceyCatastrophe_apply, pearceyZeroOneSaddle_apply,
        pearceyZeroOneRoot_zero, x₀]
      norm_cast
      ring
    rw [hl, hr]
    linear_combination (x 0 - x₀) * hx₀_cubed
  have hpos : 0 < (x 0 - x₀) ^ 2 * ((x 0 + x₀) ^ 2 + 2 * x₀ ^ 2) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos two_pos (sq_pos_of_ne_zero hx₀_ne)))
  linarith

/-- Exact $\theta = \pi / 2$ dual-thimble intersections with $\mathbb{R}$ for all three saddles of
Pearcey $(0, 1)$: $\mathcal{K}_0(\pi / 2) \cap \mathbb{R} = \{u_0\}$ while
$\mathcal{K}_1(\pi / 2) \cap \mathbb{R} = \mathcal{K}_2(\pi / 2) \cap \mathbb{R} = \emptyset$. -/
theorem pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus :
    steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle 0) ∩ realLocus 1 = {pearceyZeroOneSaddle 0} ∧
      steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle 1) ∩ realLocus 1 = ∅ ∧
      steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle 2) ∩ realLocus 1 = ∅ := by
  have hf : Differentiable ℂ (pearceyCatastrophe 0 1) :=
    pearceyZeroOne_contDiff.differentiable (by decide)
  have hC2 : ContDiff ℝ 2 (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) :=
    contDiff_real_rotatedActionRe pearceyZeroOne_contDiff (Real.pi / 2)
  have hS : IsSchwarzSymmetric (pearceyCatastrophe 0 1) := pearceyZeroOne_isSchwarzSymmetric
  have hreal0 : pearceyZeroOneSaddle 0 ∈ realLocus 1 :=
    mem_realLocus_iff.mpr ⟨toLp 2 ![-((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ))], by
      ext i
      rw [Subsingleton.elim i 0]
      simp [realToComplex_apply, pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero]⟩
  have hcrit0 : IsHolomorphicCriticalPoint (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle 0) :=
    (isHolomorphicCriticalPoint_pearceyZeroOne_iff _).mpr ⟨0, rfl⟩
  exact ⟨steepestAscent_pi_div_two_inter_realLocus_of_strictMin hf hC2 hS hreal0 hcrit0
      pearceyZeroOne_real_strictGlobalMin,
    steepestAscent_pi_div_two_inter_realLocus_eq_empty hC2 hS
      pearceyZeroOneSaddle_one_not_mem_realLocus,
    steepestAscent_pi_div_two_inter_realLocus_eq_empty hC2 hS
      pearceyZeroOneSaddle_two_not_mem_realLocus⟩

private lemma hasFDerivAt_pearceyZeroOne (z : EuclideanSpace ℂ (Fin 1)) :
    HasFDerivAt (pearceyCatastrophe 0 1)
      ((4 * (z 0) ^ 3 + 1) • EuclideanSpace.proj (𝕜 := ℂ) 0) z := by
  let proj : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) 0
  have hfn : pearceyCatastrophe 0 1 = fun p ↦ (proj p) ^ 4 + proj p := by
    ext p; simp [pearceyCatastrophe_apply, proj]
  have hpow : HasFDerivAt (fun p ↦ (proj p) ^ 4 + proj p)
      ((4 * (proj z) ^ 3 + 1) • proj) z := by
    have h1 := ((proj.hasFDerivAt (x := z)).pow 4).add (proj.hasFDerivAt (x := z))
    convert h1 using 1
    ext v
    simp [proj]
    ring
  rw [hfn]
  exact hpow

private lemma gradient_rotatedActionRe_pi_div_two_pearceyZeroOne
    (z : EuclideanSpace ℂ (Fin 1)) :
    gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z 0 =
      -star (4 * (z 0) ^ 3 + 1) := by
  have hpf : Complex.I * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -1 := by
    rw [mul_comm Complex.I ((Real.pi / 2 : ℝ) : ℂ), Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hfd : HasFDerivAt (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2))
      (Complex.reCLM.comp
        (((Complex.I * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) •
          ((4 * (z 0) ^ 3 + 1) • EuclideanSpace.proj (𝕜 := ℂ) 0)).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z
      (((hasFDerivAt_pearceyZeroOne z).const_mul _).restrictScalars ℝ)
  have hinner : ∀ v : EuclideanSpace ℂ (Fin 1),
      @inner ℝ _ _ (gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z) v =
        -(((4 * (z 0) ^ 3 + 1) * (v 0 : ℂ)) : ℂ).re := by
    intro v
    rw [inner_gradient_left, hfd.fderiv]
    change Complex.reCLM ((Complex.I * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) *
      ((4 * (z 0) ^ 3 + 1) * (v 0 : ℂ))) = -(((4 * (z 0) ^ 3 + 1) * (v 0 : ℂ)) : ℂ).re
    rw [hpf, Complex.reCLM_apply]
    simp
  have h1 := hinner (complexBasisVec 1 0)
  have hI := hinner (Complex.I • complexBasisVec 1 0)
  have hl1 : @inner ℝ _ _
      (gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z)
      (complexBasisVec 1 0) =
      (gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z 0).re := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [complexBasisVec_apply, Complex.inner]
  have hlI : @inner ℝ _ _
      (gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z)
      (Complex.I • complexBasisVec 1 0) =
      (gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z 0).im := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [complexBasisVec_apply, Complex.inner]
  rw [hl1] at h1
  rw [hlI] at hI
  refine Complex.ext ?_ ?_
  · rw [Complex.neg_re, Complex.star_def, Complex.conj_re]
    simpa [complexBasisVec_apply] using h1
  · rw [Complex.neg_im, Complex.star_def, Complex.conj_im]
    simpa [complexBasisVec_apply] using hI

private lemma mem_realLocus_at_zero_of_mem_realLocus_le {d : ℕ}
    {f : EuclideanSpace ℂ (Fin d) → ℂ} (hC2 : ContDiff ℝ 2 (rotatedActionRe f (Real.pi / 2)))
    (hS : IsSchwarzSymmetric f) {γ : ℝ → EuclideanSpace ℂ (Fin d)}
    (hγ : IsIntegralCurveOn γ (fun _ z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z) (Iic 0))
    {t₁ : ℝ} (ht₁_le : t₁ ≤ 0) (ht₁_real : γ t₁ ∈ realLocus d) :
    γ 0 ∈ realLocus d := by
  let v : EuclideanSpace ℂ (Fin d) → EuclideanSpace ℂ (Fin d) :=
    fun z ↦ -gradient (rotatedActionRe f (Real.pi / 2)) z
  have hv : ContDiff ℝ 1 v := (hC2.gradient_right (m := 1) le_rfl).neg
  let γ_bar : ℝ → EuclideanSpace ℂ (Fin d) := fun t ↦ conjSpace d (γ t)
  have hγ_bar : IsIntegralCurveOn γ_bar (fun _ z ↦ v z) (Iic 0) := by
    intro t ht
    have hlin : HasFDerivAt (conjSpace d) (conjSpace d).toLinearIsometry.toContinuousLinearMap
        (γ t) := (conjSpace d).toLinearIsometry.toContinuousLinearMap.hasFDerivAt
    refine (hlin.comp_hasDerivWithinAt t (hγ t ht)).congr_deriv ?_
    change conjSpace d (-gradient (rotatedActionRe f (Real.pi / 2)) (γ t)) =
      -gradient (rotatedActionRe f (Real.pi / 2)) (conjSpace d (γ t))
    rw [map_neg, gradient_rotatedActionRe_pi_div_two_conjSpace hS]
  have hcont : ContinuousOn γ (Icc t₁ 0) :=
    (hγ.mono Icc_subset_Iic_self).continuousOn
  have hcont_bar : ContinuousOn γ_bar (Icc t₁ 0) :=
    (hγ_bar.mono Icc_subset_Iic_self).continuousOn
  let S : Set (EuclideanSpace ℂ (Fin d)) := γ '' Icc t₁ 0 ∪ γ_bar '' Icc t₁ 0
  have hS_comp : IsCompact S :=
    (isCompact_Icc.image_of_continuousOn hcont).union
      (isCompact_Icc.image_of_continuousOn hcont_bar)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hS_comp fun x _ ↦
    let ⟨L, u, hu, hL⟩ := hv.locallyLipschitz x
    ⟨L, u, nhdsWithin_le_nhds hu, hL⟩
  have heq : EqOn γ_bar γ (Icc t₁ 0) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ z ↦ v z) (s := fun _ ↦ S)
      (fun _ _ ↦ hL) hcont_bar
      (fun t ht ↦ ((hγ_bar t ht.2.le).hasDerivAt (Iic_mem_nhds ht.2)).hasDerivWithinAt)
      (fun t ht ↦ Or.inr (mem_image_of_mem γ_bar (Ico_subset_Icc_self ht)))
      hcont
      (fun t ht ↦ ((hγ t ht.2.le).hasDerivAt (Iic_mem_nhds ht.2)).hasDerivWithinAt)
      (fun t ht ↦ Or.inl (mem_image_of_mem γ (Ico_subset_Icc_self ht)))
      (conjSpace_eq_self_iff_mem_realLocus.mpr ht₁_real)
  exact conjSpace_eq_self_iff_mem_realLocus.mp (heq ⟨ht₁_le, le_rfl⟩)

private lemma exists_real_integralCurve_gt_general {a₀ x : ℝ} (ha : a₀ < x) {v : ℝ → ℝ}
    (hv_cont : Continuous v) (hv_pos : ∀ u, a₀ < u → 0 < v u) {C : ℝ} (hC : 0 < C)
    (hv_le : ∀ u ∈ Ioc a₀ x, v u ≤ C * (u - a₀)) :
    ∃ yFun : ℝ → ℝ, yFun 0 = x ∧
      (∀ t ≤ 0, a₀ < yFun t ∧ HasDerivAt yFun (v (yFun t)) t) ∧
      Tendsto yFun atBot (𝓝 a₀) := by
  let g : ℝ → ℝ := fun u ↦ (v u)⁻¹
  have hg_pos : ∀ u ∈ Ioi a₀, 0 < g u := fun u hu ↦ inv_pos.mpr (hv_pos u hu)
  have hg_cont : ContinuousOn g (Ioi a₀) := fun u hu ↦
    (hv_cont.continuousAt.inv₀ (hv_pos u hu).ne').continuousWithinAt
  let Φ : ℝ → ℝ := fun y ↦ ∫ u in x..y, g u
  have hΦ_deriv : ∀ y ∈ Ioi a₀, HasDerivAt Φ (g y) y := by
    intro y hy
    have hsub : uIcc x y ⊆ Ioi a₀ := fun u hu ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (lt_min ha hy) hu.1)
    have hint : IntervalIntegrable g volume x y := (hg_cont.mono hsub).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter g (𝓝 y) volume :=
      hg_cont.stronglyMeasurableAtFilter isOpen_Ioi y hy
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas
      (hg_cont.continuousAt (Ioi_mem_nhds hy))
  have hΦ_cont : ContinuousOn Φ (Ioi a₀) :=
    fun y hy ↦ (hΦ_deriv y hy).continuousAt.continuousWithinAt
  have hΦ_mono : StrictMonoOn Φ (Ioi a₀) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi a₀) hΦ_cont
      (fun y hy ↦ (hΦ_deriv y (by rwa [interior_Ioi] at hy)).hasDerivWithinAt)
      (fun y hy ↦ hg_pos y (by rwa [interior_Ioi] at hy))
  have hΦ_x : Φ x = 0 := by simp [Φ]
  let cap : ℝ := Φ (x + 1)
  have hcap_pos : 0 < cap := by
    rw [← hΦ_x]
    exact hΦ_mono ha (by linarith : a₀ < x + 1) (by linarith)
  have hΦ_upper : ∀ y ∈ Ioo a₀ x, Φ y ≤ C⁻¹ * Real.log ((y - a₀) / (x - a₀)) := by
    intro y ⟨hy0, hyx⟩
    have hsub_y : uIcc y x ⊆ Ioi a₀ := fun u hu ↦
      Set.mem_Ioi.mpr (lt_of_lt_of_le (lt_min hy0 ha) hu.1)
    have hint_g : IntervalIntegrable g volume y x := (hg_cont.mono hsub_y).intervalIntegrable
    have hcont_c : ContinuousOn (fun u : ℝ ↦ C⁻¹ * (u - a₀)⁻¹) (Icc y x) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        fun u hu ↦ by dsimp; exact sub_ne_zero.mpr (by linarith [hu.1, hy0]))
    have hint_c : IntervalIntegrable (fun u ↦ C⁻¹ * (u - a₀)⁻¹) volume y x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hyx.le]
      exact hcont_c.integrableOn_Icc
    have hmono : ∫ u in y..x, C⁻¹ * (u - a₀)⁻¹ ≤ ∫ u in y..x, g u := by
      refine intervalIntegral.integral_mono_on hyx.le hint_c hint_g fun u hu ↦ ?_
      have hu_mem : u ∈ Ioc a₀ x := ⟨lt_of_lt_of_le hy0 hu.1, hu.2⟩
      have hcu : 0 < C * (u - a₀) := mul_pos hC (sub_pos.mpr hu_mem.1)
      have hvu : 0 < v u := hv_pos u hu_mem.1
      rw [show C⁻¹ * (u - a₀)⁻¹ = (C * (u - a₀))⁻¹ by rw [mul_inv, mul_comm]]
      exact (inv_le_inv₀ hcu hvu).mpr (hv_le u hu_mem)
    have heval : ∫ u in y..x, C⁻¹ * (u - a₀)⁻¹ = C⁻¹ * Real.log ((x - a₀) / (y - a₀)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun z : ℝ ↦ z⁻¹) a₀,
        integral_inv_of_pos (sub_pos.mpr hy0) (sub_pos.mpr ha)]
    rw [heval] at hmono
    have hsym : Φ y = -(∫ u in y..x, g u) := intervalIntegral.integral_symm y x
    have hlog_neg : -Real.log ((x - a₀) / (y - a₀)) = Real.log ((y - a₀) / (x - a₀)) := by
      rw [← Real.log_inv, inv_div]
    calc Φ y = -(∫ u in y..x, g u) := hsym
      _ ≤ -(C⁻¹ * Real.log ((x - a₀) / (y - a₀))) := neg_le_neg hmono
      _ = C⁻¹ * (-Real.log ((x - a₀) / (y - a₀))) := by ring
      _ = C⁻¹ * Real.log ((y - a₀) / (x - a₀)) := by rw [hlog_neg]
  have hsurj : ∀ t ∈ Iio cap, ∃ y ∈ Ioo a₀ (x + 1), Φ y = t := by
    intro t ht
    by_cases ht_ge : 0 ≤ t
    · obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc (by linarith : x ≤ x + 1)
        (hΦ_cont.mono (fun u hu ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha hu.1)))
        ⟨by simpa [hΦ_x] using ht_ge, ht.le⟩
      have hlt : y < x + 1 := lt_of_le_of_ne hy.2 fun heq ↦ by
        rw [heq] at ht; exact absurd ht (lt_irrefl _)
      exact ⟨y, ⟨lt_of_lt_of_le ha hy.1, hlt⟩, rfl⟩
    · have ht_lt : t < 0 := lt_of_not_ge ht_ge
      let ylow : ℝ := a₀ + min ((x - a₀) / 2) ((x - a₀) * Real.exp (C * (t - 1)))
      have hx_pos : 0 < x - a₀ := sub_pos.mpr ha
      have hylow_gt : a₀ < ylow := by
        dsimp only [ylow]
        linarith [lt_min (half_pos hx_pos) (mul_pos hx_pos (Real.exp_pos (C * (t - 1))))]
      have hylow_lt : ylow < x := by
        dsimp only [ylow]
        linarith [min_le_left ((x - a₀) / 2) ((x - a₀) * Real.exp (C * (t - 1)))]
      have hlog_le : Real.log ((ylow - a₀) / (x - a₀)) ≤ C * (t - 1) := by
        have hquot_le : (ylow - a₀) / (x - a₀) ≤ Real.exp (C * (t - 1)) := by
          rw [div_le_iff₀ hx_pos]
          have h1 : ylow - a₀ ≤ (x - a₀) * Real.exp (C * (t - 1)) := by
            dsimp only [ylow]
            linarith [min_le_right ((x - a₀) / 2) ((x - a₀) * Real.exp (C * (t - 1)))]
          linarith
        exact (Real.log_le_log (div_pos (sub_pos.mpr hylow_gt) hx_pos) hquot_le).trans
          (Real.log_exp _).le
      have hΦ_low : Φ ylow < t := by
        have hup := hΦ_upper ylow ⟨hylow_gt, hylow_lt⟩
        have hmul := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hC.le)
        rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hmul
        linarith
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc hylow_lt.le
        (hΦ_cont.mono (fun u hu ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le hylow_gt hu.1)))
        ⟨hΦ_low.le, by simpa [hΦ_x] using ht_lt.le⟩
      exact ⟨y, ⟨lt_of_lt_of_le hylow_gt hy.1, lt_of_le_of_lt hy.2 (by linarith)⟩, rfl⟩
  let yFun : ℝ → ℝ := fun t ↦ if ht : t < cap then Classical.choose (hsurj t ht) else x + 1
  have hy_mem : ∀ {t : ℝ}, t < cap → yFun t ∈ Ioo a₀ (x + 1) := fun {t} ht ↦ by
    dsimp only [yFun]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact (Classical.choose_spec (hsurj t ht)).1
  have hy_eq : ∀ {t : ℝ}, t < cap → Φ (yFun t) = t := fun {t} ht ↦ by
    dsimp only [yFun]
    rw [dite_eq_left_of_eq_true (eq_true ht)]
    exact (Classical.choose_spec (hsurj t ht)).2
  have hy0 : yFun 0 = x :=
    hΦ_mono.injOn (hy_mem hcap_pos).1 ha ((hy_eq hcap_pos).trans hΦ_x.symm)
  have hy_cont : ∀ {t : ℝ}, t < cap → ContinuousAt yFun t := by
    intro t ht
    rw [Metric.continuousAt_iff]
    intro ε hε
    let y₀ := yFun t
    have hy₀ := hy_mem ht
    let δy : ℝ := min (ε / 2) (min ((y₀ - a₀) / 2) ((x + 1 - y₀) / 2))
    have hδy : 0 < δy :=
      lt_min (half_pos hε)
        (lt_min (half_pos (sub_pos.mpr hy₀.1)) (half_pos (sub_pos.mpr hy₀.2)))
    have hδy_left : δy ≤ (y₀ - a₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδy_right : δy ≤ (x + 1 - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hyl : y₀ - δy ∈ Ioo a₀ (x + 1) :=
      ⟨by linarith [hy₀.1, hδy_left], by linarith [hy₀.2, hδy]⟩
    have hyr : y₀ + δy ∈ Ioo a₀ (x + 1) :=
      ⟨by linarith [hy₀.1, hδy], by linarith [hy₀.2, hδy_right]⟩
    have htl : Φ (y₀ - δy) < t := by
      rw [← hy_eq ht]; exact hΦ_mono hyl.1 hy₀.1 (by linarith)
    have htr : t < Φ (y₀ + δy) := by
      rw [← hy_eq ht]; exact hΦ_mono hy₀.1 hyr.1 (by linarith)
    have htr_cap : Φ (y₀ + δy) < cap := hΦ_mono hyr.1 (by linarith : a₀ < x + 1) hyr.2
    let δt : ℝ := min (t - Φ (y₀ - δy)) (Φ (y₀ + δy) - t)
    refine ⟨δt, lt_min (sub_pos.mpr htl) (sub_pos.mpr htr), fun {s} hs ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hs ⊢
    have hsl : Φ (y₀ - δy) < s :=
      by linarith [min_le_left (t - Φ (y₀ - δy)) (Φ (y₀ + δy) - t)]
    have hsr : s < Φ (y₀ + δy) :=
      by linarith [min_le_right (t - Φ (y₀ - δy)) (Φ (y₀ + δy) - t)]
    have hsc : s < cap := hsr.trans htr_cap
    have hys := hy_mem hsc
    have hsy_eq := hy_eq hsc
    have hlow : y₀ - δy < yFun s :=
      (hΦ_mono.lt_iff_lt hyl.1 hys.1).mp (hsy_eq.symm ▸ hsl)
    have hupp : yFun s < y₀ + δy :=
      (hΦ_mono.lt_iff_lt hys.1 hyr.1).mp (hsy_eq.symm ▸ hsr)
    have hδy_le : δy ≤ ε / 2 := min_le_left _ _
    exact ⟨by linarith, by linarith⟩
  have hy_deriv : ∀ t ≤ 0, a₀ < yFun t ∧ HasDerivAt yFun (v (yFun t)) t := by
    intro t ht
    have ht_cap : t < cap := lt_of_le_of_lt ht hcap_pos
    have hyt := hy_mem ht_cap
    refine ⟨hyt.1, ?_⟩
    have hleft := HasDerivAt.of_local_left_inverse (hy_cont ht_cap) (hΦ_deriv _ hyt.1)
      (hg_pos _ hyt.1).ne' ?_
    · convert hleft using 1
      dsimp only [g]
      rw [inv_inv]
    · filter_upwards [Iio_mem_nhds ht_cap] with s hs
      exact hy_eq hs
  have hy_tend : Tendsto yFun atBot (𝓝 a₀) := by
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    rw [eventually_atBot]
    let yε : ℝ := a₀ + min (ε / 2) ((x - a₀) / 2)
    have hyε_gt : a₀ < yε := by
      dsimp only [yε]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr ha))]
    refine ⟨min 0 (Φ yε - 1), fun t ht ↦ ?_⟩
    have ht_le : t ≤ 0 := ht.trans (min_le_left _ _)
    have ht_cap : t < cap := lt_of_le_of_lt ht_le hcap_pos
    have hyt := hy_mem ht_cap
    have hΦ_lt : Φ (yFun t) < Φ yε := by
      rw [hy_eq ht_cap]
      linarith [ht.trans (min_le_right 0 (Φ yε - 1))]
    have hy_lt : yFun t < yε := (hΦ_mono.lt_iff_lt hyt.1 hyε_gt).mp hΦ_lt
    have hy_dist : yFun t - a₀ < ε / 2 := by
      have : yε - a₀ ≤ ε / 2 := by
        dsimp only [yε]; linarith [min_le_left (ε / 2) ((x - a₀) / 2)]
      linarith
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hyt.1)]
    linarith
  exact ⟨yFun, hy0, hy_deriv, hy_tend⟩

private lemma isIntegralCurveOn_real_pearcey_pi_div_two
    {yFun : ℝ → ℝ} (hy_deriv : ∀ t ≤ 0, HasDerivAt yFun (4 * (yFun t) ^ 3 + 1) t) :
    IsIntegralCurveOn (fun t ↦ realToComplex 1 (toLp 2 ![yFun t]))
      (fun _ z ↦ -gradient (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) z)
      (Iic 0) := by
  intro t ht
  let e : ℝ →L[ℝ] EuclideanSpace ℂ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (complexBasisVec 1 0)
  have he_apply : ∀ r : ℝ, e r = realToComplex 1 (toLp 2 ![r]) := by
    intro r
    ext i
    rw [Subsingleton.elim i 0]
    simp [e, complexBasisVec_apply, realToComplex_apply]
  have hcomp : HasDerivAt (fun s ↦ realToComplex 1 (toLp 2 ![yFun s]))
      (e (4 * (yFun t) ^ 3 + 1)) t := by
    simpa only [Function.comp_def, he_apply] using e.hasFDerivAt.comp_hasDerivAt t (hy_deriv t ht)
  refine hcomp.hasDerivWithinAt.congr_deriv ?_
  ext i
  rw [Subsingleton.elim i 0, PiLp.neg_apply, gradient_rotatedActionRe_pi_div_two_pearceyZeroOne]
  have h0 : (realToComplex 1 (toLp 2 ![yFun t])) 0 = ((yFun t : ℝ) : ℂ) := by
    simp [realToComplex_apply]
  rw [h0]
  have hstar : star (4 * ((yFun t : ℝ) : ℂ) ^ 3 + 1) =
      ((4 * (yFun t) ^ 3 + 1 : ℝ) : ℂ) := by
    norm_cast
    exact Complex.conj_ofReal _
  rw [hstar, neg_neg, he_apply]
  simp [realToComplex_apply]

/-- **Exact 1D Pearcey $(0, 1)$ Lefschetz Thimble Decomposition at $\theta = \pi / 2$**: proving
directly from the Cauchy--Riemann gradient-flow ODE `IsIntegralCurveOn` that the steepest descent
manifold $\mathcal{J}_0(\pi / 2)$ of the real saddle $u_0 = -(1/4)^{1/3}$ coincides identically
with the real integration contour $\mathbb{R} \subset \mathbb{C}$, while the non-real saddles
have empty real intersection $\mathcal{J}_{1,2}(\pi / 2) \cap \mathbb{R} = \emptyset$. -/
theorem pearceyZeroOne_steepestDescent_pi_div_two_eq_realLocus :
    steepestDescentManifold (pearceyCatastrophe 0 1) (Real.pi / 2) (pearceyZeroOneSaddle 0) =
        realLocus 1 ∧
      steepestDescentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle 1) ∩ realLocus 1 = ∅ ∧
      steepestDescentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle 2) ∩ realLocus 1 = ∅ := by
  have hf : Differentiable ℂ (pearceyCatastrophe 0 1) :=
    pearceyZeroOne_contDiff.differentiable (by decide)
  have hC2 : ContDiff ℝ 2 (rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2)) :=
    contDiff_real_rotatedActionRe pearceyZeroOne_contDiff (Real.pi / 2)
  have hS : IsSchwarzSymmetric (pearceyCatastrophe 0 1) := pearceyZeroOne_isSchwarzSymmetric
  let x₀ : ℝ := -((4 : ℝ)⁻¹ ^ (1 / 3 : ℝ))
  have hx₀_cubed : 4 * x₀ ^ 3 + 1 = 0 := pearceyZeroOne_real_cubed_eq
  have hx₀_neg : x₀ < 0 := by
    dsimp only [x₀]
    linarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (4 : ℝ)⁻¹) (1 / 3 : ℝ)]
  have hJ0 : steepestDescentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
      (pearceyZeroOneSaddle 0) = realLocus 1 := by
    ext z₀
    constructor
    · intro hz₀
      rcases hz₀ with ⟨γ, hγ, hγ0, hlim⟩
      by_contra hz_not_real
      have hv0 : (z₀ 0).im ≠ 0 := by
        intro him
        apply hz_not_real
        refine mem_realLocus_iff.mpr ⟨toLp 2 ![(z₀ 0).re], ?_⟩
        ext i
        rw [Subsingleton.elim i 0]
        simp [realToComplex_apply, Complex.ext_iff, him]
      let u₀ : ℝ := (z₀ 0).re
      let v₀ : ℝ := (z₀ 0).im
      have him_eq : rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) z₀ =
          rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) (pearceyZeroOneSaddle 0) :=
        rotatedActionIm_eq_of_mem_steepestDescent hf ⟨γ, hγ, hγ0, hlim⟩
      have him_saddle :
          rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) (pearceyZeroOneSaddle 0) = 0 := by
        rw [rotatedActionIm_pi_div_two]
        simp only [pearceyCatastrophe_apply, pearceyZeroOneSaddle_apply,
          pearceyZeroOneRoot_zero]
        norm_cast
        simp
      have him_z₀ : rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) z₀ =
          -(v₀ * (4 * u₀ ^ 3 - 4 * u₀ * v₀ ^ 2 + 1)) := by
        rw [rotatedActionIm_pi_div_two]
        have hz_eq : z₀ 0 = (u₀ : ℂ) + (v₀ : ℂ) * Complex.I := (Complex.re_add_im (z₀ 0)).symm
        rw [pearceyCatastrophe_apply, hz_eq, complex_pow_four_val]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
          mul_zero, mul_one, zero_mul, add_zero, zero_add]
        ring
      rw [him_z₀, him_saddle] at him_eq
      have hcubic_uv : 4 * u₀ ^ 3 - 4 * u₀ * v₀ ^ 2 + 1 = 0 := by
        have hmul : v₀ * (4 * u₀ ^ 3 - 4 * u₀ * v₀ ^ 2 + 1) = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hv0
      by_cases hu₀ : u₀ < 0
      · have hre_le : rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2) z₀ ≤
            rotatedActionRe (pearceyCatastrophe 0 1) (Real.pi / 2) (pearceyZeroOneSaddle 0) :=
          rotatedActionRe_le_of_mem_steepestDescent hf ⟨γ, hγ, hγ0, hlim⟩
        rw [rotatedActionRe_pi_div_two, rotatedActionRe_pi_div_two, neg_le_neg_iff] at hre_le
        have hre_z₀ : (pearceyCatastrophe 0 1 z₀).re =
            u₀ ^ 4 - 6 * u₀ ^ 2 * v₀ ^ 2 + v₀ ^ 4 + u₀ := by
          have hz_eq : z₀ 0 = (u₀ : ℂ) + (v₀ : ℂ) * Complex.I := (Complex.re_add_im (z₀ 0)).symm
          rw [pearceyCatastrophe_apply, hz_eq, complex_pow_four_val]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
            mul_zero, sub_zero, zero_mul, add_zero]
          ring
        have hre_sad : (pearceyCatastrophe 0 1 (pearceyZeroOneSaddle 0)).re = x₀ ^ 4 + x₀ := by
          simp only [pearceyCatastrophe_apply, pearceyZeroOneSaddle_apply,
            pearceyZeroOneRoot_zero, x₀]
          norm_cast
          ring
        rw [hre_z₀, hre_sad] at hre_le
        have hv_sq : 4 * u₀ * v₀ ^ 2 = 4 * u₀ ^ 3 + 1 := by linarith
        have h4u_pos : 4 * u₀ ^ 3 + 1 < 0 := by
          have : 0 < v₀ ^ 2 := sq_pos_of_ne_zero hv0
          nlinarith [hu₀]
        have hu_lt_x : u₀ < x₀ := by
          by_contra hge
          have hle : x₀ ≤ u₀ := le_of_not_gt hge
          have hcub : x₀ ^ 3 ≤ u₀ ^ 3 := (by decide : Odd 3).pow_le_pow.mpr hle
          linarith [hx₀_cubed]
        have hquad_pos : 0 < u₀ ^ 2 - x₀ ^ 2 := by nlinarith [hu_lt_x, hx₀_neg]
        have hfac_pos :
            0 < 16 * (u₀ ^ 2 - x₀ ^ 2) * (2 * u₀ ^ 2 + x₀ ^ 2) ^ 2 :=
          mul_pos (mul_pos (by norm_num) hquad_pos) (sq_pos_of_ne_zero (by nlinarith [hx₀_neg]))
        have hid : 16 * u₀ ^ 2 * ((x₀ ^ 4 + x₀) - (u₀ ^ 4 - 6 * u₀ ^ 2 * v₀ ^ 2 + v₀ ^ 4 + u₀)) =
            16 * (u₀ ^ 2 - x₀ ^ 2) * (2 * u₀ ^ 2 + x₀ ^ 2) ^ 2 := by
          linear_combination (16 * u₀ ^ 2 * x₀ + 4 * x₀ ^ 3 - 1) * hx₀_cubed -
            (4 * u₀ * v₀ ^ 2 + 4 * u₀ ^ 3 + 1 - 24 * u₀ ^ 3) * hv_sq
        have hneg_ge : 16 * u₀ ^ 2 * ((x₀ ^ 4 + x₀) -
            (u₀ ^ 4 - 6 * u₀ ^ 2 * v₀ ^ 2 + v₀ ^ 4 + u₀)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
      · have hu₀_ge : 0 ≤ u₀ := le_of_not_gt hu₀
        let uFn : ℝ → ℝ := fun t ↦ (γ t 0).re
        have hcoord : Continuous (fun z : EuclideanSpace ℂ (Fin 1) ↦ (z 0).re) :=
          Complex.continuous_re.comp (EuclideanSpace.proj (𝕜 := ℂ) 0).continuous
        have hu_cont : ContinuousOn uFn (Iic 0) := hcoord.comp_continuousOn hγ.continuousOn
        have hlim_u : Tendsto uFn atBot (𝓝 x₀) := by
          have hgoal := hcoord.continuousAt.tendsto.comp hlim
          have hsad : (pearceyZeroOneSaddle 0 0).re = x₀ := by
            simp [pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero, x₀]
          rw [hsad] at hgoal
          exact hgoal
        obtain ⟨tneg, htneg_u, htneg_le⟩ :=
          ((hlim_u.eventually (Iio_mem_nhds hx₀_neg)).and (eventually_le_atBot 0)).exists
        have hu0_eq : uFn 0 = u₀ := by simp [uFn, hγ0, u₀]
        obtain ⟨t₁, ht₁, hu_t₁⟩ := intermediate_value_Icc htneg_le
          (hu_cont.mono Icc_subset_Iic_self)
          ⟨htneg_u.le, by rw [hu0_eq]; exact hu₀_ge⟩
        have him_t₁ : rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) (γ t₁) = 0 := by
          rw [rotatedActionIm_const_along_flow (convex_Iic 0) hγ (fun t _ ↦ hf (γ t))
            ht₁.2 le_rfl, hγ0, him_z₀]
          linarith [him_eq, him_saddle]
        have him_t₁_eval : rotatedActionIm (pearceyCatastrophe 0 1) (Real.pi / 2) (γ t₁) =
            -((γ t₁ 0).im * (4 * (uFn t₁) ^ 3 - 4 * (uFn t₁) * (γ t₁ 0).im ^ 2 + 1)) := by
          rw [rotatedActionIm_pi_div_two]
          have hzt : γ t₁ 0 = (uFn t₁ : ℂ) + ((γ t₁ 0).im : ℂ) * Complex.I :=
            (Complex.re_add_im (γ t₁ 0)).symm
          rw [pearceyCatastrophe_apply, hzt, complex_pow_four_val]
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
            mul_zero, mul_one, zero_mul, add_zero, zero_add]
          ring
        rw [him_t₁_eval, hu_t₁] at him_t₁
        have him_zero : (γ t₁ 0).im = 0 := by linarith
        have ht₁_real : γ t₁ ∈ realLocus 1 := by
          refine mem_realLocus_iff.mpr ⟨toLp 2 ![uFn t₁], ?_⟩
          ext i
          rw [Subsingleton.elim i 0]
          simp [realToComplex_apply, Complex.ext_iff, uFn, him_zero]
        have hz_real : z₀ ∈ realLocus 1 := by
          rw [← hγ0]
          exact mem_realLocus_at_zero_of_mem_realLocus_le hC2 hS hγ ht₁.2 ht₁_real
        exact hz_not_real hz_real
    · intro hz₀
      rcases mem_realLocus_iff.mp hz₀ with ⟨x_vec, rfl⟩
      let x : ℝ := x_vec 0
      have hvec_eq : realToComplex 1 x_vec = realToComplex 1 (toLp 2 ![x]) := by
        ext i; rw [Subsingleton.elim i 0]; simp [realToComplex_apply, x]
      rw [hvec_eq]
      rcases lt_trichotomy x x₀ with hlt | heq | hgt
      · let vtilde : ℝ → ℝ := fun u ↦ 4 * u ^ 3 - 1
        let M : ℝ := |x| + |x₀| + 1
        let C : ℝ := 4 * (M ^ 2 + M * |x₀| + x₀ ^ 2)
        have hC_pos : 0 < C := by
          have hM : 0 < M := by positivity
          have : 0 < M ^ 2 + M * |x₀| + x₀ ^ 2 := by nlinarith [abs_nonneg x₀]
          linarith
        have hv_cont : Continuous vtilde := by fun_prop
        have hv_pos : ∀ u, -x₀ < u → 0 < vtilde u := by
          intro u hu
          have hcu : (-x₀) ^ 3 < u ^ 3 := (by decide : Odd 3).pow_lt_pow.mpr hu
          have hneg_cubed : 4 * (-x₀) ^ 3 - 1 = 0 := by linarith [hx₀_cubed]
          dsimp only [vtilde]
          linarith
        have hv_le : ∀ u ∈ Ioc (-x₀) (-x), vtilde u ≤ C * (u - -x₀) := by
          intro u hu
          have hu_abs : |u| ≤ M := by
            rw [abs_le]
            have hx_abs : -x ≤ |x| := neg_le_abs x
            have hneg_x₀ : -|x₀| ≤ -x₀ := neg_le_neg (le_abs_self x₀)
            have hlt_M : -x ≤ M := by dsimp only [M]; linarith [abs_nonneg x₀]
            have hgt_M : -M ≤ -x₀ := by dsimp only [M]; linarith [abs_nonneg x]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hfac : vtilde u = 4 * (u - -x₀) * (u ^ 2 - u * x₀ + x₀ ^ 2) := by
            dsimp only [vtilde]
            linear_combination -hx₀_cubed
          have hquad_le : u ^ 2 - u * x₀ + x₀ ^ 2 ≤ M ^ 2 + M * |x₀| + x₀ ^ 2 := by
            have hu2 : u ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hu_abs]
            have hux : -(u * x₀) ≤ M * |x₀| := by
              calc -(u * x₀) ≤ |u * x₀| := neg_le_abs _
                _ = |u| * |x₀| := abs_mul u x₀
                _ ≤ M * |x₀| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg x₀)
            linarith
          have hstep : 4 * (u - -x₀) * (u ^ 2 - u * x₀ + x₀ ^ 2) ≤
              4 * (u - -x₀) * (M ^ 2 + M * |x₀| + x₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hquad_le (by linarith [hu.1])
          rw [hfac]
          linarith
        obtain ⟨ytilde, hy0, hy_deriv, hy_tend⟩ :=
          exists_real_integralCurve_gt_general (by linarith : -x₀ < -x) hv_cont hv_pos hC_pos hv_le
        let yFun : ℝ → ℝ := fun t ↦ -(ytilde t)
        have hderiv : ∀ t ≤ 0, HasDerivAt yFun (4 * (yFun t) ^ 3 + 1) t := by
          intro t ht
          have hd := (hy_deriv t ht).2.neg
          convert hd using 1
          dsimp only [yFun, vtilde]
          ring
        refine ⟨fun t ↦ realToComplex 1 (toLp 2 ![yFun t]),
          isIntegralCurveOn_real_pearcey_pi_div_two hderiv, ?_, ?_⟩
        · simp [yFun, hy0]
        · have hlim_y : Tendsto yFun atBot (𝓝 x₀) := by
            simpa [yFun] using hy_tend.neg
          have hpeq : realToComplex 1 (toLp 2 ![x₀]) = pearceyZeroOneSaddle 0 := by
            ext i; rw [Subsingleton.elim i 0]; simp [realToComplex_apply,
              pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero, x₀]
          have hmap : Tendsto (fun r : ℝ ↦ realToComplex 1 (toLp 2 ![r])) (𝓝 x₀)
              (𝓝 (pearceyZeroOneSaddle 0)) := by
            rw [← hpeq]
            exact continuous_realToComplex_toLp.continuousAt.tendsto
          exact hmap.comp hlim_y
      · have hpeq : realToComplex 1 (toLp 2 ![x]) = pearceyZeroOneSaddle 0 := by
          ext i; rw [Subsingleton.elim i 0]; simp [realToComplex_apply,
            pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero, x₀, heq]
        rw [hpeq]
        exact mem_steepestDescent_self
          ((isHolomorphicCriticalPoint_pearceyZeroOne_iff _).mpr ⟨0, rfl⟩) (Real.pi / 2)
      · let vfun : ℝ → ℝ := fun u ↦ 4 * u ^ 3 + 1
        let M : ℝ := |x| + |x₀| + 1
        let C : ℝ := 4 * (M ^ 2 + M * |x₀| + x₀ ^ 2)
        have hC_pos : 0 < C := by
          have hM : 0 < M := by positivity
          have : 0 < M ^ 2 + M * |x₀| + x₀ ^ 2 := by nlinarith [abs_nonneg x₀]
          linarith
        have hv_cont : Continuous vfun := by fun_prop
        have hv_pos : ∀ u, x₀ < u → 0 < vfun u := by
          intro u hu
          have hcu : x₀ ^ 3 < u ^ 3 := (by decide : Odd 3).pow_lt_pow.mpr hu
          dsimp only [vfun]
          linarith [hx₀_cubed]
        have hv_le : ∀ u ∈ Ioc x₀ x, vfun u ≤ C * (u - x₀) := by
          intro u hu
          have hu_abs : |u| ≤ M := by
            rw [abs_le]
            have hle_M : x ≤ M :=
              le_trans (le_abs_self x) (by dsimp only [M]; linarith [abs_nonneg x₀])
            have hneg_M : -M ≤ x₀ := by dsimp only [M]; linarith [neg_le_abs x₀, abs_nonneg x]
            exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hfac : vfun u = 4 * (u - x₀) * (u ^ 2 + u * x₀ + x₀ ^ 2) := by
            dsimp only [vfun]
            linear_combination hx₀_cubed
          have hquad_le : u ^ 2 + u * x₀ + x₀ ^ 2 ≤ M ^ 2 + M * |x₀| + x₀ ^ 2 := by
            have hu2 : u ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hu_abs]
            have hux : u * x₀ ≤ M * |x₀| := by
              calc u * x₀ ≤ |u * x₀| := le_abs_self _
                _ = |u| * |x₀| := abs_mul u x₀
                _ ≤ M * |x₀| := mul_le_mul_of_nonneg_right hu_abs (abs_nonneg x₀)
            linarith
          have hstep : 4 * (u - x₀) * (u ^ 2 + u * x₀ + x₀ ^ 2) ≤
              4 * (u - x₀) * (M ^ 2 + M * |x₀| + x₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hquad_le (by linarith [hu.1])
          rw [hfac]
          linarith
        obtain ⟨yFun, hy0, hy_deriv, hy_tend⟩ :=
          exists_real_integralCurve_gt_general hgt hv_cont hv_pos hC_pos hv_le
        refine ⟨fun t ↦ realToComplex 1 (toLp 2 ![yFun t]),
          isIntegralCurveOn_real_pearcey_pi_div_two (fun t ht ↦ (hy_deriv t ht).2),
          by simp [hy0], ?_⟩
        have hpeq : realToComplex 1 (toLp 2 ![x₀]) = pearceyZeroOneSaddle 0 := by
          ext i; rw [Subsingleton.elim i 0]; simp [realToComplex_apply,
            pearceyZeroOneSaddle_apply, pearceyZeroOneRoot_zero, x₀]
        have hmap : Tendsto (fun r : ℝ ↦ realToComplex 1 (toLp 2 ![r])) (𝓝 x₀)
            (𝓝 (pearceyZeroOneSaddle 0)) := by
          rw [← hpeq]
          exact continuous_realToComplex_toLp.continuousAt.tendsto
        exact hmap.comp hy_tend
  exact ⟨hJ0,
    steepestDescent_pi_div_two_inter_realLocus_eq_empty hC2 hS
      pearceyZeroOneSaddle_one_not_mem_realLocus,
    steepestDescent_pi_div_two_inter_realLocus_eq_empty hC2 hS
      pearceyZeroOneSaddle_two_not_mem_realLocus⟩

/-- **Unconditional Geometric-Seed Pearcey $(0, 1)$ South-East Rule Theorem**: defining the
Euclidean seed weight $n_0(j) = \mathbf{1}_{\mathcal{K}_j(\pi / 2) \cap \mathbb{R} \neq \emptyset}
\cdot w_j$ directly from the $\theta = \pi / 2$ Cauchy--Riemann dual-thimble intersection
(`pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus`) forces $n_0 = ![w_0, 0, 0]$
unconditionally; when $w_0 \neq 0$ and $K_{02} \neq 0$, `southEastRule` produces weights
$(w_0, 0, w_0 K_{02})$ and relevant set `{0, 2}`. -/
theorem southEastRule_pearceyZeroOne_unconditional {K : Fin 3 → Fin 3 → ℤ} {w : Fin 3 → ℤ}
    (hK02 : K 0 2 ≠ 0) (hw0 : w 0 ≠ 0) :
    let t : Fin 3 → ℂ := fun j ↦ borelValue (pearceyCatastrophe 0 1) (pearceyZeroOneSaddle j)
    let n₀ : Fin 3 → ℤ := fun j ↦
      @ite ℤ
        ((steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
          (pearceyZeroOneSaddle j) ∩ realLocus 1).Nonempty)
        (Classical.propDecidable _) (w j) 0
    n₀ = ![w 0, 0, 0] ∧
      activeStokesAngles t K = {Real.pi / 3} ∧
      southEastRule t K n₀ 0 = w 0 ∧ southEastRule t K n₀ 1 = 0 ∧
      southEastRule t K n₀ 2 = w 0 * K 0 2 ∧
      {j : Fin 3 | IsRelevantWeight (southEastRule t K n₀ j)} = {0, 2} := by
  classical
  intro t n₀
  obtain ⟨h0, h1, h2⟩ := pearceyZeroOne_steepestAscent_pi_div_two_inter_realLocus
  have hn0 : n₀ = ![w 0, 0, 0] := by
    ext j
    fin_cases j
    · simp [n₀, h0]
    · simp [n₀, h1]
    · simp [n₀, h2]
  have hsupp : ∀ j : Fin 3, n₀ j ≠ 0 →
      (steepestAscentManifold (pearceyCatastrophe 0 1) (Real.pi / 2)
        (pearceyZeroOneSaddle j) ∩ realLocus 1).Nonempty := by
    intro j hj
    dsimp only [n₀] at hj
    split_ifs at hj with hinter
    · exact hinter
    · exact False.elim (hj rfl)
  have hn0_val : n₀ 0 = w 0 := by simp [hn0]
  obtain ⟨_, _, hact, hw_eq0, hw_eq1, hw_eq2, hrel⟩ :=
    southEastRule_pearceyZeroOne_of_ascent_support hK02 (by simpa [hn0_val] using hw0) hsupp
  rw [hn0_val] at hw_eq0 hw_eq2
  exact ⟨hn0, hact, hw_eq0, hw_eq1, hw_eq2, hrel⟩

end

end Papers.arxiv_2606_28271
