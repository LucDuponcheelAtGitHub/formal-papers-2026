module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672v2, https://arxiv.org/abs/2610.32672v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2610_32672.Defs

import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Fourier-Localized Nonnegative Weights and Gap Separation (§3)
Formalizes Section 3 (`(3.1)`--`(3.11)` and `Lemma 3.1`)
of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even difference from a
uniform zeta-ratios conjecture* (`arXiv:2610.32672v2`).
-/
public section

open Complex Real Filter Set MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators FourierTransform Convolution ContDiff

namespace Papers.arxiv_2610_32672

/-! ### Smooth Compactly Supported Bump Function `b` (`(3.2)`) -/

/-- Bundled smooth bump data centered at `0` with inner radius `1/80` and outer radius `1/40`. -/
@[expose] noncomputable def fourierBaseBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 80
  rOut := 1 / 40
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Explicit real, even smooth bump function `b ∈ C_c^∞((-1/40, 1/40))`. -/
@[expose] noncomputable def fourierBaseWeight (v : ℝ) : ℝ := fourierBaseBump v
/-- Definitional unfolding of `fourierBaseWeight`. -/
theorem fourierBaseWeight_def (v : ℝ) : fourierBaseWeight v = fourierBaseBump v := rfl
/-- `fourierBaseWeight` is `C^∞` on `ℝ`. -/
theorem fourierBaseWeight_contDiff : ContDiff ℝ (⊤ : ℕ∞) fourierBaseWeight :=
  fourierBaseBump.contDiff

/-- `fourierBaseWeight` has compact support. -/
theorem fourierBaseWeight_hasCompactSupport : HasCompactSupport fourierBaseWeight :=
  fourierBaseBump.hasCompactSupport

/-- `fourierBaseWeight` is even. -/
theorem fourierBaseWeight_even (v : ℝ) : fourierBaseWeight (-v) = fourierBaseWeight v :=
  fourierBaseBump.neg v

/-- `fourierBaseWeight` is nonnegative everywhere. -/
theorem fourierBaseWeight_nonneg (v : ℝ) : 0 ≤ fourierBaseWeight v := fourierBaseBump.nonneg
/-- `fourierBaseWeight v ≤ 1` for all `v : ℝ`. -/
theorem fourierBaseWeight_le_one (v : ℝ) : fourierBaseWeight v ≤ 1 := fourierBaseBump.le_one
/-- `fourierBaseWeight` is strictly positive on `(-1/40, 1/40)`. -/
theorem fourierBaseWeight_pos {v : ℝ} (hv : |v| < 1 / 40) : 0 < fourierBaseWeight v :=
  fourierBaseBump.pos_of_mem_ball
    (by simpa [Metric.mem_ball, Real.dist_eq, fourierBaseBump] using hv)

/-- `fourierBaseWeight` vanishes whenever `1/40 ≤ |v|`. -/
theorem fourierBaseWeight_eq_zero {v : ℝ} (hv : 1 / 40 ≤ |v|) : fourierBaseWeight v = 0 :=
  fourierBaseBump.zero_of_le_dist (by simpa [Real.dist_eq, fourierBaseBump] using hv)

/-- `fourierBaseWeight` is integrable on `ℝ`. -/
theorem fourierBaseWeight_integrable : Integrable fourierBaseWeight :=
  fourierBaseWeight_contDiff.continuous.integrable_of_hasCompactSupport
    fourierBaseWeight_hasCompactSupport

/-! ### General Parity & Rapid-Decay Helpers -/

private lemma im_ofReal_mul_exp_ofReal_mul_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]

private lemma re_ofReal_mul_exp_ofReal_mul_I (r θ : ℝ) :
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, sub_zero]

private lemma integral_eq_zero_of_odd {f : ℝ → ℝ} (hf : ∀ x : ℝ, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have h1 : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := integral_neg_eq_self f volume
  simp_rw [hf, integral_neg] at h1; linarith

private lemma integral_Ioi_eq_half_of_even {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_even : ∀ x : ℝ, f (-x) = f x) :
    ∫ x in Set.Ioi (0 : ℝ), f x = (1 / 2 : ℝ) * ∫ x : ℝ, f x := by
  have h_split : (∫ x in Set.Iic (0 : ℝ), f x) + ∫ x in Set.Ioi (0 : ℝ), f x = ∫ x : ℝ, f x := by
    simpa [Set.compl_Iic] using integral_add_compl measurableSet_Iic hf_int
  have h_ic : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ici (0 : ℝ), f x := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Set.Iic (0 : ℝ)).indicator f) volume]
    congr 1 with x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show -x ∈ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show x ∈ Set.Ici (0 : ℝ) by simp; linarith), hf_even]
    · rw [Set.indicator_of_notMem (show -x ∉ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show x ∉ Set.Ici (0 : ℝ) by simp; linarith)]
  rw [h_ic, integral_Ici_eq_integral_Ioi] at h_split; linarith

private lemma hasCompactSupport_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : HasCompactSupport f) (n : ℕ) : HasCompactSupport (iteratedDeriv n f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma integrable_iteratedDeriv_of_contDiff_compact {g : ℝ → ℂ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hcomp : HasCompactSupport g) (k : ℕ) :
    Integrable (iteratedDeriv k g) :=
  (hg.continuous_iteratedDeriv k (by simp)).integrable_of_hasCompactSupport
    (hasCompactSupport_iteratedDeriv hcomp k)

private lemma integrable_of_rapid_decay {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_decay : ∃ C > 0, ∀ t : ℝ, |t| ^ 2 * |f t| ≤ C) : Integrable f := by
  obtain ⟨C, _, hbound⟩ := hf_decay
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn
    hf_cont.norm.continuousOn
  let M := max (max M₀ C) 1
  have hMbound : ∀ t : ℝ, |f t| ≤ M := fun t ↦ by
    by_cases ht : |t| ≤ 1
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t (abs_le.mp ht) : |f t| ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at ht; have : 1 ≤ |t| ^ 2 := by nlinarith
      exact ((by nlinarith [abs_nonneg (f t)] : |f t| ≤ |t| ^ 2 * |f t|).trans
        (hbound t)).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine (integrable_inv_one_add_sq.const_mul (M + C)).mono hf_cont.aestronglyMeasurable ?_
  filter_upwards with t; have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < M + C),
    abs_of_pos (inv_pos.mpr hpos), le_mul_inv_iff₀ hpos,
    show |f t| * (1 + t ^ 2) = |f t| + |t| ^ 2 * |f t| by rw [sq_abs]; ring]
  linarith [hMbound t, hbound t]

private lemma integrable_real_sq_of_rapid_decay {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf1 : ∃ C₁ > 0, ∀ t : ℝ, |t| * |f t| ≤ C₁) : Integrable (fun t : ℝ ↦ f t ^ 2) := by
  obtain ⟨C₁, _, hb₁⟩ := hf1
  refine integrable_of_rapid_decay (hf_cont.pow 2) ⟨C₁ ^ 2 + 1, by positivity, fun t ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg (f t)),
    show |t| ^ 2 * f t ^ 2 = (|t| * |f t|) ^ 2 by rw [mul_pow, sq_abs, sq_abs]]
  linarith [pow_le_pow_left₀ (by positivity) (hb₁ t) 2]

private lemma integrable_cplx_exp_mul {f : ℝ → ℂ} (hf : Integrable f) (w : ℝ) :
    Integrable (fun t : ℝ ↦
      f t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ))) := by
  refine (hf.bdd_mul (c := 1) (by fun_prop : Continuous fun t : ℝ ↦
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [show (-2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * (t : ℂ)) =
        ((-2 * Real.pi * w * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])).congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)

private lemma fourierTransform_shift_exp (f : ℝ → ℂ) (a v : ℝ) :
    fourierTransform (fun t : ℝ ↦
      f t * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ))) v =
      fourierTransform f (v - a) := by
  rw [fourierTransform_def, fourierTransform_def]; congr 1 with t
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma integrableOn_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integralOn_sum_finset {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (A : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) A) :
    (∫ t in A, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in A, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k t hk ih =>
    simp only [Finset.sum_insert hk]; rw [integral_add (hf k (Finset.mem_insert_self k t))
        (integrableOn_sum_finset t f A fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fourier_neg_re_rapid_decay {gC : ℝ → ℂ}
    (hgC_top : ContDiff ℝ (⊤ : ℕ∞) gC) (hgC_comp : HasCompactSupport gC) (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |(𝓕 gC (-t)).re| ≤ C := by
  let C₀ := (∫ v, ‖gC v‖) + ((2 * Real.pi) ^ N)⁻¹ * ∫ v, ‖iteratedDeriv N gC v‖
  refine ⟨max C₀ 1, by positivity, fun t ↦ ?_⟩
  have h1 := Real.one_add_pow_mul_norm_fourier_le (n := N) (hgC_top.of_le (by simp))
    (fun k _ ↦ integrable_iteratedDeriv_of_contDiff_compact hgC_top hgC_comp k) (-t)
  rw [abs_neg] at h1
  have hre : |(𝓕 gC (-t)).re| ≤ ‖𝓕 gC (-t)‖ := Complex.abs_re_le_norm _
  exact (by nlinarith [abs_nonneg (𝓕 gC (-t)).re, norm_nonneg (𝓕 gC (-t)),
    pow_nonneg (abs_nonneg t) N] :
    |t| ^ N * |(𝓕 gC (-t)).re| ≤ (1 + |t| ^ N) * ‖𝓕 gC (-t)‖).trans (h1.trans (le_max_left _ _))

/-! ### Inverse Fourier Transform `k` and Modulated Bump `ℓ` (`(3.2)`) -/

/-- The inverse Fourier transform `k(t) = ∫ b(v) e^{2π i v t} dv` of `fourierBaseWeight`. -/
@[expose] noncomputable def fourierInvBump (t : ℝ) : ℝ :=
  (∫ v : ℝ, (fourierBaseWeight v : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))).re

/-- Definitional unfolding of `fourierInvBump`. -/ theorem fourierInvBump_def (t : ℝ) :
    fourierInvBump t =
      (∫ v : ℝ, (fourierBaseWeight v : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))).re := rfl

private lemma fourierInvBump_integrand_integrable (t : ℝ) :
    Integrable (fun v : ℝ ↦ (fourierBaseWeight v : ℂ) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))) :=
  ((Complex.continuous_ofReal.comp fourierBaseWeight_contDiff.continuous).mul
    (by fun_prop)).integrable_of_hasCompactSupport
    ((fourierBaseWeight_hasCompactSupport.comp_left Complex.ofReal_zero).mul_right)

/-- `fourierInvBump t` has zero imaginary part in the defining inverse Fourier integral. -/
theorem ofReal_fourierInvBump (t : ℝ) :
    (fourierInvBump t : ℂ) =
      ∫ v : ℝ, (fourierBaseWeight v : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) := by
  rw [fourierInvBump_def]; apply Complex.ext
  · simp
  · change (0 : ℝ) = Complex.imCLM (∫ v : ℝ, (fourierBaseWeight v : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)))
    rw [← Complex.imCLM.integral_comp_comm (fourierInvBump_integrand_integrable t)]
    simp only [Complex.imCLM_apply]; have him : (fun v : ℝ ↦ ((fourierBaseWeight v : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))).im) =
        fun v : ℝ ↦ fourierBaseWeight v * Real.sin (2 * Real.pi * v * t) := by
      ext v; rw [show (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) =
        ((2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact im_ofReal_mul_exp_ofReal_mul_I _ _
    rw [him]; exact (integral_eq_zero_of_odd fun v ↦ by
      rw [fourierBaseWeight_even, show 2 * Real.pi * (-v) * t = -(2 * Real.pi * v * t) by ring,
        Real.sin_neg, mul_neg]).symm

/-- Connection between `fourierInvBump` and Mathlib's inverse Fourier transform `𝓕⁻`. -/
theorem fourierInvBump_eq_fourierInv (t : ℝ) :
    (fourierInvBump t : ℂ) = 𝓕⁻ (fun v : ℝ ↦ (fourierBaseWeight v : ℂ)) t := by
  rw [ofReal_fourierInvBump, Real.fourierInv_eq']; congr 1 with v
  rw [smul_eq_mul, mul_comm, RCLike.inner_apply', conj_trivial]; congr 2; push_cast; ring

/-- `fourierInvBump` is even. -/
theorem fourierInvBump_even (t : ℝ) : fourierInvBump (-t) = fourierInvBump t := by
  apply Complex.ofReal_injective; rw [fourierInvBump_eq_fourierInv, fourierInvBump_eq_fourierInv,
    Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_comp_neg, neg_neg,
    show (fun x : ℝ ↦ (fourierBaseWeight (-x) : ℂ)) = fun x : ℝ ↦ (fourierBaseWeight x : ℂ) by
      ext x; simp [fourierBaseWeight_even]]

private lemma fourierInvBump_eq_re_fourier_neg :
    fourierInvBump =
      Complex.reCLM ∘ fun t : ℝ ↦ 𝓕 (fun v : ℝ ↦ (fourierBaseWeight v : ℂ)) (-t) := by
  ext t; exact congrArg (fun z : ℂ ↦ z.re)
    (by rw [← ofReal_fourierInvBump, fourierInvBump_eq_fourierInv, Real.fourierInv_eq_fourier_neg])

/-- `fourierInvBump` is `C^∞` on `ℝ`. -/
theorem fourierInvBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) fourierInvBump := by
  rw [fourierInvBump_eq_re_fourier_neg]
  refine Complex.reCLM.contDiff.comp ((Real.contDiff_fourier (N := ⊤) fun n _ ↦ ?_).comp
    contDiff_neg)
  exact ((continuous_norm.pow n).mul
    (Complex.continuous_ofReal.comp fourierBaseWeight_contDiff.continuous).norm
    ).integrable_of_hasCompactSupport
    ((fourierBaseWeight_hasCompactSupport.comp_left Complex.ofReal_zero).norm.mul_left)

/-- `fourierInvBump` decays faster than every polynomial power `|t|^N`. -/
theorem fourierInvBump_rapid_decay (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |fourierInvBump t| ≤ C := by
  simpa [fourierInvBump_eq_re_fourier_neg, Function.comp_def] using fourier_neg_re_rapid_decay
    (Complex.ofRealCLM.contDiff.comp fourierBaseWeight_contDiff)
    (fourierBaseWeight_hasCompactSupport.comp_left Complex.ofReal_zero) N

/-- `deriv fourierInvBump` decays faster than every polynomial power `|t|^N`. -/
theorem deriv_fourierInvBump_rapid_decay (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv fourierInvBump t| ≤ C := by
  let bC : ℝ → ℂ := fun v ↦ (fourierBaseWeight v : ℂ)
  let gC : ℝ → ℂ := fun v ↦ (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) * bC v
  have hbC_top : ContDiff ℝ (⊤ : ℕ∞) bC :=
    Complex.ofRealCLM.contDiff.comp fourierBaseWeight_contDiff
  have hbC_comp : HasCompactSupport bC :=
    fourierBaseWeight_hasCompactSupport.comp_left Complex.ofReal_zero
  have hvbC_int : Integrable (fun v : ℝ ↦ v • bC v) :=
    (continuous_id'.smul hbC_top.continuous).integrable_of_hasCompactSupport
      (hbC_comp.mono fun v hv hb ↦ hv (by simp [hb]))
  have hderiv_eq : ∀ t : ℝ, deriv fourierInvBump t = -(𝓕 gC (-t)).re := fun t ↦ by
    let F : ℝ → ℂ := 𝓕 bC
    have hd_base : HasDerivAt F
        (𝓕 (fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • bC x) (-t)) (-t) := by
      simpa [F] using Real.hasDerivAt_fourier
        (integrable_iteratedDeriv_of_contDiff_compact hbC_top hbC_comp 0) hvbC_int (-t)
    have hd0 : HasDerivAt (fun x : ℝ ↦ F (-x))
        ((-1 : ℝ) • 𝓕 (fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • bC x) (-t)) t :=
      show HasDerivAt (F ∘ Neg.neg) _ t from
        HasDerivAt.scomp (g₁ := F) t hd_base (hasDerivAt_neg t)
    have hd : HasDerivAt (fun x : ℝ ↦ F (-x)) (-(𝓕 gC (-t))) t := by
      rw [show (fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • bC x) = gC by
        ext x; simp [gC, bC, smul_eq_mul]] at hd0
      convert hd0 using 1; simp
    rw [fourierInvBump_eq_re_fourier_neg, (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd).deriv]
    simp
  obtain ⟨C, hC, hb⟩ := fourier_neg_re_rapid_decay
    ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul hbC_top) hbC_comp.mul_left N
  exact ⟨C, hC, fun t ↦ by simpa [hderiv_eq t] using hb t⟩

/-- The modulated odd Schwartz function `ℓ(t) = sin(π t / 5) * k(t)` in `(3.2)`. -/
@[expose] noncomputable def fourierModulatedBump (t : ℝ) : ℝ :=
  Real.sin (Real.pi * t / 5) * fourierInvBump t

/-- Definitional unfolding of `fourierModulatedBump`. -/
theorem fourierModulatedBump_def (t : ℝ) :
    fourierModulatedBump t = Real.sin (Real.pi * t / 5) * fourierInvBump t := rfl

/-- `fourierModulatedBump` is odd (`ℓ(-t) = -ℓ(t)`). -/ theorem fourierModulatedBump_odd (t : ℝ) :
    fourierModulatedBump (-t) = -fourierModulatedBump t := by
  rw [fourierModulatedBump_def, fourierModulatedBump_def,
    show Real.pi * (-t) / 5 = -(Real.pi * t / 5) by ring, Real.sin_neg,
    fourierInvBump_even, neg_mul]

/-- `fourierModulatedBump` is `C^∞` on `ℝ`. -/
theorem fourierModulatedBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) fourierModulatedBump :=
  (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const 5)).mul
    fourierInvBump_contDiff

/-- `fourierModulatedBump` decays faster than every polynomial power `|t|^N`. -/
theorem fourierModulatedBump_rapid_decay (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |fourierModulatedBump t| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := fourierInvBump_rapid_decay N
  refine ⟨C, hC, fun t ↦ ?_⟩; rw [fourierModulatedBump_def, abs_mul]
  calc |t| ^ N * (|Real.sin (Real.pi * t / 5)| * |fourierInvBump t|)
      ≤ |t| ^ N * (1 * |fourierInvBump t|) := by gcongr; exact Real.abs_sin_le_one _
    _ ≤ C := by simpa using hbound t

private lemma deriv_fourierModulatedBump_eq (t : ℝ) :
    deriv fourierModulatedBump t =
      (Real.pi / 5) * Real.cos (Real.pi * t / 5) * fourierInvBump t +
        Real.sin (Real.pi * t / 5) * deriv fourierInvBump t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / 5) (Real.pi / 5) t := by
    simpa using ((hasDerivAt_id t).const_mul Real.pi).div_const 5
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / 5))
      (Real.cos (Real.pi * t / 5) * (Real.pi / 5)) t :=
    show HasDerivAt (Real.sin ∘ fun x : ℝ ↦ Real.pi * x / 5) _ t from
      (Real.hasDerivAt_sin (Real.pi * t / 5)).comp t hlin
  have h2 := (fourierInvBump_contDiff.differentiable (by simp) t).hasDerivAt
  change deriv (fun x : ℝ ↦ Real.sin (Real.pi * x / 5) * fourierInvBump x) t = _
  rw [(h1.fun_mul h2).deriv]; ring

/-- `deriv fourierModulatedBump` decays faster than every polynomial power `|t|^N`. -/
theorem deriv_fourierModulatedBump_rapid_decay (N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv fourierModulatedBump t| ≤ C := by
  obtain ⟨C₁, _, hb₁⟩ := fourierInvBump_rapid_decay N
  obtain ⟨C₂, _, hb₂⟩ := deriv_fourierInvBump_rapid_decay N
  refine ⟨(Real.pi / 5) * C₁ + C₂, by positivity, fun t ↦ ?_⟩
  have habs : |deriv fourierModulatedBump t| ≤
      (Real.pi / 5) * |fourierInvBump t| + |deriv fourierInvBump t| := by
    rw [deriv_fourierModulatedBump_eq t]
    calc |(Real.pi / 5) * Real.cos (Real.pi * t / 5) * fourierInvBump t +
          Real.sin (Real.pi * t / 5) * deriv fourierInvBump t|
        ≤ (Real.pi / 5) * |Real.cos (Real.pi * t / 5)| * |fourierInvBump t| +
            |Real.sin (Real.pi * t / 5)| * |deriv fourierInvBump t| := by
          grw [abs_add_le, abs_mul, abs_mul, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 5)]
      _ ≤ (Real.pi / 5) * 1 * |fourierInvBump t| + 1 * |deriv fourierInvBump t| := by
          gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ = _ := by ring
  calc |t| ^ N * |deriv fourierModulatedBump t|
      ≤ |t| ^ N * ((Real.pi / 5) * |fourierInvBump t| + |deriv fourierInvBump t|) := by gcongr
    _ = (Real.pi / 5) * (|t| ^ N * |fourierInvBump t|) + |t| ^ N * |deriv fourierInvBump t| := by
        ring
    _ ≤ (Real.pi / 5) * C₁ + C₂ := by have := hb₁ t; have := hb₂ t; gcongr

/-- Linear vanishing bound `|ℓ(t)| ≤ C * |t|` for `fourierModulatedBump`. -/
theorem abs_fourierModulatedBump_le_mul_abs :
    ∃ C > 0, ∀ t : ℝ, |fourierModulatedBump t| ≤ C * |t| := by
  obtain ⟨C₀, _, hb₀⟩ := fourierInvBump_rapid_decay 0
  refine ⟨(Real.pi / 5) * C₀, by positivity, fun t ↦ ?_⟩; rw [fourierModulatedBump_def, abs_mul]
  have hsin : |Real.sin (Real.pi * t / 5)| ≤ (Real.pi / 5) * |t| :=
    Real.abs_sin_le_abs.trans_eq (by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 5)]; ring)
  calc |Real.sin (Real.pi * t / 5)| * |fourierInvBump t|
      ≤ ((Real.pi / 5) * |t|) * C₀ := by gcongr; simpa using hb₀ t
    _ = _ := by ring

/-! ### Self-Convolution `K = b * b` and Fourier Kernel `H = \widehat{\ell^2}` (`(3.4)`, `(3.6)`) -/

/-- The self-convolution `K(v) = (b * b)(v) = ∫ w, b(w) b(v - w) dw` in `(3.4)`. -/
@[expose] noncomputable def fourierBumpConv (v : ℝ) : ℝ :=
  ∫ w : ℝ, fourierBaseWeight w * fourierBaseWeight (v - w)

/-- Definitional unfolding of `fourierBumpConv`. -/ theorem fourierBumpConv_def (v : ℝ) :
    fourierBumpConv v = ∫ w : ℝ, fourierBaseWeight w * fourierBaseWeight (v - w) := rfl

private lemma fourierBumpConv_integrable (v : ℝ) :
    Integrable (fun w : ℝ ↦ fourierBaseWeight w * fourierBaseWeight (v - w)) := by
  refine (fourierBaseWeight_integrable.bdd_mul (c := 1)
    (fourierBaseWeight_contDiff.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)).congr
    (Filter.Eventually.of_forall fun w ↦ mul_comm _ _)
  dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]
  rw [Real.norm_eq_abs, abs_of_nonneg (fourierBaseWeight_nonneg _)]
  exact fourierBaseWeight_le_one _

/-- `fourierBumpConv` is nonnegative everywhere. -/
theorem fourierBumpConv_nonneg (v : ℝ) : 0 ≤ fourierBumpConv v :=
  integral_nonneg fun w ↦ mul_nonneg (fourierBaseWeight_nonneg w) (fourierBaseWeight_nonneg _)

/-- `fourierBumpConv` is even. -/
theorem fourierBumpConv_even (v : ℝ) : fourierBumpConv (-v) = fourierBumpConv v := by
  rw [fourierBumpConv_def, fourierBumpConv_def,
    ← integral_neg_eq_self (fun w : ℝ ↦ fourierBaseWeight w * fourierBaseWeight (-v - w)) volume]
  congr 1 with w
  rw [fourierBaseWeight_even w, show -v - -w = -(v - w) by ring, fourierBaseWeight_even]

/-- `fourierBumpConv` vanishes whenever `1/20 ≤ |v|`. -/
theorem fourierBumpConv_eq_zero {v : ℝ} (hv : 1 / 20 ≤ |v|) : fourierBumpConv v = 0 := by
  rw [fourierBumpConv_def]
  have hzero : (fun w : ℝ ↦ fourierBaseWeight w * fourierBaseWeight (v - w)) = 0 := by
    ext w; simp only [Pi.zero_apply]
    by_cases hw : 1 / 40 ≤ |w|
    · rw [fourierBaseWeight_eq_zero hw, zero_mul]
    · push Not at hw
      have hvw : 1 / 40 ≤ |v - w| := by
        have := abs_add_le w (v - w); simp at this; linarith
      rw [fourierBaseWeight_eq_zero hvw, mul_zero]
  simp [hzero]

/-- `fourierBumpConv` is strictly positive on `(-1/20, 1/20)`. -/
theorem fourierBumpConv_pos {v : ℝ} (hv : |v| < 1 / 20) : 0 < fourierBumpConv v := by
  refine integral_pos_of_integrable_nonneg_ne_zero
    (fourierBaseWeight_contDiff.continuous.mul
      (fourierBaseWeight_contDiff.continuous.comp (continuous_const.sub continuous_id)))
    (fourierBumpConv_integrable v)
    (fun w ↦ mul_nonneg (fourierBaseWeight_nonneg w) (fourierBaseWeight_nonneg _)) (x := v / 2) ?_
  have hv2 : |v / 2| < 1 / 40 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [show v - v / 2 = v / 2 by ring]
  exact mul_ne_zero (fourierBaseWeight_pos hv2).ne' (fourierBaseWeight_pos hv2).ne'

private lemma fourierBumpConv_eq_conv :
    fourierBumpConv = (fourierBaseWeight ⋆[ContinuousLinearMap.mul ℝ ℝ] fourierBaseWeight) := by
  ext v; simp [fourierBumpConv_def, convolution]

/-- `fourierBumpConv` is continuous on `ℝ`. -/
theorem fourierBumpConv_continuous : Continuous fourierBumpConv := by
  rw [fourierBumpConv_eq_conv]
  refine BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    ⟨1, ?_⟩ fourierBaseWeight_integrable fourierBaseWeight_contDiff.continuous
  rintro x ⟨w, hw⟩; dsimp at hw
  rw [← hw, abs_of_nonneg (fourierBaseWeight_nonneg w)]; exact fourierBaseWeight_le_one w

/-- `fourierBumpConv` has compact support. -/
theorem fourierBumpConv_hasCompactSupport : HasCompactSupport fourierBumpConv := by
  rw [fourierBumpConv_eq_conv]
  exact fourierBaseWeight_hasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ)
    fourierBaseWeight_hasCompactSupport

private lemma integrable_fourierInvBump_sq_cplx :
    Integrable (fun t : ℝ ↦ ((fourierInvBump t : ℂ) ^ 2)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := fourierInvBump_rapid_decay 1
  simpa [Complex.ofReal_pow] using Complex.ofRealCLM.integrable_comp
    (integrable_real_sq_of_rapid_decay fourierInvBump_contDiff.continuous
      ⟨C₁, hC₁, fun t ↦ by simpa using hb₁ t⟩)

private lemma fourier_fourierInvBump_sq (v : ℝ) :
    𝓕 (fun t : ℝ ↦ ((fourierInvBump t : ℂ) ^ 2)) v = (fourierBumpConv v : ℂ) := by
  let bC : ℝ → ℂ := fun w ↦ (fourierBaseWeight w : ℂ)
  have hbC_int : Integrable bC :=
    (Complex.continuous_ofReal.comp
      fourierBaseWeight_contDiff.continuous).integrable_of_hasCompactSupport
      (fourierBaseWeight_hasCompactSupport.comp_left Complex.ofReal_zero)
  let convC : ℝ → ℂ := bC ⋆[ContinuousLinearMap.mul ℂ ℂ] bC
  have hconvC_eq : convC = Complex.ofRealCLM ∘ fourierBumpConv := by
    ext w; simp only [Function.comp_apply, Complex.ofRealCLM_apply, convC, convolution,
      ContinuousLinearMap.mul_apply', bC, fourierBumpConv_def, ← Complex.ofReal_mul]
    exact Complex.ofRealCLM.integral_comp_comm (fourierBumpConv_integrable w)
  have hfour_convC : 𝓕 convC = fun w : ℝ ↦ ((fourierInvBump w : ℂ) ^ 2) := by
    ext w; rw [Real.fourier_mul_convolution_eq hbC_int hbC_int w, sq, fourierInvBump_eq_fourierInv,
      Real.fourierInv_eq_fourier_comp_neg,
      show (fun x : ℝ ↦ bC (-x)) = bC by ext x; simp [bC, fourierBaseWeight_even]]
  have hconvC_int : Integrable convC := hconvC_eq ▸ Complex.ofRealCLM.integrable_comp
    (fourierBumpConv_continuous.integrable_of_hasCompactSupport fourierBumpConv_hasCompactSupport)
  have hv := congrFun (Continuous.fourierInv_fourier_eq
    (hconvC_eq ▸ Complex.ofRealCLM.continuous.comp fourierBumpConv_continuous)
    hconvC_int (hfour_convC ▸ integrable_fourierInvBump_sq_cplx)) (-v)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg, hfour_convC, hconvC_eq] at hv
  simpa [fourierBumpConv_even] using hv

private lemma fourierTransform_lincomb_three {f : ℝ → ℂ} (hf : Integrable f)
    (c₀ c₁ c₂ a₁ a₂ v : ℝ) :
    fourierTransform (fun t : ℝ ↦ f t * ((c₀ : ℂ) +
      (c₁ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a₁ : ℂ) * (t : ℂ)) +
      (c₂ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a₂ : ℂ) * (t : ℂ)))) v =
    (c₀ : ℂ) * fourierTransform f v +
    (c₁ : ℂ) * fourierTransform f (v - a₁) +
    (c₂ : ℂ) * fourierTransform f (v - a₂) := by
  let e : ℝ → ℝ → ℂ := fun a t ↦
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (t : ℂ))
  have hi (w : ℝ) : Integrable (fun t : ℝ ↦ f t * e (-w) t) := by
    simpa [e] using integrable_cplx_exp_mul hf w
  have hi_shift (a : ℝ) : Integrable (fun t : ℝ ↦ (f t * e a t) * e (-v) t) := by
    have heq : (fun t : ℝ ↦ (f t * e a t) * e (-v) t) = fun t ↦ f t * e (-(v - a)) t := by
      ext t; dsimp only [e]; rw [mul_assoc, ← Complex.exp_add]; congr 3; push_cast; ring
    rw [heq]; exact hi (v - a)
  rw [fourierTransform_def]
  have hrew : (fun t : ℝ ↦ f t * ((c₀ : ℂ) + (c₁ : ℂ) * e a₁ t + (c₂ : ℂ) * e a₂ t) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ (c₀ : ℂ) * (f t * e (-v) t) + (c₁ : ℂ) * ((f t * e a₁ t) * e (-v) t) +
        (c₂ : ℂ) * ((f t * e a₂ t) * e (-v) t) := by
    ext t; have : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) = e (-v) t := by
      dsimp only [e]; congr 2; push_cast; ring
    rw [this]; ring
  rw [hrew,
    integral_add (f := fun t ↦ (c₀ : ℂ) * (f t * e (-v) t) + (c₁ : ℂ) * ((f t * e a₁ t) * e (-v) t))
      (g := fun t ↦ (c₂ : ℂ) * ((f t * e a₂ t) * e (-v) t))
      ((hi v).const_mul (c₀ : ℂ) |>.add ((hi_shift a₁).const_mul (c₁ : ℂ)))
      ((hi_shift a₂).const_mul (c₂ : ℂ)),
    integral_add (f := fun t ↦ (c₀ : ℂ) * (f t * e (-v) t))
      (g := fun t ↦ (c₁ : ℂ) * ((f t * e a₁ t) * e (-v) t))
      ((hi v).const_mul (c₀ : ℂ)) ((hi_shift a₁).const_mul (c₁ : ℂ)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hft (a : ℝ) : (∫ t : ℝ, (f t * e a t) * e (-v) t) = fourierTransform f (v - a) := by
    rw [← fourierTransform_shift_exp f a v, fourierTransform_def]
    congr 1 with t; dsimp only [e]; congr 2; push_cast; ring
  have hft0 : (∫ t : ℝ, f t * e (-v) t) = fourierTransform f v := by
    rw [fourierTransform_def]; congr 1 with t; dsimp only [e]; congr 2; push_cast; ring
  rw [hft0, hft a₁, hft a₂]

/-- The real-valued Fourier kernel `H(v) = \widehat{\ell^2}(v)` in `(3.2)`. -/
@[expose] noncomputable def fourierKernelH (v : ℝ) : ℝ :=
  (fourierTransform (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) v).re

/-- Definitional unfolding of `fourierKernelH`. -/ theorem fourierKernelH_def (v : ℝ) :
    fourierKernelH v =
      (fourierTransform (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) v).re := rfl

/-- Explicit convolution decomposition `(3.4)`:
`H(v) = (1/2) K(v) - (1/4) K(v - 1/5) - (1/4) K(v + 1/5)`. -/
theorem fourierKernelH_eq_conv (v : ℝ) :
    fourierKernelH v =
      (1 / 2 : ℝ) * fourierBumpConv v -
        (1 / 4 : ℝ) * fourierBumpConv (v - 1 / 5) -
        (1 / 4 : ℝ) * fourierBumpConv (v + 1 / 5) := by
  let sqK : ℝ → ℂ := fun t ↦ (fourierInvBump t : ℂ) ^ 2
  have hfn : (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) =
      fun t : ℝ ↦ sqK t * (((1 / 2 : ℝ) : ℂ) +
        ((-(1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 5 : ℝ) : ℂ) * (t : ℂ)) +
        ((-(1 / 4 : ℝ) : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 5 : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
    ext t
    have hsin_sq : ((Real.sin (Real.pi * t / 5) : ℂ) ^ 2) =
        (1 / 2 : ℂ) -
          (1 / 4 : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 5 : ℝ) : ℂ) * (t : ℂ)) -
          (1 / 4 : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 5 : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [Complex.ofReal_sin, show ((Real.pi * t / 5 : ℝ) : ℂ) =
        (Real.pi : ℂ) * (t : ℂ) / 5 by push_cast; ring, Complex.sin]
      have hz1 : Complex.exp ((Real.pi : ℂ) * (t : ℂ) / 5 * Complex.I) ^ 2 =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 5 : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hz2 : Complex.exp (-((Real.pi : ℂ) * (t : ℂ) / 5) * Complex.I) ^ 2 =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 5 : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hexp0 : Complex.exp (-((Real.pi : ℂ) * (t : ℂ) / 5) * Complex.I) *
          Complex.exp ((Real.pi : ℂ) * (t : ℂ) / 5 * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc ((Complex.exp (-((Real.pi : ℂ) * (t : ℂ) / 5) * Complex.I) -
              Complex.exp ((Real.pi : ℂ) * (t : ℂ) / 5 * Complex.I)) * Complex.I / 2) ^ 2
          = ((Complex.exp (-((Real.pi : ℂ) * (t : ℂ) / 5) * Complex.I) -
              Complex.exp ((Real.pi : ℂ) * (t : ℂ) / 5 * Complex.I)) ^ 2 * Complex.I ^ 2) / 4 := by
            ring
        _ = -(Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(1 / 5 : ℝ) : ℝ) : ℂ) * (t : ℂ)) -
              2 * (Complex.exp (-((Real.pi : ℂ) * (t : ℂ) / 5) * Complex.I) *
                Complex.exp ((Real.pi : ℂ) * (t : ℂ) / 5 * Complex.I)) +
              Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 / 5 : ℝ) : ℂ) * (t : ℂ))) / 4 := by
            rw [Complex.I_sq, sub_sq, hz1, hz2]; ring
        _ = _ := by rw [hexp0]; ring
    rw [fourierModulatedBump_def, Complex.ofReal_mul, mul_pow, hsin_sq]
    dsimp only [sqK]; push_cast; ring
  have hfour_sqK (w : ℝ) : fourierTransform sqK w = (fourierBumpConv w : ℂ) := by
    rw [← fourier_fourierInvBump_sq w, fourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
    congr 1 with t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  rw [fourierKernelH_def, hfn,
    fourierTransform_lincomb_three integrable_fourierInvBump_sq_cplx
      (1 / 2) (-(1 / 4)) (-(1 / 4)) (1 / 5) (-(1 / 5)) v,
    hfour_sqK, hfour_sqK, hfour_sqK, sub_neg_eq_add]
  simp; ring

private lemma integrable_fourierModulatedBump_sq_cplx :
    Integrable (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := fourierModulatedBump_rapid_decay 1
  simpa [Complex.ofReal_pow] using Complex.ofRealCLM.integrable_comp
    (integrable_real_sq_of_rapid_decay fourierModulatedBump_contDiff.continuous
      ⟨C₁, hC₁, fun t ↦ by simpa using hb₁ t⟩)

/-- `fourierTransform (ℓ^2) v` is purely real and equals `(fourierKernelH v : ℂ)`. -/
theorem ofReal_fourierKernelH (v : ℝ) :
    (fourierKernelH v : ℂ) =
      fourierTransform (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) v := by
  apply Complex.ext
  · simp [fourierKernelH_def]
  · change (0 : ℝ) = Complex.imCLM (fourierTransform
        (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) v)
    rw [fourierTransform_def, ← Complex.imCLM.integral_comp_comm
      (integrable_cplx_exp_mul integrable_fourierModulatedBump_sq_cplx v)]
    simp only [Complex.imCLM_apply]; have him : (fun t : ℝ ↦ (((fourierModulatedBump t) ^ 2 : ℂ) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))).im) =
        fun t : ℝ ↦ fourierModulatedBump t ^ 2 * Real.sin (-2 * Real.pi * v * t) := by
      ext t; rw [show (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) =
        ((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I by push_cast; ring, ← Complex.ofReal_pow]
      exact im_ofReal_mul_exp_ofReal_mul_I _ _
    rw [him]; exact (integral_eq_zero_of_odd fun t ↦ by
      rw [fourierModulatedBump_odd, neg_sq,
        show -2 * Real.pi * v * (-t) = -(-2 * Real.pi * v * t) by ring, Real.sin_neg, mul_neg]).symm

/-- `fourierKernelH` is even (`H(-v) = H(v)`). -/
theorem fourierKernelH_even (v : ℝ) : fourierKernelH (-v) = fourierKernelH v := by
  rw [fourierKernelH_eq_conv, fourierKernelH_eq_conv, fourierBumpConv_even v,
    show -v - 1 / 5 = -(v + 1 / 5) by ring, show -v + 1 / 5 = -(v - 1 / 5) by ring,
    fourierBumpConv_even (v + 1 / 5), fourierBumpConv_even (v - 1 / 5)]
  ring

/-- `fourierKernelH v = 0` whenever `1 / 4 < |v|` (`supp H ⊂ [-1/4, 1/4]`, `(3.6)`). -/
theorem fourierKernelH_eq_zero {v : ℝ} (hv : 1 / 4 < |v|) : fourierKernelH v = 0 := by
  rw [fourierKernelH_eq_conv]; have h2 : 1 / 20 ≤ |v - 1 / 5| := by
    have : |v| ≤ |v - 1 / 5| + |1 / 5| := by simpa using abs_add_le (v - 1 / 5) (1 / 5)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith
  have h3 : 1 / 20 ≤ |v + 1 / 5| := by
    have : |v| ≤ |v + 1 / 5| + |-(1 / 5 : ℝ)| := by simpa using abs_add_le (v + 1 / 5) (-(1 / 5))
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith
  rw [fourierBumpConv_eq_zero (by linarith), fourierBumpConv_eq_zero h2,
    fourierBumpConv_eq_zero h3]; ring

/-- `0 < fourierKernelH v` whenever `|v| < 1 / 20` (`(3.6)`). -/
theorem fourierKernelH_pos {v : ℝ} (hv : |v| < 1 / 20) : 0 < fourierKernelH v := by
  rw [fourierKernelH_eq_conv]; have h2 : 1 / 20 ≤ |v - 1 / 5| := by
    have : |(1 / 5 : ℝ)| ≤ |v| + |v - 1 / 5| := by
      simpa [abs_sub_comm] using abs_add_le v (1 / 5 - v)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith
  have h3 : 1 / 20 ≤ |v + 1 / 5| := by
    have : |(1 / 5 : ℝ)| ≤ |v| + |v + 1 / 5| := by simpa using abs_add_le (-v) (v + 1 / 5)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at this; linarith
  rw [fourierBumpConv_eq_zero h2, fourierBumpConv_eq_zero h3]; linarith [fourierBumpConv_pos hv]

/-- `0 < fourierKernelH 0` (`(3.6)`). -/
theorem fourierKernelH_zero_pos : 0 < fourierKernelH 0 := fourierKernelH_pos (by norm_num)
/-- `fourierKernelH` is `C^∞` on `ℝ`. -/
theorem fourierKernelH_contDiff : ContDiff ℝ (⊤ : ℕ∞) fourierKernelH := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ))) := by
    refine Real.contDiff_fourier (N := ⊤) fun n _ ↦ ?_
    obtain ⟨C₀, _, hb₀⟩ := fourierModulatedBump_rapid_decay 0
    obtain ⟨Cn, _, hbn⟩ := fourierModulatedBump_rapid_decay (n + 2)
    have hreal : Integrable (fun t : ℝ ↦ ‖t‖ ^ n * fourierModulatedBump t ^ 2) := by
      refine integrable_of_rapid_decay ((continuous_norm.pow n).mul
        (fourierModulatedBump_contDiff.continuous.pow 2)) ⟨Cn * C₀ + 1, by positivity, fun t ↦ ?_⟩
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
        abs_of_nonneg (sq_nonneg (fourierModulatedBump t))]
      calc |t| ^ 2 * (|t| ^ n * fourierModulatedBump t ^ 2)
          = (|t| ^ (n + 2) * |fourierModulatedBump t|) * |fourierModulatedBump t| := by
              rw [pow_add, ← sq_abs (fourierModulatedBump t)]; ring
        _ ≤ Cn * C₀ := mul_le_mul (hbn t) (by simpa using hb₀ t) (abs_nonneg _) (by positivity)
        _ ≤ Cn * C₀ + 1 := by linarith
    refine hreal.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← Complex.ofReal_pow (fourierModulatedBump t) 2, Complex.norm_real,
      Real.norm_eq_abs (fourierModulatedBump t ^ 2),
      abs_of_nonneg (sq_nonneg (fourierModulatedBump t))]
  have heq : fourierKernelH =
      Complex.reCLM ∘ 𝓕 (fun t : ℝ ↦ ((fourierModulatedBump t) ^ 2 : ℂ)) := by
    ext v; simp only [Function.comp_apply, Complex.reCLM_apply, fourierKernelH_def,
      fourierTransform_def, Real.fourier_real_eq_integral_exp_smul]
    congr 2 with t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  rw [heq]; exact Complex.reCLM.contDiff.comp h1

/-! ### Time Weights `g_±` and Shift Weight `a(u)` (`(3.2)`, `(3.5)`, `(3.7)`) -/

private noncomputable def signedTimeWeight (s : ℝ) (h : ℕ) (t : ℝ) : ℝ :=
  fourierModulatedBump t ^ 2 * (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t))

/-- The nonnegative time weight `g_+(t) = ℓ(t)^2 (1 + cos(2 π h t))` in `(3.2)`. -/
@[expose] noncomputable def timeWeightPlus (h : ℕ) (t : ℝ) : ℝ :=
  fourierModulatedBump t ^ 2 * (1 + Real.cos (2 * Real.pi * (h : ℝ) * t))

/-- Definitional unfolding of `timeWeightPlus`. -/ theorem timeWeightPlus_def (h : ℕ) (t : ℝ) :
    timeWeightPlus h t =
      fourierModulatedBump t ^ 2 * (1 + Real.cos (2 * Real.pi * (h : ℝ) * t)) := rfl

/-- The nonnegative time weight `g_-(t) = ℓ(t)^2 (1 - cos(2 π h t))` in `(3.2)`. -/
@[expose] noncomputable def timeWeightMinus (h : ℕ) (t : ℝ) : ℝ :=
  fourierModulatedBump t ^ 2 * (1 - Real.cos (2 * Real.pi * (h : ℝ) * t))

/-- Definitional unfolding of `timeWeightMinus`. -/ theorem timeWeightMinus_def (h : ℕ) (t : ℝ) :
    timeWeightMinus h t =
      fourierModulatedBump t ^ 2 * (1 - Real.cos (2 * Real.pi * (h : ℝ) * t)) := rfl

private lemma timeWeightPlus_eq_signed (h : ℕ) : timeWeightPlus h = signedTimeWeight 1 h := by
  ext t; simp [timeWeightPlus_def, signedTimeWeight]

private lemma timeWeightMinus_eq_signed (h : ℕ) : timeWeightMinus h = signedTimeWeight (-1) h := by
  ext t; simp [timeWeightMinus_def, signedTimeWeight, sub_eq_add_neg]

private lemma one_add_s_cos_bounds {s : ℝ} (hs : |s| ≤ 1) (θ : ℝ) :
    0 ≤ 1 + s * Real.cos θ ∧ 1 + s * Real.cos θ ≤ 2 := by
  have hcos : |s * Real.cos θ| ≤ 1 := by
    rw [abs_mul]; nlinarith [Real.abs_cos_le_one θ, abs_nonneg s]
  exact ⟨by linarith [(abs_le.mp hcos).1], by linarith [(abs_le.mp hcos).2]⟩

private lemma deriv_signedTimeWeight_eq (s : ℝ) (h : ℕ) (t : ℝ) :
    deriv (signedTimeWeight s h) t =
      2 * fourierModulatedBump t * deriv fourierModulatedBump t *
        (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t)) -
        s * fourierModulatedBump t ^ 2 *
          (Real.sin (2 * Real.pi * (h : ℝ) * t) * (2 * Real.pi * (h : ℝ))) := by
  have hl := (fourierModulatedBump_contDiff.differentiable (by simp) t).hasDerivAt
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * (h : ℝ) * x) (2 * Real.pi * (h : ℝ)) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (h : ℝ))
  have hc : HasDerivAt (fun x : ℝ ↦ 1 + s * Real.cos (2 * Real.pi * (h : ℝ) * x))
      (s * (-Real.sin (2 * Real.pi * (h : ℝ) * t) * (2 * Real.pi * (h : ℝ)))) t := by
    simpa using (((Real.hasDerivAt_cos _).comp t hlin).const_mul s).const_add (1 : ℝ)
  change deriv (fun x : ℝ ↦ fourierModulatedBump x ^ 2 *
      (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * x))) t = _
  rw [((hl.fun_pow 2).fun_mul hc).deriv]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private lemma abs_deriv_signedTimeWeight_bound {s : ℝ} (hs : |s| ≤ 1) (h : ℕ) (t : ℝ) :
    |deriv (signedTimeWeight s h) t| ≤
      4 * |fourierModulatedBump t| * |deriv fourierModulatedBump t| +
        2 * Real.pi * (h : ℝ) * |fourierModulatedBump t| * |fourierModulatedBump t| := by
  have hcos : |1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t)| ≤ 2 := by
    rw [abs_of_nonneg (one_add_s_cos_bounds hs _).1]; exact (one_add_s_cos_bounds hs _).2
  rw [deriv_signedTimeWeight_eq]
  calc |2 * fourierModulatedBump t * deriv fourierModulatedBump t *
          (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t)) -
        s * fourierModulatedBump t ^ 2 *
            (Real.sin (2 * Real.pi * (h : ℝ) * t) * (2 * Real.pi * (h : ℝ)))|
      ≤ 2 * |fourierModulatedBump t| * |deriv fourierModulatedBump t| * 2 +
          1 * (|fourierModulatedBump t| * |fourierModulatedBump t|) *
            (1 * (2 * Real.pi * (h : ℝ))) := by
        grw [abs_sub]; simp only [abs_mul, sq, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (h : ℝ))]
        gcongr; exact Real.abs_sin_le_one _
    _ = _ := by ring

private lemma signedTimeWeight_props {s : ℝ} (hs : |s| ≤ 1) (h : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (signedTimeWeight s h) ∧
    (∀ t : ℝ, signedTimeWeight s h (-t) = signedTimeWeight s h t) ∧
    (∀ t : ℝ, 0 ≤ signedTimeWeight s h t) ∧
    (∃ C > 0, ∀ t : ℝ, |signedTimeWeight s h t| ≤ C * t ^ 2) ∧
    (∃ C > 0, ∀ t : ℝ, |deriv (signedTimeWeight s h) t| ≤ C * |t|) ∧
    (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |signedTimeWeight s h t| ≤ C) ∧
    (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv (signedTimeWeight s h) t| ≤ C) := by
  have hnn : ∀ t, 0 ≤ signedTimeWeight s h t := fun t ↦
    mul_nonneg (sq_nonneg _) (one_add_s_cos_bounds hs _).1
  refine ⟨(fourierModulatedBump_contDiff.pow 2).mul (contDiff_const.add
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))),
    fun t ↦ by simp only [signedTimeWeight, fourierModulatedBump_odd, neg_sq,
      show 2 * Real.pi * (h : ℝ) * (-t) = -(2 * Real.pi * (h : ℝ) * t) by ring, Real.cos_neg],
    hnn, ?_, ?_, ?_, ?_⟩
  · obtain ⟨C₀, _, hb₀⟩ := abs_fourierModulatedBump_le_mul_abs
    refine ⟨2 * C₀ ^ 2, by positivity, fun t ↦ ?_⟩; rw [abs_of_nonneg (hnn t), signedTimeWeight]
    have hl : fourierModulatedBump t ^ 2 ≤ C₀ ^ 2 * t ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hb₀ t) 2; rwa [sq_abs, mul_pow, sq_abs] at h1
    exact (mul_le_mul hl (one_add_s_cos_bounds hs _).2 (one_add_s_cos_bounds hs _).1
      (by positivity)).trans_eq (by ring)
  · obtain ⟨C₀, _, hb₀⟩ := abs_fourierModulatedBump_le_mul_abs
    obtain ⟨Cd, _, hbd⟩ := deriv_fourierModulatedBump_rapid_decay 0
    obtain ⟨Cm, _, hbm⟩ := fourierModulatedBump_rapid_decay 0
    refine ⟨4 * C₀ * Cd + 2 * Real.pi * (h : ℝ) * C₀ * Cm + 1, by positivity, fun t ↦ ?_⟩
    have h1 := hb₀ t; have h2 : |deriv fourierModulatedBump t| ≤ Cd := by simpa using hbd t
    have h3 : |fourierModulatedBump t| ≤ Cm := by simpa using hbm t
    calc |deriv (signedTimeWeight s h) t|
        ≤ 4 * |fourierModulatedBump t| * |deriv fourierModulatedBump t| +
            2 * Real.pi * (h : ℝ) * |fourierModulatedBump t| * |fourierModulatedBump t| :=
          abs_deriv_signedTimeWeight_bound hs h t
      _ ≤ 4 * (C₀ * |t|) * Cd + 2 * Real.pi * (h : ℝ) * (C₀ * |t|) * Cm := by gcongr
      _ ≤ _ := by nlinarith [abs_nonneg t]
  · intro N; obtain ⟨C₀, _, hb₀⟩ := fourierModulatedBump_rapid_decay 0
    obtain ⟨CN, _, hbN⟩ := fourierModulatedBump_rapid_decay N
    refine ⟨2 * CN * C₀ + 1, by positivity, fun t ↦ ?_⟩
    rw [abs_of_nonneg (hnn t), signedTimeWeight]
    have h0 : |fourierModulatedBump t| ≤ C₀ := by simpa using hb₀ t
    have hN := hbN t
    have hb := one_add_s_cos_bounds hs (2 * Real.pi * (h : ℝ) * t)
    calc |t| ^ N * (fourierModulatedBump t ^ 2 * (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t)))
        = (|t| ^ N * |fourierModulatedBump t|) * |fourierModulatedBump t| *
            (1 + s * Real.cos (2 * Real.pi * (h : ℝ) * t)) := by rw [← sq_abs, sq]; ring
      _ ≤ CN * C₀ * 2 := by have := hb.1; have := hb.2; gcongr
      _ ≤ _ := by linarith
  · intro N; obtain ⟨C₀, _, hb₀⟩ := fourierModulatedBump_rapid_decay 0
    obtain ⟨CN, _, hbN⟩ := fourierModulatedBump_rapid_decay N
    obtain ⟨Cd, _, hbd⟩ := deriv_fourierModulatedBump_rapid_decay 0
    refine ⟨4 * CN * Cd + 2 * Real.pi * (h : ℝ) * CN * C₀ + 1, by positivity, fun t ↦ ?_⟩
    have h0 : |fourierModulatedBump t| ≤ C₀ := by simpa using hb₀ t
    have hN := hbN t; have h2 : |deriv fourierModulatedBump t| ≤ Cd := by simpa using hbd t
    calc |t| ^ N * |deriv (signedTimeWeight s h) t|
        ≤ 4 * (|t| ^ N * |fourierModulatedBump t|) * |deriv fourierModulatedBump t| +
            2 * Real.pi * (h : ℝ) * (|t| ^ N * |fourierModulatedBump t|) *
              |fourierModulatedBump t| := by
          grw [abs_deriv_signedTimeWeight_bound hs h t]; exact le_of_eq (by ring)
      _ ≤ 4 * CN * Cd + 2 * Real.pi * (h : ℝ) * CN * C₀ := by gcongr
      _ ≤ _ := by linarith

/-- `timeWeightPlus h` is `C^∞` on `ℝ`. -/
theorem timeWeightPlus_contDiff (h : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (timeWeightPlus h) :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).1

/-- `timeWeightMinus h` is `C^∞` on `ℝ`. -/
theorem timeWeightMinus_contDiff (h : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (timeWeightMinus h) :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).1

/-- `timeWeightPlus h` is even. -/
theorem timeWeightPlus_even (h : ℕ) (t : ℝ) : timeWeightPlus h (-t) = timeWeightPlus h t :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.1 t

/-- `timeWeightMinus h` is even. -/
theorem timeWeightMinus_even (h : ℕ) (t : ℝ) : timeWeightMinus h (-t) = timeWeightMinus h t :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.1 t

/-- `timeWeightPlus h` is nonnegative everywhere. -/
theorem timeWeightPlus_nonneg (h : ℕ) (t : ℝ) : 0 ≤ timeWeightPlus h t :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.1 t

/-- `timeWeightMinus h` is nonnegative everywhere. -/
theorem timeWeightMinus_nonneg (h : ℕ) (t : ℝ) : 0 ≤ timeWeightMinus h t :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.1 t

/-- `timeWeightPlus h` vanishes at `t = 0`. -/
@[simp] theorem timeWeightPlus_zero (h : ℕ) : timeWeightPlus h 0 = 0 := by
  simp [timeWeightPlus_def, fourierModulatedBump_def]

/-- `timeWeightMinus h` vanishes at `t = 0`. -/
@[simp] theorem timeWeightMinus_zero (h : ℕ) : timeWeightMinus h 0 = 0 := by
  simp [timeWeightMinus_def, fourierModulatedBump_def]

/-- `deriv (timeWeightPlus h) 0 = 0` (`(3.3)`). -/
@[simp] theorem deriv_timeWeightPlus_zero (h : ℕ) : deriv (timeWeightPlus h) 0 = 0 := by
  rw [timeWeightPlus_eq_signed, deriv_signedTimeWeight_eq]; simp [fourierModulatedBump_def]

/-- `deriv (timeWeightMinus h) 0 = 0` (`(3.3)`). -/
@[simp] theorem deriv_timeWeightMinus_zero (h : ℕ) : deriv (timeWeightMinus h) 0 = 0 := by
  rw [timeWeightMinus_eq_signed, deriv_signedTimeWeight_eq]; simp [fourierModulatedBump_def]

/-- Quadratic vanishing bound `|timeWeightPlus h t| ≤ C * t ^ 2` (`(3.3)`). -/
theorem abs_timeWeightPlus_le_mul_sq (h : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |timeWeightPlus h t| ≤ C * t ^ 2 :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.1

/-- Quadratic vanishing bound `|timeWeightMinus h t| ≤ C * t ^ 2` (`(3.3)`). -/
theorem abs_timeWeightMinus_le_mul_sq (h : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |timeWeightMinus h t| ≤ C * t ^ 2 :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.1

/-- Linear bound `|deriv (timeWeightPlus h) t| ≤ C * |t|` (`(3.3)`). -/
theorem abs_deriv_timeWeightPlus_le_mul_abs (h : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |deriv (timeWeightPlus h) t| ≤ C * |t| :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.1

/-- Linear bound `|deriv (timeWeightMinus h) t| ≤ C * |t|` (`(3.3)`). -/
theorem abs_deriv_timeWeightMinus_le_mul_abs (h : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |deriv (timeWeightMinus h) t| ≤ C * |t| :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.1

/-- `timeWeightPlus h` decays faster than every polynomial power `|t|^N`. -/
theorem timeWeightPlus_rapid_decay (h N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |timeWeightPlus h t| ≤ C :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.2.1 N

/-- `timeWeightMinus h` decays faster than every polynomial power `|t|^N`. -/
theorem timeWeightMinus_rapid_decay (h N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |timeWeightMinus h t| ≤ C :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.2.1 N

/-- `deriv (timeWeightPlus h)` decays faster than every polynomial power `|t|^N`. -/
theorem deriv_timeWeightPlus_rapid_decay (h N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv (timeWeightPlus h) t| ≤ C :=
  timeWeightPlus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.2.2 N

/-- `deriv (timeWeightMinus h)` decays faster than every polynomial power `|t|^N`. -/
theorem deriv_timeWeightMinus_rapid_decay (h N : ℕ) :
    ∃ C > 0, ∀ t : ℝ, |t| ^ N * |deriv (timeWeightMinus h) t| ≤ C :=
  timeWeightMinus_eq_signed h ▸ (signedTimeWeight_props (by norm_num) h).2.2.2.2.2.2 N

private lemma fourierTransform_signedTimeWeight (s : ℝ) (h : ℕ) (v : ℝ) :
    fourierTransform (fun t : ℝ ↦ (signedTimeWeight s h t : ℂ)) v =
      (fourierKernelH v : ℂ) +
        ((s : ℂ) / 2) * (fourierKernelH (v - (h : ℝ)) : ℂ) +
        ((s : ℂ) / 2) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
  let sqL : ℝ → ℂ := fun t ↦ ((fourierModulatedBump t) ^ 2 : ℂ)
  have hfn : (fun t : ℝ ↦ (signedTimeWeight s h t : ℂ)) =
      fun t : ℝ ↦ sqL t * (((1 : ℝ) : ℂ) +
        ((s / 2 : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℝ) : ℂ) * (t : ℂ)) +
        ((s / 2 : ℝ) : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(h : ℝ) : ℝ) : ℂ) * (t : ℂ))) := by
    ext t; have hcos_t : (Real.cos (2 * Real.pi * (h : ℝ) * t) : ℂ) =
        (1 / 2 : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((h : ℝ) : ℂ) * (t : ℂ)) +
        (1 / 2 : ℂ) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(h : ℝ) : ℝ) : ℂ) * (t : ℂ)) := by
      rw [Complex.ofReal_cos, show ((2 * Real.pi * (h : ℝ) * t : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) * ((h : ℝ) : ℂ) * (t : ℂ) by push_cast; ring, Complex.cos]
      have he1 : -(2 * (Real.pi : ℂ) * ((h : ℝ) : ℂ) * (t : ℂ)) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I * ((-(h : ℝ) : ℝ) : ℂ) * (t : ℂ) := by push_cast; ring
      have he2 : (2 * (Real.pi : ℂ) * ((h : ℝ) : ℂ) * (t : ℂ)) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I * ((h : ℝ) : ℂ) * (t : ℂ) := by ring
      rw [he1, he2]; ring
    simp only [signedTimeWeight, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add,
      Complex.ofReal_one, hcos_t]; dsimp only [sqL]; push_cast; ring
  rw [hfn, fourierTransform_lincomb_three integrable_fourierModulatedBump_sq_cplx 1 (s / 2) (s / 2)
    (h : ℝ) (-(h : ℝ)) v, sub_neg_eq_add,
    ← ofReal_fourierKernelH v, ← ofReal_fourierKernelH (v - (h : ℝ)),
    ← ofReal_fourierKernelH (v + (h : ℝ))]; push_cast; ring

/-- Fourier transform of `timeWeightPlus h` (`(3.5)`). -/
theorem fourierTransform_timeWeightPlus (h : ℕ) (v : ℝ) :
    fourierTransform (fun t : ℝ ↦ (timeWeightPlus h t : ℂ)) v =
      (fourierKernelH v : ℂ) +
        (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) +
        (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
  rw [timeWeightPlus_eq_signed, fourierTransform_signedTimeWeight]; simp

/-- Fourier transform of `timeWeightMinus h` (`(3.5)`). -/
theorem fourierTransform_timeWeightMinus (h : ℕ) (v : ℝ) :
    fourierTransform (fun t : ℝ ↦ (timeWeightMinus h t : ℂ)) v =
      (fourierKernelH v : ℂ) -
        (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) -
        (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
  rw [timeWeightMinus_eq_signed, fourierTransform_signedTimeWeight]
  simp only [Complex.ofReal_neg, Complex.ofReal_one]; ring

/-- At `v = 0` with `1 ≤ h`, both `\widehat{g_+}(0)` and `\widehat{g_-}(0)` equal `H(0)`. -/
theorem fourierTransform_timeWeight_zero {h : ℕ} (hh : 1 ≤ h) :
    fourierTransform (fun t : ℝ ↦ (timeWeightPlus h t : ℂ)) 0 = (fourierKernelH 0 : ℂ) ∧
    fourierTransform (fun t : ℝ ↦ (timeWeightMinus h t : ℂ)) 0 = (fourierKernelH 0 : ℂ) := by
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hh
  have h1 : 1 / 4 < |(0 : ℝ) - (h : ℝ)| := by
    rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; linarith
  have h2 : 1 / 4 < |(0 : ℝ) + (h : ℝ)| := by rw [zero_add, abs_of_pos (by positivity)]; linarith
  rw [fourierTransform_timeWeightPlus, fourierTransform_timeWeightMinus,
    fourierKernelH_eq_zero h1, fourierKernelH_eq_zero h2]; simp

/-- Outside the three `1/4`-intervals around `0`, `h`, `-h`, both `\widehat{g_±}(v)` vanish. -/
theorem fourierTransform_timeWeight_eq_zero_of_not_mem_support {h : ℕ} {v : ℝ}
    (hv1 : 1 / 4 < |v|) (hv2 : 1 / 4 < |v - (h : ℝ)|) (hv3 : 1 / 4 < |v + (h : ℝ)|) :
    fourierTransform (fun t : ℝ ↦ (timeWeightPlus h t : ℂ)) v = 0 ∧
    fourierTransform (fun t : ℝ ↦ (timeWeightMinus h t : ℂ)) v = 0 := by
  rw [fourierTransform_timeWeightPlus, fourierTransform_timeWeightMinus,
    fourierKernelH_eq_zero hv1, fourierKernelH_eq_zero hv2, fourierKernelH_eq_zero hv3]; simp

/-- On `[h - 1/4, h + 1/4]` with `1 ≤ h`, `\widehat{g_±}(v) = ± (1/2) H(v - h)`. -/
theorem fourierTransform_timeWeight_of_mem_side {h : ℕ} (hh : 1 ≤ h) {v : ℝ}
    (hv : |v - (h : ℝ)| ≤ 1 / 4) :
    fourierTransform (fun t : ℝ ↦ (timeWeightPlus h t : ℂ)) v =
      (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) ∧
    fourierTransform (fun t : ℝ ↦ (timeWeightMinus h t : ℂ)) v =
      -(1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) := by
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hh
  have hv_lo : (h : ℝ) - 1 / 4 ≤ v := by have := (abs_le.mp hv).1; linarith
  have h1 : 1 / 4 < |v| := by rw [abs_of_pos (by linarith)]; linarith
  have h3 : 1 / 4 < |v + (h : ℝ)| := by rw [abs_of_pos (by linarith)]; linarith
  rw [fourierTransform_timeWeightPlus, fourierTransform_timeWeightMinus,
    fourierKernelH_eq_zero h1, fourierKernelH_eq_zero h3]; exact ⟨by simp, by simp⟩

/-- The shift weight `a(u) = (1 / 2) H(h / u - h)` in `(3.7)`. -/
@[expose] noncomputable def shiftWeightA (h : ℕ) (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * fourierKernelH ((h : ℝ) / u - (h : ℝ))

/-- Definitional unfolding of `shiftWeightA`. -/ theorem shiftWeightA_def (h : ℕ) (u : ℝ) :
    shiftWeightA h u = (1 / 2 : ℝ) * fourierKernelH ((h : ℝ) / u - (h : ℝ)) := rfl

/-- `shiftWeightA h` is `C^∞` on `(0, ∞)`. -/ theorem shiftWeightA_contDiffOn (h : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (shiftWeightA h) (Set.Ioi 0) :=
  contDiffOn_const.mul (fourierKernelH_contDiff.comp_contDiffOn
    ((contDiffOn_const.div contDiffOn_id fun _ hx ↦ (Set.mem_Ioi.mp hx).ne').sub
      contDiffOn_const))

/-- `shiftWeightA h` is strictly positive on `Set.Ioo 1 (kappa h)` for `1 ≤ h` (`(3.7)`). -/
theorem shiftWeightA_pos {h : ℕ} (hh : 1 ≤ h) {u : ℝ} (hu : u ∈ Set.Ioo 1 (kappa h)) :
    0 < shiftWeightA h u := by
  rw [shiftWeightA_def]; have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hu2 : u < 1 + 1 / (25 * (h : ℝ)) := by simpa [kappa_def] using hu.2
  have hu_pos : 0 < u := by linarith [hu.1]
  have h_neg : (h : ℝ) / u - (h : ℝ) < 0 := by
    rw [sub_lt_zero, div_lt_iff₀ hu_pos]; nlinarith [hu.1]
  have h_lo : -(1 / 20 : ℝ) < (h : ℝ) / u - (h : ℝ) := by
    have h1 : (h : ℝ) - (h : ℝ) / u = (h : ℝ) * (u - 1) / u := by field_simp [hu_pos.ne']
    have h2 : (h : ℝ) * (u - 1) < 1 / 25 :=
      (mul_lt_mul_of_pos_left (show u - 1 < 1 / (25 * (h : ℝ)) by linarith) hh_pos).trans_eq
        (by field_simp [hh_pos.ne'])
    have h3 : (h : ℝ) * (u - 1) / u < 1 / 25 := by rw [div_lt_iff₀ hu_pos]; nlinarith [hu.1]
    linarith
  exact mul_pos (by norm_num) (fourierKernelH_pos (by rw [abs_of_neg h_neg]; linarith))

/-! ### Dirichlet Polynomial and Gap Separation (`(3.8)`--`(3.11)`) -/

/-- The smoothed prime-power Dirichlet polynomial `P_x(t)` in `(3.8)`. -/
@[expose] noncomputable def dirichletPoly (W : ℝ → ℝ) (x : ℝ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
    (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (W ((n : ℝ) / x) : ℂ)

/-- Definitional unfolding of `dirichletPoly`. -/
theorem dirichletPoly_def (W : ℝ → ℝ) (x : ℝ) (t : ℝ) :
    dirichletPoly W x t =
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
        (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (W ((n : ℝ) / x) : ℂ) := rfl

/-- The positive weighted mean-square integral `I_+(x)` in `(3.9)`. -/
@[expose] noncomputable def weightedMomentPlus (h : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), timeWeightPlus h (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2

/-- Definitional unfolding of `weightedMomentPlus`. -/
theorem weightedMomentPlus_def (h : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    weightedMomentPlus h W x =
      ∫ t in Set.Ioi (0 : ℝ),
        timeWeightPlus h (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2 := rfl

/-- The negative weighted mean-square integral `I_-(x)` in `(3.9)`. -/
@[expose] noncomputable def weightedMomentMinus (h : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), timeWeightMinus h (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2

/-- Definitional unfolding of `weightedMomentMinus`. -/
theorem weightedMomentMinus_def (h : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    weightedMomentMinus h W x =
      ∫ t in Set.Ioi (0 : ℝ),
        timeWeightMinus h (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2 := rfl

/-- The diagonal contribution `D_x = π x H(0) ∑_n (Λ(n)^2 / n) W(n / x)^2` in `(3.9)`. -/
@[expose] noncomputable def diagonalTerm (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.pi * x * fourierKernelH 0 *
    ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)), (Λ n ^ 2 / (n : ℝ)) * W ((n : ℝ) / x) ^ 2

/-- Definitional unfolding of `diagonalTerm`. -/ theorem diagonalTerm_def (W : ℝ → ℝ) (x : ℝ) :
    diagonalTerm W x =
      Real.pi * x * fourierKernelH 0 *
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)), (Λ n ^ 2 / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := rfl

/-- The shifted prime-power correlation `J_W(x)` in `(3.11)`. -/
@[expose] noncomputable def shiftedCorrelation (h : ℕ) (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
    (Λ n * Λ (n + h) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (h : ℝ)))) *
      W ((n : ℝ) / x) * W (((n : ℝ) + (h : ℝ)) / x) *
      fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))

/-- Definitional unfolding of `shiftedCorrelation`. -/
theorem shiftedCorrelation_def (h : ℕ) (W : ℝ → ℝ) (x : ℝ) :
    shiftedCorrelation h W x =
      (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
        (Λ n * Λ (n + h) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (h : ℝ)))) *
          W ((n : ℝ) / x) * W (((n : ℝ) + (h : ℝ)) / x) *
          fourierKernelH (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)) := rfl

private lemma norm_sq_dirichletPoly (W : ℝ → ℝ) (x : ℝ) (t : ℝ) :
    ‖dirichletPoly W x t‖ ^ 2 =
      ∑ m ∈ Finset.Icc 1 (Nat.floor (2 * x)), ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
        (Λ m * Λ n / Real.sqrt ((m : ℝ) * (n : ℝ))) *
          W ((m : ℝ) / x) * W ((n : ℝ) / x) * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))) := by
  let S := Finset.Icc 1 (Nat.floor (2 * x))
  have hterm : ∀ n ∈ S,
      (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (W ((n : ℝ) / x) : ℂ) =
      ((Λ n * W ((n : ℝ) / x) * (n : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
      Real.rpow_def_of_pos hn_pos, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
      show ((Real.log (n : ℝ) : ℂ) * (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) =
        ((Real.log (n : ℝ) * (-1 / 2 : ℝ) : ℝ) : ℂ) +
          (-((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add]; ring
  have hnsq : ‖dirichletPoly W x t‖ ^ 2 =
      (dirichletPoly W x t * star (dirichletPoly W x t)).re := by
    rw [← Complex.normSq_eq_norm_sq]; exact congrArg (fun z : ℂ ↦ z.re) (Complex.mul_conj _).symm
  rw [hnsq, dirichletPoly_def, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [hterm m hm, hterm n hn]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  have hstar : star (((Λ n * W ((n : ℝ) / x) * (n : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ((Λ n * W ((n : ℝ) / x) * (n : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal]; congr 2; push_cast; ring
  have hsqrt : (m : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ) =
      1 / Real.sqrt ((m : ℝ) * (n : ℝ)) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
      Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow, Real.mul_rpow hm_pos.le hn_pos.le]
    simp only [one_div]; exact (mul_inv ((m : ℝ) ^ (2 : ℝ)⁻¹) ((n : ℝ) ^ (2 : ℝ)⁻¹)).symm
  rw [hstar, show (((Λ m * W ((m : ℝ) / x) * (m : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (-((t * Real.log (m : ℝ) : ℝ) : ℂ) * Complex.I)) *
    (((Λ n * W ((n : ℝ) / x) * (n : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) =
    (((Λ m * Λ n / Real.sqrt ((m : ℝ) * (n : ℝ))) * W ((m : ℝ) / x) * W ((n : ℝ) / x) : ℝ) : ℂ) *
      Complex.exp (((t * (Real.log (n : ℝ) - Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I) by
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]; congr 1
    · congr 1
      calc (Λ m * W ((m : ℝ) / x) * (m : ℝ) ^ (-1 / 2 : ℝ)) *
              (Λ n * W ((n : ℝ) / x) * (n : ℝ) ^ (-1 / 2 : ℝ))
          = (Λ m * Λ n) * ((m : ℝ) ^ (-1 / 2 : ℝ) * (n : ℝ) ^ (-1 / 2 : ℝ)) *
              W ((m : ℝ) / x) * W ((n : ℝ) / x) := by ring
        _ = _ := by rw [hsqrt]; ring
    · congr 1; push_cast; ring,
    re_ofReal_mul_exp_ofReal_mul_I, ← Real.log_div hn_pos.ne' hm_pos.ne',
    show t * Real.log ((n : ℝ) / (m : ℝ)) = -(t * Real.log ((m : ℝ) / (n : ℝ))) by
      rw [← inv_div, Real.log_inv]; ring, Real.cos_neg]

private lemma integral_Ioi_scaled_cos_eq_fourier {g : ℝ → ℝ}
    (hg_int : Integrable g) (hg_even : ∀ u : ℝ, g (-u) = g u) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), g (t / (2 * Real.pi * x)) * Real.cos (t * α) =
      Real.pi * x * (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * α)).re := by
  let T := 2 * Real.pi * x; have hT_pos : 0 < T := by positivity
  have hint_full : Integrable (fun t : ℝ ↦ g (t / T) * Real.cos (t * α)) :=
    ((hg_int.comp_mul_left' (inv_ne_zero hT_pos.ne')).bdd_mul (c := 1)
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t * α)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      ).congr (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [mul_comm, div_eq_inv_mul])
  rw [integral_Ioi_eq_half_of_even hint_full fun t ↦ by
    rw [neg_div, hg_even, neg_mul, Real.cos_neg]]
  have h4 := Measure.integral_comp_mul_left (fun t : ℝ ↦ g (t / T) * Real.cos (t * α)) T
  rw [abs_of_pos (inv_pos.mpr hT_pos), smul_eq_mul] at h4
  simp_rw [show (fun u : ℝ ↦ g ((T * u) / T) * Real.cos ((T * u) * α)) =
    fun u : ℝ ↦ g u * Real.cos (2 * Real.pi * (x * α) * u) by
      ext u; rw [mul_div_cancel_left₀ u hT_pos.ne']; congr 2; dsimp only [T]; ring] at h4
  have hsubst : ∫ t : ℝ, g (t / T) * Real.cos (t * α) =
      T * ∫ u : ℝ, g u * Real.cos (2 * Real.pi * (x * α) * u) := by
    have hinv : T * (T⁻¹ * ∫ t : ℝ, g (t / T) * Real.cos (t * α)) =
        T * ∫ u : ℝ, g u * Real.cos (2 * Real.pi * (x * α) * u) := by rw [h4]
    rwa [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at hinv
  have hre_fourier : (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * α)).re =
      ∫ u : ℝ, g u * Real.cos (2 * Real.pi * (x * α) * u) := by
    change Complex.reCLM (fourierTransform (fun u : ℝ ↦ Complex.ofRealCLM (g u)) (x * α)) = _
    rw [fourierTransform_def, ← Complex.reCLM.integral_comp_comm
      (integrable_cplx_exp_mul (Complex.ofRealCLM.integrable_comp hg_int) (x * α))]
    simp only [Complex.reCLM_apply, Complex.ofRealCLM_apply]; congr 1 with u
    rw [show (-2 * (Real.pi : ℂ) * Complex.I * ((x * α : ℝ) : ℂ) * (u : ℂ)) =
      ((-(2 * Real.pi * (x * α) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      re_ofReal_mul_exp_ofReal_mul_I, Real.cos_neg]
  rw [hsubst, hre_fourier]; dsimp only [T]; ring

private lemma log_one_add_gt_sub_sq_div_two {y : ℝ} (hy : 0 < y) :
    y - y ^ 2 / 2 < Real.log (1 + y) := by
  let f : ℝ → ℝ := fun z ↦ Real.log (1 + z) - (z - z ^ 2 / 2)
  have hf_strict : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (ContinuousOn.sub (Real.continuousOn_log.comp (by fun_prop) fun z hz ↦
        (add_pos_of_pos_of_nonneg zero_lt_one (Set.mem_Ici.mp hz)).ne') (by fun_prop))
      fun z hz ↦ ?_
    rw [interior_Ici] at hz; have hz1 : 0 < 1 + z := by linarith [Set.mem_Ioi.mp hz]
    have hd : HasDerivAt f (1 / (1 + z) - (1 - z)) z := by
      have h2 : HasDerivAt (fun w : ℝ ↦ Real.log (1 + w)) ((1 + z)⁻¹ * 1) z :=
        (Real.hasDerivAt_log hz1.ne').comp z (by simpa using (hasDerivAt_id z).const_add 1)
      have h3 : HasDerivAt (fun w : ℝ ↦ w - w ^ 2 / 2) (1 - 2 * z ^ 1 / 2) z :=
        (hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).div_const 2)
      convert h2.sub h3 using 1; simp [one_div]
    rw [hd.deriv, show 1 / (1 + z) - (1 - z) = z ^ 2 / (1 + z) by field_simp [hz1.ne']; ring]
    exact div_pos (sq_pos_of_pos (Set.mem_Ioi.mp hz)) hz1
  simpa [f] using hf_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy

private lemma log_one_add_lt {y : ℝ} (hy : 0 < y) : Real.log (1 + y) < y := by
  have h1 : Real.log (1 + y) ≤ (1 + y) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hexp_eq := Real.exp_log (by linarith : 0 < 1 + y); rw [heq] at hexp_eq
  have hsq : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have := Real.sum_le_exp_of_nonneg hy.le 3; simp [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  nlinarith [sq_pos_of_pos hy]

private lemma scaled_log_bounds {x a n kappa_x : ℝ} (hx : 0 < x) (ha : 0 < a) (hn : 0 < n)
    (hlo : x < n) (hhi : n < kappa_x) (hkp : 0 < kappa_x) :
    a / (kappa_x / x) - a ^ 2 / (2 * x) < x * Real.log (1 + a / n) ∧
    x * Real.log (1 + a / n) < a := by
  set y : ℝ := a / n; have hy_pos : 0 < y := div_pos ha hn
  have hy_lt : y < a / x := div_lt_div_of_pos_left ha hx hlo
  have hy_gt : a / kappa_x < y := div_lt_div_of_pos_left ha hn hhi
  refine ⟨?_, ?_⟩
  · have h1 := mul_lt_mul_of_pos_left (log_one_add_gt_sub_sq_div_two hy_pos) hx
    have h2 : a / (kappa_x / x) < x * y := by
      have : x * (a / kappa_x) = a / (kappa_x / x) := by field_simp [hkp.ne', hx.ne']
      linarith [mul_lt_mul_of_pos_left hy_gt hx]
    have h3 : x * y ^ 2 / 2 < a ^ 2 / (2 * x) := by
      have hsq : y ^ 2 < (a / x) ^ 2 := pow_lt_pow_left₀ hy_lt hy_pos.le two_ne_zero
      have : x * (a / x) ^ 2 / 2 = a ^ 2 / (2 * x) := by field_simp [hx.ne']
      linarith [mul_lt_mul_of_pos_left hsq hx]
    linarith [show x * (y - y ^ 2 / 2) = x * y - x * y ^ 2 / 2 by ring]
  · calc x * Real.log (1 + y) < x * y := mul_lt_mul_of_pos_left (log_one_add_lt hy_pos) hx
      _ < x * (a / x) := mul_lt_mul_of_pos_left hy_lt hx
      _ = a := mul_div_cancel₀ _ hx.ne'

private lemma weightedMoment_expand {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {x : ℝ} (hx : 0 < x)
    {g : ℝ → ℝ} (hg_int : Integrable g) (hg_even : ∀ u : ℝ, g (-u) = g u) :
    (∫ t in Set.Ioi (0 : ℝ), g (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2) =
    Real.pi * x * (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0).re *
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)), (Λ n ^ 2 / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 +
    (2 * Real.pi * x) * ∑ j ∈ Finset.Icc 1 (Nat.floor (2 * x)),
      ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)),
        (Λ n * Λ (n + j) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (j : ℝ)))) *
          W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) *
          (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log (1 + (j : ℝ) / (n : ℝ)))).re := by
  have hW_supp : ∀ u : ℝ, W u ≠ 0 → u ∈ Set.Ioo 1 (kappa h) :=
    fun u hu ↦ hW.2.2 (subset_tsupport W (Function.mem_support.mpr hu))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let N := Nat.floor (2 * x); let S := Finset.Icc 1 N
  let coeff : ℕ → ℕ → ℝ := fun m n ↦
    (Λ m * Λ n / Real.sqrt ((m : ℝ) * (n : ℝ))) * W ((m : ℝ) / x) * W ((n : ℝ) / x)
  have hint_pair : ∀ m ∈ S, ∀ n ∈ S,
      IntegrableOn (fun t : ℝ ↦ g (t / (2 * Real.pi * x)) *
        (coeff m n * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))))) (Set.Ioi 0) := by
    intro m _ n _; let T := 2 * Real.pi * x; have hT_pos : 0 < T := by positivity
    refine (((hg_int.comp_mul_left' (inv_ne_zero hT_pos.ne')).bdd_mul (c := |coeff m n|)
      (by fun_prop : Continuous fun t : ℝ ↦
        coeff m n * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)).trans_eq
          (mul_one _))).congr (Filter.Eventually.of_forall fun t ↦ by
            dsimp only [T]; rw [mul_comm, ← div_eq_inv_mul])).integrableOn
  have hrew : (∫ t in Set.Ioi (0 : ℝ), g (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re) := by
    have h1 : (fun t : ℝ ↦ g (t / (2 * Real.pi * x)) * ‖dirichletPoly W x t‖ ^ 2) =
        fun t : ℝ ↦ ∑ m ∈ S, ∑ n ∈ S, g (t / (2 * Real.pi * x)) *
          (coeff m n * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))) := by
      ext t; rw [norm_sq_dirichletPoly]; simp_rw [Finset.mul_sum]; rfl
    rw [h1, integralOn_sum_finset S _ (Set.Ioi 0) fun m hm ↦
      integrableOn_sum_finset S _ (Set.Ioi 0) (fun n hn ↦ hint_pair m hm n hn)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integralOn_sum_finset S _ (Set.Ioi 0) fun n hn ↦ hint_pair m hm n hn]
    refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [show (fun t : ℝ ↦ g (t / (2 * Real.pi * x)) *
        (coeff m n * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))))) =
        fun t : ℝ ↦ coeff m n * (g (t / (2 * Real.pi * x)) *
          Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))) by ext t; ring,
      integral_const_mul, integral_Ioi_scaled_cos_eq_fourier hg_int hg_even hx]
  rw [hrew]; have hsplit_inner : ∀ m ∈ S, (∑ n ∈ S, coeff m n * (Real.pi * x *
      (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) =
      coeff m m * (Real.pi * x * (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0).re) +
      (∑ n ∈ S.filter (fun n ↦ n < m), coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) +
      (∑ n ∈ S.filter (fun n ↦ m < n), coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) := by
    intro m hm; have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    rw [← Finset.add_sum_erase S _ hm, div_self hm_pos.ne', Real.log_one, mul_zero,
      ← Finset.sum_filter_add_sum_filter_not (S.erase m) (fun n ↦ n < m), add_assoc]
    congr 2 <;> refine Finset.sum_congr (by
      ext n; dsimp only [S]; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hsplit_inner]; simp_rw [Finset.sum_add_distrib]; have hdiag_sum :
      (∑ m ∈ S, coeff m m * (Real.pi * x * (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0).re)) =
      Real.pi * x * (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) 0).re *
        ∑ n ∈ S, (Λ n ^ 2 / (n : ℝ)) * W ((n : ℝ) / x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [coeff]; rw [Real.sqrt_mul_self (Nat.cast_nonneg n)]; ring
  have hfour_even : ∀ v : ℝ,
      (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (-v)).re =
      (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) v).re := fun v ↦ by
    rw [fourierTransform_def, fourierTransform_def, Complex.ofReal_neg,
      ← integral_neg_eq_self (fun u : ℝ ↦
        (g u : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (-v : ℂ) * (u : ℂ))) volume]
    congr 2 with u; rw [hg_even u]; congr 2; push_cast; ring
  have hoff_symm :
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n ↦ m < n), coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) =
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n ↦ n < m), coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']; refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun ⟨_, _⟩ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢; tauto)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by cases heq; rfl)
      (fun ⟨m, n⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        exact ⟨⟨n, m⟩, Finset.mem_sigma.mpr ⟨hp.2.1, Finset.mem_filter.mpr ⟨hp.1, hp.2.2⟩⟩, rfl⟩)
      (fun ⟨m, n⟩ hp ↦ ?_)
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hp.1).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hp.2.1).1
    rw [show coeff m n = coeff n m by
        dsimp only [coeff]; rw [mul_comm (Λ m) (Λ n), mul_comm (m : ℝ) (n : ℝ)]; ring,
      show x * Real.log ((m : ℝ) / (n : ℝ)) = -(x * Real.log ((n : ℝ) / (m : ℝ))) by
        rw [← inv_div, Real.log_inv]; ring, hfour_even]
  have hoff_reindex :
      (∑ m ∈ S, ∑ n ∈ S.filter (fun n ↦ n < m), coeff m n * (Real.pi * x *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log ((m : ℝ) / (n : ℝ)))).re)) =
      (Real.pi * x) * ∑ j ∈ S, ∑ n ∈ S,
        (Λ n * Λ (n + j) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (j : ℝ)))) *
          W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) *
          (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log (1 + (j : ℝ) / (n : ℝ)))).re := by
    let term : ℕ → ℕ → ℝ := fun j n ↦
      (Λ n * Λ (n + j) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (j : ℝ)))) *
        W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) *
        (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log (1 + (j : ℝ) / (n : ℝ)))).re
    rw [Finset.sum_sigma', Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
    have h_rhs :
        (∑ p ∈ S.sigma (fun _ ↦ S), (Real.pi * x) * term p.1 p.2) =
        ∑ p ∈ (S.sigma (fun _ ↦ S)).filter (fun p ↦ p.2 + p.1 ≤ N),
          (Real.pi * x) * term p.1 p.2 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp hnot
      have hgt : 2 * x < (p.2 : ℝ) + (p.1 : ℝ) := by
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ ((p.2 + p.1 : ℕ) : ℝ) := by
          exact_mod_cast (not_le.mp fun hle ↦ hnot ⟨hp, hle⟩)
        have h3 : 2 * x < (N : ℝ) + 1 := Nat.lt_floor_add_one (2 * x); push_cast at h2; linarith
      have hW0 : W (((p.2 : ℝ) + (p.1 : ℝ)) / x) = 0 := by
        by_contra hne; have hlt := (div_lt_iff₀ hx).mp (hW_supp _ hne).2
        have hkappa2 : kappa h < 2 := by
          rw [kappa_def]; have hh1 : (1 : ℝ) ≤ (h : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hh
          have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        nlinarith
      dsimp only [term]; rw [hW0]; ring
    rw [h_rhs]; refine Finset.sum_bij (fun p _ ↦ (⟨p.1 - p.2, p.2⟩ : Σ _ : ℕ, ℕ))
      (fun ⟨m, n⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp ⊢
        dsimp only [S] at hp ⊢; simp only [Finset.mem_Icc] at hp ⊢; omega)
      (fun ⟨m₁, n₁⟩ hp₁ ⟨m₂, n₂⟩ hp₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
        have : m₁ - n₁ = m₂ - n₂ := congrArg Sigma.fst heq
        have hsnd : n₁ = n₂ := congrArg Sigma.snd heq
        have hm_eq : m₁ = m₂ := by have := hp₁.2.2; have := hp₂.2.2; omega
        subst hsnd; subst hm_eq; rfl)
      (fun ⟨j, n⟩ hp ↦ by
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        dsimp only [S] at hp; simp only [Finset.mem_Icc] at hp
        refine ⟨⟨n + j, n⟩, ?_, by simp⟩
        simp only [Finset.mem_sigma, Finset.mem_filter]; dsimp only [S]; simp only [Finset.mem_Icc]
        omega)
      (fun ⟨m, n⟩ hp ↦ ?_)
    simp only [Finset.mem_sigma, Finset.mem_filter] at hp
    have hlt : n < m := hp.2.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hp.2.1).1
    have hm_eq : n + (m - n) = m := Nat.add_sub_of_le hlt.le
    have hcast : (n : ℝ) + ((m - n : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
    have hdiv : (m : ℝ) / (n : ℝ) = 1 + ((m - n : ℕ) : ℝ) / (n : ℝ) := by
      rw [← hcast]; field_simp [hn_pos.ne']
    simp only [coeff, term, hm_eq, hcast, hdiv, mul_comm (Λ m) (Λ n), mul_comm (m : ℝ) (n : ℝ)]
    ring
  rw [hdiag_sum, hoff_symm, hoff_reindex]; ring

/-- **`Lemma 3.1` (`(3.10)`)**: for every positive integer `h ≥ 1`, every real
weight `W ∈ C_c^∞((1, κ_h))`, and all sufficiently large `x`,
`I_±(x) = D_x ± (2 π x) J_W(x)`. -/
theorem weightedMoment_eq_diagonal_add_sub_shifted {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      weightedMomentPlus h W x =
        diagonalTerm W x + (2 * Real.pi * x) * shiftedCorrelation h W x ∧
      weightedMomentMinus h W x =
        diagonalTerm W x - (2 * Real.pi * x) * shiftedCorrelation h W x := by
  have hW_supp : ∀ u : ℝ, W u ≠ 0 → u ∈ Set.Ioo 1 (kappa h) :=
    fun u hu ↦ hW.2.2 (subset_tsupport W (Function.mem_support.mpr hu))
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hh
  have hg_plus_int : Integrable (timeWeightPlus h) := by
    obtain ⟨C, hC, hb⟩ := timeWeightPlus_rapid_decay h 2
    exact integrable_of_rapid_decay (timeWeightPlus_contDiff h).continuous ⟨C, hC, hb⟩
  have hg_minus_int : Integrable (timeWeightMinus h) := by
    obtain ⟨C, hC, hb⟩ := timeWeightMinus_rapid_decay h 2
    exact integrable_of_rapid_decay (timeWeightMinus_contDiff h).continuous ⟨C, hC, hb⟩
  refine ⟨max 2 (10 * ((h : ℝ) + 1) ^ 2), le_max_left _ _, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hx_bound : 10 * ((h : ℝ) + 1) ^ 2 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := by linarith
  let S := Finset.Icc 1 (Nat.floor (2 * x))
  have hh_mem : h ∈ S := by
    refine Finset.mem_Icc.mpr ⟨hh, (Nat.le_floor_iff (by positivity)).mpr ?_⟩
    have : (h : ℝ) + 1 ≤ ((h : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have h_arg_bounds : ∀ j ∈ S, ∀ n ∈ S,
      W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) ≠ 0 →
      let v := x * Real.log (1 + (j : ℝ) / (n : ℝ)); 1 / 4 < |v| ∧ 1 / 4 < |v + (h : ℝ)| ∧
      (j ≠ h → 1 / 4 < |v - (h : ℝ)|) ∧ (j = h → |v - (h : ℝ)| ≤ 1 / 4) := by
    intro j hj n hn hne
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hn_gt : x < (n : ℝ) := (one_lt_div hx_pos).mp (hW_supp _ (left_ne_zero_of_mul hne)).1
    have hnj_lt : (n : ℝ) + (j : ℝ) < kappa h * x :=
      (div_lt_iff₀ hx_pos).mp (hW_supp _ (right_ne_zero_of_mul hne)).2
    have hkappa_pos : 0 < kappa h := by linarith [one_lt_kappa hh]
    have hk_le : kappa h ≤ 26 / 25 := by
      rw [kappa_def]; have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hj_lt_25 : (j : ℝ) < x / 25 := by
      rw [kappa_def] at hnj_lt
      have h1 : (j : ℝ) < (1 / (25 * (h : ℝ))) * x := by linarith
      have h2 : (1 / (25 * (h : ℝ))) * x ≤ x / 25 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hkx_div : kappa h * x / x = kappa h := mul_div_cancel_right₀ _ hx_pos.ne'
    obtain ⟨hv_gt_j, hv_lt_j⟩ := scaled_log_bounds hx_pos hj_pos hn_pos hn_gt
      (by linarith) (mul_pos hkappa_pos hx_pos)
    rw [hkx_div] at hv_gt_j
    have hv_gt_half : 1 / 2 < x * Real.log (1 + (j : ℝ) / (n : ℝ)) := by
      have h1 : (25 / 26 : ℝ) * (j : ℝ) ≤ (j : ℝ) / kappa h := by
        rw [le_div_iff₀ hkappa_pos]; nlinarith
      have h2 : (j : ℝ) ^ 2 / (2 * x) < (1 / 50 : ℝ) * (j : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (Finset.mem_Icc.mp hj).1
      linarith
    refine ⟨by rw [abs_of_pos (by linarith)]; linarith,
      by rw [abs_of_pos (by linarith)]; linarith, ?_, ?_⟩
    · intro hj_ne; rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have : ((j + 1 : ℕ) : ℝ) ≤ (h : ℝ) := Nat.cast_le.mpr hlt
        push_cast at this; rw [abs_of_neg (by linarith)]; linarith
      · have hj_ge : (h : ℝ) + 1 ≤ (j : ℝ) := by
          have : ((h + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hgt; push_cast at this; linarith
        have hv_ge : x * Real.log (1 + ((h : ℝ) + 1) / (n : ℝ)) ≤
            x * Real.log (1 + (j : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
            (by linarith [div_le_div_of_nonneg_right hj_ge hn_pos.le])) hx_pos.le
        obtain ⟨hv₁_gt, _⟩ := scaled_log_bounds hx_pos (by positivity : (0 : ℝ) < (h : ℝ) + 1)
          hn_pos hn_gt (by linarith) (mul_pos hkappa_pos hx_pos)
        rw [hkx_div] at hv₁_gt
        have hkappa_id : ((h : ℝ) + 1) / kappa h - (h : ℝ) = 24 * (h : ℝ) / (25 * (h : ℝ) + 1) := by
          rw [kappa_def]; field_simp [show 25 * (h : ℝ) ≠ 0 by positivity,
            show 25 * (h : ℝ) + 1 ≠ 0 by positivity]; ring
        have hfrac_gt : 1 / 2 < 24 * (h : ℝ) / (25 * (h : ℝ) + 1) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
        have herr_lt : ((h : ℝ) + 1) ^ 2 / (2 * x) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [abs_of_pos (by linarith)]; linarith
    · intro hj_eq; rw [hj_eq] at hv_lt_j hv_gt_j ⊢
      have hk_id : (h : ℝ) - (h : ℝ) / kappa h = (h : ℝ) / (25 * (h : ℝ) + 1) := by
        rw [kappa_def]; field_simp [show 25 * (h : ℝ) ≠ 0 by positivity,
          show 25 * (h : ℝ) + 1 ≠ 0 by positivity]; ring
      have hk_lt : (h : ℝ) / (25 * (h : ℝ) + 1) < 1 / 25 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have herr_le : (h : ℝ) ^ 2 / (2 * x) ≤ 1 / 20 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      rw [abs_of_neg (by linarith)]; linarith
  let offTerm : (ℝ → ℝ) → ℕ → ℕ → ℝ := fun g j n ↦
    (Λ n * Λ (n + j) / Real.sqrt ((n : ℝ) * ((n : ℝ) + (j : ℝ)))) *
      W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) *
      (fourierTransform (fun u : ℝ ↦ (g u : ℂ)) (x * Real.log (1 + (j : ℝ) / (n : ℝ)))).re
  have h_inner_zero : ∀ j ∈ S, j ≠ h →
      (∑ n ∈ S, offTerm (timeWeightPlus h) j n) = 0 ∧
      (∑ n ∈ S, offTerm (timeWeightMinus h) j n) = 0 := by
    intro j hj hj_ne
    refine ⟨Finset.sum_eq_zero fun n hn ↦ ?_, Finset.sum_eq_zero fun n hn ↦ ?_⟩
    all_goals
      dsimp only [offTerm]
      by_cases hW_prod : W ((n : ℝ) / x) * W (((n : ℝ) + (j : ℝ)) / x) = 0
      · rw [mul_assoc _ (W ((n : ℝ) / x)), hW_prod, mul_zero, zero_mul]
      · obtain ⟨hb1, hb3, hb2, _⟩ := h_arg_bounds j hj n hn hW_prod
        have hft := fourierTransform_timeWeight_eq_zero_of_not_mem_support hb1 (hb2 hj_ne) hb3
        simp [hft.1, hft.2]
  have h_inner_h :
      (∑ n ∈ S, offTerm (timeWeightPlus h) h n) = shiftedCorrelation h W x ∧
      (∑ n ∈ S, offTerm (timeWeightMinus h) h n) = -shiftedCorrelation h W x := by
    rw [shiftedCorrelation_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine ⟨Finset.sum_congr rfl fun n hn ↦ ?_, Finset.sum_congr rfl fun n hn ↦ ?_⟩
    all_goals
      dsimp only [offTerm]
      by_cases hW_prod : W ((n : ℝ) / x) * W (((n : ℝ) + (h : ℝ)) / x) = 0
      · rw [mul_assoc _ (W ((n : ℝ) / x)), hW_prod, mul_zero]; ring
      · obtain ⟨_, _, _, hb2⟩ := h_arg_bounds h hh_mem n hn hW_prod
        have hft := fourierTransform_timeWeight_of_mem_side hh (hb2 rfl)
        simp only [hft.1, hft.2, Complex.mul_re, Complex.neg_re, Complex.div_ofNat_re,
          Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; ring
  have hp := weightedMoment_expand hh hW hx_pos hg_plus_int (timeWeightPlus_even h)
  have hm := weightedMoment_expand hh hW hx_pos hg_minus_int (timeWeightMinus_even h)
  rw [← weightedMomentPlus_def, (fourierTransform_timeWeight_zero hh).1, Complex.ofReal_re,
    ← diagonalTerm_def,
    Finset.sum_eq_single h (fun j hj hj_ne ↦ (h_inner_zero j hj hj_ne).1)
      (fun hnot ↦ absurd hh_mem hnot), h_inner_h.1] at hp
  rw [← weightedMomentMinus_def, (fourierTransform_timeWeight_zero hh).2, Complex.ofReal_re,
    ← diagonalTerm_def,
    Finset.sum_eq_single h (fun j hj hj_ne ↦ (h_inner_zero j hj hj_ne).2)
      (fun hnot ↦ absurd hh_mem hnot), h_inner_h.2] at hm
  exact ⟨hp, by linarith [hm]⟩

end Papers.arxiv_2610_32672
