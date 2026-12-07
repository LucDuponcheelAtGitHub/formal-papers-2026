module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "A counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07805.Defs

import PaperLib.Analysis.SpecialFunctions.ComplexArctan
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Maximal Kato Strip for the Scaled Arctangent

This module determines the maximal Kato strip of the rescaled arctangent family
$\vartheta_s(x) = \arctan(x/s)$ ($s > 0$) and of $-\vartheta_s$, formalizing Proposition
`prop:arctan-strip` (together with its $s = 1$ specialization from Section 1) of Rupert L. Frank
and Paata Ivanisvili, *A counterexample to the Kato conjecture for positive commutators*
(`arXiv:2608.07805v1`).

## Main declarations

* `Papers.«arxiv-2608.07805».arctan_mem_katoClass`,
  `Papers.«arxiv-2608.07805».thetaFun_mem_katoClass`:
  $\arctan \in K_1$ and $\vartheta_s \in K_s$ for every $s > 0$.
* `Papers.«arxiv-2608.07805».arctan_notMem_katoClass_of_lt`,
  `Papers.«arxiv-2608.07805».thetaFun_notMem_katoClass_of_lt`:
  $\arctan \notin K_a$ for $a > 1$ and $\vartheta_s \notin K_a$ for $a > s > 0$.
* `Papers.«arxiv-2608.07805».neg_arctan_notMem_katoClass`,
  `Papers.«arxiv-2608.07805».neg_thetaFun_notMem_katoClass`:
  $-\arctan \notin K_a$ and $-\vartheta_s \notin K_a$ for every $a > 0$ and $s > 0$.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`):
* Section 1 (line 138): `Papers.«arxiv-2608.07805».arctan_mem_katoClass`,
  `Papers.«arxiv-2608.07805».arctan_notMem_katoClass_of_lt`,
  `Papers.«arxiv-2608.07805».neg_arctan_notMem_katoClass`.
* Section 5 (`\label{sec:arctank1}`, `\label{prop:arctan-strip}`, `\label{eq:Im-arctan}`):
  `Papers.«arxiv-2608.07805».thetaFun_mem_katoClass`,
  `Papers.«arxiv-2608.07805».thetaFun_notMem_katoClass_of_lt`,
  `Papers.«arxiv-2608.07805».neg_thetaFun_notMem_katoClass`.

-/

public section

noncomputable section

namespace Papers.arxiv_2608_07805

/-! ### Imaginary part formula and sign on the unit strip -/

private lemma im_arctan_eq {z : ℂ} (hz : z ∈ katoStrip 1) :
    (Complex.arctan z).im =
      (1 / 4 : ℝ) * Real.log ((z.re ^ 2 + (1 + z.im) ^ 2) / (z.re ^ 2 + (1 - z.im) ^ 2)) := by
  have hz_slit : z ∈ Complex.arctanSlitPlane := Or.inr ((mem_katoStrip_iff 1 z).mp hz)
  have h1 : 1 + z * Complex.I ≠ 0 := Complex.one_add_mul_I_ne_zero_of_mem_arctanSlitPlane hz_slit
  have h2 : 1 - z * Complex.I ≠ 0 := Complex.one_sub_mul_I_ne_zero_of_mem_arctanSlitPlane hz_slit
  set q : ℂ := (1 + z * Complex.I) / (1 - z * Complex.I)
  have hq_ne : q ≠ 0 := div_ne_zero h1 h2
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq_ne
  have hns1 : Complex.normSq (1 + z * Complex.I) = z.re ^ 2 + (1 - z.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, zero_sub, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add, add_zero]
    ring
  have hns2 : Complex.normSq (1 - z * Complex.I) = z.re ^ 2 + (1 + z.im) ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, zero_sub, Complex.sub_im, Complex.one_im, Complex.mul_im]
    ring
  have hq_sq : ‖q‖ ^ 2 = (z.re ^ 2 + (1 - z.im) ^ 2) / (z.re ^ 2 + (1 + z.im) ^ 2) := by
    dsimp [q]
    rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hns1, hns2]
  have him : (Complex.arctan z).im = -(Real.log ‖q‖) / 2 := by
    rw [Complex.arctan]
    change (-Complex.I / 2 * Complex.log q).im = -(Real.log ‖q‖) / 2
    rw [Complex.mul_im, Complex.log_re]
    simp only [neg_div, Complex.neg_re, Complex.div_ofNat_re, Complex.I_re, zero_div, neg_zero,
      zero_mul, Complex.neg_im, Complex.div_ofNat_im, Complex.I_im, neg_mul]
    ring
  have hlog_sq : Real.log (‖q‖ ^ 2) = 2 * Real.log ‖q‖ := by
    rw [sq, Real.log_mul hq_pos.ne' hq_pos.ne']
    ring
  have hratio : (z.re ^ 2 + (1 + z.im) ^ 2) / (z.re ^ 2 + (1 - z.im) ^ 2) = (‖q‖ ^ 2)⁻¹ := by
    rw [hq_sq, inv_div]
  rw [him, hratio, Real.log_inv, hlog_sq]
  ring

private lemma im_arctan_pos_of_im_pos {z : ℂ} (hz : z ∈ katoStrip 1) (hy : 0 < z.im) :
    0 < (Complex.arctan z).im := by
  rw [im_arctan_eq hz]
  have hz1 : z.im < 1 := (abs_lt.mp ((mem_katoStrip_iff 1 z).mp hz)).2
  have hden : 0 < z.re ^ 2 + (1 - z.im) ^ 2 := by
    have hsq : 0 < (1 - z.im) ^ 2 := sq_pos_of_pos (sub_pos.mpr hz1)
    linarith [sq_nonneg z.re]
  have hlt : z.re ^ 2 + (1 - z.im) ^ 2 < z.re ^ 2 + (1 + z.im) ^ 2 := by linarith
  exact mul_pos (by norm_num) (Real.log_pos ((one_lt_div hden).mpr hlt))

private lemma im_arctan_neg_of_im_neg {z : ℂ} (hz : z ∈ katoStrip 1) (hy : z.im < 0) :
    (Complex.arctan z).im < 0 := by
  have hneg_mem : -z ∈ katoStrip 1 := by simpa [mem_katoStrip_iff] using hz
  have hpos : 0 < (Complex.arctan (-z)).im :=
    im_arctan_pos_of_im_pos hneg_mem (by simpa using hy)
  rw [Complex.arctan_neg_of_mem_arctanSlitPlane (Or.inr ((mem_katoStrip_iff 1 z).mp hz)),
    Complex.neg_im] at hpos
  linarith

private lemma im_arctan_mul_im_nonneg {z : ℂ} (hz : z ∈ katoStrip 1) :
    0 ≤ (Complex.arctan z).im * z.im := by
  rcases lt_trichotomy z.im 0 with hy | hy | hy
  · exact mul_nonneg_of_nonpos_of_nonpos (im_arctan_neg_of_im_neg hz hy).le hy.le
  · simp [hy]
  · exact mul_nonneg (im_arctan_pos_of_im_pos hz hy).le hy.le

/-! ### Scaling and identity-principle helpers on Kato strips -/

private lemma comp_div_mem_katoClass_iff {h : ℝ → ℝ} {s a : ℝ} (hs : 0 < s) :
    (fun x ↦ h (x / s)) ∈ katoClass a ↔ h ∈ katoClass (a / s) := by
  rw [mem_katoClass_iff, mem_katoClass_iff]
  constructor
  · rintro ⟨⟨C, hC⟩, H, hH_diff, hH_real, hH_sign⟩
    refine ⟨⟨C, fun x ↦ ?_⟩, fun w ↦ H ((s : ℂ) * w), ?_, fun x ↦ ?_, fun w hw ↦ ?_⟩
    · simpa [mul_div_cancel_right₀ _ hs.ne'] using hC (x * s)
    · have hmaps : Set.MapsTo (fun w : ℂ ↦ (s : ℂ) * w) (katoStrip (a / s)) (katoStrip a) := by
        intro w hw
        rw [mem_katoStrip_iff] at hw ⊢
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
          abs_of_pos hs]
        exact (mul_lt_mul_of_pos_left hw hs).trans_eq (mul_div_cancel₀ a hs.ne')
      exact hH_diff.comp (differentiable_id.const_mul (s : ℂ)).differentiableOn hmaps
    · simpa [← Complex.ofReal_mul, mul_div_cancel_left₀ _ hs.ne'] using hH_real (s * x)
    · have hw_mem : (s : ℂ) * w ∈ katoStrip a := by
        rw [mem_katoStrip_iff] at hw ⊢
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
          abs_of_pos hs]
        exact (mul_lt_mul_of_pos_left hw hs).trans_eq (mul_div_cancel₀ a hs.ne')
      have hsign := hH_sign ((s : ℂ) * w) hw_mem
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        ← mul_assoc, mul_comm (H ((s : ℂ) * w)).im s, mul_assoc] at hsign
      exact nonneg_of_mul_nonneg_right hsign hs
  · rintro ⟨⟨C, hC⟩, H, hH_diff, hH_real, hH_sign⟩
    refine ⟨⟨C, fun x ↦ hC (x / s)⟩, fun z ↦ H (z / (s : ℂ)), ?_, fun x ↦ ?_, fun z hz ↦ ?_⟩
    · have hmaps : Set.MapsTo (fun z : ℂ ↦ z / (s : ℂ)) (katoStrip a) (katoStrip (a / s)) := by
        intro z hz
        rw [mem_katoStrip_iff] at hz ⊢
        rw [Complex.div_ofReal_im, abs_div, abs_of_pos hs]
        exact div_lt_div_of_pos_right hz hs
      exact hH_diff.comp (differentiable_id.div_const (s : ℂ)).differentiableOn hmaps
    · simpa [← Complex.ofReal_div] using hH_real (x / s)
    · have hz_mem : z / (s : ℂ) ∈ katoStrip (a / s) := by
        rw [mem_katoStrip_iff] at hz ⊢
        rw [Complex.div_ofReal_im, abs_div, abs_of_pos hs]
        exact div_lt_div_of_pos_right hz hs
      have hsign := hH_sign (z / (s : ℂ)) hz_mem
      rw [Complex.div_ofReal_im, ← mul_div_assoc] at hsign
      have hmul := mul_nonneg hsign hs.le
      rwa [div_mul_cancel₀ _ hs.ne'] at hmul

private lemma eqOn_zero_katoStrip_of_ofReal {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (katoStrip r)) (hreal : ∀ x : ℝ, f (x : ℂ) = 0) :
    Set.EqOn f 0 (katoStrip r) := by
  have h0_mem : (0 : ℂ) ∈ katoStrip r := by simpa using ofReal_mem_katoStrip hr 0
  have hclos : (0 : ℂ) ∈ closure ({z : ℂ | f z = 0} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set t : ℝ := min (ε / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hε) zero_lt_one
    refine ⟨(t : ℂ), ⟨hreal t, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩, ?_⟩
    rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  exact hf.eqOn_zero_of_preconnected_of_mem_closure (isPreconnected_katoStrip r) h0_mem hclos

/-! ### Proposition `prop:arctan-strip` and `s = 1` specializations -/

/-- The real arctangent function belongs to the unit Kato class `katoClass 1`. -/
theorem arctan_mem_katoClass : Real.arctan ∈ katoClass 1 := by
  rw [mem_katoClass_iff]
  refine ⟨⟨Real.pi / 2, fun x ↦ by simpa [thetaFun_def] using abs_thetaFun_le 1 x⟩,
    Complex.arctan, ?_, fun x ↦ (Complex.ofReal_arctan x).symm,
    fun z hz ↦ im_arctan_mul_im_nonneg hz⟩
  exact Complex.differentiableOn_arctan_arctanSlitPlane.mono
    fun _ hz ↦ Or.inr ((mem_katoStrip_iff 1 _).mp hz)

/-- For every `s > 0`, the rescaled arctangent $\vartheta_s(x) = \arctan(x/s)$ belongs to
`katoClass s`. -/
theorem thetaFun_mem_katoClass {s : ℝ} (hs : 0 < s) : thetaFun s ∈ katoClass s := by
  have hfun : thetaFun s = fun x ↦ Real.arctan (x / s) := funext (thetaFun_def s)
  rw [hfun, comp_div_mem_katoClass_iff hs, div_self hs.ne']
  exact arctan_mem_katoClass

/-- For every `a > 1`, `Real.arctan` does not belong to `katoClass a`. -/
theorem arctan_notMem_katoClass_of_lt {a : ℝ} (ha : 1 < a) : Real.arctan ∉ katoClass a := by
  intro hmem
  rw [mem_katoClass_iff] at hmem
  rcases hmem with ⟨_, G, hG_diff, hG_real, _⟩
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hG_an : AnalyticOnNhd ℂ G (katoStrip a) := hG_diff.analyticOnNhd (isOpen_katoStrip a)
  have hG'_an : AnalyticOnNhd ℂ (deriv G) (katoStrip a) := hG_an.deriv
  set H : ℂ → ℂ := fun z ↦ (1 + z ^ 2) * deriv G z - 1
  have hH_an : AnalyticOnNhd ℂ H (katoStrip a) :=
    (((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul hG'_an).sub analyticOnNhd_const)
  have hH_real : ∀ x : ℝ, H (x : ℂ) = 0 := by
    intro x
    have hx_mem : (x : ℂ) ∈ katoStrip a := ofReal_mem_katoStrip ha_pos x
    have hG_at : DifferentiableAt ℂ G (x : ℂ) :=
      hG_diff.differentiableAt ((isOpen_katoStrip a).mem_nhds hx_mem)
    have hcomp : HasDerivAt (fun t : ℝ ↦ G (t : ℂ)) (deriv G (x : ℂ)) x :=
      hG_at.hasDerivAt.comp_ofReal
    have harctan : HasDerivAt (fun t : ℝ ↦ (Real.arctan t : ℂ)) ((1 / (1 + x ^ 2) : ℝ) : ℂ) x :=
      (Real.hasDerivAt_arctan x).ofReal_comp
    have heq_fun : (fun t : ℝ ↦ G (t : ℂ)) = (fun t : ℝ ↦ (Real.arctan t : ℂ)) :=
      funext hG_real
    rw [heq_fun] at hcomp
    have hderiv_eq : deriv G (x : ℂ) = ((1 / (1 + x ^ 2) : ℝ) : ℂ) := hcomp.unique harctan
    have hden_ne : (1 + (x : ℂ) ^ 2) ≠ 0 := by
      have hre_pos : 0 < (1 + (x : ℂ) ^ 2).re := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_re]
        positivity
      exact fun h0 ↦ by simp [h0] at hre_pos
    dsimp [H]
    rw [hderiv_eq]
    push_cast
    rw [one_div, mul_inv_cancel₀ hden_ne, sub_self]
  have hH_zero : Set.EqOn H 0 (katoStrip a) := eqOn_zero_katoStrip_of_ofReal ha_pos hH_an hH_real
  have hI_mem : Complex.I ∈ katoStrip a := by
    rw [mem_katoStrip_iff, Complex.I_im, abs_one]
    exact ha
  have hI_zero := hH_zero hI_mem
  dsimp [H] at hI_zero
  rw [Complex.I_sq, add_neg_cancel, zero_mul, zero_sub] at hI_zero
  norm_num at hI_zero

/-- For `0 < s < a`, the rescaled arctangent $\vartheta_s$ does not belong to `katoClass a`. -/
theorem thetaFun_notMem_katoClass_of_lt {s a : ℝ} (hs : 0 < s) (ha : s < a) :
    thetaFun s ∉ katoClass a := by
  have hfun : thetaFun s = fun x ↦ Real.arctan (x / s) := funext (thetaFun_def s)
  rw [hfun, comp_div_mem_katoClass_iff hs]
  exact arctan_notMem_katoClass_of_lt ((one_lt_div hs).mpr ha)

/-- For every `a > 0`, `-Real.arctan` does not belong to `katoClass a`. -/
theorem neg_arctan_notMem_katoClass {a : ℝ} (ha : 0 < a) :
    (fun x ↦ -Real.arctan x) ∉ katoClass a := by
  intro hmem
  rw [mem_katoClass_iff] at hmem
  rcases hmem with ⟨_, G, hG_diff, hG_real, hG_sign⟩
  set c : ℝ := min 1 a
  have hc_pos : 0 < c := lt_min zero_lt_one ha
  have hc_le_one : c ≤ 1 := min_le_left 1 a
  have hc_le_a : c ≤ a := min_le_right 1 a
  have hG_an : AnalyticOnNhd ℂ G (katoStrip c) :=
    (hG_diff.mono (katoStrip_mono hc_le_a)).analyticOnNhd (isOpen_katoStrip c)
  have harctan_diff : DifferentiableOn ℂ Complex.arctan (katoStrip c) :=
    Complex.differentiableOn_arctan_arctanSlitPlane.mono
      fun _ hz ↦ Or.inr (lt_of_lt_of_le ((mem_katoStrip_iff c _).mp hz) hc_le_one)
  have harctan_an : AnalyticOnNhd ℂ Complex.arctan (katoStrip c) :=
    harctan_diff.analyticOnNhd (isOpen_katoStrip c)
  set F : ℂ → ℂ := fun z ↦ G z + Complex.arctan z
  have hF_an : AnalyticOnNhd ℂ F (katoStrip c) := hG_an.add harctan_an
  have hF_real : ∀ x : ℝ, F (x : ℂ) = 0 := fun x ↦ by
    dsimp [F]
    rw [hG_real x, ← Complex.ofReal_arctan, Complex.ofReal_neg, neg_add_cancel]
  have hF_zero : Set.EqOn F 0 (katoStrip c) := eqOn_zero_katoStrip_of_ofReal hc_pos hF_an hF_real
  set z₀ : ℂ := ((c / 2 : ℝ) : ℂ) * Complex.I
  have hz₀_im : z₀.im = c / 2 := by simp [z₀]
  have hz₀_c : z₀ ∈ katoStrip c := by
    rw [mem_katoStrip_iff, hz₀_im, abs_of_pos (half_pos hc_pos)]
    exact half_lt_self hc_pos
  have hz₀_1 : z₀ ∈ katoStrip 1 := katoStrip_mono hc_le_one hz₀_c
  have hz₀_a : z₀ ∈ katoStrip a := katoStrip_mono hc_le_a hz₀_c
  have hFz₀ : G z₀ + Complex.arctan z₀ = 0 := hF_zero hz₀_c
  have hGz₀ : G z₀ = -Complex.arctan z₀ := eq_neg_of_add_eq_zero_left hFz₀
  have harc_im_pos : 0 < (Complex.arctan z₀).im :=
    im_arctan_pos_of_im_pos hz₀_1 (hz₀_im ▸ half_pos hc_pos)
  have hsign_pos : 0 ≤ (G z₀).im * z₀.im := hG_sign z₀ hz₀_a
  have hsign_neg : (G z₀).im * z₀.im < 0 := by
    rw [hGz₀, Complex.neg_im, hz₀_im]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr harc_im_pos) (half_pos hc_pos)
  linarith

/-- For every `s > 0` and `a > 0`, `-ϑ_s` does not belong to `katoClass a`. -/
theorem neg_thetaFun_notMem_katoClass {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    (fun x ↦ -thetaFun s x) ∉ katoClass a := by
  have hfun : (fun x ↦ -thetaFun s x) = fun x ↦ (-Real.arctan (x / s)) := by
    funext x
    rw [thetaFun_def]
  rw [hfun, comp_div_mem_katoClass_iff (h := fun x ↦ -Real.arctan x) hs]
  exact neg_arctan_notMem_katoClass (div_pos ha hs)

end Papers.arxiv_2608_07805
