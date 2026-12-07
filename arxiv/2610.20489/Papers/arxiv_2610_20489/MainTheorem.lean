module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.SpecialContour

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Contour Integral Estimate, Main Theorem 1, and Remarks (Sections 6 & 7)

This module formalizes Lemma 13 (`lem:integral`), Main Theorem 1 (`thm:main`), and the remarks of
Section 7 (`sec:remarks`) of Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* **Lemma 13** (`lem:integral`, `exists_uniform_specialContour_integral_bound`):
  $\int_{\Gamma_{1/(n+1)}} \frac{|\lambda|^n}{d_\lambda}\,|d\lambda| \le K_0$ for an explicit
  absolute constant $K_0 > 0$ independent of $n \ge 1$.
* **Main Theorem 1** (`thm:main`, `uniform_calderon_commutator_bound` and
  `uniform_calderon_commutator_bound_of_lipschitzWith`): there exists an absolute constant $C > 0$
  such that $\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C \|A'\|_\infty^n$ for every
  real Lipschitz function $A : \mathbb{R} \to \mathbb{R}$ and every integer $n \ge 1$.
* **Section 7 Remarks** (`sec:remarks`): affine sharpness $T_{L x + b, n} = L^n T_{\mathrm{id}, 1}$
  (`calderonOp_affine`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Lemma 13 (`lem:integral`): Uniform Contour Integral Bound -/

private lemma arcR_integral_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (pieceAR (1 / ((n : ℝ) + 1))).a..(pieceAR (1 / ((n : ℝ) + 1))).b,
      (‖(pieceAR (1 / ((n : ℝ) + 1))).γ t‖ ^ n /
        unitSegmentDist ((pieceAR (1 / ((n : ℝ) + 1))).γ t)) *
        ‖(pieceAR (1 / ((n : ℝ) + 1))).γ' t‖) ≤
      2 * Real.pi * Real.sqrt 5 * Real.exp 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpow : (1 + δ) ^ n ≤ Real.exp 1 := by
    calc (1 + δ) ^ n ≤ (Real.exp δ) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) n
      _ = Real.exp ((n : ℝ) * δ) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
          refine Real.exp_le_exp.mpr ?_
          simp only [δ]
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
  have hd_ge : ∀ t ∈ Set.Icc (pieceAR δ).a (pieceAR δ).b,
      δ / Real.sqrt 5 ≤ unitSegmentDist ((pieceAR δ).γ t) := by
    intro t ht
    let lam := (pieceAR δ).γ t
    rcases le_or_gt 1 lam.re with hre1 | hre1
    · have h1 : δ ≤ unitSegmentDist lam := by
        have hnorm : ‖lam - 1‖ = δ := by
          have : lam - 1 = (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
            simp [lam, pieceAR_gamma]
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [← hnorm, unitSegmentDist_def,
          Metric.le_infDist nonempty_realUnitSegment]
        rintro _ ⟨a, ha, rfl⟩
        rw [Complex.dist_eq]
        have hsq : ‖lam - 1‖ ^ 2 ≤ ‖lam - (a : ℂ)‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
            Complex.one_im, Complex.ofReal_im, sub_zero]
          have ha1 : (a : ℝ) ≤ 1 := ha.2
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      have hsq5 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      exact (div_le_self hδ0.le hsq5).trans h1
    · simp only [pieceAR_a, pieceAR_b] at ht
      have hcos_neg : Real.cos t < 0 := by
        simp only [lam, pieceAR_gamma, Complex.add_re, Complex.one_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero] at hre1
        nlinarith
      have habs_gt : Real.pi / 2 < |t| := by
        by_contra hle; push Not at hle
        have hcos_nn : 0 ≤ Real.cos |t| :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t], hle⟩
        rw [Real.cos_abs] at hcos_nn
        linarith
      have hsin_ge : 1 / Real.sqrt 5 ≤ |Real.sin t| := by
        have hsin_abs : |Real.sin t| = Real.sin (Real.pi - |t|) := by
          rcases le_total 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0, Real.sin_pi_sub,
              abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [ht.2, phi0_pos]))]
          · have hsin_neg : Real.sin t ≤ 0 := by
              have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith)
                (by linarith [ht.1, phi0_pos])
              rw [Real.sin_neg] at this; linarith
            rw [abs_of_nonpos ht0, abs_of_nonpos hsin_neg, Real.sin_pi_sub, Real.sin_neg]
        rw [hsin_abs, ← sin_phi0]
        have habs_le : |t| ≤ Real.pi - phi0 := abs_le.mpr ht
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [phi0_pos]) (by linarith) (by linarith)
      have him : lam.im = δ * Real.sin t := by
        simp [lam, pieceAR_gamma, Complex.add_im, Complex.mul_im, Complex.exp_ofReal_mul_I_im,
          Complex.exp_ofReal_mul_I_re]
      calc δ / Real.sqrt 5 = δ * (1 / Real.sqrt 5) := by ring
        _ ≤ δ * |Real.sin t| := mul_le_mul_of_nonneg_left hsin_ge hδ0.le
        _ = |lam.im| := by rw [him, abs_mul, abs_of_pos hδ0]
        _ ≤ unitSegmentDist lam := abs_im_le_unitSegmentDist lam
  have hpt_le : ∀ t ∈ Set.Icc (pieceAR δ).a (pieceAR δ).b,
      (‖(pieceAR δ).γ t‖ ^ n / unitSegmentDist ((pieceAR δ).γ t)) *
        ‖(pieceAR δ).γ' t‖ ≤ Real.sqrt 5 * Real.exp 1 := by
    intro t ht
    have hnorm_le : ‖(pieceAR δ).γ t‖ ≤ 1 + δ := by
      rw [pieceAR_gamma]
      calc ‖(1 : ℂ) + (δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖
          ≤ ‖(1 : ℂ)‖ + ‖(δ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ := norm_add_le _ _
        _ = 1 + δ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ0.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsp : ‖(pieceAR δ).γ' t‖ = δ := by
      simp [pieceAR_gamma', Complex.norm_real, Real.norm_of_nonneg hδ0.le,
        Complex.norm_exp_ofReal_mul_I]
    have hdiv : ‖(pieceAR δ).γ t‖ ^ n / unitSegmentDist ((pieceAR δ).γ t) ≤
        Real.exp 1 / (δ / Real.sqrt 5) :=
      div_le_div₀ (Real.exp_nonneg 1)
        ((pow_le_pow_left₀ (norm_nonneg _) hnorm_le n).trans hpow)
        (by positivity) (hd_ge t ht)
    rw [hsp]
    calc (‖(pieceAR δ).γ t‖ ^ n / unitSegmentDist ((pieceAR δ).γ t)) * δ
        ≤ (Real.exp 1 / (δ / Real.sqrt 5)) * δ :=
          mul_le_mul_of_nonneg_right hdiv hδ0.le
      _ = Real.sqrt 5 * Real.exp 1 := by
          have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          field_simp [hδ0.ne', hsq5]
  have hdist_cont : ContinuousOn (fun t : ℝ ↦ unitSegmentDist ((pieceAR δ).γ t))
      (Set.Icc (pieceAR δ).a (pieceAR δ).b) :=
    (Metric.continuous_infDist_pt realUnitSegment).comp_continuousOn (pieceAR δ).continuousOn
  have hlen : (pieceAR δ).b - (pieceAR δ).a ≤ 2 * Real.pi := by
    simp only [pieceAR_a, pieceAR_b]; linarith [phi0_pos]
  calc (∫ t in (pieceAR δ).a..(pieceAR δ).b,
        (‖(pieceAR δ).γ t‖ ^ n / unitSegmentDist ((pieceAR δ).γ t)) *
          ‖(pieceAR δ).γ' t‖)
      ≤ ∫ _ in (pieceAR δ).a..(pieceAR δ).b, Real.sqrt 5 * Real.exp 1 := by
        refine intervalIntegral.integral_mono_on (pieceAR δ).hab ?_ intervalIntegrable_const hpt_le
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (pieceAR δ).hab]
        exact ((((pieceAR δ).continuousOn.norm.pow n).div hdist_cont
          fun t ht ↦ ne_of_gt (lt_of_lt_of_le (by positivity) (hd_ge t ht))).mul
          (pieceAR δ).contDeriv.norm).integrableOn_Icc
    _ = ((pieceAR δ).b - (pieceAR δ).a) * (Real.sqrt 5 * Real.exp 1) := by
        simp [smul_eq_mul]; ring
    _ ≤ (2 * Real.pi) * (Real.sqrt 5 * Real.exp 1) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = 2 * Real.pi * Real.sqrt 5 * Real.exp 1 := by ring

private noncomputable def deltaOfNat (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma deltaOfNat_pos (n : ℕ) : 0 < deltaOfNat n := by
  simp only [deltaOfNat]; positivity

private lemma deltaOfNat_le_half {n : ℕ} (hn : 1 ≤ n) : deltaOfNat n ≤ 1 / 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [deltaOfNat]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

private lemma side_integral_le {n : ℕ} (hn : 1 ≤ n) :
    (∫ s in (pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)).a..
      (pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)).b,
      (‖(pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)).γ s‖ ^ n /
        unitSegmentDist ((pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)).γ s)) *
        ‖(pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)).γ' s‖) ≤ 40 / 3 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set p := pieceSigmaRPlus (deltaOfNat n) (deltaOfNat_le_half hn)
  have hsδ_ge : 1 / (Real.sqrt 5 * (n : ℝ)) ≤ sDelta (deltaOfNat n) := by
    rw [sDelta_def, deltaOfNat, mul_one_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hpt_le : ∀ s ∈ Set.Icc p.a p.b,
      (‖p.γ s‖ ^ n / unitSegmentDist (p.γ s)) * ‖p.γ' s‖ ≤
        (5 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) / 8) * s) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (sDelta_pos (deltaOfNat_pos n)) hs.1
    have hsb : s ≤ 1 := by simpa [p, pieceSigmaRPlus_b] using hs.2
    have hnorm_sq : ‖p.γ s‖ ^ 2 ≤ Real.exp (-(3 / 4 : ℝ) * s) := by
      have h1 : ‖p.γ s‖ ^ 2 = (1 - s) ^ 2 + s ^ 2 / 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [p, pieceSigmaRPlus_gamma, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, mul_one, zero_add]
        ring
      have h2 : (1 - s) ^ 2 + s ^ 2 / 4 ≤ 1 - (3 / 4 : ℝ) * s := by
        have hs_sq : s ^ 2 ≤ s := by nlinarith [hs_pos, hsb]
        linarith
      exact (h1.trans_le h2).trans (by linarith [Real.add_one_le_exp (-(3 / 4 : ℝ) * s)])
    have hnorm_pow : ‖p.γ s‖ ^ n ≤ Real.exp (-(3 * (n : ℝ) / 8) * s) := by
      have h1 : ‖p.γ s‖ ^ n = (‖p.γ s‖ ^ 2) ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ‖p.γ s‖ 2,
          ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [h1]
      calc (‖p.γ s‖ ^ 2) ^ ((n : ℝ) / 2)
          ≤ (Real.exp (-(3 / 4 : ℝ) * s)) ^ ((n : ℝ) / 2) :=
            Real.rpow_le_rpow (sq_nonneg _) hnorm_sq (by positivity)
        _ = Real.exp ((-(3 / 4 : ℝ) * s) * ((n : ℝ) / 2)) := by
            rw [← Real.exp_mul]
        _ = Real.exp (-(3 * (n : ℝ) / 8) * s) := by congr 1; ring
    have hd_ge : s / 2 ≤ unitSegmentDist (p.γ s) := by
      have him : (p.γ s).im = s / 2 := by
        simp only [p, pieceSigmaRPlus_gamma, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
        ring
      have h1 := abs_im_le_unitSegmentDist (p.γ s)
      rwa [him, abs_of_pos (half_pos hs_pos)] at h1
    have hsp : ‖p.γ' s‖ = Real.sqrt 5 / 2 := by
      have hsq : ‖p.γ' s‖ ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [p, pieceSigmaRPlus_gamma', Complex.add_re, Complex.neg_re, Complex.one_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, sub_self, add_zero, Complex.add_im, Complex.neg_im, Complex.one_im,
          Complex.mul_im, neg_zero, mul_one, zero_add]
        have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hs_inv : 1 / s ≤ Real.sqrt 5 * (n : ℝ) := by
      rw [one_div]
      refine inv_le_of_inv_le₀ (by positivity) ?_
      rw [← one_div]
      exact hsδ_ge.trans hs.1
    rw [hsp]
    have hdiv : ‖p.γ s‖ ^ n / unitSegmentDist (p.γ s) ≤
        Real.exp (-(3 * (n : ℝ) / 8) * s) / (s / 2) :=
      div_le_div₀ (Real.exp_nonneg _) hnorm_pow (half_pos hs_pos) hd_ge
    calc (‖p.γ s‖ ^ n / unitSegmentDist (p.γ s)) * (Real.sqrt 5 / 2)
        ≤ (Real.exp (-(3 * (n : ℝ) / 8) * s) / (s / 2)) * (Real.sqrt 5 / 2) :=
          mul_le_mul_of_nonneg_right hdiv (by positivity)
      _ = Real.sqrt 5 * (1 / s) * Real.exp (-(3 * (n : ℝ) / 8) * s) := by
          field_simp [hs_pos.ne']
      _ ≤ Real.sqrt 5 * (Real.sqrt 5 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) / 8) * s) := by
          gcongr
      _ = (5 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) / 8) * s) := by
          have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
          linear_combination (n : ℝ) * Real.exp (-(3 * (n : ℝ) / 8) * s) * h5
  have hdist_cont : ContinuousOn (fun s : ℝ ↦ unitSegmentDist (p.γ s)) (Set.Icc p.a p.b) :=
    (Metric.continuous_infDist_pt realUnitSegment).comp_continuousOn p.continuousOn
  have hd_min : ∀ s ∈ Set.Icc p.a p.b, 0 < unitSegmentDist (p.γ s) := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (sDelta_pos (deltaOfNat_pos n)) hs.1
    have him : (p.γ s).im = s / 2 := by
      simp only [p, pieceSigmaRPlus_gamma, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
      ring
    calc 0 < s / 2 := half_pos hs_pos
      _ = |(p.γ s).im| := by rw [him, abs_of_pos (half_pos hs_pos)]
      _ ≤ unitSegmentDist (p.γ s) := abs_im_le_unitSegmentDist (p.γ s)
  let c : ℝ := 3 * (n : ℝ) / 8
  have hc_pos : 0 < c := by positivity
  have hint_exp : (∫ s in p.a..p.b, (5 * (n : ℝ)) * Real.exp (-c * s)) ≤ 40 / 3 := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ s ∈ Set.uIcc p.a p.b,
        HasDerivAt (fun t : ℝ ↦ (-c⁻¹) * Real.exp (-c * t)) (Real.exp (-c * s)) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ ↦ -c * t) (-c) s := by
        simpa using (hasDerivAt_id s).const_mul (-c)
      have h2 := ((Real.hasDerivAt_exp (-c * s)).comp s h1).const_mul (-c⁻¹)
      refine h2.congr_deriv ?_
      field_simp [hc_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-c * s)).intervalIntegrable p.a p.b)]
    have hnonneg_b : 0 ≤ Real.exp (-c * p.b) := Real.exp_nonneg _
    have hle_a : Real.exp (-c * p.a) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have ha_nn : 0 ≤ p.a := (sDelta_pos (deltaOfNat_pos n)).le
      nlinarith
    calc (5 * (n : ℝ)) * ((-c⁻¹) * Real.exp (-c * p.b) - (-c⁻¹) * Real.exp (-c * p.a))
        = (5 * (n : ℝ)) * c⁻¹ * (Real.exp (-c * p.a) - Real.exp (-c * p.b)) := by ring
      _ ≤ (5 * (n : ℝ)) * c⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 40 / 3 := by
          simp only [c]
          field_simp [hn_pos.ne']
          ring
  calc (∫ s in p.a..p.b, (‖p.γ s‖ ^ n / unitSegmentDist (p.γ s)) * ‖p.γ' s‖)
      ≤ ∫ s in p.a..p.b, (5 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) / 8) * s) := by
        refine intervalIntegral.integral_mono_on p.hab ?_
          ((by fun_prop : Continuous fun s : ℝ ↦
            (5 * (n : ℝ)) * Real.exp (-(3 * (n : ℝ) / 8) * s)).intervalIntegrable p.a p.b) hpt_le
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
        exact (((p.continuousOn.norm.pow n).div hdist_cont
          fun s hs ↦ (hd_min s hs).ne').mul p.contDeriv.norm).integrableOn_Icc
    _ ≤ 40 / 3 := hint_exp

/-- **Lemma 13 (`lem:integral`)**: There exists an absolute constant $K_0 > 0$ such that
for every integer $n \ge 1$,
$$\int_{\Gamma_{1/(n+1)}} \frac{|\lambda|^n}{d_\lambda}\,|d\lambda| \le K_0.$$ -/
theorem exists_uniform_specialContour_integral_bound :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {n : ℕ} (_hn : 1 ≤ n),
      contourArcIntegral
        (specialContour (1 / ((n : ℝ) + 1)) (by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast _hn
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith))
        (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) ≤ K₀ := by
  refine ⟨4 * Real.pi * Real.sqrt 5 * Real.exp 1 + 160 / 3, by positivity, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  set δ : ℝ := 1 / ((n : ℝ) + 1)
  have harcR := arcR_integral_le hn
  have hsideRPlus : (∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
      (‖(pieceSigmaRPlus δ hδ1).γ s‖ ^ n / unitSegmentDist ((pieceSigmaRPlus δ hδ1).γ s)) *
        ‖(pieceSigmaRPlus δ hδ1).γ' s‖) ≤ 40 / 3 := side_integral_le hn
  have hsym_norm : ∀ z : ℂ, ‖-starRingEnd ℂ z‖ ^ n / unitSegmentDist (-starRingEnd ℂ z) =
      ‖z‖ ^ n / unitSegmentDist z := fun z ↦ by
    rw [norm_neg, Complex.norm_conj, unitSegmentDist_neg_conj]
  have hconj_norm : ∀ z : ℂ, ‖starRingEnd ℂ z‖ ^ n / unitSegmentDist (starRingEnd ℂ z) =
      ‖z‖ ^ n / unitSegmentDist z := fun z ↦ by
    rw [Complex.norm_conj, unitSegmentDist_conj]
  have harcL : (∫ t in (pieceAL δ).a..(pieceAL δ).b,
      (‖(pieceAL δ).γ t‖ ^ n / unitSegmentDist ((pieceAL δ).γ t)) *
        ‖(pieceAL δ).γ' t‖) ≤ 2 * Real.pi * Real.sqrt 5 * Real.exp 1 := by
    have hshift : (∫ t in (pieceAL δ).a..(pieceAL δ).b,
        (‖(pieceAL δ).γ t‖ ^ n / unitSegmentDist ((pieceAL δ).γ t)) *
          ‖(pieceAL δ).γ' t‖) =
        ∫ t in (pieceAR δ).a..(pieceAR δ).b,
          (‖(pieceAR δ).γ t‖ ^ n / unitSegmentDist ((pieceAR δ).γ t)) *
            ‖(pieceAR δ).γ' t‖ := by
      have hsub := intervalIntegral.integral_comp_add_right
        (a := (pieceAR δ).a) (b := (pieceAR δ).b)
        (fun t : ℝ ↦ (‖(pieceAL δ).γ t‖ ^ n / unitSegmentDist ((pieceAL δ).γ t)) *
          ‖(pieceAL δ).γ' t‖) Real.pi
      have ha_eq : (pieceAR δ).a + Real.pi = (pieceAL δ).a := by
        simp [pieceAR_a, pieceAL_a]
      have hb_eq : (pieceAR δ).b + Real.pi = (pieceAL δ).b := by
        simp [pieceAR_b, pieceAL_b]; ring
      rw [ha_eq, hb_eq] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hγ_eq : (pieceAL δ).γ (t + Real.pi) = -((pieceAR δ).γ t) := by
        simp only [pieceAL_gamma, pieceAR_gamma]
        have hexp : Complex.exp (((t + Real.pi : ℝ) : ℂ) * Complex.I) =
            -Complex.exp ((t : ℂ) * Complex.I) := by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
          simp [Real.cos_add_pi, Real.sin_add_pi]
          ring
        rw [hexp]; ring
      have hγ'_eq : ‖(pieceAL δ).γ' (t + Real.pi)‖ = ‖(pieceAR δ).γ' t‖ := by
        rw [pieceAL_gamma', pieceAR_gamma', norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      have hdist_eq : unitSegmentDist (-((pieceAR δ).γ t)) = unitSegmentDist ((pieceAR δ).γ t) := by
        have : -((pieceAR δ).γ t) = -starRingEnd ℂ (starRingEnd ℂ ((pieceAR δ).γ t)) := by simp
        rw [this, unitSegmentDist_neg_conj, unitSegmentDist_conj]
      rw [hγ_eq, norm_neg, hdist_eq, hγ'_eq]
    rw [hshift]
    exact harcR
  have hsideLPlus : (∫ u in (pieceSigmaLPlus δ hδ1).a..(pieceSigmaLPlus δ hδ1).b,
      (‖(pieceSigmaLPlus δ hδ1).γ u‖ ^ n / unitSegmentDist ((pieceSigmaLPlus δ hδ1).γ u)) *
        ‖(pieceSigmaLPlus δ hδ1).γ' u‖) ≤ 40 / 3 := by
    have hsub := intervalIntegral.integral_comp_neg
      (a := (pieceSigmaRPlus δ hδ1).a) (b := (pieceSigmaRPlus δ hδ1).b)
      (fun u : ℝ ↦ (‖(pieceSigmaLPlus δ hδ1).γ u‖ ^ n /
        unitSegmentDist ((pieceSigmaLPlus δ hδ1).γ u)) *
        ‖(pieceSigmaLPlus δ hδ1).γ' u‖)
    have ha_eq : -(pieceSigmaRPlus δ hδ1).a = (pieceSigmaLPlus δ hδ1).b := by
      simp [pieceSigmaLPlus_b, pieceSigmaRPlus_a]
    have hb_eq : -(pieceSigmaRPlus δ hδ1).b = (pieceSigmaLPlus δ hδ1).a := by
      simp [pieceSigmaLPlus_a, pieceSigmaRPlus_b]
    rw [hb_eq, ha_eq] at hsub
    have hcongr : (∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
        (‖(pieceSigmaLPlus δ hδ1).γ (-s)‖ ^ n /
          unitSegmentDist ((pieceSigmaLPlus δ hδ1).γ (-s))) *
          ‖(pieceSigmaLPlus δ hδ1).γ' (-s)‖) =
        ∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
          (‖(pieceSigmaRPlus δ hδ1).γ s‖ ^ n /
            unitSegmentDist ((pieceSigmaRPlus δ hδ1).γ s)) *
            ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hγ_eq : (pieceSigmaLPlus δ hδ1).γ (-s) =
          -starRingEnd ℂ ((pieceSigmaRPlus δ hδ1).γ s) := by
        simp only [pieceSigmaLPlus_gamma, pieceSigmaRPlus_gamma, map_add, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hγ'_eq : ‖(pieceSigmaLPlus δ hδ1).γ' (-s)‖ = ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
        have : (pieceSigmaLPlus δ hδ1).γ' (-s) =
            starRingEnd ℂ ((pieceSigmaRPlus δ hδ1).γ' s) := by
          apply Complex.ext <;> simp [pieceSigmaLPlus_gamma', pieceSigmaRPlus_gamma']
        rw [this, Complex.norm_conj]
      rw [hγ_eq, hsym_norm, hγ'_eq]
    rw [← hsub, hcongr]
    exact hsideRPlus
  have hsideLMinus : (∫ s in (pieceSigmaLMinus δ hδ1).a..(pieceSigmaLMinus δ hδ1).b,
      (‖(pieceSigmaLMinus δ hδ1).γ s‖ ^ n / unitSegmentDist ((pieceSigmaLMinus δ hδ1).γ s)) *
        ‖(pieceSigmaLMinus δ hδ1).γ' s‖) ≤ 40 / 3 := by
    have hcongr : (∫ s in (pieceSigmaLMinus δ hδ1).a..(pieceSigmaLMinus δ hδ1).b,
        (‖(pieceSigmaLMinus δ hδ1).γ s‖ ^ n /
          unitSegmentDist ((pieceSigmaLMinus δ hδ1).γ s)) *
          ‖(pieceSigmaLMinus δ hδ1).γ' s‖) =
        ∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
          (‖(pieceSigmaRPlus δ hδ1).γ s‖ ^ n /
            unitSegmentDist ((pieceSigmaRPlus δ hδ1).γ s)) *
            ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
      have ha_eq : (pieceSigmaLMinus δ hδ1).a = (pieceSigmaRPlus δ hδ1).a := by
        simp [pieceSigmaLMinus_a, pieceSigmaRPlus_a]
      have hb_eq : (pieceSigmaLMinus δ hδ1).b = (pieceSigmaRPlus δ hδ1).b := by
        simp [pieceSigmaLMinus_b, pieceSigmaRPlus_b]
      rw [ha_eq, hb_eq]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hγ_eq : (pieceSigmaLMinus δ hδ1).γ s = -((pieceSigmaRPlus δ hδ1).γ s) := by
        simp only [pieceSigmaLMinus_gamma, pieceSigmaRPlus_gamma]; push_cast; ring
      have hγ'_eq : ‖(pieceSigmaLMinus δ hδ1).γ' s‖ = ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
        have : (pieceSigmaLMinus δ hδ1).γ' s = -((pieceSigmaRPlus δ hδ1).γ' s) := by
          simp [pieceSigmaLMinus_gamma', pieceSigmaRPlus_gamma']; ring
        rw [this, norm_neg]
      have hdist_eq : unitSegmentDist (-((pieceSigmaRPlus δ hδ1).γ s)) =
          unitSegmentDist ((pieceSigmaRPlus δ hδ1).γ s) := by
        have : -((pieceSigmaRPlus δ hδ1).γ s) =
            -starRingEnd ℂ (starRingEnd ℂ ((pieceSigmaRPlus δ hδ1).γ s)) := by simp
        rw [this, unitSegmentDist_neg_conj, unitSegmentDist_conj]
      rw [hγ_eq, norm_neg, hdist_eq, hγ'_eq]
    rw [hcongr]
    exact hsideRPlus
  have hsideRMinus : (∫ u in (pieceSigmaRMinus δ hδ1).a..(pieceSigmaRMinus δ hδ1).b,
      (‖(pieceSigmaRMinus δ hδ1).γ u‖ ^ n / unitSegmentDist ((pieceSigmaRMinus δ hδ1).γ u)) *
        ‖(pieceSigmaRMinus δ hδ1).γ' u‖) ≤ 40 / 3 := by
    have hsub := intervalIntegral.integral_comp_neg
      (a := (pieceSigmaRPlus δ hδ1).a) (b := (pieceSigmaRPlus δ hδ1).b)
      (fun u : ℝ ↦ (‖(pieceSigmaRMinus δ hδ1).γ u‖ ^ n /
        unitSegmentDist ((pieceSigmaRMinus δ hδ1).γ u)) *
        ‖(pieceSigmaRMinus δ hδ1).γ' u‖)
    have ha_eq : -(pieceSigmaRPlus δ hδ1).a = (pieceSigmaRMinus δ hδ1).b := by
      simp [pieceSigmaRMinus_b, pieceSigmaRPlus_a]
    have hb_eq : -(pieceSigmaRPlus δ hδ1).b = (pieceSigmaRMinus δ hδ1).a := by
      simp [pieceSigmaRMinus_a, pieceSigmaRPlus_b]
    rw [hb_eq, ha_eq] at hsub
    have hcongr : (∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
        (‖(pieceSigmaRMinus δ hδ1).γ (-s)‖ ^ n /
          unitSegmentDist ((pieceSigmaRMinus δ hδ1).γ (-s))) *
          ‖(pieceSigmaRMinus δ hδ1).γ' (-s)‖) =
        ∫ s in (pieceSigmaRPlus δ hδ1).a..(pieceSigmaRPlus δ hδ1).b,
          (‖(pieceSigmaRPlus δ hδ1).γ s‖ ^ n /
            unitSegmentDist ((pieceSigmaRPlus δ hδ1).γ s)) *
            ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hγ_eq : (pieceSigmaRMinus δ hδ1).γ (-s) =
          starRingEnd ℂ ((pieceSigmaRPlus δ hδ1).γ s) := by
        simp only [pieceSigmaRMinus_gamma, pieceSigmaRPlus_gamma, map_add, map_mul,
          Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      have hγ'_eq : ‖(pieceSigmaRMinus δ hδ1).γ' (-s)‖ = ‖(pieceSigmaRPlus δ hδ1).γ' s‖ := by
        have : (pieceSigmaRMinus δ hδ1).γ' (-s) =
            -starRingEnd ℂ ((pieceSigmaRPlus δ hδ1).γ' s) := by
          apply Complex.ext <;> simp [pieceSigmaRMinus_gamma', pieceSigmaRPlus_gamma']
        rw [this, norm_neg, Complex.norm_conj]
      rw [hγ_eq, hconj_norm, hγ'_eq]
    rw [← hsub, hcongr]
    exact hsideRPlus
  simp only [contourArcIntegral_def, specialContour_pieces, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  linarith

/-! ### 2. Main Theorem 1 (`thm:main`): Uniform $L^2$-Bound for Calderón Commutators -/

/-- **Main Theorem 1 (`thm:main`)**: There exists an absolute constant $C > 0$ such that,
for every real Lipschitz function $A : \mathbb{R} \to \mathbb{R}$ and every integer $n \ge 1$,
$$\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C \|A'\|_\infty^n.$$ -/
theorem uniform_calderon_commutator_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → ℝ} {L : ℝ≥0} (_hA : LipschitzWith L A)
      {n : ℕ} (_hn : 1 ≤ n),
      ‖calderonOp A n‖ ≤ C * (minLipConst A) ^ n := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_uniform_specialContour_integral_bound
  let C : ℝ := (cmmConstant M0 / (2 * Real.pi) + 1) * K₀
  have hCM0_nn : 0 ≤ cmmConstant M0 := cmmConstant_nonneg M0
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  intro A L hA n hn
  have hunit_case : ∀ {B : ℝ → ℝ} (_hB : LipschitzWith 1 B), ‖calderonOp B n‖ ≤ C := by
    intro B hB
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hδ0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hδ1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hΓ := specialContour_isPositivelyOrientedJordanEnclosingUnitSegment hδ0 hδ1
    have hcor := opNorm_calderonOp_le_contourIntegral hB hΓ
      (fun _ hlam ↦ graphLipBound_le_M0_of_mem_specialContour hδ0 hδ1 hlam) hn
    calc ‖calderonOp B n‖
        ≤ (cmmConstant M0 / (2 * Real.pi)) *
            contourArcIntegral (specialContour (1 / ((n : ℝ) + 1)) hδ1)
              (fun lam : ℂ ↦ ‖lam‖ ^ n / unitSegmentDist lam) := hcor
      _ ≤ (cmmConstant M0 / (2 * Real.pi)) * K₀ :=
          mul_le_mul_of_nonneg_left (hK₀ hn) (by positivity)
      _ ≤ (cmmConstant M0 / (2 * Real.pi) + 1) * K₀ :=
          mul_le_mul_of_nonneg_right (by linarith) hK₀_pos.le
      _ = C := rfl
  rcases (minLipConst_nonneg A).eq_or_lt with hL0 | hL0
  · have hLip0 : LipschitzWith 0 A := by
      have h := lipschitzWith_minLipConst hA
      simpa [← hL0] using h
    rw [calderonOp_of_lipschitzZero hLip0 hn, norm_zero]
    exact mul_nonneg hC_pos.le (pow_nonneg (minLipConst_nonneg A) n)
  · set L₀ := minLipConst A
    have hB : LipschitzWith 1 (fun x : ℝ ↦ A x / L₀) := by
      have hL := lipschitzWith_minLipConst hA
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div,
        abs_of_pos hL0, div_le_iff₀ hL0, mul_comm]
      have h1 := hL.dist_le_mul x y
      rw [Real.coe_toNNReal _ (minLipConst_nonneg A), Real.dist_eq] at h1
      exact h1
    have hA_eq : A = fun x : ℝ ↦ L₀ * (A x / L₀) := by
      ext x; rw [mul_div_cancel₀ _ hL0.ne']
    rw [hA_eq, calderonOp_const_mul hB hL0 hn, norm_smul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hL0.le]
    calc L₀ ^ n * ‖calderonOp (fun x : ℝ ↦ A x / L₀) n‖
        ≤ L₀ ^ n * C := mul_le_mul_of_nonneg_left (hunit_case hB) (pow_nonneg hL0.le n)
      _ = C * L₀ ^ n := mul_comm _ _

/-- **Main Theorem 1 (`thm:main`, explicit Lipschitz constant form)**:
$\|T_{A, n}\|_{L^2(\mathbb{R}) \to L^2(\mathbb{R})} \le C L^n$ for every $L$-Lipschitz
$A : \mathbb{R} \to \mathbb{R}$ and every $n \ge 1$. -/
theorem uniform_calderon_commutator_bound_of_lipschitzWith :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → ℝ} {L : ℝ≥0} (_hA : LipschitzWith L A)
      {n : ℕ} (_hn : 1 ≤ n),
      ‖calderonOp A n‖ ≤ C * (L : ℝ) ^ n := by
  obtain ⟨C, hC_pos, hC⟩ := uniform_calderon_commutator_bound
  refine ⟨C, hC_pos, fun {A} {L} hA {n} hn ↦ ?_⟩
  exact (hC hA hn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (minLipConst_nonneg _) (minLipConst_le hA) _)
      hC_pos.le)

/-! ### 3. Sharpness and Remarks (Section 7, `sec:remarks`) -/

/-- **Section 7, Remark 14 (Affine sharpness)**: When $A(x) = L x + b$ ($L > 0$,
$b \in \mathbb{R}$), every secant slope equals $L$, so $t_n(f, g) = L^n t_1(f, g)$ and
$T_{A, n} = L^n T_{\mathrm{id}, 1}$, where $T_{\mathrm{id}, 1}$ is the principal-value Hilbert
transform operator
$\langle T_{\mathrm{id}, 1} f, g \rangle =
\frac{1}{2} \iint \frac{f(y) g(x) - f(x) g(y)}{x - y}\,dx\,dy$. -/
theorem calderonOp_affine {L : ℝ} (hL : 0 < L) (b : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    calderonOp (fun x : ℝ ↦ L * x + b) n = ((L : ℂ) ^ n) • calderonOp id 1 := by
  have hid_lip : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  have hA_lip : LipschitzWith (Real.toNNReal L) (fun x : ℝ ↦ L * x + b) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.coe_toNNReal L hL.le, Real.dist_eq, Real.dist_eq]
    have hsub : (L * x + b) - (L * y + b) = L * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos hL]
  have huniq := exists_unique_op_of_testBilinear (calderonBilinearForm (fun x ↦ L * x + b) n)
    (fun hf₁ hf₂ hg ↦ calderonBilinearForm_add_left _ n _ _ _ hf₁ hf₂ hg hA_lip)
    (fun c f g _ _ ↦ calderonBilinearForm_smul_left _ n c f g)
    (fun hf hg₁ hg₂ ↦ calderonBilinearForm_add_right _ n _ _ _ hf hg₁ hg₂ hA_lip)
    (fun c f g _ _ ↦ calderonBilinearForm_smul_right _ n c f g)
    (norm_nonneg (calderonOp (fun x : ℝ ↦ L * x + b) n))
    (fun hf hg ↦ by
      rw [← pairingLp_calderonOp_toLp hA_lip hn hf hg]
      exact (norm_pairingLp_le _ _).trans
        (mul_le_mul_of_nonneg_right ((calderonOp _ n).le_opNorm _) (norm_nonneg _)))
  have h1 : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      pairingLp (calderonOp (fun x : ℝ ↦ L * x + b) n hf.toLp) hg.toLp =
        calderonBilinearForm (fun x : ℝ ↦ L * x + b) n f g :=
    fun hf hg ↦ pairingLp_calderonOp_toLp hA_lip hn hf hg
  have h2 : ∀ {f g} (hf : IsTestFunction f) (hg : IsTestFunction g),
      pairingLp (((L : ℂ) ^ n • calderonOp id 1) hf.toLp) hg.toLp =
        calderonBilinearForm (fun x : ℝ ↦ L * x + b) n f g := by
    intro f g hf hg
    simp only [smul_apply, pairingLp_def]
    have hpull : (∫ x : ℝ, (((L : ℂ) ^ n • calderonOp id 1 hf.toLp :
        Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) x * (hg.toLp : ℝ → ℂ) x) =
        ((L : ℂ) ^ n) * pairingLp (calderonOp id 1 hf.toLp) hg.toLp := by
      simp only [pairingLp_def]
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul ((L : ℂ) ^ n) (calderonOp id 1 hf.toLp)] with x hx
      simp [hx]; ring
    rw [hpull, pairingLp_calderonOp_toLp hid_lip le_rfl hf hg]
    simp only [calderonBilinearForm_def, calderonKernel_def, secantSlope_def, id_eq]
    have hpull2 : (∫ p : ℝ × ℝ,
        ((((L * p.1 + b - (L * p.2 + b)) / (p.1 - p.2) : ℝ) : ℂ) ^ n /
          ((p.1 - p.2 : ℝ) : ℂ)) * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume)) =
        (L : ℂ) ^ n * ∫ p : ℝ × ℝ,
          ((((p.1 - p.2) / (p.1 - p.2) : ℝ) : ℂ) ^ 1 /
            ((p.1 - p.2 : ℝ) : ℂ)) * (f p.2 * g p.1 - f p.1 * g p.2) ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ p.2 := by
        have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
          (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
        rw [Measure.ae_prod_iff_ae_ae hmeas]
        exact Filter.Eventually.of_forall fun x ↦ (Measure.ae_ne volume x).mono fun _ hy ↦ hy.symm
      filter_upwards [hae] with ⟨x, y⟩ hxy
      have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy
      simp only [pow_one]
      have hq1 : (L * x + b - (L * y + b)) / (x - y) = L := by field_simp [hxy']; ring
      have hq2 : (x - y) / (x - y) = 1 := div_self hxy'
      rw [hq1, hq2]
      push_cast
      ring
    rw [hpull2]
    ring
  exact huniq.unique h1 h2

end Papers.arxiv_2610_20489
