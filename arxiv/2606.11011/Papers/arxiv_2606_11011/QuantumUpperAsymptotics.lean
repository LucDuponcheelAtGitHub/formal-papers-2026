module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George E. Andrews, Mohamed El Bachraoui, Aritram Dhar, Ankush Goswami, and Runqiao Li,
"Weighted partitions with interval restrictions: exact formulas and a bivariate master identity",
arXiv:2606.11011, https://arxiv.org/abs/2606.11011. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11011.QuantumAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Upper-Half-Plane All-Orders Asymptotic Expansions

This module proves the all-orders asymptotic power series expansions of $\\vartheta_\\psi(w)$ and
$\\Theta(\\tau) = \\vartheta_\\psi(2\\tau)$ at every rational cusp $\\alpha \\in \\mathbb{Q}$ inside
arbitrary upper Stolz cones and along vertical rays, matching the lower-half-plane asymptotic series
of `eichlerLower` in `Papers.«arxiv-2606.11011».QuantumAsymptotics`.

## Main declarations

- `Papers.«arxiv-2606.11011».tendsto_iteratedDeriv_varthetaPsi_cone_rat`:
  Stolz-cone convergence of every derivative `iteratedDeriv n varthetaPsi` to
  $n!\\,\\mathrm{varthetaPsiAsympCoeff}(\\alpha, n)$.
- `Papers.«arxiv-2606.11011».isBigO_varthetaPsi_asymptotic_cone`,
  `Papers.«arxiv-2606.11011».isBigO_thetaUpper_asymptotic_cone`,
  `Papers.«arxiv-2606.11011».isBigO_varthetaPsi_asymptotic_vertical`,
  `Papers.«arxiv-2606.11011».isBigO_thetaUpper_asymptotic_vertical`:
  all-orders asymptotic power series expansions of $\\vartheta_\\psi$ and $\\Theta$ at every
  $\\alpha \\in \\mathbb{Q}$ in any upper Stolz cone and along vertical rays.

## Source correspondence

Supports the strong quantum modularity assertions in Section 6 (lines 1025--1029 and Theorem 3,
lines 1080--1109) of `ABDGL_joint_final.tex`.
-/

public section

open Complex Filter Matrix Matrix.SpecialLinearGroup MeasureTheory Real Set
  Topology UpperHalfPlane
open scoped ContDiff MatrixGroups ModularGroup Real

namespace Papers.arxiv_2606_11011

private lemma rpow_neg_exp_inv_le_const_upper (p : ℝ) {c₀ t : ℝ} (hc₀ : 0 < c₀) (ht : 0 < t)
    (hp : 0 < p) :
    t ^ (-p) * Real.exp (-c₀ / t) ≤ (p / c₀) ^ p := by
  have hrpow : t ^ (-p) = (t ^ p)⁻¹ := Real.rpow_neg ht.le p
  rw [hrpow, neg_div, Real.exp_neg, ← mul_inv, ← one_div,
    div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos ht p) (Real.exp_pos (c₀ / t)))]
  let u : ℝ := c₀ / (p * t)
  have hu : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpow : u ^ p ≤ Real.exp (c₀ / t) := by
    calc u ^ p ≤ (Real.exp u) ^ p := Real.rpow_le_rpow (by positivity) hu hp.le
      _ = Real.exp (u * p) := (Real.exp_mul u p).symm
      _ = Real.exp (c₀ / t) := by dsimp [u]; congr 1; field_simp [hp.ne', ht.ne']
  have h1 : ((p / c₀) * t * u) ^ p = 1 := by
    rw [show (p / c₀) * t * u = 1 by dsimp [u]; field_simp [hc₀.ne', hp.ne', ht.ne'],
      Real.one_rpow]
  calc (1 : ℝ) = ((p / c₀) * t * u) ^ p := h1.symm
    _ = (p / c₀) ^ p * t ^ p * u ^ p := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
    _ ≤ (p / c₀) ^ p * t ^ p * Real.exp (c₀ / t) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (p / c₀) ^ p * (t ^ p * Real.exp (c₀ / t)) := by ring

private lemma taylor_remainder_bound (g : ℕ → ℝ → ℂ) (N : ℕ) {M : ℝ} (_hM : 0 ≤ M)
    (hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1))
    (hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤ M) :
    ‖g 0 1 - ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ)‖ ≤ M / (N.factorial : ℝ) := by
  cases N with
  | zero => simpa using hbd 1 ⟨zero_le_one, le_rfl⟩
  | succ N =>
    have hrem : ∀ k : ℕ, 1 ≤ k → k ≤ N + 1 →
        g 0 1 - ∑ n ∈ Finset.range k, g n 0 / (n.factorial : ℂ) =
          ∫ s in (0 : ℝ)..1,
            ((((1 - s) ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ)) * g k s := by
      intro k hk1 hkN
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
            div_one, Nat.zero_add, Nat.sub_self, pow_zero, Complex.ofReal_one, one_mul]
          have hint : IntervalIntegrable (g 1) volume 0 1 :=
            (hcont 1 (by omega)).intervalIntegrable_of_Icc zero_le_one
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
            (hcont 0 (by omega)) (fun s hs ↦ hderiv 0 (by omega) s hs) hint).symm
        | succ k =>
          have ihk := ih (by omega) (by omega)
          let F : ℝ → ℂ := fun s ↦
            -((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
          have hF_cont : ContinuousOn F (Icc 0 1) := by
            refine ContinuousOn.neg (ContinuousOn.mul ?_ (hcont (k + 1) (by omega)))
            exact Complex.continuous_ofReal.comp_continuousOn (by fun_prop)
          have hF_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F
              (((((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s) -
                ((((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)) s := by
            intro s hs
            have hpoly : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ))
                (-((1 - s) ^ k / (k.factorial : ℝ))) s := by
              have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
                ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
              have h2 := ((hasDerivAt_pow (k + 1) (1 - s)).comp s h1).div_const
                (((k + 1).factorial : ℝ))
              refine h2.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.add_sub_cancel]
              field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
                (by positivity : (k : ℝ) + 1 ≠ 0)]
            have hpoly_c : HasDerivAt
                (fun u : ℝ ↦ (((1 - u) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ))
                ((-((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) s :=
              hpoly.ofReal_comp.congr_deriv (by push_cast; rfl)
            have hmul := (hpoly_c.mul (hderiv (k + 1) (by omega) s hs)).neg
            refine hmul.congr_deriv ?_
            push_cast; ring
          have hint1 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * g (k + 1) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 1) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hint2 : IntervalIntegrable
              (fun s : ℝ ↦ (((1 - s) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) * g (k + 2) s)
              volume 0 1 :=
            (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
              (hcont (k + 2) (by omega))).intervalIntegrable_of_Icc zero_le_one
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont
            hF_deriv (hint1.sub hint2)
          rw [intervalIntegral.integral_sub hint1 hint2] at hftc
          have hF1 : F 1 = 0 := by simp [F]
          have hF0 : F 0 = -(g (k + 1) 0 / ((k + 1).factorial : ℂ)) := by
            simp [F, div_eq_mul_inv, mul_comm]
          rw [hF1, hF0, zero_sub, neg_neg] at hftc
          rw [Finset.sum_range_succ, ← sub_sub, ihk]
          simp only [Nat.add_sub_cancel] at hftc ⊢
          linear_combination hftc
    have htop := hrem (N + 1) (Nat.succ_pos N) le_rfl
    simp only [Nat.add_sub_cancel] at htop
    rw [htop]
    have hnorm_int : ‖∫ s in (0 : ℝ)..1,
        (((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ ≤
        ∫ s in (0 : ℝ)..1, ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint_lhs : IntervalIntegrable
        (fun s : ℝ ↦ ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖)
        volume 0 1 :=
      (ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn (by fun_prop))
        (hcont (N + 1) le_rfl)).intervalIntegrable_of_Icc zero_le_one |>.norm
    have hint_rhs : IntervalIntegrable
        (fun s : ℝ ↦ ((1 - s) ^ N / (N.factorial : ℝ)) * M) volume 0 1 :=
      (ContinuousOn.mul (by fun_prop) continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    have hle_int : (∫ s in (0 : ℝ)..1,
          ‖(((1 - s) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * g (N + 1) s‖) ≤
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M := by
      refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have hfac : 0 ≤ (1 - s) ^ N / (N.factorial : ℝ) :=
        div_nonneg (pow_nonneg hs0 N) (by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac]
      exact mul_le_mul_of_nonneg_left (hbd s hs) hfac
    have hval_rhs : ∫ s in (0 : ℝ)..1, ((1 - s) ^ N / (N.factorial : ℝ)) * M =
        M / ((N + 1).factorial : ℝ) := by
      have hF_d : ∀ s ∈ (univ : Set ℝ),
          HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (N + 1) / ((N + 1).factorial : ℝ)) * M)
            (((1 - s) ^ N / (N.factorial : ℝ)) * M) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) - u) (-1) s :=
          ((hasDerivAt_id s).const_sub (1 : ℝ)).congr_deriv (by ring)
        have h2 := ((hasDerivAt_pow (N + 1) (1 - s)).comp s h1).div_const
          ((N + 1).factorial : ℝ)
        refine (h2.neg.mul_const M).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N),
          (by positivity : (N : ℝ) + 1 ≠ 0)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_d s trivial)
        hint_rhs
      rw [hftc]; simp [div_eq_mul_inv, mul_comm]
    exact hnorm_int.trans (hle_int.trans_eq hval_rhs)

private lemma analyticOnNhd_iteratedDeriv_thetaShadowPsi (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k thetaShadowPsi) {z : ℂ | 0 < z.im} := by
  have h0 : AnalyticOnNhd ℂ thetaShadowPsi {z : ℂ | 0 < z.im} :=
    differentiableOn_thetaShadowPsi.analyticOnNhd
      (Complex.continuous_im.isOpen_preimage _ isOpen_Ioi)
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma norm_iteratedDeriv_thetaShadowPsi_le_of_le_im (k : ℕ) :
    ∀ {y₀ : ℝ}, 0 < y₀ → ∃ C > 0, ∀ z : ℂ, y₀ ≤ z.im →
      ‖iteratedDeriv k thetaShadowPsi z‖ ≤ C * Real.exp (-Real.pi * z.im / 8) := by
  induction k with
  | zero =>
    intro y₀ hy₀
    simpa using norm_thetaShadowPsi_le_of_le_im hy₀
  | succ k ih =>
    intro y₀ hy₀
    obtain ⟨C_k, hC_k, hbd_k⟩ := ih (half_pos hy₀)
    let r : ℝ := y₀ / 2
    have hr : 0 < r := half_pos hy₀
    refine ⟨C_k * Real.exp (Real.pi * r / 8) / r, by positivity, fun z hz ↦ ?_⟩
    have hcl_sub : Metric.closedBall z r ⊆ {ζ : ℂ | 0 < ζ.im} := fun ζ hζ ↦ by
      have hd := (Complex.abs_im_le_norm (ζ - z)).trans (mem_closedBall_iff_norm.mp hζ)
      rw [abs_le] at hd; simp only [Complex.sub_im] at hd
      change 0 < ζ.im; dsimp [r] at hd; linarith
    have hdiff : DiffContOnCl ℂ (iteratedDeriv k thetaShadowPsi) (Metric.ball z r) :=
      ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k).differentiableOn.mono
        (Metric.closure_ball_subset_closedBall.trans hcl_sub)).diffContOnCl
    have hsp : ∀ ζ ∈ Metric.sphere z r,
        ‖iteratedDeriv k thetaShadowPsi ζ‖ ≤
          (C_k * Real.exp (Real.pi * r / 8)) * Real.exp (-Real.pi * z.im / 8) := by
      intro ζ hζ
      have hd := (Complex.abs_im_le_norm (ζ - z)).trans
        (mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hζ))
      rw [abs_le] at hd; simp only [Complex.sub_im] at hd
      have hζ_im : y₀ / 2 ≤ ζ.im := by dsimp [r] at hd; linarith
      calc ‖iteratedDeriv k thetaShadowPsi ζ‖
          ≤ C_k * Real.exp (-Real.pi * ζ.im / 8) := hbd_k ζ hζ_im
        _ ≤ C_k * Real.exp (-Real.pi * z.im / 8 + Real.pi * r / 8) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_k.le
            nlinarith [Real.pi_pos, hd.1]
        _ = (C_k * Real.exp (Real.pi * r / 8)) * Real.exp (-Real.pi * z.im / 8) := by
            rw [Real.exp_add]; ring
    rw [iteratedDeriv_succ]
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hsp).trans_eq ?_
    ring

private lemma iteratedDeriv_thetaShadowPsi_cusp_approach_bound_rat (α : ℚ) (k : ℕ) :
    ∀ {K : ℝ}, 0 < K → ∃ C > 0, ∃ c₀ > 0, ∃ δ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ δ →
      |w.re - (α : ℝ)| ≤ K * w.im →
      ‖iteratedDeriv k thetaShadowPsi w‖ ≤
        C * w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / w.im) := by
  induction k with
  | zero =>
    intro K hK
    simpa using thetaShadowPsi_cusp_approach_bound_rat α hK
  | succ k ih =>
    intro K hK
    have hK' : 0 < 2 * K + 1 := by positivity
    obtain ⟨C_k, hC_k, c_k, hc_k, δ_k, hδ_k, hbd_k⟩ := ih hK'
    let C : ℝ := 2 * (K + 1) * C_k * (2 : ℝ) ^ (3 / 2 + (k : ℝ))
    let c₀ : ℝ := 2 * c_k / 3
    let δ : ℝ := min (2 * δ_k / 3) 1
    refine ⟨C, by positivity, c₀, by positivity, δ, lt_min (by positivity) one_pos,
      fun w hw_pos hw_le hw_cone ↦ ?_⟩
    let r : ℝ := w.im / (2 * (K + 1))
    have hr : 0 < r := by positivity
    have hr_half : r ≤ w.im / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    have hcl_sub : Metric.closedBall w r ⊆ {ζ : ℂ | 0 < ζ.im} := fun ζ hζ ↦ by
      have hd := (Complex.abs_im_le_norm (ζ - w)).trans (mem_closedBall_iff_norm.mp hζ)
      rw [abs_le] at hd; simp only [Complex.sub_im] at hd
      change 0 < ζ.im; linarith
    have hdiff : DiffContOnCl ℂ (iteratedDeriv k thetaShadowPsi) (Metric.ball w r) :=
      ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k).differentiableOn.mono
        (Metric.closure_ball_subset_closedBall.trans hcl_sub)).diffContOnCl
    let M : ℝ := C_k * (2 : ℝ) ^ (3 / 2 + (k : ℝ)) *
      w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / w.im)
    have hsp : ∀ ζ ∈ Metric.sphere w r, ‖iteratedDeriv k thetaShadowPsi ζ‖ ≤ M := by
      intro ζ hζ
      have hd_norm : ‖ζ - w‖ ≤ r := mem_closedBall_iff_norm.mp (Metric.sphere_subset_closedBall hζ)
      have hd_im := (Complex.abs_im_le_norm (ζ - w)).trans hd_norm
      have hd_re := (Complex.abs_re_le_norm (ζ - w)).trans hd_norm
      rw [abs_le] at hd_im hd_re
      simp only [Complex.sub_im, Complex.sub_re] at hd_im hd_re
      have hζ_im_lo : w.im / 2 ≤ ζ.im := by linarith
      have hζ_im_pos : 0 < ζ.im := by linarith
      have hζ_im_δ : ζ.im ≤ δ_k := by
        have hwδ : w.im ≤ 2 * δ_k / 3 := hw_le.trans (min_le_left _ _)
        linarith
      have hζ_cone : |ζ.re - (α : ℝ)| ≤ (2 * K + 1) * ζ.im := by
        have htri : |ζ.re - (α : ℝ)| ≤ |ζ.re - w.re| + |w.re - (α : ℝ)| := by
          calc |ζ.re - (α : ℝ)| = |(ζ.re - w.re) + (w.re - (α : ℝ))| := by ring_nf
            _ ≤ |ζ.re - w.re| + |w.re - (α : ℝ)| := abs_add_le _ _
        have h1 : |ζ.re - w.re| ≤ w.im / 2 := (abs_le.mpr hd_re).trans hr_half
        calc |ζ.re - (α : ℝ)| ≤ w.im / 2 + K * w.im := by linarith
          _ = (2 * K + 1) * (w.im / 2) := by ring
          _ ≤ (2 * K + 1) * ζ.im := mul_le_mul_of_nonneg_left hζ_im_lo (by positivity)
      have hbd := hbd_k ζ hζ_im_pos hζ_im_δ hζ_cone
      have hrpow_le : ζ.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) ≤
          (2 : ℝ) ^ (3 / 2 + (k : ℝ)) * w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) := by
        have hexp_nonpos : -(3 / 2 : ℝ) - (k : ℝ) ≤ 0 := by
          have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
        calc ζ.im ^ (-(3 / 2 : ℝ) - (k : ℝ))
            ≤ (w.im / 2) ^ (-(3 / 2 : ℝ) - (k : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (half_pos hw_pos) hζ_im_lo hexp_nonpos
          _ = w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) * ((2 : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ)))⁻¹ := by
              rw [div_eq_mul_inv, Real.mul_rpow hw_pos.le (by positivity),
                Real.inv_rpow (by norm_num)]
          _ = (2 : ℝ) ^ (3 / 2 + (k : ℝ)) * w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) := by
              rw [← Real.rpow_neg (by norm_num),
                show -(-(3 / 2 : ℝ) - (k : ℝ)) = 3 / 2 + (k : ℝ) by ring, mul_comm]
      have hexp_le : Real.exp (-c_k / ζ.im) ≤ Real.exp (-c₀ / w.im) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hw_pos hζ_im_pos]
        dsimp [c₀]; nlinarith [hc_k.le]
      calc ‖iteratedDeriv k thetaShadowPsi ζ‖
          ≤ C_k * ζ.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c_k / ζ.im) := hbd
        _ ≤ C_k * ((2 : ℝ) ^ (3 / 2 + (k : ℝ)) * w.im ^ (-(3 / 2 : ℝ) - (k : ℝ))) *
              Real.exp (-c₀ / w.im) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hC_k.le) hexp_le
              (Real.exp_pos _).le (by positivity)
        _ = M := by dsimp [M]; ring
    rw [iteratedDeriv_succ]
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hsp).trans_eq ?_
    have hrpow_step : w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) / w.im =
        w.im ^ (-(3 / 2 : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one w.im, ← Real.rpow_add hw_pos]
      congr 1; push_cast; ring
    dsimp [M, C, r]
    rw [show C_k * (2 : ℝ) ^ (3 / 2 + (k : ℝ)) * w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) *
          Real.exp (-c₀ / w.im) / (w.im / (2 * (K + 1))) =
        (2 * (K + 1) * C_k * (2 : ℝ) ^ (3 / 2 + (k : ℝ))) *
          (w.im ^ (-(3 / 2 : ℝ) - (k : ℝ)) / w.im) * Real.exp (-c₀ / w.im) by
        field_simp [(by positivity : (2 : ℝ) * (K + 1) ≠ 0)],
      hrpow_step]

private noncomputable def varthetaDerivRay (k : ℕ) (w : ℂ) : ℂ :=
  ((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
    ∫ t in Ioi (0 : ℝ), iteratedDeriv k thetaShadowPsi (w + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I

private lemma varthetaDerivRay_zero {w : ℂ} (hw : 0 < w.im) :
    varthetaDerivRay 0 w = varthetaPsi w := by
  rw [varthetaPsi_eq_eichlerRayIntegral hw, eichlerRayIntegral_def, varthetaDerivRay]
  congr 2; ext t
  simp [iteratedDeriv_zero]

private lemma integrableOn_rpow_neg_half_mul_exp_Ioi_upper {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-a * t)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t 1 |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hrp : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1
    refine hrp.mono' (AEStronglyMeasurable.mul hrp.aestronglyMeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by nlinarith [ht.1, ha]))
  · have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t)) (Ioi 1) :=
      (integrableOn_exp_neg_mul_Ioi ha).mono_set (Ioi_subset_Ioi zero_le_one)
    refine hexp.mono' ((ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (ContinuousAt.rpow continuousAt_id continuousAt_const
        (Or.inl (ne_of_gt (lt_trans zero_lt_one ht)))).continuousWithinAt)
        measurableSet_Ioi).mul hexp.aestronglyMeasurable) ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht1 : 1 < t := ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by norm_num))

private lemma hasDerivAt_varthetaDerivRay (k : ℕ) {w₀ : ℂ} (hw₀ : 0 < w₀.im) :
    HasDerivAt (varthetaDerivRay k) (varthetaDerivRay (k + 1) w₀) w₀ := by
  let r : ℝ := w₀.im / 4
  have hr : 0 < r := by positivity
  obtain ⟨C₀, hC₀, hbd₀⟩ := norm_iteratedDeriv_thetaShadowPsi_le_of_le_im k hr
  obtain ⟨C₁, hC₁, hbd₁⟩ := norm_iteratedDeriv_thetaShadowPsi_le_of_le_im (k + 1) hr
  have hball_im {w : ℂ} (hw : w ∈ Metric.ball w₀ r) : 3 * r < w.im := by
    have hd := (Complex.abs_im_le_norm (w - w₀)).trans_lt (mem_ball_iff_norm.mp hw)
    rw [abs_lt] at hd; simp only [Complex.sub_im] at hd; dsimp [r] at hd ⊢; linarith
  let F : ℂ → ℝ → ℂ := fun w t ↦
    iteratedDeriv k thetaShadowPsi (w + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I
  let F' : ℂ → ℝ → ℂ := fun w t ↦
    iteratedDeriv (k + 1) thetaShadowPsi (w + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I
  have hF_meas_at (w : ℂ) (hw_pos : 0 < w.im) (m : ℕ) :
      AEStronglyMeasurable (fun t : ℝ ↦
        iteratedDeriv m thetaShadowPsi (w + (t : ℂ) * Complex.I) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    have hθ : ContinuousAt (fun s : ℝ ↦
        iteratedDeriv m thetaShadowPsi (w + (s : ℂ) * Complex.I)) t := by
      have ha := ((analyticOnNhd_iteratedDeriv_thetaShadowPsi m) (w + (t : ℂ) * Complex.I)
        (by simp; linarith)).continuousAt
      have hc : Continuous (fun s : ℝ ↦ w + (s : ℂ) * Complex.I) := by fun_prop
      exact ContinuousAt.comp (g := iteratedDeriv m thetaShadowPsi) ha hc.continuousAt
    have hcp : ContinuousAt (fun s : ℝ ↦ ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * Complex.I)
        (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
        (Complex.continuous_ofReal.mul continuous_const).continuousAt
    exact ((hθ.mul hcp).mul continuousAt_const).continuousWithinAt
  have hF_meas : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
    filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
    exact hF_meas_at w (by linarith [hball_im hw]) k
  have hnorm_cp {t : ℝ} (ht : 0 < t) :
      ‖((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ = t ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real (by simp [ht.ne', Complex.I_ne_zero])]
    simp [Real.norm_of_nonneg ht.le]
  have hF_int : IntegrableOn (F w₀) (Ioi 0) :=
    ((integrableOn_rpow_neg_half_mul_exp_Ioi_upper
        (by positivity : 0 < Real.pi / 8)).const_mul C₀).mono'
      (hF_meas_at w₀ hw₀ k) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht_pos : 0 < t := ht
        dsimp [F]; rw [norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_cp ht_pos]
        have hθ : ‖iteratedDeriv k thetaShadowPsi (w₀ + (t : ℂ) * Complex.I)‖ ≤
            C₀ * Real.exp (-(Real.pi / 8) * t) :=
          (hbd₀ _ (by simp; dsimp [r]; linarith)).trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by simp; nlinarith [Real.pi_pos, hw₀])) hC₀.le)
        calc ‖iteratedDeriv k thetaShadowPsi (w₀ + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ))
            ≤ (C₀ * Real.exp (-(Real.pi / 8) * t)) * t ^ (-(1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg ht_pos.le _)
          _ = C₀ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 8) * t)) := by ring)
  have h_diff : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (F · t) (F' w t) w :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      have ht_pos : 0 < t := ht
      have hw_im : 0 < (w + (t : ℂ) * Complex.I).im := by simp; linarith [hball_im hw]
      have hdθ : HasDerivAt (iteratedDeriv k thetaShadowPsi)
          (iteratedDeriv (k + 1) thetaShadowPsi (w + (t : ℂ) * Complex.I))
          (w + (t : ℂ) * Complex.I) := by
        rw [iteratedDeriv_succ]
        exact ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k _ hw_im).differentiableAt).hasDerivAt
      have hcomp := hdθ.comp w ((hasDerivAt_id w).add_const ((t : ℂ) * Complex.I))
      simpa [F, F', Function.comp_def] using
        (hcomp.mul_const (((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)))).mul_const Complex.I
  have h_bd : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ w ∈ Metric.ball w₀ r,
      ‖F' w t‖ ≤ C₁ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 8) * t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw ↦ by
      have ht_pos : 0 < t := ht; have hw_im := hball_im hw
      dsimp [F']; rw [norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_cp ht_pos]
      have hθ : ‖iteratedDeriv (k + 1) thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
          C₁ * Real.exp (-(Real.pi / 8) * t) :=
        (hbd₁ _ (by simp; linarith)).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simp; nlinarith [Real.pi_pos, hw_im, hr])) hC₁.le)
      calc ‖iteratedDeriv (k + 1) thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ))
          ≤ (C₁ * Real.exp (-(Real.pi / 8) * t)) * t ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg ht_pos.le _)
        _ = C₁ * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 8) * t)) := by ring
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds w₀ hr) hF_meas hF_int (hF_meas_at w₀ hw₀ (k + 1)) h_bd
    ((integrableOn_rpow_neg_half_mul_exp_Ioi_upper (by positivity)).const_mul C₁) h_diff
  exact hd.const_mul (((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹)

private lemma iteratedDeriv_varthetaPsi_eq_varthetaDerivRay (n : ℕ) :
    ∀ {w : ℂ}, 0 < w.im → iteratedDeriv n varthetaPsi w = varthetaDerivRay n w := by
  induction n with
  | zero =>
    intro w hw; simp [iteratedDeriv_zero, varthetaDerivRay_zero hw]
  | succ n ih =>
    intro w hw
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n varthetaPsi =ᶠ[nhds w] varthetaDerivRay n := by
      have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := Complex.continuous_im.isOpen_preimage _ isOpen_Ioi
      filter_upwards [hopen.mem_nhds hw] with ζ hζ
      exact ih hζ
    exact (hasDerivAt_varthetaDerivRay n hw).congr_of_eventuallyEq hev |>.deriv

private lemma analyticOnNhd_varthetaPsi :
    AnalyticOnNhd ℂ varthetaPsi {w : ℂ | 0 < w.im} := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := Complex.continuous_im.isOpen_preimage _ isOpen_Ioi
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hopen
  have hev : varthetaPsi =ᶠ[nhds w] varthetaDerivRay 0 := by
    filter_upwards [hopen.mem_nhds hw] with ζ hζ
    exact (varthetaDerivRay_zero hζ).symm
  exact ((hasDerivAt_varthetaDerivRay 0 hw).congr_of_eventuallyEq hev).differentiableAt
    |>.differentiableWithinAt

private lemma analyticOnNhd_iteratedDeriv_varthetaPsi (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k varthetaPsi) {w : ℂ | 0 < w.im} := by
  induction k with
  | zero => simpa using analyticOnNhd_varthetaPsi
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma integrableOn_iteratedDeriv_ray_mul_rpow (α : ℚ) (k m : ℕ) :
    IntegrableOn (fun t : ℝ ↦
      ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
        t ^ (-(1 / 2 : ℝ) - (m : ℝ))) (Ioi 0) := by
  obtain ⟨C_c, hC_c, c₀, hc₀, δ, hδ, hcusp⟩ :=
    iteratedDeriv_thetaShadowPsi_cusp_approach_bound_rat α k one_pos
  let δ₀ : ℝ := min δ (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  obtain ⟨C_i, hC_i, hinf⟩ := norm_iteratedDeriv_thetaShadowPsi_le_of_le_im k hδ₀
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
      ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
        t ^ (-(1 / 2 : ℝ) - (m : ℝ))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    have hθ : ContinuousAt (fun s : ℝ ↦
        iteratedDeriv k thetaShadowPsi ((α : ℂ) + (s : ℂ) * Complex.I)) t :=
      ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k _ (by simp [ht_pos])).continuousAt).comp
        (by fun_prop : Continuous _).continuousAt
    exact (hθ.norm.mul (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl ht_pos.ne'))).continuousWithinAt
  have hsplit : Ioi (0 : ℝ) = Ioc 0 δ₀ ∪ Ioi δ₀ := by
    ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun h ↦ le_or_gt t δ₀ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
      fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · let p : ℝ := (k : ℝ) + (m : ℝ) + 2
    have hp : 0 < p := by positivity
    refine (integrableOn_const (C := C_c * (p / c₀) ^ p) (hs := measure_Ioc_lt_top.ne)).mono'
      (hmeas.mono_set Ioc_subset_Ioi_self) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht.1
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    have hθ := hcusp ((α : ℂ) + (t : ℂ) * Complex.I) (by simp [ht_pos])
      (by simp [ht.2.trans (min_le_left _ _)]) (by simp [ht_pos.le])
    have hθ' : ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_c * t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / t) := by simpa using hθ
    have hcomb : t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) = t ^ (-p) := by
      rw [← Real.rpow_add ht_pos]; congr 1; dsimp [p]; ring
    calc ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
          t ^ (-(1 / 2 : ℝ) - (m : ℝ))
        ≤ C_c * (t ^ (-p) * Real.exp (-c₀ / t)) := by
          calc _ ≤ (C_c * t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / t)) *
                t ^ (-(1 / 2 : ℝ) - (m : ℝ)) :=
                mul_le_mul_of_nonneg_right hθ' (Real.rpow_nonneg ht_pos.le _)
            _ = C_c * (t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) *
                Real.exp (-c₀ / t)) := by ring
            _ = _ := by rw [hcomb]
      _ ≤ C_c * (p / c₀) ^ p :=
          mul_le_mul_of_nonneg_left (rpow_neg_exp_inv_le_const_upper p hc₀ ht_pos hp) hC_c.le
  · let K₁ : ℝ := C_i * δ₀ ^ (-(1 / 2 : ℝ) - (m : ℝ))
    refine (((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
        (Ioi_subset_Ioi hδ₀.le)).const_mul K₁).mono'
      (hmeas.mono_set (Ioi_subset_Ioi hδ₀.le))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    have ht_δ : δ₀ < t := ht; have ht_pos : 0 < t := lt_trans hδ₀ ht_δ
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    have hθ : ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_i * Real.exp (-(Real.pi / 8) * t) :=
      (hinf _ (by simp; linarith)).trans_eq (by
        simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        ring_nf)
    exact (mul_le_mul hθ (Real.rpow_le_rpow_of_nonpos hδ₀ ht_δ.le
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith))
      (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans_eq (by dsimp [K₁]; ring)

private lemma integral_iteratedDeriv_thetaShadowPsi_ray_ibp (α : ℚ) (k m : ℕ) :
    ∫ t in Ioi (0 : ℝ),
        iteratedDeriv (k + 1) thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I =
      (1 / 2 + (m : ℂ)) * ∫ t in Ioi (0 : ℝ),
        iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) * Complex.I := by
  let u : ℝ → ℂ := fun t ↦
    iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ))
  let g₁ : ℝ → ℂ := fun t ↦
    iteratedDeriv (k + 1) thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ)) * Complex.I
  let g₂ : ℝ → ℂ := fun t ↦
    (1 / 2 + (m : ℂ)) * (iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
      ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) * Complex.I)
  have hnorm_cp (j : ℕ) {t : ℝ} (ht : 0 < t) :
      ‖((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (j : ℂ))‖ = t ^ (-(1 / 2 : ℝ) - (j : ℝ)) := by
    rw [show -(1 / 2 : ℂ) - (j : ℂ) = ((-(1 / 2 : ℝ) - (j : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real (by simp [ht.ne', Complex.I_ne_zero])]
    simp [Real.norm_of_nonneg ht.le]
  have hg₁_int : IntegrableOn g₁ (Ioi 0) := by
    have hmeas : AEStronglyMeasurable g₁ (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht
      have hθ : ContinuousAt (fun s : ℝ ↦
          iteratedDeriv (k + 1) thetaShadowPsi ((α : ℂ) + (s : ℂ) * Complex.I)) t :=
        ((analyticOnNhd_iteratedDeriv_thetaShadowPsi (k + 1) _
          (by simp [ht_pos])).continuousAt).comp (by fun_prop : Continuous _).continuousAt
      have hcp : ContinuousAt (fun s : ℝ ↦
          ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ))) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * Complex.I)
          (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
          (by fun_prop : Continuous _).continuousAt
      exact ((hθ.mul hcp).mul continuousAt_const).continuousWithinAt
    refine (integrableOn_iteratedDeriv_ray_mul_rpow α (k + 1) m).mono' hmeas
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    dsimp [g₁]; rw [norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_cp m ht]
  have hg₂_int : IntegrableOn g₂ (Ioi 0) := by
    have hmeas : AEStronglyMeasurable g₂ (volume.restrict (Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht
      have hθ : ContinuousAt (fun s : ℝ ↦
          iteratedDeriv k thetaShadowPsi ((α : ℂ) + (s : ℂ) * Complex.I)) t :=
        ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k _ (by simp [ht_pos])).continuousAt).comp
          (by fun_prop : Continuous _).continuousAt
      have hcp : ContinuousAt (fun s : ℝ ↦
          ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ))) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * Complex.I)
          (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
          (by fun_prop : Continuous _).continuousAt
      exact (((hθ.mul hcp).mul continuousAt_const).const_mul _).continuousWithinAt
    refine ((integrableOn_iteratedDeriv_ray_mul_rpow α k (m + 1)).const_mul
      (1 / 2 + (m : ℝ))).mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_)
    dsimp [g₂]
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_cp (m + 1) ht,
      show ‖(1 / 2 : ℂ) + (m : ℂ)‖ = 1 / 2 + (m : ℝ) by
        rw [show (1 / 2 : ℂ) + (m : ℂ) = ((1 / 2 + (m : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
  have hu_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt u (g₁ t - g₂ t) t := by
    have hθ_d : HasDerivAt (fun s : ℝ ↦
        iteratedDeriv k thetaShadowPsi ((α : ℂ) + (s : ℂ) * Complex.I))
        (iteratedDeriv (k + 1) thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) * Complex.I) t := by
      have hd : HasDerivAt (iteratedDeriv k thetaShadowPsi)
          (iteratedDeriv (k + 1) thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I))
          ((α : ℂ) + (t : ℂ) * Complex.I) := by
        rw [iteratedDeriv_succ]
        exact ((analyticOnNhd_iteratedDeriv_thetaShadowPsi k _
          (by simpa using ht)).differentiableAt).hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ ↦ (α : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t).mul_const Complex.I).const_add (α : ℂ)
      exact hd.comp t hlin
    have hcp_d : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ)))
        ((-(1 / 2 : ℂ) - (m : ℂ)) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ)) * Complex.I) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
        simpa using Complex.ofRealCLM.hasDerivAt (x := t).mul_const Complex.I
      have hpw : HasDerivAt (fun w : ℂ ↦ w ^ (-(1 / 2 : ℂ) - (m : ℂ)))
          ((-(1 / 2 : ℂ) - (m : ℂ)) *
            ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (m : ℂ) - 1)) ((t : ℂ) * Complex.I) := by
        simpa using (hasDerivAt_id _).cpow_const (Or.inr (by simp [ht.ne']))
      refine (hpw.comp t hlin).congr_deriv ?_
      rw [show -(1 / 2 : ℂ) - (m : ℂ) - 1 = -(1 / 2 : ℂ) - ((m + 1 : ℕ) : ℂ) by
        push_cast; ring]
    refine (hθ_d.mul hcp_d).congr_deriv ?_
    dsimp [g₁, g₂]; ring
  have hu_top : Tendsto u atTop (nhds 0) := by
    obtain ⟨C_i, hC_i, hinf⟩ := norm_iteratedDeriv_thetaShadowPsi_le_of_le_im k one_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp_lim : Tendsto (fun t : ℝ ↦ C_i * Real.exp (-(Real.pi / 8) * t)) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (by linarith [Real.pi_pos] : -(Real.pi / 8) < 0) tendsto_id)).const_mul C_i
    refine squeeze_zero' (eventually_ge_atTop 1 |>.mono fun _ _ ↦ norm_nonneg _)
      (eventually_ge_atTop 1 |>.mono fun t ht ↦ ?_) hexp_lim
    have ht1 : 1 ≤ t := ht; have ht_pos : 0 < t := by linarith
    dsimp [u]; rw [norm_mul, hnorm_cp m ht_pos]
    have hθ : ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_i * Real.exp (-(Real.pi / 8) * t) :=
      (hinf _ (by simp; linarith)).trans_eq (by
        simp only [Complex.add_im, Complex.ratCast_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        ring_nf)
    have hrp_le : t ^ (-(1 / 2 : ℝ) - (m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht1
        (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    exact (mul_le_mul hθ hrp_le (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans_eq
      (mul_one _)
  have hu_zero : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    obtain ⟨C_c, hC_c, c₀, hc₀, δ, hδ, hcusp⟩ :=
      iteratedDeriv_thetaShadowPsi_cusp_approach_bound_rat α k one_pos
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let p : ℝ := (k : ℝ) + (m : ℝ) + 3
    have hp : 0 < p := by positivity
    have hlim_id : Tendsto (fun t : ℝ ↦ C_c * (p / c₀) ^ p * t)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using ((continuous_id.const_mul (C_c * (p / c₀) ^ p)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio δ, isOpen_Iio, hδ, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_id
    filter_upwards [hmem] with t ht
    have ht_pos : 0 < t := ht.1
    dsimp [u]; rw [norm_mul, hnorm_cp m ht_pos]
    have hθ : ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_c * t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / t) := by
      simpa using hcusp ((α : ℂ) + (t : ℂ) * Complex.I) (by simp [ht_pos])
        (by simp [ht.2.le]) (by simp [ht_pos.le])
    have hcomb : t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ)) =
        t * t ^ (-p) := by
      conv_lhs => rw [← Real.rpow_add ht_pos]
      conv_rhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht_pos]; congr 1; dsimp [p]; ring
    calc ‖iteratedDeriv k thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I)‖ *
          t ^ (-(1 / 2 : ℝ) - (m : ℝ))
        ≤ (C_c * t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * Real.exp (-c₀ / t)) *
            t ^ (-(1 / 2 : ℝ) - (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg ht_pos.le _)
      _ = C_c * (t * t ^ (-p)) * Real.exp (-c₀ / t) := by
          calc _ = C_c * (t ^ (-(3 / 2 : ℝ) - (k : ℝ)) * t ^ (-(1 / 2 : ℝ) - (m : ℝ))) *
                Real.exp (-c₀ / t) := by ring
            _ = _ := by rw [hcomb]
      _ = C_c * (t ^ (-p) * Real.exp (-c₀ / t)) * t := by ring
      _ ≤ C_c * (p / c₀) ^ p * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (rpow_neg_exp_inv_le_const_upper p hc₀ ht_pos hp) hC_c.le) ht_pos.le
  have hIoi_a {a : ℝ} (ha : 0 < a) :
      ∫ t in Ioi a, (g₁ t - g₂ t) = -u a := by
    have hint_sub : IntegrableOn (fun t ↦ g₁ t - g₂ t) (Ioi a) :=
      (hg₁_int.sub hg₂_int).mono_set (Ioi_subset_Ioi ha.le)
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ hu_deriv (lt_of_lt_of_le ha ht)) hint_sub hu_top
  have hint_sub0 : IntegrableOn (fun t ↦ g₁ t - g₂ t) (Ioi 0) := hg₁_int.sub hg₂_int
  have hlim_int : Tendsto (fun a : ℝ ↦ ∫ t in Ioi a, (g₁ t - g₂ t)) (nhdsWithin 0 (Ioi 0))
      (nhds (∫ t in Ioi (0 : ℝ), (g₁ t - g₂ t))) := by
    have heq (a : ℝ) (ha : 0 < a) :
        ∫ t in Ioi a, (g₁ t - g₂ t) =
          ∫ t in Ioi (0 : ℝ), Set.indicator (Ioi a) (fun s ↦ g₁ s - g₂ s) t := by
      conv_lhs => rw [← Set.inter_eq_right.mpr (Ioi_subset_Ioi ha.le)]
      rw [setIntegral_indicator measurableSet_Ioi]
    have hmem : Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Ioi 0) := self_mem_nhdsWithin
    have htend : Tendsto
        (fun a : ℝ ↦ ∫ t in Ioi (0 : ℝ), Set.indicator (Ioi a) (fun s ↦ g₁ s - g₂ s) t)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ t in Ioi (0 : ℝ), (g₁ t - g₂ t))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g₁ t - g₂ t‖) ?_ ?_
        hint_sub0.norm ?_
      · filter_upwards [hmem] with a _
        exact hint_sub0.aestronglyMeasurable.indicator measurableSet_Ioi
      · filter_upwards [hmem] with a _
        exact (ae_restrict_mem measurableSet_Ioi).mono fun t _ ↦ norm_indicator_le_norm_self _ t
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
          have ht0 : 0 < t := ht
          have hev : ∀ᶠ a in nhdsWithin (0 : ℝ) (Ioi 0),
              Set.indicator (Ioi a) (fun s ↦ g₁ s - g₂ s) t = g₁ t - g₂ t := by
            have hI : Ioo (0 : ℝ) t ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
              mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio, ht0, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
            filter_upwards [hI] with a ha
            exact Set.indicator_of_mem ha.2 _
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact htend.congr' (by filter_upwards [hmem] with a ha; exact (heq a ha).symm)
  have hzero : ∫ t in Ioi (0 : ℝ), (g₁ t - g₂ t) = 0 := by
    have hlim_neg_u : Tendsto (fun a : ℝ ↦ ∫ t in Ioi a, (g₁ t - g₂ t))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ -u a) (nhdsWithin 0 (Ioi 0)) (nhds (-0)) := hu_zero.neg
      rw [neg_zero] at h1
      exact h1.congr' (by filter_upwards [self_mem_nhdsWithin] with a ha; exact (hIoi_a ha).symm)
    exact tendsto_nhds_unique hlim_int hlim_neg_u
  have hsub := integral_sub hg₁_int hg₂_int
  rw [hzero] at hsub
  have heq : ∫ t in Ioi (0 : ℝ), g₁ t = ∫ t in Ioi (0 : ℝ), g₂ t := sub_eq_zero.mp hsub.symm
  simpa [g₁, g₂, integral_const_mul] using heq

private lemma uniform_bound_and_tendsto_iteratedDeriv_varthetaPsi (α : ℚ) {K : ℝ} (hK : 0 < K)
    (n : ℕ) :
    (∃ M ≥ 0, ∃ δ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ δ → |w.re - (α : ℝ)| ≤ K * w.im →
      ‖iteratedDeriv n varthetaPsi w‖ ≤ M) ∧
    Tendsto (iteratedDeriv n varthetaPsi)
      (nhdsWithin (α : ℂ) {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im})
      (nhds ((n.factorial : ℂ) * varthetaPsiAsympCoeff α n)) := by
  obtain ⟨C_c, hC_c, c₀, hc₀, δ_c, hδ_c, hcusp⟩ :=
    iteratedDeriv_thetaShadowPsi_cusp_approach_bound_rat α n hK
  let δ₀ : ℝ := δ_c / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ_c
  obtain ⟨C_i, hC_i, hinf⟩ := norm_iteratedDeriv_thetaShadowPsi_le_of_le_im n hδ₀
  let p : ℝ := 3 / 2 + (n : ℝ)
  have hp : 0 < p := by positivity
  let M₀ : ℝ := C_c * (p / c₀) ^ p
  let dom : ℝ → ℝ := fun t ↦
    if t ≤ δ₀ then M₀ * t ^ (-(1 / 2 : ℝ))
    else C_i * δ₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 8) * t)
  have hdom_int : IntegrableOn dom (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioc 0 δ₀ ∪ Ioi δ₀ := by
      ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ le_or_gt t δ₀ |>.imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim And.left fun hgt ↦ by linarith⟩
    rw [hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hrp : IntegrableOn (fun t : ℝ ↦ M₀ * t ^ (-(1 / 2 : ℝ))) (Ioc 0 δ₀) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1.const_mul M₀
      refine hrp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      rw [mem_Ioc] at ht; simp [dom, ht.2]
    · have hexp : IntegrableOn (fun t : ℝ ↦
          (C_i * δ₀ ^ (-(1 / 2 : ℝ))) * Real.exp (-(Real.pi / 8) * t)) (Ioi δ₀) :=
        ((integrableOn_exp_neg_mul_Ioi (by positivity : 0 < Real.pi / 8)).mono_set
          (Ioi_subset_Ioi hδ₀.le)).const_mul _
      refine hexp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have hgt : ¬(t ≤ δ₀) := not_le.mpr ht
      simp [dom, hgt]
  have hnorm_cp {t : ℝ} (ht : 0 < t) :
      ‖((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))‖ = t ^ (-(1 / 2 : ℝ)) := by
    rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_real (by simp [ht.ne', Complex.I_ne_zero])]
    simp [Real.norm_of_nonneg ht.le]
  have hbd_dom {w : ℂ} (hw_pos : 0 < w.im) (hw_le : w.im ≤ δ₀)
      (hw_cone : |w.re - (α : ℝ)| ≤ K * w.im) {t : ℝ} (ht_pos : 0 < t) :
      ‖iteratedDeriv n thetaShadowPsi (w + (t : ℂ) * Complex.I) *
        ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I‖ ≤ dom t := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, hnorm_cp ht_pos]
    by_cases htle : t ≤ δ₀
    · have hu_im : 0 < (w + (t : ℂ) * Complex.I).im := by simp; linarith
      have hu_le : (w + (t : ℂ) * Complex.I).im ≤ δ_c := by
        simp; dsimp [δ₀] at hw_le htle; linarith
      have hu_cone : |(w + (t : ℂ) * Complex.I).re - (α : ℝ)| ≤
          K * (w + (t : ℂ) * Complex.I).im := by
        have hre : (w + (t : ℂ) * Complex.I).re = w.re := by simp
        rw [hre]; simp; nlinarith
      have hc := hcusp (w + (t : ℂ) * Complex.I) hu_im hu_le hu_cone
      have hθ : ‖iteratedDeriv n thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤ M₀ := by
        refine hc.trans ?_
        rw [mul_assoc, show -(3 / 2 : ℝ) - (n : ℝ) = -p by dsimp [p]; ring]
        exact mul_le_mul_of_nonneg_left
          (rpow_neg_exp_inv_le_const_upper p hc₀ hu_im hp) hC_c.le
      simp only [dom, htle, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right hθ (Real.rpow_nonneg ht_pos.le _)
    · have him_t : δ₀ ≤ (w + (t : ℂ) * Complex.I).im := by
        simp; linarith [not_le.mp htle]
      have hθ : ‖iteratedDeriv n thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ ≤
          C_i * Real.exp (-(Real.pi / 8) * t) :=
        (hinf _ him_t).trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by simp; nlinarith [Real.pi_pos, hw_pos])) hC_i.le)
      have hrp : t ^ (-(1 / 2 : ℝ)) ≤ δ₀ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hδ₀ (not_le.mp htle).le (by norm_num)
      simp only [dom, htle, ↓reduceIte]
      calc ‖iteratedDeriv n thetaShadowPsi (w + (t : ℂ) * Complex.I)‖ * t ^ (-(1 / 2 : ℝ))
          ≤ (C_i * Real.exp (-(Real.pi / 8) * t)) * δ₀ ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul hθ hrp (Real.rpow_nonneg ht_pos.le _) (by positivity)
        _ = C_i * δ₀ ^ (-(1 / 2 : ℝ)) * Real.exp (-(Real.pi / 8) * t) := by ring
  let I_dom : ℝ := ∫ t in Ioi (0 : ℝ), dom t
  let P0 : ℝ := ‖((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹‖
  have hI_dom : 0 ≤ I_dom := setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    dsimp [dom, M₀]
    split_ifs
    · exact mul_nonneg (mul_nonneg hC_c.le (Real.rpow_nonneg (by positivity) _))
        (Real.rpow_nonneg ht.le _)
    · exact mul_nonneg (mul_nonneg hC_i.le (Real.rpow_nonneg hδ₀.le _)) (Real.exp_pos _).le
  refine ⟨⟨P0 * I_dom, by positivity, δ₀, hδ₀, fun w hw_pos hw_le hw_cone ↦ ?_⟩, ?_⟩
  · rw [iteratedDeriv_varthetaPsi_eq_varthetaDerivRay n hw_pos, varthetaDerivRay, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ hdom_int measurableSet_Ioi fun t ht ↦
      hbd_dom hw_pos hw_le hw_cone ht
    refine hdom_int.mono' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hbd_dom hw_pos hw_le hw_cone ht)
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := ht
    have hθ : ContinuousAt (fun s : ℝ ↦
        iteratedDeriv n thetaShadowPsi (w + (s : ℂ) * Complex.I)) t :=
      ((analyticOnNhd_iteratedDeriv_thetaShadowPsi n _ (by simp; linarith)).continuousAt).comp
        (by fun_prop : Continuous _).continuousAt
    have hcp : ContinuousAt (fun s : ℝ ↦ ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * Complex.I)
        (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
        (by fun_prop : Continuous _).continuousAt
    exact ((hθ.mul hcp).mul continuousAt_const).norm.continuousWithinAt
  · let S_up : Set ℂ := {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im}
    let F : ℂ → ℝ → ℂ := fun w t ↦
      iteratedDeriv n thetaShadowPsi (w + (t : ℂ) * Complex.I) *
        ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I
    have hF_meas : ∀ᶠ w in nhdsWithin (α : ℂ) S_up,
        AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := ht; have hw_pos : 0 < w.im := hw.1
      have hθ : ContinuousAt (fun s : ℝ ↦
          iteratedDeriv n thetaShadowPsi (w + (s : ℂ) * Complex.I)) t :=
        ((analyticOnNhd_iteratedDeriv_thetaShadowPsi n _
          (by simp; linarith)).continuousAt).comp (by fun_prop : Continuous _).continuousAt
      have hcp : ContinuousAt (fun s : ℝ ↦ ((s : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ))) t :=
        ContinuousAt.comp (f := fun s : ℝ ↦ (s : ℂ) * Complex.I)
          (_root_.continuousAt_cpow_const (Or.inr (by simp [ht_pos.ne'])))
          (by fun_prop : Continuous _).continuousAt
      exact ((hθ.mul hcp).mul continuousAt_const).continuousWithinAt
    have hF_bd : ∀ᶠ w in nhdsWithin (α : ℂ) S_up, ∀ᵐ t ∂volume.restrict (Ioi 0),
        ‖F w t‖ ≤ dom t := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hδ₀)] with w hw hball
      have hw_le : w.im ≤ δ₀ := by
        have him : w.im = |(w - (α : ℂ)).im| := by simp [abs_of_pos hw.1]
        exact him ▸ (Complex.abs_im_le_norm _).trans
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
      exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦
        hbd_dom hw.1 hw_le hw.2 ht
    have hF_lim : ∀ᵐ t ∂volume.restrict (Ioi 0),
        Tendsto (fun w : ℂ ↦ F w t) (nhdsWithin (α : ℂ) S_up)
          (nhds (iteratedDeriv n thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
            ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I)) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht_pos : 0 < t := ht
        have hθ_c : ContinuousAt (iteratedDeriv n thetaShadowPsi)
            ((α : ℂ) + (t : ℂ) * Complex.I) :=
          (analyticOnNhd_iteratedDeriv_thetaShadowPsi n _ (by simp [ht_pos])).continuousAt
        have htend : Tendsto (fun w : ℂ ↦ w + (t : ℂ) * Complex.I) (nhdsWithin (α : ℂ) S_up)
            (nhds ((α : ℂ) + (t : ℂ) * Complex.I)) :=
          ((continuous_id.add continuous_const).tendsto (α : ℂ)).mono_left nhdsWithin_le_nhds
        exact ((hθ_c.tendsto.comp htend).mul tendsto_const_nhds).mul tendsto_const_nhds
    have hint_lim := tendsto_integral_filter_of_dominated_convergence dom hF_meas hF_bd
      hdom_int.integrable hF_lim
    have hid : Tendsto (fun w : ℂ ↦ varthetaDerivRay n w) (nhdsWithin (α : ℂ) S_up)
        (nhds (((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹ *
          ∫ t in Ioi (0 : ℝ), iteratedDeriv n thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
            ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ)) * Complex.I)) :=
      hint_lim.const_mul (((32 * Complex.I : ℂ) ^ (1 / 2 : ℂ))⁻¹)
    have hev_eq : varthetaDerivRay n =ᶠ[nhdsWithin (α : ℂ) S_up] iteratedDeriv n varthetaPsi := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (iteratedDeriv_varthetaPsi_eq_varthetaDerivRay n hw.1).symm
    have hval : ∀ a b : ℕ,
        ∫ t in Ioi (0 : ℝ), iteratedDeriv a thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
          ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - (b : ℂ)) * Complex.I =
        (∏ j ∈ Finset.range a, (1 / 2 + ((b + j : ℕ) : ℂ))) *
          ∫ t in Ioi (0 : ℝ), thetaShadowPsi ((α : ℂ) + (t : ℂ) * Complex.I) *
            ((t : ℂ) * Complex.I) ^ (-(1 / 2 : ℂ) - ((b + a : ℕ) : ℂ)) * Complex.I := by
      intro a
      induction a with
      | zero => intro b; simp [iteratedDeriv_zero]
      | succ a ih =>
        intro b
        rw [integral_iteratedDeriv_thetaShadowPsi_ray_ibp α a b, ih (b + 1),
          Finset.prod_range_succ']
        have hprod_eq : ∏ x ∈ Finset.range a, (1 / 2 + ((b + (x + 1) : ℕ) : ℂ)) =
            ∏ j ∈ Finset.range a, (1 / 2 + ((b + 1 + j : ℕ) : ℂ)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          congr 1; norm_cast; omega
        have hint_eq : b + (a + 1) = b + 1 + a := by omega
        rw [hprod_eq, hint_eq, ← mul_assoc]
        congr 1
        rw [mul_comm]
        simp only [Nat.add_zero]
    have hval_n := hval n 0
    simp only [Nat.zero_add, Nat.cast_zero, sub_zero] at hval_n
    rw [hval_n, ← mul_assoc, ← factorial_mul_varthetaPsiAsympCoeff α n] at hid
    exact hid.congr' hev_eq

/-- Stolz-cone convergence of every derivative `iteratedDeriv n varthetaPsi` to
$n!\, \mathrm{varthetaPsiAsympCoeff}(\alpha, n)$ at every $\alpha \in \mathbb{Q}$. -/
theorem tendsto_iteratedDeriv_varthetaPsi_cone_rat (α : ℚ) {K : ℝ} (hK : 0 < K) (n : ℕ) :
    Tendsto (iteratedDeriv n varthetaPsi)
      (nhdsWithin (α : ℂ) {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im})
      (nhds ((n.factorial : ℂ) * varthetaPsiAsympCoeff α n)) :=
  (uniform_bound_and_tendsto_iteratedDeriv_varthetaPsi α hK n).2

private lemma norm_varthetaPsi_taylor_cone_le (α : ℚ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ w : ℂ, 0 < w.im → w.im ≤ δ → |w.re - (α : ℝ)| ≤ K * w.im →
      ‖varthetaPsi w -
          ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n‖ ≤
        C * ‖w - (α : ℂ)‖ ^ N := by
  obtain ⟨⟨M_N, hM_N, δ, hδ, hbd⟩, hlim⟩ :=
    uniform_bound_and_tendsto_iteratedDeriv_varthetaPsi α hK N
  refine ⟨M_N / (N.factorial : ℝ), by positivity, δ, hδ, fun w hw_pos hw_le hw_cone ↦ ?_⟩
  let S_up : Set ℂ := {ζ : ℂ | 0 < ζ.im ∧ |ζ.re - (α : ℝ)| ≤ K * ζ.im}
  let w_ray : ℝ → ℂ := fun ε ↦ (α : ℂ) + (ε : ℂ) * (w - (α : ℂ))
  have heps_bd {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
      ‖varthetaPsi w - ∑ n ∈ Finset.range N,
          (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) *
            (w - w_ray ε) ^ n‖ ≤
        (M_N / (N.factorial : ℝ)) * ‖w - w_ray ε‖ ^ N := by
    let w_ε : ℂ := w_ray ε
    let h : ℝ → ℂ := fun s ↦ w_ε + (s : ℂ) * (w - w_ε)
    let g : ℕ → ℝ → ℂ := fun m s ↦ (w - w_ε) ^ m * iteratedDeriv m varthetaPsi (h s)
    have hh_in {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
        0 < (h s).im ∧ (h s).im ≤ δ ∧ |(h s).re - (α : ℝ)| ≤ K * (h s).im := by
      have hcoeff : h s = (α : ℂ) + (((ε + s * (1 - ε)) : ℝ) : ℂ) * (w - (α : ℂ)) := by
        dsimp [h, w_ε, w_ray]; push_cast; ring
      rw [hcoeff]
      let u : ℝ := ε + s * (1 - ε)
      have hu0 : 0 < u := by nlinarith [hs.1, hε1]
      have hu1 : u ≤ 1 := by nlinarith [hs.2, hε1]
      have him : ((α : ℂ) + (u : ℂ) * (w - (α : ℂ))).im = u * w.im := by
        simp [Complex.add_im, Complex.mul_im]
      have hre : ((α : ℂ) + (u : ℂ) * (w - (α : ℂ))).re - (α : ℝ) = u * (w.re - (α : ℝ)) := by
        simp
      refine ⟨by rw [him]; positivity,
        by rw [him]; exact (mul_le_of_le_one_left hw_pos.le hu1).trans hw_le, ?_⟩
      rw [hre, abs_mul, abs_of_nonneg hu0.le, him]
      calc u * |w.re - (α : ℝ)| ≤ u * (K * w.im) := mul_le_mul_of_nonneg_left hw_cone hu0.le
        _ = K * (u * w.im) := by ring
    have hcont : ∀ m ≤ N, ContinuousOn (g m) (Icc 0 1) := fun m _ ↦ by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ((analyticOnNhd_iteratedDeriv_varthetaPsi m).continuousOn).comp
        (by fun_prop : Continuous h).continuousOn fun s hs ↦ (hh_in hs).1
    have hderiv : ∀ m < N, ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (g m) (g (m + 1) s) s := by
      intro m _ s hs
      have him : 0 < (h s).im := (hh_in ⟨hs.1.le, hs.2.le⟩).1
      have hd_v : HasDerivAt (iteratedDeriv m varthetaPsi)
          (iteratedDeriv (m + 1) varthetaPsi (h s)) (h s) := by
        rw [iteratedDeriv_succ]
        exact ((analyticOnNhd_iteratedDeriv_varthetaPsi m _ him).differentiableAt).hasDerivAt
      have hd_h : HasDerivAt h (w - w_ε) s := by
        simpa [h] using (Complex.ofRealCLM.hasDerivAt (x := s).mul_const (w - w_ε)).const_add w_ε
      refine ((hd_v.comp s hd_h).const_mul ((w - w_ε) ^ m)).congr_deriv ?_
      dsimp [g]; rw [pow_succ]; ring
    have hbd_N : ∀ s ∈ Icc (0 : ℝ) 1, ‖g N s‖ ≤ M_N * ‖w - w_ε‖ ^ N := fun s hs ↦ by
      obtain ⟨hs1, hs2, hs3⟩ := hh_in hs
      dsimp [g]; rw [norm_mul, norm_pow, mul_comm (‖w - w_ε‖ ^ N)]
      exact mul_le_mul_of_nonneg_right (hbd (h s) hs1 hs2 hs3) (by positivity)
    have htay := taylor_remainder_bound g N (by positivity) hcont hderiv hbd_N
    have hg01 : g 0 1 = varthetaPsi w := by simp [g, h, iteratedDeriv_zero]
    rw [hg01] at htay
    have hsum_eq : ∑ n ∈ Finset.range N, g n 0 / (n.factorial : ℂ) =
        ∑ n ∈ Finset.range N,
          (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) * (w - w_ray ε) ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [g, h, w_ε, Complex.ofReal_zero, zero_mul, add_zero]; ring
    rw [hsum_eq] at htay
    exact htay.trans_eq (by ring)
  have htend_ray : Tendsto w_ray (nhdsWithin 0 (Ioi 0)) (nhdsWithin (α : ℂ) S_up) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [w_ray] using ((Complex.continuous_ofReal.mul continuous_const).const_add
        (α : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
    have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, one_pos, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
    filter_upwards [hmem] with ε hε
    have him : (w_ray ε).im = ε * w.im := by simp [w_ray, Complex.add_im, Complex.mul_im]
    have hre : (w_ray ε).re - (α : ℝ) = ε * (w.re - (α : ℝ)) := by simp [w_ray]
    refine ⟨by rw [him]; exact mul_pos hε.1 hw_pos, ?_⟩
    rw [hre, abs_mul, abs_of_nonneg hε.1.le, him]
    calc ε * |w.re - (α : ℝ)| ≤ ε * (K * w.im) := mul_le_mul_of_nonneg_left hw_cone hε.1.le
      _ = K * (ε * w.im) := by ring
  have htend_sum : Tendsto (fun ε : ℝ ↦ ∑ n ∈ Finset.range N,
      (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) * (w - w_ray ε) ^ n)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n)) := by
    have hterm : ∀ n : ℕ, Tendsto (fun ε : ℝ ↦
        (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) * (w - w_ray ε) ^ n)
        (nhdsWithin 0 (Ioi 0)) (nhds (varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n)) := by
      intro n
      have hn_lim := (tendsto_iteratedDeriv_varthetaPsi_cone_rat α hK n).comp htend_ray
      have hdiv : Tendsto (fun ε : ℝ ↦ iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds (varthetaPsiAsympCoeff α n)) := by
        have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hlim_div := hn_lim.div_const (n.factorial : ℂ)
        rwa [mul_div_cancel_left₀ _ hfac] at hlim_div
      have hw_lim : Tendsto (fun ε : ℝ ↦ (w - w_ray ε) ^ n) (nhdsWithin 0 (Ioi 0))
          (nhds ((w - (α : ℂ)) ^ n)) := by
        have hc : Continuous (fun ε : ℝ ↦ (w - w_ray ε) ^ n) := by fun_prop
        simpa [w_ray] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact hdiv.mul hw_lim
    suffices hS : ∀ S : Finset ℕ, Tendsto (fun ε : ℝ ↦ ∑ n ∈ S,
        (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) * (w - w_ray ε) ^ n)
        (nhdsWithin 0 (Ioi 0))
        (nhds (∑ n ∈ S, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n)) from hS _
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert n s hn ih =>
      simp only [Finset.sum_insert hn]
      exact (hterm n).add ih
  have htend_lhs : Tendsto (fun ε : ℝ ↦ ‖varthetaPsi w - ∑ n ∈ Finset.range N,
      (iteratedDeriv n varthetaPsi (w_ray ε) / (n.factorial : ℂ)) * (w - w_ray ε) ^ n‖)
      (nhdsWithin 0 (Ioi 0))
      (nhds ‖varthetaPsi w -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n‖) :=
    (tendsto_const_nhds.sub htend_sum).norm
  have htend_rhs : Tendsto (fun ε : ℝ ↦ (M_N / (N.factorial : ℝ)) * ‖w - w_ray ε‖ ^ N)
      (nhdsWithin 0 (Ioi 0)) (nhds ((M_N / (N.factorial : ℝ)) * ‖w - (α : ℂ)‖ ^ N)) := by
    have hc : Continuous (fun ε : ℝ ↦ (M_N / (N.factorial : ℝ)) * ‖w - w_ray ε‖ ^ N) := by
      fun_prop
    simpa [w_ray] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (by
    have hmem : Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, one_pos, fun x ⟨hx1, hx0⟩ ↦ ⟨hx0, hx1⟩⟩
    filter_upwards [hmem] with ε hε
    exact heps_bd hε.1 hε.2)

/-- All-orders asymptotic power series expansion of $\vartheta_\psi(w)$ at every rational point
$\alpha \in \mathbb{Q}$ inside any upper Stolz cone. -/
theorem isBigO_varthetaPsi_asymptotic_cone (α : ℚ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    (fun w : ℂ ↦ varthetaPsi w -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * (w - (α : ℂ)) ^ n)
      =O[nhdsWithin (α : ℂ) {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ K * w.im}]
      (fun w : ℂ ↦ (w - (α : ℂ)) ^ N) := by
  obtain ⟨C, _, δ, hδ, hbd⟩ := norm_varthetaPsi_taylor_cone_le α hK N
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (α : ℂ) hδ)] with w hw hball
  have hw_le : w.im ≤ δ := by
    have him : w.im = |(w - (α : ℂ)).im| := by simp [abs_of_pos hw.1]
    exact him ▸ (Complex.abs_im_le_norm _).trans
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hball)
  simpa [norm_pow] using hbd w hw.1 hw_le hw.2

/-- All-orders asymptotic power series expansion of $\Theta(\tau) = \vartheta_\psi(2\tau)$ at every
rational point $\alpha \in \mathbb{Q}$ inside any upper Stolz cone. -/
theorem isBigO_thetaUpper_asymptotic_cone (α : ℚ) {K : ℝ} (hK : 0 < K) (N : ℕ) :
    (fun τ : ℂ ↦ thetaUpper τ -
        ∑ n ∈ Finset.range N, thetaAsympCoeff α n * (τ - (α : ℂ)) ^ n)
      =O[nhdsWithin (α : ℂ) {τ : ℂ | 0 < τ.im ∧ |τ.re - (α : ℝ)| ≤ K * τ.im}]
      (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
  let S_α : Set ℂ := {τ : ℂ | 0 < τ.im ∧ |τ.re - (α : ℝ)| ≤ K * τ.im}
  let S_2α : Set ℂ := {w : ℂ | 0 < w.im ∧ |w.re - ((2 * α : ℚ) : ℝ)| ≤ K * w.im}
  have htend : Tendsto (fun τ : ℂ ↦ 2 * τ) (nhdsWithin (α : ℂ) S_α)
      (nhdsWithin ((2 * α : ℚ) : ℂ) S_2α) := by
    have hc : Continuous (fun τ : ℂ ↦ 2 * τ) := by fun_prop
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [Rat.cast_mul, Rat.cast_ofNat] using
        (hc.tendsto (α : ℂ)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    refine ⟨by simpa using hτ.1, ?_⟩
    have hre : (2 * τ).re - ((2 * α : ℚ) : ℝ) = 2 * (τ.re - (α : ℝ)) := by
      simp [Rat.cast_mul, Rat.cast_ofNat]; ring
    have him : (2 * τ).im = 2 * τ.im := by simp
    rw [hre, him, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    linarith [hτ.2]
  have hcomp := (isBigO_varthetaPsi_asymptotic_cone (2 * α) hK N).comp_tendsto htend
  have hsum (τ : ℂ) :
      ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff (2 * α) n * (2 * τ - ((2 * α : ℚ) : ℂ)) ^ n =
        ∑ n ∈ Finset.range N, thetaAsympCoeff α n * (τ - (α : ℂ)) ^ n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [thetaAsympCoeff_def, show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring,
      mul_pow]
    ring
  have hpow : (fun τ : ℂ ↦ (2 * τ - ((2 * α : ℚ) : ℂ)) ^ N)
      =O[nhdsWithin (α : ℂ) S_α] (fun τ : ℂ ↦ (τ - (α : ℂ)) ^ N) := by
    refine Asymptotics.IsBigO.of_bound ((2 : ℝ) ^ N) (Eventually.of_forall fun τ ↦ ?_)
    rw [show 2 * τ - ((2 * α : ℚ) : ℂ) = 2 * (τ - (α : ℂ)) by push_cast; ring,
      mul_pow, norm_mul, norm_pow, Complex.norm_ofNat]
  refine (hcomp.trans hpow).congr' (Eventually.of_forall fun τ ↦ ?_) EventuallyEq.rfl
  dsimp [Function.comp_def]
  rw [thetaUpper_def, hsum τ]

/-- All-orders vertical asymptotic expansion of $t \mapsto \vartheta_\psi(\alpha + it)$ as
$t \to 0^+$ at every rational cusp $\alpha \in \mathbb{Q}$. -/
theorem isBigO_varthetaPsi_asymptotic_vertical (α : ℚ) (N : ℕ) :
    (fun t : ℝ ↦ varthetaPsi ((α : ℂ) + (t : ℂ) * Complex.I) -
        ∑ n ∈ Finset.range N, varthetaPsiAsympCoeff α n * ((t : ℂ) * Complex.I) ^ n)
      =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ N) := by
  let S_up : Set ℂ := {w : ℂ | 0 < w.im ∧ |w.re - (α : ℝ)| ≤ 1 * w.im}
  have htend : Tendsto (fun t : ℝ ↦ (α : ℂ) + (t : ℂ) * Complex.I) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (α : ℂ) S_up) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using ((Complex.continuous_ofReal.mul continuous_const).const_add
        (α : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨by simpa using ht, ?_⟩
    simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      abs_zero, Complex.add_im, Complex.ratCast_im, Complex.mul_im, zero_add, one_mul]
    exact (ht : 0 < t).le
  have hcomp := (isBigO_varthetaPsi_asymptotic_cone α one_pos N).comp_tendsto htend
  have hpow : (fun t : ℝ ↦ (((α : ℂ) + (t : ℂ) * Complex.I) - (α : ℂ)) ^ N)
      =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ N) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp [norm_pow, Complex.norm_I]
  simpa [Function.comp_def, add_sub_cancel_left] using hcomp.trans hpow

/-- All-orders vertical asymptotic expansion of $t \mapsto \Theta(\alpha + it)$ as $t \to 0^+$ at
every rational cusp $\alpha \in \mathbb{Q}$. -/
theorem isBigO_thetaUpper_asymptotic_vertical (α : ℚ) (N : ℕ) :
    (fun t : ℝ ↦ thetaUpper ((α : ℂ) + (t : ℂ) * Complex.I) -
        ∑ n ∈ Finset.range N, thetaAsympCoeff α n * ((t : ℂ) * Complex.I) ^ n)
      =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ N) := by
  let S_up : Set ℂ := {τ : ℂ | 0 < τ.im ∧ |τ.re - (α : ℝ)| ≤ 1 * τ.im}
  have htend : Tendsto (fun t : ℝ ↦ (α : ℂ) + (t : ℂ) * Complex.I) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (α : ℂ) S_up) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using ((Complex.continuous_ofReal.mul continuous_const).const_add
        (α : ℂ)).tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨by simpa using ht, ?_⟩
    simp only [Complex.add_re, Complex.ratCast_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
      abs_zero, Complex.add_im, Complex.ratCast_im, Complex.mul_im, zero_add, one_mul]
    exact (ht : 0 < t).le
  have hcomp := (isBigO_thetaUpper_asymptotic_cone α one_pos N).comp_tendsto htend
  have hpow : (fun t : ℝ ↦ (((α : ℂ) + (t : ℂ) * Complex.I) - (α : ℂ)) ^ N)
      =O[nhdsWithin 0 (Ioi 0)] (fun t : ℝ ↦ t ^ N) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ ?_)
    simp [norm_pow, Complex.norm_I]
  simpa [Function.comp_def, add_sub_cancel_left] using hcomp.trans hpow


end Papers.arxiv_2606_11011
