
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Su, Yang Xu, Guangyue Han, "A
   Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula", arXiv:2609.15977,
   https://arxiv.org/abs/2609.15977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.CanonicalFactorization
public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary
public import Papers.arxiv_2609_15977.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Covering.DensityTheorem
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Section 1.2 & Section 2.1: Szegő Outer Spectral Factorization, Smirnov Class, and Schur Ratios

This module formalizes the Hardy-space outer spectral factorization and Smirnov-class multiplier
theory from Section 1.2 (*Hardy-Space Preliminaries*, Eqs. (12)–(13))
and Section 2.1 (*Spectral Factorization and the Schur Defect*,
Eqs. (20)–(30)) of Jun Su, Yang Xu, and Guangyue Han,
*"A Hardy-Space Proof of the Filter-Only Gaussian Feedback-Capacity Formula"*
(`arXiv:2609.15977v2`).

## Main definitions and results

- `Papers.«arxiv-2609.15977».herglotzIntegral`: the Herglotz integral transform
  $\mathcal{H}[u](z) = \int_{\mathbb{T}} \frac{e^{i\theta} + z}{e^{i\theta} - z} u(e^{i\theta})
  \frac{d\theta}{2\pi}$ on $\mathbb{D}$ for $u \in L^1(\mathbb{T})$.
- `Papers.«arxiv-2609.15977».szegoOuterDisk` and `Papers.«arxiv-2609.15977».szegoOuter`:
  the Szegő normalized outer function $\mathcal{O}_S \in \mathcal{H}^2$
  (Eqs. (12)–(13)) for $S$ satisfying the Paley–Wiener condition
  (Eq. (2)).
- `Papers.«arxiv-2609.15977».diskFunction_szegoOuter`,
  `Papers.«arxiv-2609.15977».diskFunction_szegoOuter_zero`,
  `Papers.«arxiv-2609.15977».ae_norm_sq_szegoOuter`,
  `Papers.«arxiv-2609.15977».norm_sq_szegoOuter`: $\mathcal{O}_S(0) =
  \exp(\frac{1}{2}\int_{\mathbb{T}} \log S \, d\mu) > 0$, $|\mathcal{O}_S|^2 = S$ a.e. on
  $\mathbb{T}$, and $\|\mathcal{O}_S\|_2^2 = \int_{\mathbb{T}} S \, d\mu$.
- `Papers.«arxiv-2609.15977».hasRealTaylorCoeffs_szegoOuter`: if $S$ is even a.e., then
  $\mathcal{O}_S$ has real Taylor coefficients.
- `Papers.«arxiv-2609.15977».le_log_norm_diskFunction_szegoOuter_of_ae_le` and
  `Papers.«arxiv-2609.15977».sqrt_le_norm_diskFunction_szegoOuter_of_ae_le`: under
  the positive essential infimum condition Eq. (3) ($S \ge \delta > 0$ a.e.),
  $\log |\mathcal{O}_S(z)| \ge \frac{1}{2}\log\delta$ and $|\mathcal{O}_S(z)| \ge \sqrt{\delta}$ on
  $\mathbb{D}$ (Eq. (45)).
- `Papers.«arxiv-2609.15977».norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le`: Szegő–Smirnov
  domination on $\mathbb{D}$ ($|g|^2 \le S$ a.e. on $\mathbb{T} \implies |g(z)| \le
  |\mathcal{O}_S(z)|$ on $\mathbb{D}$), proved via bounded outer damping factors
  (Eqs. (27)–(30)).
- `Papers.«arxiv-2609.15977».isOuterHardy_szegoOuter` and
  `Papers.«arxiv-2609.15977».szegoOuter_unique`: outerness (Section 1.2, outer cyclicity Eq. (14))
  and uniqueness of the normalized outer spectral factor $\mathcal{O}_S \in \mathcal{H}^2$.
- `Papers.«arxiv-2609.15977».exists_schur_multiplier_of_ae_norm_sq_le`: division by an outer
  spectral factor in the Smirnov class $\mathcal{N}^+$ producing a Schur multiplier
  $\phi = F / G \in \mathcal{H}^\infty(\mathbb{T})$ with $\|\phi\|_\infty \le 1$ and $T_\phi G = F$.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal ComplexConjugate

namespace Papers.arxiv_2609_15977

/-- The boundary $L^\infty(\mathbb{T})$ space with respect to normalized Haar measure `μT`. -/
abbrev LinfT : Type := Lp ℂ ∞ μT

/-- Explicit unfolding of `LinfT`. -/
theorem LinfT_def : LinfT = Lp ℂ ∞ μT := (rfl)

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma volume_eq_μT : (volume : Measure UnitAddCircle) = μT := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

private lemma cont_toC : Continuous toC :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} (hf : Continuous f) : Integrable f μT :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma toC_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) (s : UnitAddCircle) :
    toC s - w ≠ 0 := by
  rw [sub_ne_zero]; rintro rfl; simp [toC] at hw

private lemma mul_toC_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : UnitAddCircle) :
    (r : ℂ) * toC t ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0]
  exact hr1

private lemma cont_pk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Continuous (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s)) :=
  (TauCeti.continuousOn_poissonKernel (c := 0) (w := w) (s := sphere 0 1) fun h ↦
    (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous cont_toC
    fun _ ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]

private lemma pk_nonneg {w : ℂ} (hw : ‖w‖ ≤ 1) (s : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (toC s) :=
  TauCeti.poissonKernel_nonneg (by simpa [toC, Circle.norm_coe] using hw)

private lemma integral_pk {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∫ s : UnitAddCircle, poissonKernel 0 w (toC s) ∂μT = 1 := by
  have h := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 w) 0 1
  simp only [Complex.ofReal_one, one_mul, add_zero] at h
  rw [h]; exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma integrable_pk_mul {g : UnitAddCircle → ℝ} (hg : Integrable g μT) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) * g s) μT := by
  have hK := cont_pk hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma pk_symm {r : ℝ} (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) =
      poissonKernel 0 ((r : ℂ) * toC s) (toC t) := by
  let z : Circle := AddCircle.toCircle s
  let ζ : Circle := AddCircle.toCircle t
  change poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (z : ℂ) =
    poissonKernel 0 ((r : ℂ) * (z : ℂ)) (ζ : ℂ)
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]; congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac z ζ, hfac ζ z, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((z : ℂ) * starRingEnd ℂ (ζ : ℂ) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

private lemma poissonKernel_unit_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * toC t) (toC s) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr1; have hr_pos : 0 < r := by linarith
  have hnum : ‖toC s - 0‖ ^ 2 - ‖(r : ℂ) * toC t - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]; dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t); set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]; change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖toC s - 0 - ((r : ℂ) * toC t - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show toC s - (r : ℂ) * toC t =
        toC t * (toC (s - t) - (r : ℂ)) by
      dsimp only [toC]
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul, ← hv_coe]
    dsimp only [toC]
    rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]; nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]; nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)

private lemma setIntegral_closedBall_dyadic_decomp {φ : UnitAddCircle → ℝ}
    (hφ : Integrable φ μT) (t : UnitAddCircle) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    ∫ s in closedBall t ((2 : ℝ) ^ (N + 1) * h), φ s ∂μT =
      (∫ s in closedBall t h, φ s ∂μT) +
        ∑ k ∈ Finset.range (N + 1),
          ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \
            closedBall t ((2 : ℝ) ^ k * h), φ s ∂μT := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, pow_zero, one_mul, pow_one, ← setIntegral_union
      disjoint_sdiff_self_right (measurableSet_closedBall.diff measurableSet_closedBall)
      hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by linarith))]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, ← setIntegral_union disjoint_sdiff_self_right
      (measurableSet_closedBall.diff measurableSet_closedBall) hφ.integrableOn hφ.integrableOn,
      union_sdiff_cancel (closedBall_subset_closedBall (by
        rw [pow_succ (2 : ℝ) (n + 1)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (n + 1)]))]

private lemma ae_tendsto_poissonIntegral {g : UnitAddCircle → ℝ} (hg : Integrable g μT) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun r : ℝ ↦ ∫ s : UnitAddCircle,
        poissonKernel 0 ((r : ℂ) * toC t) (toC s) * g s ∂μT) (𝓝[<] (1 : ℝ)) (𝓝 (g t)) := by
  rw [← volume_eq_μT] at hg ⊢
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
    (μ := (volume : Measure UnitAddCircle)) hg.locallyIntegrable 1] with t ht
  have hleb : Tendsto (fun δ : ℝ ↦ ⨍ s in closedBall t δ, ‖g s - g t‖ ∂volume) (𝓝[>] 0) (𝓝 0) :=
    ht (fun _ : ℝ ↦ t) id tendsto_id
      (Filter.eventually_of_mem self_mem_nhdsWithin fun δ hδ ↦
        mem_closedBall_self (by simp only [id_eq, one_mul]; exact le_of_lt hδ))
  rw [volume_eq_μT] at hg ⊢
  let φ : UnitAddCircle → ℝ := fun s ↦ ‖g s - g t‖
  have hφ_int : Integrable φ μT := (hg.sub (integrable_const (g t))).norm
  have hφ_nn : ∀ s, 0 ≤ φ s := fun _ ↦ norm_nonneg _
  rw [Metric.tendsto_nhds]; intro ε₀ hε₀; set ε : ℝ := ε₀ / 22; have hε : 0 < ε := by positivity
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := Metric.mem_nhdsWithin_iff.mp (hleb.eventually (gt_mem_nhds hε))
  set η : ℝ := min (1 / 4) (η₀ / 3); have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hball_le : ∀ {δ : ℝ}, 0 < δ → δ ≤ 2 * η → ∫ s in closedBall t δ, φ s ∂μT ≤ 2 * δ * ε := by
    intro δ hδ_pos hδ_le
    have havg : ⨍ s in closedBall t δ, φ s ∂volume < ε := hη₀ ⟨by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hδ_pos]
      linarith [min_le_right (1 / 4 : ℝ) (η₀ / 3)], hδ_pos⟩
    rw [setAverage_eq, smul_eq_mul, Measure.real, AddCircle.volume_closedBall,
      min_eq_right (by linarith [min_le_left (1 / 4 : ℝ) (η₀ / 3)] : 2 * δ ≤ 1),
      ENNReal.toReal_ofReal (by positivity), inv_mul_lt_iff₀ (by positivity),
      volume_eq_μT] at havg
    linarith
  set Iφ : ℝ := ∫ s, φ s ∂μT; have hIφ_nn : 0 ≤ Iφ := integral_nonneg hφ_nn
  set h_max : ℝ := min (1 / 2) (min η (ε * η ^ 2 / (2 * (Iφ + 1))))
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self 1
    (lt_min (by norm_num) (lt_min hη_pos (by positivity)) : 0 < h_max))] with r ⟨hr_lo, hr_hi⟩
  set h : ℝ := 1 - r; have hh_pos : 0 < h := sub_pos.mpr hr_hi
  have hh_lt : h < h_max := by dsimp [h]; linarith
  have hr_half : 1 / 2 ≤ r := by linarith [hh_lt.trans_le (min_le_left _ _)]
  have hh_lt_η : h < η := hh_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hh_tail : 2 * h / η ^ 2 * Iφ ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Iφ + 1))).mp
      (hh_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    exact (mul_le_mul_of_nonneg_left (show Iφ ≤ Iφ + 1 by linarith) (by positivity)).trans
      (by rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hη_pos 2)]; linarith)
  let w : ℂ := (r : ℂ) * toC t
  have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mul_toC_mem_ball (by linarith) hr_hi t
  let K : UnitAddCircle → ℝ := fun s ↦ poissonKernel 0 w (toC s)
  have hK_nn : ∀ s, 0 ≤ K s := pk_nonneg (mem_ball_zero_iff.mp hw_ball).le
  have hK_le : ∀ s, K s ≤ 2 * h / (h ^ 2 + dist s t ^ 2) := poissonKernel_unit_le hr_half hr_hi t
  have hKφ_int : Integrable (fun s ↦ K s * φ s) μT := integrable_pk_mul hφ_int hw_ball
  have hpart_le : ∀ (S : Set UnitAddCircle) (c : ℝ), MeasurableSet S → (∀ s ∈ S, K s ≤ c) →
      ∫ s in S, K s * φ s ∂μT ≤ c * ∫ s in S, φ s ∂μT := fun S c hS hKc ↦ by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hKφ_int.integrableOn (hφ_int.const_mul _).integrableOn hS
      fun s hs ↦ mul_le_mul_of_nonneg_right (hKc s hs) (hφ_nn s)
  have hdist_le : dist (∫ s, K s * g s ∂μT) (g t) ≤ ∫ s, K s * φ s ∂μT := by
    rw [dist_eq_norm]
    have hgt_eq : g t = ∫ s, K s * g t ∂μT := by
      rw [integral_mul_const, integral_pk hw_ball, one_mul]
    conv_lhs => rw [hgt_eq, ← integral_sub (integrable_pk_mul hg hw_ball)
      (integrable_pk_mul (integrable_const (g t)) hw_ball)]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall ?_))
    intro s; change ‖K s * g s - K s * g t‖ = K s * φ s
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hK_nn s)]
  have hex_nat : ∃ n : ℕ, η ≤ (2 : ℝ) ^ n * h := by
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually (eventually_ge_atTop (η / h))).exists
    exact ⟨n, (div_le_iff₀ hh_pos).mp hn⟩
  classical
  let m : ℕ := Nat.find hex_nat; have hm_ge : η ≤ (2 : ℝ) ^ m * h := Nat.find_spec hex_nat
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (n := m) fun hm0 ↦ by
    rw [hm0, pow_zero, one_mul] at hm_ge; linarith
  have hm_ge' : η ≤ (2 : ℝ) ^ (N + 1) * h := by simpa [hN] using hm_ge
  have hN1_le : (2 : ℝ) ^ (N + 1) * h ≤ 2 * η := by
    have := not_le.mp (Nat.find_min hex_nat (show N < m by rw [hN]; exact Nat.lt_succ_self N))
    rw [pow_succ']; linarith
  have hB0 : ∫ s in closedBall t h, K s * φ s ∂μT ≤ 4 * ε :=
    (hpart_le _ (2 / h) measurableSet_closedBall fun s _ ↦ (hK_le s).trans (by
      rw [div_le_div_iff₀ (by positivity) hh_pos]; nlinarith [sq_nonneg (dist s t)])).trans <|
      (mul_le_mul_of_nonneg_left (hball_le hh_pos (by linarith)) (by positivity)).trans_eq
        (by field_simp [hh_pos.ne']; ring)
  have hAk : ∀ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h),
        K s * φ s ∂μT ≤ 8 * (1 / 2 : ℝ) ^ k * ε := fun k hk ↦ by
    have hp : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num)
      (Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have h1 := hpart_le (closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
      (2 * h / ((2 : ℝ) ^ k * h) ^ 2) (measurableSet_closedBall.diff measurableSet_closedBall)
      fun s hs ↦ (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : (2 : ℝ) ^ k * h < dist s t := not_le.mp (by simpa using hs.2)
        have : (0 : ℝ) < (2 : ℝ) ^ k * h := by positivity
        nlinarith [sq_nonneg h]))
    have h2 : ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h),
        φ s ∂μT ≤ 2 * ((2 : ℝ) ^ (k + 1) * h) * ε :=
      (setIntegral_mono_set
        (s := closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h))
        (t := closedBall t ((2 : ℝ) ^ (k + 1) * h))
        hφ_int.integrableOn (Eventually.of_forall hφ_nn)
        (Eventually.of_forall sdiff_subset)).trans
        (hball_le (by positivity) (by nlinarith))
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
    rw [pow_succ', mul_pow, one_div, inv_pow]
    field_simp [hh_pos.ne', (pow_pos (by norm_num : (0 : ℝ) < 2) k).ne']; ring
  have hsum_le : ∑ k ∈ Finset.range (N + 1),
      ∫ s in closedBall t ((2 : ℝ) ^ (k + 1) * h) \ closedBall t ((2 : ℝ) ^ k * h),
        K s * φ s ∂μT ≤ 16 * ε := by
    refine (Finset.sum_le_sum hAk).trans ?_
    rw [show ∑ k ∈ Finset.range (N + 1), 8 * (1 / 2 : ℝ) ^ k * ε =
      (8 * ε) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hgeom : ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), show ((1 / 2 : ℝ) ^ (N + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (N + 1)) by ring]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (N + 1)]
    nlinarith
  have hTail : ∫ s in (closedBall t ((2 : ℝ) ^ (N + 1) * h))ᶜ, K s * φ s ∂μT ≤ ε :=
    (hpart_le _ (2 * h / η ^ 2) measurableSet_closedBall.compl fun s hs ↦
      (hK_le s).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by
        have hgt : η < dist s t := hm_ge'.trans_lt (not_le.mp (by simpa using hs))
        nlinarith [sq_nonneg h]))).trans <|
      (mul_le_mul_of_nonneg_left (setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn))
        (by positivity)).trans hh_tail
  rw [← integral_add_compl measurableSet_closedBall hKφ_int,
    setIntegral_closedBall_dyadic_decomp hKφ_int t hh_pos.le N] at hdist_le
  dsimp [ε] at hB0 hsum_le hTail hdist_le; linarith

/-! ### Herglotz Integral Transform on $\mathbb{T}$ -/

/-- The Herglotz integral transform of $u : \mathbb{T} \to \mathbb{R}$ on the unit disk:
$$\mathcal{H}[u](z) = \int_{-\pi}^\pi \frac{e^{i\theta} + z}{e^{i\theta} - z} u(e^{i\theta})
\frac{d\theta}{2\pi}.$$ -/
def herglotzIntegral (u : UnitAddCircle → ℝ) (z : ℂ) : ℂ :=
  ∫ s : UnitAddCircle,
    (((AddCircle.toCircle s : ℂ) + z) / ((AddCircle.toCircle s : ℂ) - z)) * (u s : ℂ) ∂μT

/-- Explicit formula for `herglotzIntegral`. -/
theorem herglotzIntegral_def (u : UnitAddCircle → ℝ) (z : ℂ) :
    herglotzIntegral u z =
      ∫ s : UnitAddCircle,
        (((AddCircle.toCircle s : ℂ) + z) / ((AddCircle.toCircle s : ℂ) - z)) *
          (u s : ℂ) ∂μT :=
  (rfl)

private lemma integrable_herglotzIntegrand {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ ((toC s + w) / (toC s - w)) * (u s : ℂ)) μT := by
  have hcont : Continuous fun s : UnitAddCircle ↦ (toC s + w) / (toC s - w) :=
    (cont_toC.add continuous_const).div (cont_toC.sub continuous_const) (toC_sub_ne_zero hw)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact (hu.norm.const_mul M).mono'
    (hcont.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable))
    (Eventually.of_forall fun s ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM s (mem_univ s)) (norm_nonneg _))

/-- At $z = 0$, the Herglotz integral equals the circle mean $\int_{\mathbb{T}} u \, d\mu$. -/
@[simp]
theorem herglotzIntegral_zero (u : UnitAddCircle → ℝ) :
    herglotzIntegral u 0 = ((∫ s : UnitAddCircle, u s ∂μT : ℝ) : ℂ) := by
  dsimp only [herglotzIntegral]
  simp_rw [add_zero, sub_zero, show ∀ s : UnitAddCircle, toC s / toC s = 1 from fun s ↦
    div_self fun h0 ↦ by have := congrArg Norm.norm h0; simp [toC] at this, one_mul]
  exact integral_ofReal

/-- Negation of the integrand in `herglotzIntegral`. -/
theorem herglotzIntegral_neg (u : UnitAddCircle → ℝ) (z : ℂ) :
    herglotzIntegral (-u) z = -herglotzIntegral u z := by
  dsimp only [herglotzIntegral]; rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Pi.neg_apply])

/-- Scalar multiplication of the integrand in `herglotzIntegral`. -/
theorem herglotzIntegral_const_mul (c : ℝ) (u : UnitAddCircle → ℝ) (z : ℂ) :
    herglotzIntegral (fun s ↦ c * u s) z = (c : ℂ) * herglotzIntegral u z := by
  dsimp only [herglotzIntegral]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  push_cast; ring

/-- The real part of `herglotzIntegral u z` for $z \in \mathbb{D}$ is the Poisson integral of
$u$. -/
theorem re_herglotzIntegral {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (herglotzIntegral u z).re =
      ∫ s : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle s : ℂ) * u s ∂μT := by
  dsimp only [herglotzIntegral]
  rw [← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (integrable_herglotzIntegrand hu hz)]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  change (((toC s + z) / (toC s - z)) * (u s : ℂ)).re = _
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm, poissonKernel_eq_re_herglotzRieszKernel]
  simp [herglotzRieszKernel_def]

/-- Radial boundary recovery for the real part of `herglotzIntegral`: for any
$u \in L^1(\mathbb{T})$, $\mathrm{Re} \mathcal{H}[u](r e^{i\theta}) \to u(e^{i\theta})$ as
$r \to 1^-$ for almost every $e^{i\theta} \in \mathbb{T}$. -/
theorem ae_tendsto_re_herglotzIntegral {u : UnitAddCircle → ℝ} (hu : Integrable u μT) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun r : ℝ ↦ (herglotzIntegral u ((r : ℂ) * (AddCircle.toCircle t : ℂ))).re)
        (𝓝[<] (1 : ℝ)) (𝓝 (u t)) := by
  filter_upwards [ae_tendsto_poissonIntegral hu] with t ht
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  exact (re_herglotzIntegral hu (mul_toC_mem_ball hr0.le hr1 t)).symm

/-- Upper bound on the real part of `herglotzIntegral u` when $u \le M$ a.e. on $\mathbb{T}$. -/
theorem re_herglotzIntegral_le {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {M : ℝ} (hM : ∀ᵐ s : UnitAddCircle ∂μT, u s ≤ M) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (herglotzIntegral u z).re ≤ M := by
  rw [re_herglotzIntegral hu hz]
  refine (integral_mono_ae (integrable_pk_mul hu hz)
    ((integrable_of_continuous (cont_pk hz)).mul_const M)
    (hM.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs
      (pk_nonneg (mem_ball_zero_iff.mp hz).le s))).trans_eq ?_
  rw [integral_mul_const, integral_pk hz, one_mul]

/-- Lower bound on the real part of `herglotzIntegral u` when $m \le u$ a.e. on $\mathbb{T}$. -/
theorem le_re_herglotzIntegral {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {m : ℝ} (hm : ∀ᵐ s : UnitAddCircle ∂μT, m ≤ u s) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    m ≤ (herglotzIntegral u z).re := by
  have hneg := re_herglotzIntegral_le hu.neg (hm.mono fun _ h ↦ neg_le_neg h) hz
  rw [herglotzIntegral_neg, Complex.neg_re] at hneg; linarith

/-- For $u \in L^1(\mathbb{T})$, `herglotzIntegral u` is holomorphic on $\mathbb{D}$. -/
theorem differentiableOn_herglotzIntegral {u : UnitAddCircle → ℝ} (hu : Integrable u μT) :
    DifferentiableOn ℂ (herglotzIntegral u) (Metric.ball (0 : ℂ) 1) := by
  intro w₀ hw₀; set ε : ℝ := (1 - ‖w₀‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith [mem_ball_zero_iff.mp hw₀]
  have hball : Metric.ball w₀ ε ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w w₀, mem_ball_iff_norm.mp hw, hε_def]
  let F : ℂ → UnitAddCircle → ℂ := fun w s ↦ ((toC s + w) / (toC s - w)) * (u s : ℂ)
  let F' : ℂ → UnitAddCircle → ℂ := fun w s ↦ (2 * toC s / (toC s - w) ^ 2) * (u s : ℂ)
  have hF' : AEStronglyMeasurable (F' w₀) μT :=
    (((continuous_const.mul cont_toC).div ((cont_toC.sub continuous_const).pow 2)
      fun s ↦ pow_ne_zero 2 (toC_sub_ne_zero hw₀ s)).aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun s ↦ (2 / ε ^ 2) * ‖u s‖) (ball_mem_nhds w₀ hε)
    (by filter_upwards [ball_mem_nhds w₀ hε] with w hw
        exact (integrable_herglotzIntegrand hu (hball hw)).aestronglyMeasurable)
    (integrable_herglotzIntegrand hu hw₀) hF'
    (Eventually.of_forall fun s w hw ↦ by
      dsimp only [F']
      rw [norm_mul, norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one,
        Complex.norm_real]
      gcongr
      have h1 := mem_ball_iff_norm.mp hw; have h2 := norm_sub_norm_le (toC s) w
      have h3 := norm_le_norm_add_norm_sub' w w₀; rw [Circle.norm_coe] at h2; linarith [hε_def])
    (hu.norm.const_mul (2 / ε ^ 2))
    (Eventually.of_forall fun s w hw ↦
      ((((hasDerivAt_id' w).const_add (toC s)).div ((hasDerivAt_id' w).const_sub (toC s))
        (toC_sub_ne_zero (hball hw) s)).mul_const (u s : ℂ)).congr_deriv (by ring))
    ).2.differentiableAt.differentiableWithinAt

/-- If $u \in L^1(\mathbb{T})$ is even ($u(-s) = u(s)$ a.e.), then `herglotzIntegral u` is
conjugation-symmetric: $\mathcal{H}[u](\bar{z}) = \overline{\mathcal{H}[u](z)}$ for all
$z \in \mathbb{D}$. -/
theorem herglotzIntegral_conj_of_even {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    (heven : ∀ᵐ s ∂μT, u (-s) = u s) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    herglotzIntegral u (starRingEnd ℂ z) = starRingEnd ℂ (herglotzIntegral u z) := by
  dsimp only [herglotzIntegral]
  rw [← integral_neg_eq_self]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
    (integrable_herglotzIntegrand hu hz)
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (heven.mono fun s hs ↦ ?_)
  dsimp only [Function.comp_def, toC]
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, hs, map_mul, map_div₀, map_add, map_sub,
    Complex.conj_ofReal]

/-! ### Szegő Normalized Outer Spectral Factor $\mathcal{O}_S \in \mathcal{H}^2$ -/

/-- The analytic disk function of the Szegő normalized outer factor $\mathcal{O}_S(z)$
(Eqs. (12)–(13)):
$$\mathcal{O}_S(z) = \exp\left\{\frac{1}{2} \int_{-\pi}^\pi \frac{e^{i\theta} + z}{e^{i\theta} - z}
\log S(e^{i\theta}) \frac{d\theta}{2\pi}\right\}.$$ -/
def szegoOuterDisk (S : UnitAddCircle → ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((1 / 2 : ℝ) * herglotzIntegral (fun s ↦ Real.log (S s)) z)

/-- Explicit formula for `szegoOuterDisk`. -/
theorem szegoOuterDisk_def (S : UnitAddCircle → ℝ) (z : ℂ) :
    szegoOuterDisk S z =
      Complex.exp ((1 / 2 : ℝ) * herglotzIntegral (fun s ↦ Real.log (S s)) z) := (rfl)

/-- The Szegő outer disk function $\mathcal{O}_S(z)$ is nowhere zero. -/
theorem szegoOuterDisk_ne_zero (S : UnitAddCircle → ℝ) (z : ℂ) :
    szegoOuterDisk S z ≠ 0 :=
  Complex.exp_ne_zero _

/-- At the origin $z = 0$,
$\mathcal{O}_S(0) = \exp(\frac{1}{2}\int_{\mathbb{T}} \log S \, d\mu) > 0$. -/
@[simp]
theorem szegoOuterDisk_zero (S : UnitAddCircle → ℝ) :
    szegoOuterDisk S 0 =
      ((Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S s) ∂μT) : ℝ) : ℂ) := by
  rw [szegoOuterDisk, herglotzIntegral_zero, ← Complex.ofReal_mul, Complex.ofReal_exp]

/-- For $S$ satisfying the Paley–Wiener condition (Eq. (2)), `szegoOuterDisk S` is
holomorphic on $\mathbb{D}$. -/
theorem differentiableOn_szegoOuterDisk {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    DifferentiableOn ℂ (szegoOuterDisk S) (Metric.ball (0 : ℂ) 1) :=
  ((differentiableOn_herglotzIntegral hPW.2.2).const_mul ((1 / 2 : ℝ) : ℂ)).cexp

/-- Modulus formula for $\mathcal{O}_S(z)$ on $\mathbb{D}$:
$|\mathcal{O}_S(z)| = \exp(\frac{1}{2} \int_{\mathbb{T}} P_z(e^{i\theta}) \log S(e^{i\theta})
\frac{d\theta}{2\pi})$. -/
theorem norm_szegoOuterDisk {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖szegoOuterDisk S z‖ =
      Real.exp ((1 / 2 : ℝ) *
        ∫ s : UnitAddCircle,
          poissonKernel 0 z (AddCircle.toCircle s : ℂ) * Real.log (S s) ∂μT) := by
  rw [szegoOuterDisk, Complex.norm_exp, Complex.re_ofReal_mul, re_herglotzIntegral hPW.2.2 hz]

/-- Pointwise Jensen bound for $|\mathcal{O}_S(z)|^2$ on $\mathbb{D}$:
$|\mathcal{O}_S(z)|^2 \le \int_{\mathbb{T}} P_z(e^{i\theta}) S(e^{i\theta})
\frac{d\theta}{2\pi}$. -/
theorem norm_sq_szegoOuterDisk_le_poissonIntegral {S : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖szegoOuterDisk S z‖ ^ 2 ≤
      ∫ s : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle s : ℂ) * S s ∂μT := by
  set I : ℝ := ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * Real.log (S s) ∂μT
  have hnorm_sq : ‖szegoOuterDisk S z‖ ^ 2 = Real.exp I := by
    rw [norm_szegoOuterDisk hPW hz, sq, ← Real.exp_add]
    congr 1; ring
  rw [hnorm_sq]
  have h1 : Integrable (fun s : UnitAddCircle ↦
      Real.exp I * (poissonKernel 0 z (toC s) * (1 + Real.log (S s) - I))) μT := by
    have hK := integrable_of_continuous (cont_pk hz)
    have hKlog := integrable_pk_mul hPW.2.2 hz
    have hEq : (fun s : UnitAddCircle ↦
        Real.exp I * (poissonKernel 0 z (toC s) * (1 + Real.log (S s) - I))) =
        fun s ↦ Real.exp I * ((1 - I) * poissonKernel 0 z (toC s) +
          poissonKernel 0 z (toC s) * Real.log (S s)) := by
      funext s; ring
    rw [hEq]
    exact ((hK.const_mul (1 - I)).add hKlog).const_mul (Real.exp I)
  have h2 : Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 z (toC s) * S s) μT :=
    integrable_pk_mul hPW.1 hz
  have hle : ∫ s : UnitAddCircle,
      Real.exp I * (poissonKernel 0 z (toC s) * (1 + Real.log (S s) - I)) ∂μT ≤
      ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * S s ∂μT := by
    refine integral_mono_ae h1 h2 (hPW.2.1.mono fun s hs ↦ ?_)
    have hexp_le := Real.add_one_le_exp (Real.log (S s) - I)
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (Real.exp_pos I).le (pk_nonneg (mem_ball_zero_iff.mp hz).le s))
    have hRHS : Real.exp I * poissonKernel 0 z (toC s) * Real.exp (Real.log (S s) - I) =
        poissonKernel 0 z (toC s) * S s := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hs, Real.exp_neg]
      field_simp [(Real.exp_pos I).ne']
    linarith
  have hLHS : ∫ s : UnitAddCircle,
      Real.exp I * (poissonKernel 0 z (toC s) * (1 + Real.log (S s) - I)) ∂μT = Real.exp I := by
    have hK := integrable_of_continuous (cont_pk hz)
    have hKlog := integrable_pk_mul hPW.2.2 hz
    have hEq : (fun s : UnitAddCircle ↦
        Real.exp I * (poissonKernel 0 z (toC s) * (1 + Real.log (S s) - I))) =
        fun s ↦ Real.exp I * ((1 - I) * poissonKernel 0 z (toC s) +
          poissonKernel 0 z (toC s) * Real.log (S s)) := by
      funext s; ring
    rw [hEq, integral_const_mul, integral_add (hK.const_mul (1 - I)) hKlog,
      integral_const_mul, integral_pk hz, mul_one]
    dsimp only [I]; ring
  exact hLHS ▸ hle

/-- Uniform $L^2$ circle-mean bound for $\mathcal{O}_S(r e^{i\theta})$ for all $0 < r < 1$:
$\int_{\mathbb{T}} |\mathcal{O}_S(r e^{i\theta})|^2 \, d\mu \le \int_{\mathbb{T}} S \, d\mu$. -/
theorem integral_norm_sq_szegoOuterDisk_le {S : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t : UnitAddCircle, ‖szegoOuterDisk S ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 ∂μT ≤
      ∫ s : UnitAddCircle, S s ∂μT := by
  have hcont_lhs : Continuous (fun t : UnitAddCircle ↦
      ‖szegoOuterDisk S ((r : ℂ) * toC t)‖ ^ 2) :=
    (((differentiableOn_szegoOuterDisk hPW).continuousOn.comp_continuous
      (continuous_const.mul cont_toC) fun t ↦ mul_toC_mem_ball hr0.le hr1 t).norm).pow 2
  let P : UnitAddCircle × UnitAddCircle → ℝ :=
    fun p ↦ poissonKernel 0 ((r : ℂ) * toC p.1) (toC p.2) * S p.2
  have hK_prod_cont : Continuous (fun p : UnitAddCircle × UnitAddCircle ↦
      poissonKernel 0 ((r : ℂ) * toC p.1) (toC p.2)) := by
    refine (((by fun_prop : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
        ‖toC p.2 - 0‖ ^ 2 - ‖(r : ℂ) * toC p.1 - 0‖ ^ 2).div (by fun_prop) fun p ↦ ?_).congr
      fun p ↦ (poissonKernel_def _ _ _).symm)
    have htri := norm_sub_norm_le (toC p.2) ((r : ℂ) * toC p.1)
    rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr0.le] at htri
    simp only [sub_zero]; exact pow_ne_zero 2 (by linarith)
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK_prod_cont.continuousOn
  have hP_int : Integrable P (μT.prod μT) := by
    have hS_prod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ MK * ‖S p.2‖)
        (μT.prod μT) :=
      (integrable_const MK).mul_prod hPW.1.norm
    refine hS_prod.mono' (hK_prod_cont.aestronglyMeasurable.mul
      (hPW.1.aestronglyMeasurable.comp_snd)) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [P]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMK p (mem_univ p)) (norm_nonneg _)
  calc ∫ t : UnitAddCircle, ‖szegoOuterDisk S ((r : ℂ) * toC t)‖ ^ 2 ∂μT
      ≤ ∫ t : UnitAddCircle, (∫ s : UnitAddCircle, P (t, s) ∂μT) ∂μT :=
        integral_mono (integrable_of_continuous hcont_lhs) hP_int.integral_prod_left fun t ↦
          norm_sq_szegoOuterDisk_le_poissonIntegral hPW (mul_toC_mem_ball hr0.le hr1 t)
    _ = ∫ s : UnitAddCircle, (∫ t : UnitAddCircle, P (t, s) ∂μT) ∂μT :=
        integral_integral_swap hP_int
    _ = ∫ s : UnitAddCircle, S s ∂μT := by
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only [P]
        simp_rw [pk_symm _ s]
        rw [integral_mul_const, integral_pk (mul_toC_mem_ball hr0.le hr1 s), one_mul]

/-- Any holomorphic function $F$ on $\mathbb{D}$ whose radial $L^2$ means are uniformly bounded by
$C$ is the disk function of an element $x \in \mathcal{H}^2$ (`TauCeti.HardySpace`) with
$\|x\|_2^2 \le C$. -/
theorem exists_hardySpace_of_differentiableOn_of_integral_norm_sq_le
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    {C : ℝ} (hC : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫ t : UnitAddCircle, ‖F ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ^ 2 ∂μT ≤ C) :
    ∃ x : TauCeti.HardySpace,
      (∀ w ∈ Metric.ball (0 : ℂ) 1, x.diskFunction w = F w) ∧ ‖x‖ ^ 2 ≤ C := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries F 0 (1 / 2 : ℝ≥0)
  have hfp_half : HasFPowerSeriesOnBall F p 0 (1 / 2 : ℝ≥0) :=
    (hF.mono (closedBall_subset_ball
      (by norm_num : ((1 / 2 : ℝ≥0) : ℝ) < 1))).hasFPowerSeriesOnBall (by norm_num)
  have hfp_all : ∀ R : ℝ≥0, 0 < R → (R : ℝ) < 1 →
      HasFPowerSeriesOnBall F p 0 R := fun R hR0 hR1 ↦ by
    have hR := (hF.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0
    rwa [hR.hasFPowerSeriesAt.eq_formalMultilinearSeries hfp_half.hasFPowerSeriesAt] at hR
  let c : ℕ → ℂ := fun n ↦ p n (fun _ ↦ 1)
  have hp_apply : ∀ (n : ℕ) (w : ℂ), p n (fun _ ↦ w) = c n * w ^ n := fun n w ↦ by
    have h := (p n).map_smul_univ (fun _ : Fin n ↦ w) (fun _ : Fin n ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  have hsum_F : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * w ^ n) (F w) :=
    fun w hw ↦ by
      have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      let R : ℝ≥0 := ⟨(‖w‖ + 1) / 2, by positivity⟩
      simpa [hp_apply] using (hfp_all R (by change (0 : ℝ) < (‖w‖ + 1) / 2; positivity)
        (by change (‖w‖ + 1) / 2 < 1; linarith)).hasSum (by
          rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
          change ‖w‖ < (‖w‖ + 1) / 2; linarith)
  have hsum_abs : ∀ {r : ℝ}, 0 < r → r < 1 → Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
    intro r hr0 hr1
    let r' : ℝ≥0 := ⟨r, hr0.le⟩; let R : ℝ≥0 := ⟨(r + 1) / 2, by positivity⟩
    have hrad : (r' : ℝ≥0∞) < p.radius :=
      (ENNReal.coe_lt_coe.mpr (show r' < R from by change r < (r + 1) / 2; linarith)).trans_le
        (hfp_all R (by change (0 : ℝ) < (r + 1) / 2; positivity)
          (by change (r + 1) / 2 < 1; linarith)).r_le
    refine (p.summable_norm_mul_pow hrad).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
      mul_le_mul_of_nonneg_right (((p n).le_opNorm _).trans_eq (by simp)) (by positivity)
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ C := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    let g_r : C(UnitAddCircle, ℂ) := ⟨fun t ↦ F ((r : ℂ) * toC t),
      hF.continuousOn.comp_continuous (continuous_const.mul cont_toC)
        fun t ↦ mul_toC_mem_ball hr0.le hr1 t⟩
    let gL2 : L2T := ContinuousMap.toLp 2 μT ℂ g_r
    have hsumm : Summable (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) • fourier (T := 1) (n : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun n ↦ by
        rw [norm_smul, fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
    have hg_series : g_r = ∑' n : ℕ, (c n * (r : ℂ) ^ n) • fourier (T := 1) (n : ℤ) := by
      ext t; rw [← ContinuousMap.tsum_apply hsumm t]
      refine ((hsum_F _ (mul_toC_mem_ball hr0.le hr1 t)).tsum_eq.symm).trans ?_
      congr 1; funext n
      simp only [ContinuousMap.smul_apply, smul_eq_mul, fourier_apply, natCast_zsmul,
        AddCircle.toCircle_nsmul, Circle.coe_pow]; ring
    have htoLp : gL2 = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • fourierBasis (T := 1) (k : ℤ) := by
      dsimp [gL2]; rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm]
      congr 1; funext k; simp [coe_fourierBasis]
    have hsumm_L2 : Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • fourierBasis (T := 1) (k : ℤ)) :=
      Summable.of_norm_bounded (hsum_abs hr0 hr1) fun k ↦ by
        rw [norm_smul, (fourierBasis (T := 1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hcoeff : ∀ n : ℕ, fourierCoeff gL2 (n : ℤ) = c n * (r : ℂ) ^ n := fun n ↦ by
      rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp, ← innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hsumm_L2, tsum_eq_single n fun m hm ↦ by
          rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
            (orthonormal_iff_ite.mp (fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
              (ite_eq_right (by omega)), mul_zero], innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one ((fourierBasis (T := 1)).orthonormal.1 (n : ℤ)), mul_one]
    have hnorm_gL2 : ‖gL2‖ ^ 2 ≤ C := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc ∫ t : UnitAddCircle, ‖gL2 t‖ ^ 2 ∂μT
          = ∫ t : UnitAddCircle, ‖F ((r : ℂ) * toC t)‖ ^ 2 ∂μT :=
            integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μT g_r).mono
              fun t ht ↦ by dsimp only [gL2]; rw [ht]; rfl)
        _ ≤ C := hC r ⟨hr0, hr1⟩
    have hsumZ : Summable (fun k : ℤ ↦ ‖fourierCoeff gL2 k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, fourierBasis_repr] using
        (lp.memℓp ((fourierBasis (T := 1)).repr gL2)).summable (by norm_num)
    calc ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)
        = ∑ n ∈ Finset.range N, ‖fourierCoeff gL2 (n : ℤ)‖ ^ 2 :=
          Finset.sum_congr rfl fun n _ ↦ by
            rw [hcoeff n, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le, mul_pow, ← pow_mul,
              mul_comm n 2]
      _ = ∑ k ∈ (Finset.range N).image Int.ofNat, ‖fourierCoeff gL2 k‖ ^ 2 :=
          (Finset.sum_image (f := fun k : ℤ ↦ ‖fourierCoeff gL2 k‖ ^ 2)
            fun _ _ _ _ h ↦ Int.ofNat.inj h).symm
      _ ≤ ∑' k : ℤ, ‖fourierCoeff gL2 k‖ ^ 2 := hsumZ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖gL2‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((fourierBasis (T := 1)).repr gL2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
            fourierBasis_repr] at h; exact h.symm
      _ ≤ C := hnorm_gL2
  have hc_summ : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hc_summ)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  refine ⟨x, fun w hw ↦ ?_, ?_⟩
  · rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [show ∀ n : ℕ, fourierCoeff (x : L2T) n = c n from fun n ↦ by
      rw [← TauCeti.hardyBasis_repr]
      exact congrFun (congrArg Subtype.val
        (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)) n]
    exact (hsum_F w hw).tsum_eq
  · have hnorm_x : ‖x‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
      rw [← TauCeti.hardyBasis.repr.norm_map x, TauCeti.hardyBasis.repr.apply_symm_apply]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (⟨c, hc_lp⟩ : lp (fun _ : ℕ ↦ ℂ) 2)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
    rw [hnorm_x]
    exact hc_summ.tsum_le_of_sum_range_le hfin_le

/-- **The Szegő Normalized Outer Spectral Factor** $\mathcal{O}_S \in \mathcal{H}^2$
(Eqs. (12)–(13)) associated to a spectral density
$S : \mathbb{T} \to \mathbb{R}$ satisfying the Paley–Wiener condition (Eq. (2)). -/
def szegoOuter (S : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S) : TauCeti.HardySpace :=
  (exists_hardySpace_of_differentiableOn_of_integral_norm_sq_le
    (differentiableOn_szegoOuterDisk hPW)
    (fun _ hr ↦ integral_norm_sq_szegoOuterDisk_le hPW hr.1 hr.2)).choose

/-- Explicit definition of `szegoOuter`. -/
theorem szegoOuter_def (S : UnitAddCircle → ℝ) (hPW : SatisfiesPaleyWiener S) :
    szegoOuter S hPW =
      (exists_hardySpace_of_differentiableOn_of_integral_norm_sq_le
        (differentiableOn_szegoOuterDisk hPW)
        (fun _ hr ↦ integral_norm_sq_szegoOuterDisk_le hPW hr.1 hr.2)).choose := (rfl)

/-- On the open unit disk $\mathbb{D}$, the disk function of `szegoOuter S hPW` equals
`szegoOuterDisk S` (Eq. (13)). -/
theorem diskFunction_szegoOuter {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (szegoOuter S hPW).diskFunction z = szegoOuterDisk S z :=
  (exists_hardySpace_of_differentiableOn_of_integral_norm_sq_le
    (differentiableOn_szegoOuterDisk hPW)
    (fun _ hr ↦ integral_norm_sq_szegoOuterDisk_le hPW hr.1 hr.2)).choose_spec.1 z hz

/-- The disk function of `szegoOuter S hPW` vanishes nowhere on $\mathbb{D}$. -/
theorem diskFunction_szegoOuter_ne_zero {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (szegoOuter S hPW).diskFunction z ≠ 0 := by
  rw [diskFunction_szegoOuter hPW hz]
  exact szegoOuterDisk_ne_zero S z

/-- At $z = 0$, $\mathcal{O}_S(0) = \exp(\frac{1}{2}\int_{\mathbb{T}} \log S \, d\mu) > 0$. -/
theorem diskFunction_szegoOuter_zero {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    (szegoOuter S hPW).diskFunction 0 =
      ((Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S s) ∂μT) : ℝ) : ℂ) := by
  rw [diskFunction_szegoOuter hPW (mem_ball_self zero_lt_one), szegoOuterDisk_zero]

/-- The real part of $\mathcal{O}_S(0)$ is
$\exp(\frac{1}{2}\int_{\mathbb{T}} \log S \, d\mu) > 0$. -/
theorem re_diskFunction_szegoOuter_zero {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    ((szegoOuter S hPW).diskFunction 0).re =
      Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S s) ∂μT) := by
  rw [diskFunction_szegoOuter_zero, Complex.ofReal_re]

/-- The norm of $\mathcal{O}_S(0)$ is $\exp(\frac{1}{2}\int_{\mathbb{T}} \log S \, d\mu) > 0$. -/
theorem norm_diskFunction_szegoOuter_zero {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    ‖(szegoOuter S hPW).diskFunction 0‖ =
      Real.exp ((1 / 2 : ℝ) * ∫ s : UnitAddCircle, Real.log (S s) ∂μT) := by
  rw [diskFunction_szegoOuter_zero, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- The value $\mathcal{O}_S(0)$ has strictly positive real part. -/
theorem re_diskFunction_szegoOuter_zero_pos {S : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S) :
    0 < ((szegoOuter S hPW).diskFunction 0).re := by
  rw [re_diskFunction_szegoOuter_zero]
  exact Real.exp_pos _

/-- The Szegő outer function is nonzero in $\mathcal{H}^2$. -/
theorem szegoOuter_ne_zero {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    szegoOuter S hPW ≠ 0 := fun h0 ↦ by
  have := diskFunction_szegoOuter_ne_zero hPW (mem_ball_self zero_lt_one)
  rw [h0, TauCeti.HardySpace.diskFunction_zero] at this
  exact this rfl

private def radialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
private lemma radialSeq_pos (n : ℕ) : 0 < radialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp [radialSeq]; linarith
private lemma radialSeq_lt_one (n : ℕ) : radialSeq n < 1 := sub_lt_self 1 (by positivity)
private lemma tendsto_radialSeq : Tendsto radialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
private lemma tendsto_radialSeq_nhdsLT : Tendsto radialSeq atTop (𝓝[<] (1 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_radialSeq
    (Eventually.of_forall radialSeq_lt_one)

private lemma integrable_pk_smul {g : UnitAddCircle → ℂ} (hg : Integrable g μT) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Integrable (fun s : UnitAddCircle ↦ poissonKernel 0 w (toC s) • g s) μT := by
  have hK := cont_pk hw
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact (hg.norm.const_mul MK).mono' (hK.aestronglyMeasurable.smul hg.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hMK s (mem_univ s)) (norm_nonneg _))

private lemma ae_tendsto_diskFunction (x : TauCeti.HardySpace) :
    ∀ᵐ t : UnitAddCircle ∂μT,
      Tendsto (fun n : ℕ ↦ x.diskFunction ((radialSeq n : ℂ) * toC t))
        atTop (𝓝 ((x : L2T) t)) := by
  have hInt : Integrable (fun s : UnitAddCircle ↦ ((x : L2T) s)) μT :=
    (Lp.memLp (x : L2T)).integrable one_le_two
  have hRe : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).re) μT :=
    Complex.reCLM.integrable_comp hInt
  have hIm : Integrable (fun s : UnitAddCircle ↦ (((x : L2T) s)).im) μT :=
    Complex.imCLM.integrable_comp hInt
  filter_upwards [ae_tendsto_poissonIntegral hRe, ae_tendsto_poissonIntegral hIm] with t htRe htIm
  have hRe_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).re)
      atTop (𝓝 (((x : L2T) t)).re) :=
    (htRe.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [x.diskFunction_eq_integral_poissonKernel hw, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (integrable_pk_smul hInt hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  have hIm_seq : Tendsto (fun n : ℕ ↦ (x.diskFunction ((radialSeq n : ℂ) * toC t)).im)
      atTop (𝓝 (((x : L2T) t)).im) :=
    (htIm.comp tendsto_radialSeq_nhdsLT).congr fun n ↦ by
      have hw := mul_toC_mem_ball (radialSeq_pos n).le (radialSeq_lt_one n) t
      dsimp only [Function.comp_apply]
      rw [x.diskFunction_eq_integral_poissonKernel hw, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm (integrable_pk_smul hInt hw)]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by simp)
  simpa only [Complex.re_add_im] using
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hRe_seq).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hIm_seq).mul_const Complex.I)).congr
      fun n ↦ Complex.re_add_im (x.diskFunction ((radialSeq n : ℂ) * toC t))

/-- **Boundary Spectral Factorization Identity** (Eq. (13)):
$|\mathcal{O}_S(e^{i\theta})|^2 = S(e^{i\theta})$ for almost every $e^{i\theta} \in \mathbb{T}$. -/
theorem ae_norm_sq_szegoOuter {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    ∀ᵐ t : UnitAddCircle ∂μT, ‖((szegoOuter S hPW : L2T) t)‖ ^ 2 = S t := by
  let H := szegoOuter S hPW
  filter_upwards [ae_tendsto_diskFunction H, ae_tendsto_re_herglotzIntegral hPW.2.2, hPW.2.1]
    with t hH hRe hS_pos
  have hlim1 : Tendsto (fun k ↦ ‖H.diskFunction ((radialSeq k : ℂ) * toC t)‖ ^ 2)
      atTop (𝓝 (‖((H : L2T) t)‖ ^ 2)) :=
    (hH.norm).pow 2
  have hlim2 : Tendsto (fun k ↦ ‖H.diskFunction ((radialSeq k : ℂ) * toC t)‖ ^ 2)
      atTop (𝓝 (S t)) := by
    have hcomp := Real.continuous_exp.continuousAt.tendsto.comp
      (hRe.comp tendsto_radialSeq_nhdsLT)
    rw [Real.exp_log hS_pos] at hcomp
    refine hcomp.congr fun k ↦ ?_
    have hw := mul_toC_mem_ball (radialSeq_pos k).le (radialSeq_lt_one k) t
    dsimp only [Function.comp_apply]
    rw [diskFunction_szegoOuter hPW hw, norm_szegoOuterDisk hPW hw,
      ← re_herglotzIntegral hPW.2.2 hw, sq, ← Real.exp_add]
    congr 1; ring
  exact tendsto_nhds_unique hlim1 hlim2

/-- The $\mathcal{H}^2$ norm squared of $\mathcal{O}_S$ equals $\int_{\mathbb{T}} S \, d\mu$. -/
theorem norm_sq_szegoOuter {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    ‖szegoOuter S hPW‖ ^ 2 = ∫ s : UnitAddCircle, S s ∂μT := by
  rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae (ae_norm_sq_szegoOuter hPW)

/-- If $S$ is even a.e. on $\mathbb{T}$, then $\mathcal{O}_S$ has real Taylor coefficients
(Section 1.2, line 162, & Lemma 2.2, line 318). -/
theorem hasRealTaylorCoeffs_szegoOuter {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    (heven : ∀ᵐ s ∂μT, S (-s) = S s) :
    HasRealTaylorCoeffs (szegoOuter S hPW) := by
  rw [hasRealTaylorCoeffs_iff_diskFunction_conj]
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
  rw [diskFunction_szegoOuter hPW hzc, diskFunction_szegoOuter hPW hz,
    szegoOuterDisk, szegoOuterDisk, ← Complex.exp_conj,
    herglotzIntegral_conj_of_even hPW.2.2 (heven.mono fun s hs ↦ by rw [hs]) hz,
    map_mul, Complex.conj_ofReal]

/-- Under a positive essential lower bound $S \ge \delta > 0$ a.e. (Eq. (3)),
$\log |\mathcal{O}_S(z)| \ge \frac{1}{2} \log \delta$ for all $z \in \mathbb{D}$
(Eq. (45)). -/
theorem le_log_norm_diskFunction_szegoOuter_of_ae_le {S : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S) {δ : ℝ} (hδ : 0 < δ) (hle : ∀ᵐ s ∂μT, δ ≤ S s)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 / 2 : ℝ) * Real.log δ ≤ Real.log ‖(szegoOuter S hPW).diskFunction z‖ := by
  rw [diskFunction_szegoOuter hPW hz, norm_szegoOuterDisk hPW hz, Real.log_exp,
    ← re_herglotzIntegral hPW.2.2 hz]
  exact mul_le_mul_of_nonneg_left
    (le_re_herglotzIntegral hPW.2.2 (hle.mono fun s hs ↦ Real.log_le_log hδ hs) hz)
    (by positivity)

/-- Under a positive essential lower bound $S \ge \delta > 0$ a.e. (Eq. (3)),
$\sqrt{\delta} \le |\mathcal{O}_S(z)|$ for all $z \in \mathbb{D}$ (Eq. (45)). -/
theorem sqrt_le_norm_diskFunction_szegoOuter_of_ae_le {S : UnitAddCircle → ℝ}
    (hPW : SatisfiesPaleyWiener S) {δ : ℝ} (hδ : 0 < δ) (hle : ∀ᵐ s ∂μT, δ ≤ S s)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Real.sqrt δ ≤ ‖(szegoOuter S hPW).diskFunction z‖ := by
  have hlog := le_log_norm_diskFunction_szegoOuter_of_ae_le hPW hδ hle hz
  have hpos : 0 < ‖(szegoOuter S hPW).diskFunction z‖ :=
    norm_pos_iff.mpr (diskFunction_szegoOuter_ne_zero hPW hz)
  rw [← Real.exp_log (Real.sqrt_pos.mpr hδ), ← Real.exp_log hpos, Real.exp_le_exp,
    Real.log_sqrt hδ.le]
  linarith

/-! ### Bounded Outer Damping Multipliers, Outerness of $\mathcal{O}_S$, and Schur Ratios -/

private lemma exists_bounded_outer_multiplier {u : UnitAddCircle → ℝ} (hu : Integrable u μT)
    {M : ℝ} (hM : ∀ᵐ s ∂μT, u s ≤ M) :
    ∃ m : LinfT, m ∈ TauCeti.hardyMultiplierAlgebra ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz m (TauCeti.hardyBasis 0)).diskFunction z =
          Complex.exp (herglotzIntegral u z)) ∧
      (∀ᵐ t ∂μT, ‖(m : UnitAddCircle → ℂ) t‖ = Real.exp (u t)) := by
  have hPW_u : SatisfiesPaleyWiener (fun s ↦ Real.exp (2 * u s)) := by
    refine ⟨?_, Eventually.of_forall fun _ ↦ Real.exp_pos _, ?_⟩
    · refine (integrable_const (Real.exp (2 * M))).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (hu.const_mul 2).aestronglyMeasurable)
        (hM.mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
      linarith
    · simp_rw [Real.log_exp]
      exact hu.const_mul 2
  let H_u := szegoOuter (fun s ↦ Real.exp (2 * u s)) hPW_u
  have hH_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      H_u.diskFunction z = Complex.exp (herglotzIntegral u z) := fun z hz ↦ by
    rw [diskFunction_szegoOuter hPW_u hz, szegoOuterDisk]
    simp_rw [Real.log_exp]
    rw [herglotzIntegral_const_mul, ← mul_assoc]
    norm_num
  have hH_bd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖H_u.diskFunction z‖ ≤ Real.exp M := fun z hz ↦ by
    rw [hH_disk z hz, Complex.norm_exp, Real.exp_le_exp]
    exact re_herglotzIntegral_le hu hM hz
  have hH_ae_norm : ∀ᵐ t ∂μT, ‖((H_u : L2T) t)‖ = Real.exp (u t) := by
    filter_upwards [ae_norm_sq_szegoOuter hPW_u] with t ht
    have hsq : ‖((H_u : L2T) t)‖ ^ 2 = Real.exp (u t) ^ 2 := by
      rw [ht, sq, ← Real.exp_add]; ring_nf
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq
  have hMemLp : MemLp (fun t : UnitAddCircle ↦ ((H_u : L2T) t)) ∞ μT :=
    memLp_top_of_bound (Lp.memLp (H_u : L2T)).aestronglyMeasurable (Real.exp M)
      (by filter_upwards [hH_ae_norm, hM] with t ht hMt
          rw [ht, Real.exp_le_exp]; exact hMt)
  obtain ⟨m, hm_ae⟩ : ∃ m : LinfT,
      ((m : UnitAddCircle → ℂ)) =ᵐ[μT] fun t : UnitAddCircle ↦ ((H_u : L2T) t) :=
    ⟨hMemLp.toLp _, hMemLp.coeFn_toLp⟩
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := max (Real.exp M) 0) H_u.differentiableOn_diskFunction
    (fun z hz ↦ (hH_bd z hz).trans (le_max_left _ _))
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := m)
    (by filter_upwards [ae_tendsto_diskFunction H_u, hm_ae] with t hseq hm_t
        rw [hm_t]; exact hseq)
  refine ⟨m, hspec.1, fun z hz ↦ (hspec.2 z hz).trans (hH_disk z hz), ?_⟩
  filter_upwards [hm_ae, hH_ae_norm] with t hm_t hnorm_t
  rw [hm_t, hnorm_t]

/-- **Szegő–Smirnov Pointwise Domination on $\mathbb{D}$**:
If $S$ satisfies the Paley–Wiener condition (Eq. (2)) and $g \in \mathcal{H}^2$
satisfies $|g(e^{i\theta})|^2 \le S(e^{i\theta})$ a.e. on $\mathbb{T}$, then
$|g(z)| \le |\mathcal{O}_S(z)|$ for every $z \in \mathbb{D}$. -/
theorem norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le
    {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {g : TauCeti.HardySpace} (hg : ∀ᵐ t ∂μT, ‖((g : L2T) t)‖ ^ 2 ≤ S t)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖g.diskFunction z‖ ≤ ‖(szegoOuter S hPW).diskFunction z‖ := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := inv_pos.mpr (by positivity)
  have hε_le1 (n : ℕ) : ε n ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let un : ℕ → UnitAddCircle → ℝ := fun n s ↦ -(1 / 2 : ℝ) * Real.log (S s + ε n)
  have hun_int (n : ℕ) : Integrable (un n) μT := by
    have hlog_int : Integrable (fun s : UnitAddCircle ↦ Real.log (S s + ε n)) μT := by
      have hBound : Integrable (fun s : UnitAddCircle ↦ |Real.log (ε n)| + (S s + 1)) μT :=
        (integrable_const |Real.log (ε n)|).add (hPW.1.add (integrable_const 1))
      refine hBound.mono'
        (Real.measurable_log.comp_aemeasurable
          (hPW.1.aemeasurable.add aemeasurable_const)).aestronglyMeasurable
        (hPW.2.1.mono fun s hs ↦ ?_)
      rw [Real.norm_eq_abs]
      have hlo : ε n ≤ S s + ε n := by linarith
      have hhi : S s + ε n ≤ S s + 1 := by linarith [hε_le1 n]
      rcases le_total (S s + ε n) 1 with h1 | h1
      · have hle0 : Real.log (S s + ε n) ≤ 0 :=
          Real.log_nonpos (by linarith [hε_pos n]) h1
        have hge : Real.log (ε n) ≤ Real.log (S s + ε n) := Real.log_le_log (hε_pos n) hlo
        rw [abs_of_nonpos hle0, abs_of_nonpos (hge.trans hle0)]
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg h1)]
        have hle_lin : Real.log (S s + ε n) ≤ S s + 1 :=
          (Real.log_le_sub_one_of_pos (by linarith [hε_pos n])).trans (by linarith)
        linarith [abs_nonneg (Real.log (ε n))]
    exact hlog_int.const_mul (-(1 / 2 : ℝ))
  have hstep : ∀ n : ℕ, ‖g.diskFunction z‖ ≤
      Real.exp ((1 / 2 : ℝ) *
        ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * Real.log (S s + ε n) ∂μT) := fun n ↦ by
    obtain ⟨m, hm_alg, hm_disk, hm_norm⟩ := exists_bounded_outer_multiplier (hun_int n)
      (M := -(1 / 2 : ℝ) * Real.log (ε n))
      (hPW.2.1.mono fun s hs ↦ by
        dsimp only [un]
        have hlog_ge : Real.log (ε n) ≤ Real.log (S s + ε n) :=
          Real.log_le_log (hε_pos n) (by linarith)
        linarith)
    let h := TauCeti.toeplitz m g
    have hh_disk : h.diskFunction z =
        Complex.exp (herglotzIntegral (un n) z) * g.diskFunction z := by
      rw [TauCeti.diskFunction_toeplitz_apply hm_alg g (mem_ball_zero_iff.mp hz), hm_disk z hz]
    have hh_ae_le1 : ∀ᵐ t ∂μT, ‖((h : L2T) t)‖ ≤ 1 := by
      have hcoe : ((h : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ (m : UnitAddCircle → ℂ) t * ((g : L2T) t) := by
        dsimp only [h]
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hm_alg g]
        exact (Lp.multiplicationOperator_ae m (g : L2T)).mono fun t ht ↦
          ht.trans (smul_eq_mul _ _)
      filter_upwards [hcoe, hm_norm, hg, hPW.2.1] with t hct hmt hgt hSt
      rw [hct, norm_mul, hmt]
      have hpos : 0 < S t + ε n := by linarith [hε_pos n]
      have hsq : (Real.exp (un n t) * ‖((g : L2T) t)‖) ^ 2 ≤ 1 ^ 2 := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
        dsimp only [un]
        rw [show -(1 / 2 : ℝ) * Real.log (S t + ε n) + -(1 / 2 : ℝ) * Real.log (S t + ε n) =
          -Real.log (S t + ε n) by ring, Real.exp_neg, Real.exp_log hpos, inv_mul_le_iff₀ hpos]
        linarith [hε_pos n]
      exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
    have hhz_le1 : ‖h.diskFunction z‖ ≤ 1 := by
      rw [h.diskFunction_eq_integral_poissonKernel hz]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_ae
        ((integrable_pk_mul ((Lp.memLp (h : L2T)).integrable one_le_two).norm hz).congr
          (Eventually.of_forall fun s ↦ by
            dsimp only
            rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hz).le s)]))
        (integrable_of_continuous (cont_pk hz))
        (hh_ae_le1.mono fun s hs ↦ ?_)).trans_eq (integral_pk hz)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (pk_nonneg (mem_ball_zero_iff.mp hz).le s)]
      exact mul_le_of_le_one_right (pk_nonneg (mem_ball_zero_iff.mp hz).le s) hs
    rw [hh_disk, norm_mul, Complex.norm_exp, re_herglotzIntegral (hun_int n) hz] at hhz_le1
    have hre_eq : (∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * un n s ∂μT) =
        -((1 / 2 : ℝ) *
          ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * Real.log (S s + ε n) ∂μT) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only [un]; ring
    rw [hre_eq, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at hhz_le1
    exact hhz_le1
  rw [diskFunction_szegoOuter hPW hz, norm_szegoOuterDisk hPW hz]
  have hK := cont_pk hz
  obtain ⟨MK, hMK⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hdct : Tendsto (fun n : ℕ ↦
      ∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * Real.log (S s + ε n) ∂μT) atTop
      (𝓝 (∫ s : UnitAddCircle, poissonKernel 0 z (toC s) * Real.log (S s) ∂μT)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun s ↦ MK * (|Real.log (S s)| + S s + 1))
      (fun n ↦ hK.aestronglyMeasurable.mul
        (Real.measurable_log.comp_aemeasurable
          (hPW.1.aemeasurable.add aemeasurable_const)).aestronglyMeasurable)
      (((hPW.2.2.norm.add hPW.1).add (integrable_const 1)).const_mul MK)
      (fun n ↦ ?_) ?_
    · filter_upwards [hPW.2.1] with s hs
      rw [norm_mul, Real.norm_eq_abs (Real.log (S s + ε n))]
      refine mul_le_mul (hMK s (mem_univ s)) ?_ (abs_nonneg _)
        ((norm_nonneg _).trans (hMK 0 (mem_univ 0)))
      have hlo : Real.log (S s) ≤ Real.log (S s + ε n) :=
        Real.log_le_log hs (by linarith [hε_pos n])
      have hhi : Real.log (S s + ε n) ≤ S s + 1 :=
        (Real.log_le_sub_one_of_pos (by linarith [hε_pos n])).trans (by linarith [hε_le1 n])
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log (S s)), abs_nonneg (Real.log (S s))],
        by linarith [abs_nonneg (Real.log (S s))]⟩
    · filter_upwards [hPW.2.1] with s hs
      have hlim_add : Tendsto (fun n : ℕ ↦ S s + ε n) atTop (𝓝 (S s)) := by
        simpa [ε, one_div] using tendsto_const_nhds.add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_const_nhds.mul ((Real.continuousAt_log hs.ne').tendsto.comp hlim_add)
  exact ge_of_tendsto
    (Real.continuous_exp.continuousAt.tendsto.comp (hdct.const_mul (1 / 2 : ℝ)))
    (Eventually.of_forall hstep)

private lemma eq_of_eqOn_diskFunction {x y : TauCeti.HardySpace}
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  rw [TauCeti.HardySpace.diskFunction_sub _ _ (mem_ball_zero_iff.mp hz), h z hz, sub_self,
    Pi.zero_apply]

private lemma exists_lp_top_of_ae_le_one {q : UnitAddCircle → ℂ}
    (hq_meas : AEStronglyMeasurable q μT) (hq_le : ∀ᵐ t ∂μT, ‖q t‖ ≤ 1) :
    ∃ φ : LinfT, ((φ : UnitAddCircle → ℂ) =ᵐ[μT] q) ∧ ‖φ‖ ≤ 1 := by
  have hMem : MemLp q ∞ μT := memLp_top_of_bound hq_meas 1 hq_le
  refine ⟨hMem.toLp q, hMem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, eLpNorm_exponent_top hq_meas]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound hq_le)

/-- **Outerness of the Szegő Spectral Factor** (Section 1.2, Eqs. (13)–(14)):
for every $S$ satisfying the Paley–Wiener condition (Eq. (2)),
$\mathcal{O}_S = \mathtt{szegoOuter}\ S\ hPW$ is an outer function in $\mathcal{H}^2$
(`TauCeti.IsOuterHardy`). -/
theorem isOuterHardy_szegoOuter {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S) :
    TauCeti.IsOuterHardy (szegoOuter S hPW) := by
  obtain ⟨b, s, g, hb, hs, hg_outer, hfac⟩ :=
    TauCeti.exists_canonical_factorization (szegoOuter_ne_zero hPW)
  let θ : LinfT := b * s
  have hθ_in : TauCeti.IsInnerMultiplier θ := hb.isInnerMultiplier.mul hs.isInnerMultiplier
  have hH_θg : szegoOuter S hPW = TauCeti.toeplitz θ g := by
    dsimp only [θ]
    rw [hfac, ← ContinuousLinearMap.comp_apply,
      TauCeti.toeplitz_comp_of_analytic b s
        ((TauCeti.mem_hardyMultiplierAlgebra_iff s).mp
          hs.isInnerMultiplier.mem_hardyMultiplierAlgebra)]
  have hg_norm_sq : ∀ᵐ t ∂μT, ‖((g : L2T) t)‖ ^ 2 ≤ S t := by
    have hcoe : (((szegoOuter S hPW : L2T) : UnitAddCircle → ℂ)) =ᵐ[μT]
        fun t ↦ (θ : UnitAddCircle → ℂ) t * ((g : L2T) t) := by
      rw [hH_θg, TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
        hθ_in.mem_hardyMultiplierAlgebra g]
      exact (Lp.multiplicationOperator_ae θ (g : L2T)).mono fun t ht ↦
        ht.trans (smul_eq_mul _ _)
    filter_upwards [ae_norm_sq_szegoOuter hPW, hcoe, hθ_in.ae_norm_eq_one] with t hHt hct h1t
    have hEq : ‖((szegoOuter S hPW : L2T) t)‖ = ‖((g : L2T) t)‖ := by
      rw [hct, norm_mul, h1t, one_mul]
    rw [← hEq, hHt]
  have hg0_le : ‖g.diskFunction 0‖ ≤ ‖(szegoOuter S hPW).diskFunction 0‖ :=
    norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le hPW hg_norm_sq (mem_ball_self zero_lt_one)
  have hH0_eq : (szegoOuter S hPW).diskFunction 0 =
      (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0 * g.diskFunction 0 := by
    rw [hH_θg]
    exact TauCeti.diskFunction_toeplitz_apply hθ_in.mem_hardyMultiplierAlgebra g (by simp)
  have hg0_pos : 0 < ‖g.diskFunction 0‖ :=
    norm_pos_iff.mpr (hg_outer.diskFunction_ne_zero (mem_ball_self zero_lt_one))
  have hθ0_ge1 : 1 ≤ ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0‖ := by
    have h1 : ‖g.diskFunction 0‖ ≤
        ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0‖ * ‖g.diskFunction 0‖ := by
      simpa only [hH0_eq, norm_mul] using hg0_le
    exact (le_mul_iff_one_le_left hg0_pos).mp h1
  have hθ_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction w‖ ≤ 1 := fun w hw ↦
    (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le
      hθ_in.mem_hardyMultiplierAlgebra hw).trans hθ_in.norm_eq_one.le
  have hθ0_eq1 : ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0‖ = 1 :=
    le_antisymm (hθ_bd 0 (mem_ball_self zero_lt_one)) hθ0_ge1
  have hθ_const_on := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).differentiableOn_diskFunction
    (mem_ball_self zero_lt_one) fun w hw ↦ by
      change ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction w‖ ≤
        ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0‖
      rw [hθ0_eq1]; exact hθ_bd w hw
  let c0 : ℂ := (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).diskFunction 0
  have hc0_ne : c0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ0_eq1]; exact one_ne_zero)
  have hH_eq_smul : szegoOuter S hPW = c0 • g :=
    eq_of_eqOn_diskFunction fun w hw ↦ by
      rw [hH_θg, TauCeti.diskFunction_toeplitz_apply hθ_in.mem_hardyMultiplierAlgebra g
          (mem_ball_zero_iff.mp hw),
        hθ_const_on hw, Function.const_apply, TauCeti.HardySpace.diskFunction_smul]
  rw [hH_eq_smul]
  exact hg_outer.smul hc0_ne

private lemma exists_schur_multiplier_of_disk_and_ae_le
    {F G : TauCeti.HardySpace}
    (hG_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, G.diskFunction z ≠ 0)
    (hG_ae_ne : ∀ᵐ t ∂μT, ((G : L2T) t) ≠ 0)
    (hFG_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F.diskFunction z‖ ≤ ‖G.diskFunction z‖)
    (hFG_ae : ∀ᵐ t ∂μT, ‖((F : L2T) t)‖ ≤ ‖((G : L2T) t)‖) :
    ∃ φ : LinfT,
      φ ∈ TauCeti.hardyMultiplierAlgebra ∧
      ‖φ‖ ≤ 1 ∧
      TauCeti.toeplitz φ G = F ∧
      (∀ᵐ t ∂μT, (φ : UnitAddCircle → ℂ) t * ((G : L2T) t) = ((F : L2T) t)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z =
          F.diskFunction z / G.diskFunction z) ∧
      (HasRealTaylorCoeffs F → HasRealTaylorCoeffs G →
        HasRealTaylorCoeffs (TauCeti.toeplitz φ (TauCeti.hardyBasis 0))) := by
  have hq_diff : DifferentiableOn ℂ (fun z ↦ F.diskFunction z / G.diskFunction z)
      (Metric.ball (0 : ℂ) 1) :=
    F.differentiableOn_diskFunction.div G.differentiableOn_diskFunction hG_ne
  have hq_le1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖F.diskFunction z / G.diskFunction z‖ ≤ 1 :=
    fun z hz ↦ by
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hG_ne z hz))]
      exact hFG_disk z hz
  have hdiv_le1 : ∀ᵐ t ∂μT, ‖((F : L2T) t) / ((G : L2T) t)‖ ≤ 1 := by
    filter_upwards [hFG_ae] with t hFt
    rw [norm_div]
    by_cases h0 : ‖((G : L2T) t)‖ = 0
    · simp [h0]
    · exact (div_le_one (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr hFt
  obtain ⟨φ, hφ_ae, hφ_norm⟩ := exists_lp_top_of_ae_le_one
    ((Lp.memLp (F : L2T)).aestronglyMeasurable.div₀ (Lp.memLp (G : L2T)).aestronglyMeasurable)
    hdiv_le1
  have hspec := TauCeti.mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae
    (M := 1) hq_diff hq_le1
    radialSeq_pos radialSeq_lt_one tendsto_radialSeq (a := φ)
    (by filter_upwards [ae_tendsto_diskFunction F, ae_tendsto_diskFunction G, hG_ae_ne, hφ_ae]
          with t hFt hGt hGne hφt
        rw [hφt, Pi.div_apply]
        simpa only [div_eq_mul_inv] using hFt.mul (hGt.inv₀ hGne))
  have hφ_alg : φ ∈ TauCeti.hardyMultiplierAlgebra := hspec.1
  have hφ_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z =
        F.diskFunction z / G.diskFunction z := hspec.2
  have hTφG : TauCeti.toeplitz φ G = F :=
    eq_of_eqOn_diskFunction fun z hz ↦ by
      rw [TauCeti.diskFunction_toeplitz_apply hφ_alg G (mem_ball_zero_iff.mp hz), hφ_disk z hz,
        div_mul_cancel₀ _ (hG_ne z hz)]
  have hae_mul : ∀ᵐ t ∂μT, (φ : UnitAddCircle → ℂ) t * ((G : L2T) t) = ((F : L2T) t) := by
    filter_upwards [hφ_ae, hG_ae_ne] with t hφt hGt
    rw [hφt, Pi.div_apply, div_mul_cancel₀ _ hGt]
  refine ⟨φ, hφ_alg, hφ_norm, hTφG, hae_mul, hφ_disk, fun hF_real hG_real ↦ ?_⟩
  rw [hasRealTaylorCoeffs_iff_diskFunction_conj] at hF_real hG_real ⊢
  intro z hz
  have hzc : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using mem_ball_zero_iff.mp hz
  rw [hφ_disk (starRingEnd ℂ z) hzc, hφ_disk z hz, hF_real z hz, hG_real z hz, map_div₀]

/-- **Existence of a Schur Multiplier Ratio $\phi = F / G$** (Lemma 2.2,
Eqs. (25)–(30)):
If $S$ satisfies the Paley–Wiener condition (Eq. (2)), $G = \mathcal{O}_S$, and
$F \in \mathcal{H}^2$ satisfies $|F(e^{i\theta})|^2 \le S(e^{i\theta})$ a.e. on $\mathbb{T}$,
then there exists a Schur multiplier $\phi \in \mathcal{H}^\infty(\mathbb{T})$
(`TauCeti.hardyMultiplierAlgebra`) such that:
1. $\|\phi\|_\infty \le 1$,
2. $T_\phi G = F$ in $\mathcal{H}^2$ and $\phi(e^{i\theta}) G(e^{i\theta}) = F(e^{i\theta})$ a.e.
   on $\mathbb{T}$,
3. $(T_\phi e_0)(z) = F(z) / G(z)$ for all $z \in \mathbb{D}$,
4. If $F$ and $G$ have real Taylor coefficients, then $T_\phi e_0$ has real Taylor coefficients. -/
theorem exists_schur_multiplier_of_ae_norm_sq_le
    {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {F : TauCeti.HardySpace} (hF : ∀ᵐ t ∂μT, ‖((F : L2T) t)‖ ^ 2 ≤ S t) :
    ∃ φ : LinfT,
      φ ∈ TauCeti.hardyMultiplierAlgebra ∧
      ‖φ‖ ≤ 1 ∧
      TauCeti.toeplitz φ (szegoOuter S hPW) = F ∧
      (∀ᵐ t ∂μT, (φ : UnitAddCircle → ℂ) t * ((szegoOuter S hPW : L2T) t) = ((F : L2T) t)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction z =
          F.diskFunction z / (szegoOuter S hPW).diskFunction z) ∧
      (HasRealTaylorCoeffs F → HasRealTaylorCoeffs (szegoOuter S hPW) →
        HasRealTaylorCoeffs (TauCeti.toeplitz φ (TauCeti.hardyBasis 0))) :=
  exists_schur_multiplier_of_disk_and_ae_le
    (fun _ hz ↦ diskFunction_szegoOuter_ne_zero hPW hz)
    (by filter_upwards [ae_norm_sq_szegoOuter hPW, hPW.2.1] with t hGt hSt h0
        rw [h0, norm_zero, sq, zero_mul] at hGt; linarith)
    (fun _ hz ↦ norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le hPW hF hz)
    (by filter_upwards [hF, ae_norm_sq_szegoOuter hPW] with t hFt hGt
        exact (abs_le_of_sq_le_sq' (hFt.trans_eq hGt.symm) (norm_nonneg _)).2)

/-- **Uniqueness of the Normalized Outer Spectral Factor** (Section 1.2, lines 155–160, &
Lemma 2.2(1)):
if $G \in \mathcal{H}^2$ is an outer function (`TauCeti.IsOuterHardy G`) with
$|G(e^{i\theta})|^2 = S(e^{i\theta})$ a.e. on $\mathbb{T}$ and $G(0) \in (0, \infty)$, then
$G = \mathcal{O}_S = \mathtt{szegoOuter}\ S\ hPW$. -/
theorem szegoOuter_unique {S : UnitAddCircle → ℝ} (hPW : SatisfiesPaleyWiener S)
    {G : TauCeti.HardySpace} (hG_outer : TauCeti.IsOuterHardy G)
    (hG_sq : ∀ᵐ t ∂μT, ‖((G : L2T) t)‖ ^ 2 = S t)
    (hG0_re : 0 < (G.diskFunction 0).re) (hG0_im : (G.diskFunction 0).im = 0) :
    G = szegoOuter S hPW := by
  obtain ⟨φ, hφ_alg, hφ_norm, hTφH, hφ_mul, hφ_disk, _⟩ :=
    exists_schur_multiplier_of_ae_norm_sq_le hPW (F := G) (hG_sq.mono fun _ ht ↦ ht.le)
  have hH_le_G : ‖(szegoOuter S hPW).diskFunction 0‖ ≤ ‖G.diskFunction 0‖ := by
    have hφ_inner : TauCeti.IsInnerMultiplier φ := by
      refine TauCeti.isInnerMultiplier_iff.mpr ⟨hφ_alg, ?_⟩
      filter_upwards [hφ_mul, hG_sq, ae_norm_sq_szegoOuter hPW, hPW.2.1] with t hct hGt hHt hSt
      have hsq : ‖(φ : UnitAddCircle → ℂ) t‖ ^ 2 * S t = 1 ^ 2 * S t := by
        calc ‖(φ : UnitAddCircle → ℂ) t‖ ^ 2 * S t
            = ‖(φ : UnitAddCircle → ℂ) t‖ ^ 2 * ‖((szegoOuter S hPW : L2T) t)‖ ^ 2 := by
                rw [hHt]
          _ = ‖(φ : UnitAddCircle → ℂ) t * ((szegoOuter S hPW : L2T) t)‖ ^ 2 := by
                rw [← mul_pow, norm_mul]
          _ = 1 ^ 2 * S t := by rw [hct, hGt, one_pow, one_mul]
      have hsq1 : ‖(φ : UnitAddCircle → ℂ) t‖ ^ 2 = 1 ^ 2 := mul_right_cancel₀ hSt.ne' hsq
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq1
    have hrange : (⊤ : Submodule ℂ TauCeti.HardySpace) ≤
        (⊤ : Submodule ℂ TauCeti.HardySpace).map (TauCeti.toeplitz φ).toLinearMap := by
      conv_lhs => rw [← (TauCeti.isOuterHardy_iff.mp hG_outer).2]
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        ((TauCeti.isometry_toeplitz_of_isInnerMultiplier hφ_inner).isClosedEmbedding.isClosedMap _
          isClosed_univ)
      rintro _ ⟨n, rfl⟩
      refine ⟨(TauCeti.hardyShift ^ n) (szegoOuter S hPW), Submodule.mem_top, ?_⟩
      change TauCeti.toeplitz φ ((TauCeti.hardyShift ^ n) (szegoOuter S hPW)) =
        (TauCeti.hardyShift ^ n) G
      have hcomm : (TauCeti.toeplitz φ).comp
          (TauCeti.toeplitz (fourierLp (T := 1) ∞ (n : ℤ))) =
          (TauCeti.toeplitz (fourierLp (T := 1) ∞ (n : ℤ))).comp (TauCeti.toeplitz φ) := by
        rw [TauCeti.toeplitz_comp_of_analytic φ _
          ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp
            ((TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff n).mpr (Int.natCast_nonneg n))),
          mul_comm,
          ← TauCeti.toeplitz_comp_of_analytic _ φ
            ((TauCeti.mem_hardyMultiplierAlgebra_iff φ).mp hφ_alg)]
      simpa only [← hTφH, TauCeti.hardyShift_pow, ← ContinuousLinearMap.comp_apply] using
        congrFun (congrArg DFunLike.coe hcomm) (szegoOuter S hPW)
    obtain ⟨y, _, hy⟩ := hrange (Submodule.mem_top : szegoOuter S hPW ∈ ⊤)
    change TauCeti.toeplitz φ y = szegoOuter S hPW at hy
    have hy_norm : ∀ᵐ t ∂μT, ‖((y : L2T) t)‖ ^ 2 ≤ S t := by
      have hcoe : (((TauCeti.toeplitz φ y : TauCeti.HardySpace) : L2T) : UnitAddCircle → ℂ) =ᵐ[μT]
          fun t ↦ (φ : UnitAddCircle → ℂ) t * ((y : L2T) t) := by
        rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hφ_alg y]
        exact (Lp.multiplicationOperator_ae φ (y : L2T)).mono fun t ht ↦
          ht.trans (smul_eq_mul _ _)
      rw [hy] at hcoe
      filter_upwards [hcoe, hφ_inner.ae_norm_eq_one, ae_norm_sq_szegoOuter hPW] with t hct h1t hHt
      have hEq : ‖((szegoOuter S hPW : L2T) t)‖ = ‖((y : L2T) t)‖ := by
        rw [hct, norm_mul, h1t, one_mul]
      rw [← hEq, hHt]
    have hy0_le : ‖y.diskFunction 0‖ ≤ ‖(szegoOuter S hPW).diskFunction 0‖ :=
      norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le hPW hy_norm (mem_ball_self zero_lt_one)
    have hH0_y : (szegoOuter S hPW).diskFunction 0 =
        (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0 * y.diskFunction 0 := by
      rw [← hy]
      exact TauCeti.diskFunction_toeplitz_apply hφ_alg y (by simp)
    have hy0_pos : 0 < ‖y.diskFunction 0‖ := by
      by_contra hnot
      have hy0 : y.diskFunction 0 = 0 :=
        norm_eq_zero.mp (le_antisymm (not_lt.mp hnot) (norm_nonneg _))
      rw [hy0, mul_zero] at hH0_y
      exact diskFunction_szegoOuter_ne_zero hPW (mem_ball_self zero_lt_one) hH0_y
    have hφ0_ge1 : 1 ≤ ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖ := by
      have h1 : ‖y.diskFunction 0‖ ≤
          ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖ * ‖y.diskFunction 0‖ := by
        simpa only [hH0_y, norm_mul] using hy0_le
      exact (le_mul_iff_one_le_left hy0_pos).mp h1
    rw [hφ_disk 0 (mem_ball_self zero_lt_one), norm_div,
      one_le_div (norm_pos_iff.mpr
        (diskFunction_szegoOuter_ne_zero hPW (mem_ball_self zero_lt_one)))]
      at hφ0_ge1
    exact hφ0_ge1
  have hG0_eq_re : G.diskFunction 0 = ((G.diskFunction 0).re : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (G.diskFunction 0)]
    rw [hG0_im, Complex.ofReal_zero, zero_mul, add_zero]
  have hG0_norm : ‖G.diskFunction 0‖ = (G.diskFunction 0).re := by
    conv_lhs => rw [hG0_eq_re]
    exact Complex.norm_of_nonneg hG0_re.le
  have hH0_norm : ‖(szegoOuter S hPW).diskFunction 0‖ = ((szegoOuter S hPW).diskFunction 0).re := by
    rw [norm_diskFunction_szegoOuter_zero, re_diskFunction_szegoOuter_zero]
  have hG_le_H : ‖G.diskFunction 0‖ ≤ ‖(szegoOuter S hPW).diskFunction 0‖ :=
    norm_diskFunction_le_szegoOuter_of_ae_norm_sq_le hPW
      (hG_sq.mono fun _ ht ↦ ht.le) (mem_ball_self zero_lt_one)
  have hGH0_eq : G.diskFunction 0 = (szegoOuter S hPW).diskFunction 0 := by
    have hre_eq : (G.diskFunction 0).re = ((szegoOuter S hPW).diskFunction 0).re := by
      linarith
    rw [hG0_eq_re, hre_eq, re_diskFunction_szegoOuter_zero hPW, diskFunction_szegoOuter_zero hPW]
  have hφ0_eq1 : (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0 = 1 := by
    rw [hφ_disk 0 (mem_ball_self zero_lt_one), hGH0_eq,
      div_self (diskFunction_szegoOuter_ne_zero hPW (mem_ball_self zero_lt_one))]
  have hφ_bd : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction w‖ ≤ 1 := fun w hw ↦
    (TauCeti.norm_diskFunction_toeplitz_hardyBasis_zero_le hφ_alg hw).trans hφ_norm
  have hφ_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).differentiableOn_diskFunction
    (mem_ball_self zero_lt_one) fun w hw ↦ by
      change ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction w‖ ≤
        ‖(TauCeti.toeplitz φ (TauCeti.hardyBasis 0)).diskFunction 0‖
      rw [hφ0_eq1, norm_one]; exact hφ_bd w hw
  exact eq_of_eqOn_diskFunction fun w hw ↦ by
    rw [← hTφH, TauCeti.diskFunction_toeplitz_apply hφ_alg (szegoOuter S hPW)
        (mem_ball_zero_iff.mp hw),
      hφ_const hw, Function.const_apply, hφ0_eq1, one_mul]

end Papers.arxiv_2609_15977

end
