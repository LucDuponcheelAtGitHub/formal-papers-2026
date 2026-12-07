module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asadollah Aghajani, Juha Kinnunen, "New
   inequalities related to sums of $L^p$ functions in connection with Carbery's problems",
   arXiv:2601.21594 (2026-01-29), https://arxiv.org/abs/2601.21594. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2601_21594.Defs

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2601_21594.ReverseLp

/-!
# Lemma 2.1, Reverse Minkowski Corollaries, and Parametric $L^p$ Derivative

This module formalizes Lemma 2.1, Remark 2.2, and the parametric integral derivative
`d/dt ∫ (f + t g)^p = p ∫ g (f + t g)^{p-1}` (`t > 0`, `1 < p`) used in the proof of
Theorem 1.1 in Aghajani and Kinnunen (`arXiv:2601.21594`, Section 2).

## Main declarations

* `Papers.arxiv_2601_21594.norm_mul_le_norm_sub_norm_of_one_lt`: Lemma 2.1
  for `1 < p`.
* `Papers.arxiv_2601_21594.norm_sub_norm_le_norm_mul_of_lt_one`: Lemma 2.1
  for `0 < p < 1` (finite-integral `lpNorm` form).
* `Papers.arxiv_2601_21594.norm_sub_norm_le_eLpNorm_mul_of_lt_one`: Lemma 2.1
  for `0 < p < 1` in extended-valued `eLpNorm` form without `Integrable` hypotheses.
* `Papers.arxiv_2601_21594.reverse_minkowski_of_one_lt`: Remark 2.2 for `1 < p`.
* `Papers.arxiv_2601_21594.reverse_minkowski_of_lt_one`: Remark 2.2 for `0 < p < 1`
  (finite-integral `lpNorm` form).
* `Papers.arxiv_2601_21594.reverse_minkowski_eLpNorm_of_lt_one`: Remark 2.2 for `0 < p < 1`
  in extended-valued `eLpNorm` form without `Integrable` hypotheses.
* `Papers.arxiv_2601_21594.continuousOn_integral_add_mul_rpow`: continuity of
  `t ↦ ∫ x, (f x + t * g x) ^ p ∂μ` on `[0, ∞)` for `1 < p`.
* `Papers.arxiv_2601_21594.hasDerivAt_integral_add_mul_rpow`: differentiability of
  `t ↦ ∫ x, (f x + t * g x) ^ p ∂μ` on `(0, ∞)` with derivative
  `p * ∫ x, g x * (f x + t * g x) ^ (p - 1) ∂μ`.

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Lemma 2.1 (lines 326--348): `norm_mul_le_norm_sub_norm_of_one_lt`,
    `norm_sub_norm_le_norm_mul_of_lt_one`, `norm_sub_norm_le_eLpNorm_mul_of_lt_one`.
  * Remark 2.2 (lines 350--359): `reverse_minkowski_of_one_lt`, `reverse_minkowski_of_lt_one`,
    `reverse_minkowski_eLpNorm_of_lt_one`.
  * Differentiation under the integral sign (lines 364--365, 396--398):
    `continuousOn_integral_add_mul_rpow`, `hasDerivAt_integral_add_mul_rpow`.

## Formalization Notes

* In `pams.tex` line 352 (Remark 2.2), the conjugate exponent is printed as `$q = \frac{q}{q-1}$`,
  a typographical misprint for $q = \frac{p}{p-1}$.
* In `pams.tex` lines 333 and 358 (`0 < p < 1`), the paper treats $L^1$ and $L^q$ ($q < 0$) norms
  as extended-valued in $[0, \infty]$. The extended-valued declarations
  `norm_sub_norm_le_eLpNorm_mul_of_lt_one` and `reverse_minkowski_eLpNorm_of_lt_one` formalize
  these inequalities directly via `eLpNorm` / `lintegral` with no extra `Integrable` hypotheses,
  while `norm_sub_norm_le_norm_mul_of_lt_one` and `reverse_minkowski_of_lt_one` provide the
  real-valued `lpNorm` specialization in the finite-integral regime.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

section LemmaAndRemark

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma memLp_of_nonneg_integrable_rpow {p : ℝ} (hp : 0 < p) {h : α → ℝ}
    (hh_meas : AEStronglyMeasurable h μ) (hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x)
    (hh_int : Integrable (fun x ↦ h x ^ p) μ) :
    MemLp h (ENNReal.ofReal p) μ := by
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [← integrable_norm_rpow_iff hh_meas hP0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  refine hh_int.congr (hh_nn.mono fun x hx ↦ ?_)
  dsimp only; rw [Real.norm_of_nonneg hx]

private lemma lpNorm_rpow_sub_one_eq_rpow {p : ℝ} (hp : 1 < p) {g : α → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm (fun x ↦ g x ^ (p - 1)) (ENNReal.ofReal (conjExpReal p)) μ =
      lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp
  have hq_ne : conjExpReal p ≠ 0 := hq0.ne'
  have hg'_mem : MemLp (fun x ↦ g x ^ (p - 1)) (ENNReal.ofReal (conjExpReal p)) μ := by
    rw [conjExpReal_def]
    exact memLp_rpow_sub_one hp hg hg_nn
  have hg'_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ (p - 1) := hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hpow_eq : (fun x ↦ (g x ^ (p - 1)) ^ conjExpReal p) =ᵐ[μ] fun x ↦ g x ^ p := by
    filter_upwards [hg_nn] with x hgx
    rw [← Real.rpow_mul hgx, conjExpReal_def, mul_div_cancel₀ _ hp1.ne']
  have h1 := lpNorm_rpow_eq_integral_of_nonneg hq0 hg'_nn hg'_mem
  have h2 := lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg
  rw [integral_congr_ae hpow_eq, ← h2] at h1
  calc
    lpNorm (fun x ↦ g x ^ (p - 1)) (ENNReal.ofReal (conjExpReal p)) μ
        = (lpNorm (fun x ↦ g x ^ (p - 1)) (ENNReal.ofReal (conjExpReal p)) μ ^
            conjExpReal p) ^ (1 / conjExpReal p) := by
          rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hq_ne, Real.rpow_one]
    _ = (lpNorm g (ENNReal.ofReal p) μ ^ p) ^ (1 / conjExpReal p) := by rw [h1]
    _ = lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
          rw [← Real.rpow_mul lpNorm_nonneg, conjExpReal_def, one_div_div,
            mul_div_cancel₀ _ hp0.ne']

/-- **Lemma 2.1 (`1 < p`).** For `1 < p`, `q = p / (p - 1)`, and nonnegative `f ∈ L^p(μ)`,
`g ∈ L^q(μ)`,
`‖f * g‖_1 ≤ ‖g‖_q * (‖f + g^{1/(p-1)}‖_p - ‖g^{1/(p-1)}‖_p) ≤ ‖g‖_q * ‖f‖_p`. -/
theorem norm_mul_le_norm_sub_norm_of_one_lt {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal (conjExpReal p)) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm (fun x ↦ f x * g x) 1 μ ≤
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
          (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ∧
      lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
          (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ≤
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ * lpNorm f (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq : 1 < conjExpReal p := conjExpReal_gt_one hp
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp
  have hqq_p : conjExpReal (conjExpReal p) = p := conjExpReal_conjExpReal hp
  have hq_sub : 1 / (p - 1) = conjExpReal p - 1 := conjExpReal_sub_one hp.ne'
  let v : α → ℝ := fun x ↦ g x ^ (1 / (p - 1))
  have hv_mem : MemLp v (ENNReal.ofReal p) μ := by
    have h1 := memLp_rpow_sub_one hq hg hg_nn
    simp only [← conjExpReal_def, hqq_p] at h1
    refine h1.ae_eq (hg_nn.mono fun x _ ↦ ?_)
    dsimp only [v]; rw [hq_sub]
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x := hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
  have hfv_mem : MemLp (f + v) (ENNReal.ofReal p) μ := hf.add hv_mem
  have hfv_nn : ∀ᵐ x ∂μ, 0 ≤ (f + v) x := by
    filter_upwards [hf_nn, hv_nn] with x hfx hvx
    exact add_nonneg hfx hvx
  have hhold := lpNorm_one_mul_rpow_sub_one_le hp hfv_nn hv_nn hfv_mem hv_mem
  have hv_pow_g : ∀ᵐ x ∂μ, v x ^ (p - 1) = g x := by
    filter_upwards [hg_nn] with x hgx
    dsimp only [v]
    rw [← Real.rpow_mul hgx, one_div_mul_cancel hp1.ne', Real.rpow_one]
  have hvp_eq_gq : ∀ᵐ x ∂μ, v x ^ p = g x ^ conjExpReal p := by
    filter_upwards [hg_nn] with x hgx
    dsimp only [v]
    rw [← Real.rpow_mul hgx, one_div_mul_eq_div, conjExpReal_def]
  have hv_norm_rpow : lpNorm v (ENNReal.ofReal p) μ ^ (p - 1) =
      lpNorm g (ENNReal.ofReal (conjExpReal p)) μ := by
    have hv_p := lpNorm_rpow_eq_integral_of_nonneg hp0 hv_nn hv_mem
    have hg_q := lpNorm_rpow_eq_integral_of_nonneg hq0 hg_nn hg
    have hv_p_eq : lpNorm v (ENNReal.ofReal p) μ ^ p =
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ ^ conjExpReal p := by
      rw [hv_p, hg_q, integral_congr_ae hvp_eq_gq]
    calc
      lpNorm v (ENNReal.ofReal p) μ ^ (p - 1)
          = (lpNorm v (ENNReal.ofReal p) μ ^ p) ^ ((p - 1) / p) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_div_cancel₀ _ hp0.ne']
      _ = (lpNorm g (ENNReal.ofReal (conjExpReal p)) μ ^ conjExpReal p) ^ ((p - 1) / p) := by
            rw [hv_p_eq]
      _ = lpNorm g (ENNReal.ofReal (conjExpReal p)) μ := by
            rw [← Real.rpow_mul lpNorm_nonneg, conjExpReal_def]
            have h1 : p / (p - 1) * ((p - 1) / p) = 1 := by field_simp [hp0.ne', hp1.ne']
            rw [h1, Real.rpow_one]
  have hfg_int : Integrable (fun x ↦ f x * g x) μ := by
    have h1 := integrable_mul_rpow_sub_one hp hf hv_mem hv_nn
    exact h1.congr (hv_pow_g.mono fun x hx ↦ by dsimp only; rw [hx])
  have hgq_int : Integrable (fun x ↦ g x ^ conjExpReal p) μ := by
    have h1 := hv_mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr ?_
    filter_upwards [hv_nn, hvp_eq_gq] with x hvx hpq
    rw [Real.norm_of_nonneg hvx, hpq]
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    exact mul_nonneg hfx hgx
  have hfg_norm : lpNorm (fun x ↦ f x * g x) 1 μ = ∫ x, f x * g x ∂μ := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hmem1 : MemLp (fun x ↦ f x * g x) (ENNReal.ofReal 1) μ := by
      rw [← h1]; exact memLp_one_iff_integrable.2 hfg_int
    rw [h1, ← Real.rpow_one (lpNorm _ _ μ),
      lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg_nn hmem1]
    simp
  have hlhs_eq : ∫ x, (f + v) x * v x ^ (p - 1) ∂μ =
      lpNorm (fun x ↦ f x * g x) 1 μ +
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ * lpNorm v (ENNReal.ofReal p) μ := by
    have hae : (fun x ↦ (f + v) x * v x ^ (p - 1)) =ᵐ[μ]
        fun x ↦ f x * g x + g x ^ conjExpReal p := by
      filter_upwards [hv_nn, hv_pow_g, hvp_eq_gq] with x hvx h1 h2
      calc
        (f + v) x * v x ^ (p - 1)
            = f x * v x ^ (p - 1) + v x * v x ^ (p - 1) := add_mul _ _ _
        _ = f x * v x ^ (p - 1) + v x ^ ((1 : ℝ) + (p - 1)) := by
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (v x)]
            rw [← Real.rpow_add' hvx (by linarith : (1 : ℝ) + (p - 1) ≠ 0)]
        _ = f x * g x + g x ^ conjExpReal p := by
            rw [h1, show (1 : ℝ) + (p - 1) = p by ring, h2]
    have hgq_prod : ∫ x, g x ^ conjExpReal p ∂μ =
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ * lpNorm v (ENNReal.ofReal p) μ := by
      calc
        ∫ x, g x ^ conjExpReal p ∂μ
            = lpNorm g (ENNReal.ofReal (conjExpReal p)) μ ^ conjExpReal p :=
              (lpNorm_rpow_eq_integral_of_nonneg hq0 hg_nn hg).symm
        _ = lpNorm g (ENNReal.ofReal (conjExpReal p)) μ ^ ((1 : ℝ) + (conjExpReal p - 1)) := by
              rw [show (1 : ℝ) + (conjExpReal p - 1) = conjExpReal p by ring]
        _ = lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
              lpNorm g (ENNReal.ofReal (conjExpReal p)) μ ^ (conjExpReal p - 1) := by
              rw [Real.rpow_add' lpNorm_nonneg (by linarith : (1 : ℝ) + (conjExpReal p - 1) ≠ 0),
                Real.rpow_one]
        _ = lpNorm g (ENNReal.ofReal (conjExpReal p)) μ * lpNorm v (ENNReal.ofReal p) μ := by
              rw [← hq_sub, ← hv_norm_rpow, ← Real.rpow_mul lpNorm_nonneg,
                mul_one_div_cancel hp1.ne', Real.rpow_one]
    rw [integral_congr_ae hae, integral_add hfg_int hgq_int, hfg_norm, hgq_prod]
  refine ⟨?_, ?_⟩
  · rw [hlhs_eq, hv_norm_rpow] at hhold
    change lpNorm (fun x ↦ f x * g x) 1 μ +
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ ≤
      lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ *
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ at hhold
    linarith [hhold, show lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
        (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) =
      lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ *
          lpNorm g (ENNReal.ofReal (conjExpReal p)) μ -
        lpNorm g (ENNReal.ofReal (conjExpReal p)) μ *
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ by ring]
  · refine mul_le_mul_of_nonneg_left ?_ lpNorm_nonneg
    have hmink := lpNorm_add_le hf (g := v) (ENNReal.one_le_ofReal.2 hp.le)
    change lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ ≤
      lpNorm f (ENNReal.ofReal p) μ +
        lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ at hmink
    linarith [hmink]

/-- **Lemma 2.1 (`0 < p < 1`).** For `0 < p < 1`, `q = p / (p - 1) < 0`, nonnegative
`f ∈ L^p(μ)`, and strictly positive `g` a.e. with `g^q ∈ L^1(μ)` and `f * g ∈ L^1(μ)`,
`(∫ g^q)^{1/q} * ‖f‖_p ≤ (∫ g^q)^{1/q} * (‖f + g^{1/(p-1)}‖_p - ‖g^{1/(p-1)}‖_p) ≤ ‖f * g‖_1`. -/
theorem norm_sub_norm_le_norm_mul_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hgq_int : Integrable (fun x ↦ g x ^ conjExpReal p) μ)
    (hfg_int : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) * lpNorm f (ENNReal.ofReal p) μ ≤
        (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) *
          (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ∧
      (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) *
          (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ≤
        lpNorm (fun x ↦ f x * g x) 1 μ := by
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hq_neg : conjExpReal p < 0 := by
    rw [conjExpReal_def]
    exact div_neg_of_pos_of_neg hp0 (by linarith)
  have hq_ne : conjExpReal p ≠ 0 := hq_neg.ne
  let v : α → ℝ := fun x ↦ g x ^ (1 / (p - 1))
  have hv_pos : ∀ᵐ x ∂μ, 0 < v x := hg_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x := hv_pos.mono fun _ hx ↦ hx.le
  have hvp_eq_gq : (fun x ↦ v x ^ p) =ᵐ[μ] fun x ↦ g x ^ conjExpReal p := by
    filter_upwards [hg_pos] with x hgx
    dsimp only [v]
    rw [← Real.rpow_mul hgx.le, one_div_mul_eq_div, conjExpReal_def]
  have hv_mem : MemLp v (ENNReal.ofReal p) μ :=
    memLp_of_nonneg_integrable_rpow hp0 (hg_meas.aemeasurable.pow_const _).aestronglyMeasurable
      hv_nn (hgq_int.congr hvp_eq_gq.symm)
  have hfv_mem : MemLp (f + v) (ENNReal.ofReal p) μ := hf.add hv_mem
  have hfv_nn : ∀ᵐ x ∂μ, 0 ≤ (f + v) x := by
    filter_upwards [hf_nn, hv_nn] with x hfx hvx
    exact add_nonneg hfx hvx
  have hv_pow_g : ∀ᵐ x ∂μ, v x ^ (p - 1) = g x := by
    filter_upwards [hg_pos] with x hgx
    dsimp only [v]
    rw [← Real.rpow_mul hgx.le, one_div_mul_cancel hp1_ne, Real.rpow_one]
  have hrhs_int : Integrable (fun x ↦ (f + v) x * v x ^ (p - 1)) μ := by
    refine (hfg_int.add hgq_int).congr (EventuallyEq.symm ?_)
    filter_upwards [hv_pos, hv_pow_g, hvp_eq_gq] with x hvx h1 h2
    calc
      (f + v) x * v x ^ (p - 1)
          = f x * v x ^ (p - 1) + v x * v x ^ (p - 1) := add_mul _ _ _
      _ = f x * v x ^ (p - 1) + v x ^ ((1 : ℝ) + (p - 1)) := by
          conv_lhs => rhs; lhs; rw [← Real.rpow_one (v x)]
          rw [← Real.rpow_add hvx]
      _ = f x * g x + g x ^ conjExpReal p := by
          rw [h1, show (1 : ℝ) + (p - 1) = p by ring, h2]
  have huq_eq : (fun x ↦ (v x ^ (p - 1)) ^ conjExpReal p) =ᵐ[μ] fun x ↦ g x ^ conjExpReal p :=
    hv_pow_g.mono fun x hx ↦ by dsimp only; rw [hx]
  have hrev := integral_rpow_mul_integral_rpow_le_integral_mul hp0 hp1 rfl
    hfv_mem.aestronglyMeasurable (hv_mem.aemeasurable.pow_const _).aestronglyMeasurable
    hfv_nn (hv_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _) hrhs_int (hgq_int.congr huq_eq.symm)
  rw [← conjExpReal_def, integral_congr_ae huq_eq,
    ← lpNorm_rpow_eq_integral_of_nonneg hp0 hfv_nn hfv_mem,
    ← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrev
  let I : ℝ := ∫ x, g x ^ conjExpReal p ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae (hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _)
  have hv_norm_eq : lpNorm v (ENNReal.ofReal p) μ = I ^ (1 / p) := by
    calc
      lpNorm v (ENNReal.ofReal p) μ
          = (lpNorm v (ENNReal.ofReal p) μ ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul lpNorm_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
      _ = I ^ (1 / p) := by
            rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hv_nn hv_mem, integral_congr_ae hvp_eq_gq]
  have hI_prod : I ^ (1 / conjExpReal p) * lpNorm v (ENNReal.ofReal p) μ = I := by
    rw [hv_norm_eq]
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · rw [← hI0, Real.zero_rpow (one_div_ne_zero hq_ne), zero_mul]
    · rw [← Real.rpow_add hI_pos, one_div_add_one_div hq_ne hp0.ne']
      have hsum : conjExpReal p + p = conjExpReal p * p := by
        rw [conjExpReal_def]
        field_simp [hp1_ne]
        ring
      rw [hsum, div_self (mul_ne_zero hq_ne hp0.ne'), Real.rpow_one]
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x := by
    filter_upwards [hf_nn, hg_pos] with x hfx hgx
    exact mul_nonneg hfx hgx.le
  have hfg_norm : lpNorm (fun x ↦ f x * g x) 1 μ = ∫ x, f x * g x ∂μ := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hmem1 : MemLp (fun x ↦ f x * g x) (ENNReal.ofReal 1) μ := by
      rw [← h1]; exact memLp_one_iff_integrable.2 hfg_int
    rw [h1, ← Real.rpow_one (lpNorm _ _ μ),
      lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg_nn hmem1]
    simp
  have hrhs_eq : ∫ x, (f + v) x * v x ^ (p - 1) ∂μ =
      lpNorm (fun x ↦ f x * g x) 1 μ + I ^ (1 / conjExpReal p) * lpNorm v (ENNReal.ofReal p) μ := by
    have hae : (fun x ↦ (f + v) x * v x ^ (p - 1)) =ᵐ[μ]
        fun x ↦ f x * g x + g x ^ conjExpReal p := by
      filter_upwards [hv_pos, hv_pow_g, hvp_eq_gq] with x hvx h1 h2
      calc
        (f + v) x * v x ^ (p - 1)
            = f x * v x ^ (p - 1) + v x * v x ^ (p - 1) := add_mul _ _ _
        _ = f x * v x ^ (p - 1) + v x ^ ((1 : ℝ) + (p - 1)) := by
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (v x)]
            rw [← Real.rpow_add hvx]
        _ = f x * g x + g x ^ conjExpReal p := by
            rw [h1, show (1 : ℝ) + (p - 1) = p by ring, h2]
    rw [integral_congr_ae hae, integral_add hfg_int hgq_int, hfg_norm, hI_prod]
  refine ⟨?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hI_nn _)
    have hrev_m := lpNorm_add_lpNorm_le_lpNorm_add hp0 hp1 hf hv_mem hf_nn hv_nn
    change lpNorm f (ENNReal.ofReal p) μ +
        lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ ≤
      lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ at hrev_m
    linarith [hrev_m]
  · rw [hrhs_eq] at hrev
    change lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ *
        (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) ≤
      lpNorm (fun x ↦ f x * g x) 1 μ +
        (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) *
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ at hrev
    linarith [hrev, show (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) *
        (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) =
      lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ *
          (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) -
        (∫ x, g x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) *
          lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ by ring]

/-- **Lemma 2.1 (`0 < p < 1`, extended-valued `eLpNorm` form).** For `0 < p < 1`,
`q = p / (p - 1) < 0`, nonnegative `f ∈ L^p(μ)`, and strictly positive measurable `g` a.e.
(with no extra `Integrable` hypotheses on `g^q` or `f * g`):
`(∫⁻ g^q)^{1/q} * ‖f‖_{p,e} ≤ (∫⁻ g^q)^{1/q} * (‖f + g^{1/(p-1)}‖_{p,e} - ‖g^{1/(p-1)}‖_{p,e})`
`≤ ‖f * g‖_{1,e}`. -/
theorem norm_sub_norm_le_eLpNorm_mul_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg_meas : AEStronglyMeasurable g μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) *
        eLpNorm f (ENNReal.ofReal p) μ ≤
      (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) *
        (eLpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
          eLpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ∧
      (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) *
        (eLpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
          eLpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) ≤
        eLpNorm (fun x ↦ f x * g x) 1 μ := by
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hq_neg : conjExpReal p < 0 := by
    rw [conjExpReal_def]; exact div_neg_of_pos_of_neg hp0 (by linarith)
  have hq_inv_neg : 1 / conjExpReal p < 0 := one_div_neg.2 hq_neg
  have hgq_meas : AEStronglyMeasurable (fun x ↦ g x ^ conjExpReal p) μ :=
    (hg_meas.aemeasurable.pow_const _).aestronglyMeasurable
  have hgq_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ conjExpReal p :=
    hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _
  by_cases hgq_int : Integrable (fun x ↦ g x ^ conjExpReal p) μ
  · let v : α → ℝ := fun x ↦ g x ^ (1 / (p - 1))
    have hv_pos : ∀ᵐ x ∂μ, 0 < v x := hg_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
    have hv_nn : ∀ᵐ x ∂μ, 0 ≤ v x := hv_pos.mono fun _ hx ↦ hx.le
    have hvp_eq_gq : (fun x ↦ v x ^ p) =ᵐ[μ] fun x ↦ g x ^ conjExpReal p := by
      filter_upwards [hg_pos] with x hgx
      dsimp only [v]
      rw [← Real.rpow_mul hgx.le, one_div_mul_eq_div, conjExpReal_def]
    have hv_mem : MemLp v (ENNReal.ofReal p) μ :=
      memLp_of_nonneg_integrable_rpow hp0 (hg_meas.aemeasurable.pow_const _).aestronglyMeasurable
        hv_nn (hgq_int.congr hvp_eq_gq.symm)
    have hfv_mem : MemLp (f + v) (ENNReal.ofReal p) μ := hf.add hv_mem
    let I : ℝ := ∫ x, g x ^ conjExpReal p ∂μ
    have hI_eq : ∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ = ENNReal.ofReal I :=
      (ofReal_integral_eq_lintegral_ofReal hgq_int hgq_nn).symm
    have hI_nn : 0 ≤ I := integral_nonneg_of_ae hgq_nn
    rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
    · have hgq_zero : (fun x ↦ g x ^ conjExpReal p) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hgq_nn hgq_int).1 hI0.symm
      have h_ae_false : ∀ᵐ x ∂μ, False := by
        filter_upwards [hg_pos, hgq_zero] with x hgx hzero
        have hpos : 0 < g x ^ conjExpReal p := Real.rpow_pos_of_pos hgx _
        simp only [Pi.zero_apply] at hzero
        linarith
      have hf_zero : f =ᵐ[μ] 0 := h_ae_false.mono fun _ h ↦ False.elim h
      have hv_zero : (fun x ↦ g x ^ (1 / (p - 1))) =ᵐ[μ] 0 :=
        h_ae_false.mono fun _ h ↦ False.elim h
      have hfv_zero : (fun x ↦ f x + g x ^ (1 / (p - 1))) =ᵐ[μ] 0 :=
        h_ae_false.mono fun _ h ↦ False.elim h
      have hfg_zero : (fun x ↦ f x * g x) =ᵐ[μ] 0 := h_ae_false.mono fun _ h ↦ False.elim h
      rw [eLpNorm_congr_ae hf_zero, eLpNorm_congr_ae hv_zero, eLpNorm_congr_ae hfv_zero,
        eLpNorm_congr_ae hfg_zero, eLpNorm_zero]
      simp
    · have hI_rpow : (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) =
          ENNReal.ofReal (I ^ (1 / conjExpReal p)) := by
        rw [hI_eq, ENNReal.ofReal_rpow_of_pos hI_pos]
      have hf_eLp : eLpNorm f (ENNReal.ofReal p) μ =
          ENNReal.ofReal (lpNorm f (ENNReal.ofReal p) μ) :=
        (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm
      have hv_eLp : eLpNorm v (ENNReal.ofReal p) μ =
          ENNReal.ofReal (lpNorm v (ENNReal.ofReal p) μ) :=
        (ENNReal.ofReal_toReal hv_mem.eLpNorm_lt_top.ne).symm
      have hfv_eLp : eLpNorm (f + v) (ENNReal.ofReal p) μ =
          ENNReal.ofReal (lpNorm (f + v) (ENNReal.ofReal p) μ) :=
        (ENNReal.ofReal_toReal hfv_mem.eLpNorm_lt_top.ne).symm
      have hrev_m := lpNorm_add_lpNorm_le_lpNorm_add hp0 hp1 hf hv_mem hf_nn hv_nn
      have hsub_le : lpNorm f (ENNReal.ofReal p) μ ≤
          lpNorm (f + v) (ENNReal.ofReal p) μ - lpNorm v (ENNReal.ofReal p) μ := by
        linarith
      have hsub_eLp :
          eLpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            eLpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ =
          ENNReal.ofReal (lpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
            lpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) := by
        change eLpNorm (f + v) (ENNReal.ofReal p) μ - eLpNorm v (ENNReal.ofReal p) μ =
          ENNReal.ofReal (lpNorm (f + v) (ENNReal.ofReal p) μ - lpNorm v (ENNReal.ofReal p) μ)
        rw [hfv_eLp, hv_eLp, ← ENNReal.ofReal_sub _ lpNorm_nonneg]
      have h1 : (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) *
            eLpNorm f (ENNReal.ofReal p) μ ≤
          (∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ) ^ (1 / conjExpReal p) *
            (eLpNorm (fun x ↦ f x + g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ -
              eLpNorm (fun x ↦ g x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ) := by
        rw [hI_rpow, hf_eLp, hsub_eLp,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_pos.le _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_pos.le _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hsub_le (Real.rpow_nonneg hI_pos.le _))
      refine ⟨h1, ?_⟩
      by_cases hfg_int : Integrable (fun x ↦ f x * g x) μ
      · have h2 := (norm_sub_norm_le_norm_mul_of_lt_one hp0 hp1 hf hg_meas hf_nn hg_pos
          hgq_int hfg_int).2
        have hfg_mem : MemLp (fun x ↦ f x * g x) 1 μ := memLp_one_iff_integrable.2 hfg_int
        have hfg_eLp : eLpNorm (fun x ↦ f x * g x) 1 μ =
            ENNReal.ofReal (lpNorm (fun x ↦ f x * g x) 1 μ) :=
          (ENNReal.ofReal_toReal hfg_mem.eLpNorm_lt_top.ne).symm
        rw [hI_rpow, hsub_eLp, hfg_eLp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_pos.le _)]
        exact ENNReal.ofReal_le_ofReal h2
      · have hfg_meas : AEStronglyMeasurable (fun x ↦ f x * g x) μ :=
          hf.aestronglyMeasurable.mul hg_meas
        have hfg_top : eLpNorm (fun x ↦ f x * g x) 1 μ = ⊤ := by
          by_contra hne
          exact hfg_int ⟨hfg_meas, by
            rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hfg_meas]
            exact lt_top_iff_ne_top.2 hne⟩
        rw [hfg_top]
        exact le_top
  · have hgq_top : ∫⁻ x, ENNReal.ofReal (g x ^ conjExpReal p) ∂μ = ⊤ := by
      by_contra hne
      have hfin : HasFiniteIntegral (fun x ↦ g x ^ conjExpReal p) μ := by
        rw [hasFiniteIntegral_iff_eNorm]
        have heq : (fun x ↦ ‖g x ^ conjExpReal p‖ₑ) =ᵐ[μ]
            fun x ↦ ENNReal.ofReal (g x ^ conjExpReal p) :=
          hgq_nn.mono fun x hx ↦ Real.eNorm_eq_ofReal hx
        rw [lintegral_congr_ae heq]
        exact lt_top_iff_ne_top.2 hne
      exact hgq_int ⟨hgq_meas, hfin⟩
    rw [hgq_top, ENNReal.top_rpow_of_neg hq_inv_neg, zero_mul, zero_mul]
    exact ⟨le_rfl, bot_le⟩

/-- **Remark 2.2 (`1 < p`).** Reverse Minkowski inequality for nonnegative `f, g ∈ L^p(μ)`:
`‖g‖_p + ‖f * g^{p-1}‖_1 / ‖g‖_p^{p-1} ≤ ‖f + g‖_p ≤ ‖f‖_p + ‖g‖_p`. -/
theorem reverse_minkowski_of_one_lt {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm g (ENNReal.ofReal p) μ +
        lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ / lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) ≤
        lpNorm (f + g) (ENNReal.ofReal p) μ ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ≤
        lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  refine ⟨?_, lpNorm_add_le hf (g := g) (ENNReal.one_le_ofReal.2 hp.le)⟩
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := ENNReal.ofReal p) (μ := μ)) with
    hg0 | hg_pos
  · rw [← hg0, Real.zero_rpow hp1.ne', div_zero, zero_add]
    exact lpNorm_nonneg
  · let g' : α → ℝ := fun x ↦ g x ^ (p - 1)
    have hg'_mem : MemLp g' (ENNReal.ofReal (conjExpReal p)) μ := by
      rw [conjExpReal_def]
      exact memLp_rpow_sub_one hp hg hg_nn
    have hg'_nn : ∀ᵐ x ∂μ, 0 ≤ g' x := hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _
    have hlem := (norm_mul_le_norm_sub_norm_of_one_lt hp hf hg'_mem hf_nn hg'_nn).1
    have hg'_rpow : ∀ᵐ x ∂μ, g' x ^ (1 / (p - 1)) = g x := by
      filter_upwards [hg_nn] with x hgx
      dsimp only [g']
      rw [← Real.rpow_mul hgx, mul_one_div_cancel hp1.ne', Real.rpow_one]
    have hfg'_eq : lpNorm (fun x ↦ f x + g' x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ =
        lpNorm (f + g) (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      refine eLpNorm_congr_ae (hg'_rpow.mono fun x hx ↦ ?_)
      dsimp only [Pi.add_apply]; rw [hx]
    have hg'_norm_eq : lpNorm (fun x ↦ g' x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ =
        lpNorm g (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      exact eLpNorm_congr_ae hg'_rpow
    rw [hfg'_eq, hg'_norm_eq, lpNorm_rpow_sub_one_eq_rpow hp hg hg_nn] at hlem
    have hden_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := Real.rpow_pos_of_pos hg_pos _
    rw [add_comm (lpNorm g _ _), ← le_sub_iff_add_le, div_le_iff₀ hden_pos, mul_comm]
    exact hlem

/-- **Remark 2.2 (`0 < p < 1`).** Reverse Minkowski inequality for nonnegative `f ∈ L^p(μ)` and
strictly positive `g ∈ L^p(μ)` a.e. with `f * g^{p-1} ∈ L^1(μ)`:
`‖f‖_p + ‖g‖_p ≤ ‖f + g‖_p ≤ ‖g‖_p + ‖f * g^{p-1}‖_1 / ‖g‖_p^{p-1}`. -/
theorem reverse_minkowski_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hfg_int : Integrable (fun x ↦ f x * g x ^ (p - 1)) μ) :
    lpNorm f (ENNReal.ofReal p) μ + lpNorm g (ENNReal.ofReal p) μ ≤
        lpNorm (f + g) (ENNReal.ofReal p) μ ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ≤
        lpNorm g (ENNReal.ofReal p) μ +
          lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ / lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have hq_ne : conjExpReal p ≠ 0 := by
    rw [conjExpReal_def]
    exact div_ne_zero hp0.ne' hp1_ne
  refine ⟨lpNorm_add_lpNorm_le_lpNorm_add hp0 hp1 hf hg hf_nn (hg_pos.mono fun _ hx ↦ hx.le), ?_⟩
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := ENNReal.ofReal p) (μ := μ)) with
    hg0 | hg_norm_pos
  · rw [← hg0, Real.zero_rpow hp1_ne, div_zero, zero_add]
    have hg_zero_ae : (fun x ↦ g x ^ p) =ᵐ[μ] 0 := by
      have h1 := lpNorm_rpow_eq_integral_of_nonneg hp0 (hg_pos.mono fun _ hx ↦ hx.le) hg
      rw [← hg0, Real.zero_rpow hp0.ne'] at h1
      refine (integral_eq_zero_iff_of_nonneg_ae
        (hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _) ?_).1 h1.symm
      have h3 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h3
      refine h3.congr (hg_pos.mono fun x hx ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg hx.le]
    have hg_ae0 : g =ᵐ[μ] 0 := by
      filter_upwards [hg_pos, hg_zero_ae] with x hx1 hx2
      have hpos : 0 < g x ^ p := Real.rpow_pos_of_pos hx1 _
      simp only [Pi.zero_apply] at hx2
      linarith
    have hfg_eq : lpNorm (f + g) (ENNReal.ofReal p) μ = lpNorm f (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      refine eLpNorm_congr_ae (hg_ae0.mono fun x hx ↦ ?_)
      simp [Pi.add_apply, hx]
    have hf_ae0 : f =ᵐ[μ] 0 := by
      filter_upwards [hg_pos, hg_ae0] with x hx1 hx2
      simp only [Pi.zero_apply] at hx2
      linarith
    have hf0 : lpNorm f (ENNReal.ofReal p) μ = 0 := by
      rw [← toReal_eLpNorm, eLpNorm_congr_ae hf_ae0, eLpNorm_zero, ENNReal.toReal_zero]
    rw [hfg_eq, hf0]
  · let g' : α → ℝ := fun x ↦ g x ^ (p - 1)
    have hg'_pos : ∀ᵐ x ∂μ, 0 < g' x := hg_pos.mono fun _ hx ↦ Real.rpow_pos_of_pos hx _
    have hg'q_eq : (fun x ↦ g' x ^ conjExpReal p) =ᵐ[μ] fun x ↦ g x ^ p := by
      filter_upwards [hg_pos] with x hgx
      dsimp only [g']
      rw [← Real.rpow_mul hgx.le, conjExpReal_def, mul_div_cancel₀ _ hp1_ne]
    have hg'q_int : Integrable (fun x ↦ g' x ^ conjExpReal p) μ := by
      have h1 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      refine h1.congr ?_
      filter_upwards [hg_pos, hg'q_eq] with x hgx hq
      rw [Real.norm_of_nonneg hgx.le, hq]
    have hlem := (norm_sub_norm_le_norm_mul_of_lt_one hp0 hp1 hf
      (hg.aemeasurable.pow_const _).aestronglyMeasurable hf_nn hg'_pos hg'q_int hfg_int).2
    have hg'_rpow : ∀ᵐ x ∂μ, g' x ^ (1 / (p - 1)) = g x := by
      filter_upwards [hg_pos] with x hgx
      dsimp only [g']
      rw [← Real.rpow_mul hgx.le, mul_one_div_cancel hp1_ne, Real.rpow_one]
    have hfg'_eq : lpNorm (fun x ↦ f x + g' x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ =
        lpNorm (f + g) (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      refine eLpNorm_congr_ae (hg'_rpow.mono fun x hx ↦ ?_)
      dsimp only [Pi.add_apply]; rw [hx]
    have hg'_norm_eq : lpNorm (fun x ↦ g' x ^ (1 / (p - 1))) (ENNReal.ofReal p) μ =
        lpNorm g (ENNReal.ofReal p) μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      congr 1
      exact eLpNorm_congr_ae hg'_rpow
    have hI_eq : (∫ x, g' x ^ conjExpReal p ∂μ) ^ (1 / conjExpReal p) =
        lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
      rw [integral_congr_ae hg'q_eq,
        ← lpNorm_rpow_eq_integral_of_nonneg hp0 (hg_pos.mono fun _ hx ↦ hx.le) hg,
        ← Real.rpow_mul lpNorm_nonneg, conjExpReal_def, one_div_div,
        mul_div_cancel₀ _ hp0.ne']
    rw [hfg'_eq, hg'_norm_eq, hI_eq] at hlem
    have hden_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) :=
      Real.rpow_pos_of_pos hg_norm_pos _
    rw [add_comm (lpNorm g _ _), ← sub_le_iff_le_add, le_div_iff₀ hden_pos, mul_comm]
    exact hlem

/-- **Remark 2.2 (`0 < p < 1`, extended-valued `eLpNorm` form).** Reverse Minkowski inequality for
nonnegative `f ∈ L^p(μ)` and strictly positive `g ∈ L^p(μ)` a.e. (without an `Integrable`
hypothesis on `f * g^{p-1}`):
`‖f‖_{p,e} + ‖g‖_{p,e} ≤ ‖f + g‖_{p,e} ≤ ‖g‖_{p,e} + ‖f * g^{p-1}‖_{1,e} / ‖g‖_{p,e}^{p-1}`. -/
theorem reverse_minkowski_eLpNorm_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    eLpNorm f (ENNReal.ofReal p) μ + eLpNorm g (ENNReal.ofReal p) μ ≤
        eLpNorm (f + g) (ENNReal.ofReal p) μ ∧
      eLpNorm (f + g) (ENNReal.ofReal p) μ ≤
        eLpNorm g (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ /
            eLpNorm g (ENNReal.ofReal p) μ ^ (p - 1) := by
  refine ⟨eLpNorm_add_eLpNorm_le_eLpNorm_add hp0 hp1 hf.aestronglyMeasurable
    hg.aestronglyMeasurable hf_nn (hg_pos.mono fun _ hx ↦ hx.le), ?_⟩
  rcases eq_or_lt_of_le (lpNorm_nonneg (f := g) (p := ENNReal.ofReal p) (μ := μ)) with
    hg0 | hg_norm_pos
  · have hg_zero_ae : (fun x ↦ g x ^ p) =ᵐ[μ] 0 := by
      have h1 := lpNorm_rpow_eq_integral_of_nonneg hp0 (hg_pos.mono fun _ hx ↦ hx.le) hg
      rw [← hg0, Real.zero_rpow hp0.ne'] at h1
      refine (integral_eq_zero_iff_of_nonneg_ae
        (hg_pos.mono fun _ hx ↦ Real.rpow_nonneg hx.le _) ?_).1 h1.symm
      have h3 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h3
      refine h3.congr (hg_pos.mono fun x hx ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg hx.le]
    have h_ae_false : ∀ᵐ x ∂μ, False := by
      filter_upwards [hg_pos, hg_zero_ae] with x hx1 hx2
      have hpos : 0 < g x ^ p := Real.rpow_pos_of_pos hx1 _
      simp only [Pi.zero_apply] at hx2
      linarith
    have hfg_zero : (f + g) =ᵐ[μ] 0 := h_ae_false.mono fun _ h ↦ False.elim h
    rw [eLpNorm_congr_ae hfg_zero, eLpNorm_zero]
    exact bot_le
  · have hg_eLp : eLpNorm g (ENNReal.ofReal p) μ =
        ENNReal.ofReal (lpNorm g (ENNReal.ofReal p) μ) :=
      (ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne).symm
    have hfg_eLp : eLpNorm (f + g) (ENNReal.ofReal p) μ =
        ENNReal.ofReal (lpNorm (f + g) (ENNReal.ofReal p) μ) :=
      (ENNReal.ofReal_toReal (hf.add hg).eLpNorm_lt_top.ne).symm
    have hg_rpow_eLp : eLpNorm g (ENNReal.ofReal p) μ ^ (p - 1) =
        ENNReal.ofReal (lpNorm g (ENNReal.ofReal p) μ ^ (p - 1)) := by
      rw [hg_eLp, ENNReal.ofReal_rpow_of_pos hg_norm_pos]
    by_cases hfg_int : Integrable (fun x ↦ f x * g x ^ (p - 1)) μ
    · have h2 := (reverse_minkowski_of_lt_one hp0 hp1 hf hg hf_nn hg_pos hfg_int).2
      have hprod_mem : MemLp (fun x ↦ f x * g x ^ (p - 1)) 1 μ :=
        memLp_one_iff_integrable.2 hfg_int
      have hprod_eLp : eLpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ =
          ENNReal.ofReal (lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ) :=
        (ENNReal.ofReal_toReal hprod_mem.eLpNorm_lt_top.ne).symm
      have hden_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ (p - 1) :=
        Real.rpow_pos_of_pos hg_norm_pos _
      rw [hfg_eLp, hprod_eLp, hg_rpow_eLp, hg_eLp,
        ← ENNReal.ofReal_div_of_pos hden_pos,
        ← ENNReal.ofReal_add lpNorm_nonneg
          (div_nonneg lpNorm_nonneg hden_pos.le)]
      exact ENNReal.ofReal_le_ofReal h2
    · have hprod_meas : AEStronglyMeasurable (fun x ↦ f x * g x ^ (p - 1)) μ :=
        hf.aestronglyMeasurable.mul (hg.aemeasurable.pow_const _).aestronglyMeasurable
      have hprod_top : eLpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ = ⊤ := by
        by_contra hne
        exact hfg_int ⟨hprod_meas, by
          rw [hasFiniteIntegral_iff_eNorm, ← eLpNorm_one_eq_lintegral_eNorm hprod_meas]
          exact lt_top_iff_ne_top.2 hne⟩
      have hden_ne_top : eLpNorm g (ENNReal.ofReal p) μ ^ (p - 1) ≠ ⊤ := by
        rw [hg_rpow_eLp]; exact ENNReal.ofReal_ne_top
      rw [hprod_top, ENNReal.top_div_of_ne_top hden_ne_top, add_top]
      exact le_top

end LemmaAndRemark

section ParametricIntegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Continuity of `t ↦ ∫ x, (f x + t * g x) ^ p ∂μ` on `[0, ∞)` for nonnegative `f, g ∈ L^p(μ)`
(`1 < p`). -/
theorem continuousOn_integral_add_mul_rpow {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    ContinuousOn (fun t : ℝ ↦ ∫ x, (f x + t * g x) ^ p ∂μ) (Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hu_tendsto
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto _
    (tendsto_subtype_rng.1 hu_tendsto)).subset_closedBall 0
  let M : ℝ := max 0 R
  have hM_nn : 0 ≤ M := le_max_left 0 R
  have hbound_mem : MemLp (fun x ↦ f x + M * g x) (ENNReal.ofReal p) μ :=
    hf.add (hg.const_mul M)
  have hbound_int : Integrable (fun x ↦ (f x + M * g x) ^ p) μ := by
    have h1 := hbound_mem.integrable_norm_rpow hP0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    rw [Real.norm_of_nonneg (by positivity)]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ (f x + M * g x) ^ p)
    (fun n ↦ ((hf.aemeasurable.add
      (hg.aemeasurable.const_mul (u n : ℝ))).pow_const p).aestronglyMeasurable)
    hbound_int ?_ ?_
  · intro n
    have hun_nn : 0 ≤ (u n : ℝ) := (u n).2
    have hun_le : (u n : ℝ) ≤ M := by
      have hn_mem : (u n : ℝ) ∈ Metric.closedBall (0 : ℝ) R := hR (mem_range_self n)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hun_nn] at hn_mem
      exact hn_mem.trans (le_max_right 0 R)
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    have hbase_nn : 0 ≤ f x + (u n : ℝ) * g x := by positivity
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hbase_nn _)]
    exact Real.rpow_le_rpow hbase_nn (by gcongr) hp0.le
  · filter_upwards with y
    have hcont : Continuous fun t : ℝ ↦ (f y + t * g y) ^ p :=
      ((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
        fun _ ↦ Or.inr hp0.le)
    exact (hcont.tendsto _).comp (tendsto_subtype_rng.1 hu_tendsto)

/-- Parametric derivative of `t ↦ ∫ x, (f x + t * g x) ^ p ∂μ` at `t₀ > 0` for nonnegative
`f, g ∈ L^p(μ)` (`1 < p`):
`d/dt ∫ x, (f x + t * g x) ^ p ∂μ = p * ∫ x, g x * (f x + t₀ * g x) ^ (p - 1) ∂μ`. -/
theorem hasDerivAt_integral_add_mul_rpow {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, (f x + t * g x) ^ p ∂μ)
      (p * ∫ x, g x * (f x + t₀ * g x) ^ (p - 1) ∂μ) t₀ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  let s : Set ℝ := Metric.ball t₀ (t₀ / 2)
  have hs : s ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ (half_pos ht₀)
  let R : ℝ := 3 * t₀ / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let bound : α → ℝ := fun x ↦ p * (g x * (f x + R * g x) ^ (p - 1))
  have hbound_int : Integrable bound μ := by
    refine (integrable_mul_rpow_sub_one hp hg (hf.add (hg.const_mul R)) ?_).const_mul p
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (f x + t * g x) ^ p) μ := by
    filter_upwards with t
    exact ((hf.aemeasurable.add (hg.aemeasurable.const_mul t)).pow_const p).aestronglyMeasurable
  have hF_int : Integrable (fun x ↦ (f x + t₀ * g x) ^ p) μ := by
    have hmem : MemLp (fun x ↦ f x + t₀ * g x) (ENNReal.ofReal p) μ := hf.add (hg.const_mul t₀)
    have h1 := hmem.integrable_norm_rpow hP0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at h1
    refine h1.congr ?_
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    rw [Real.norm_of_nonneg (by positivity)]
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ p * (f x + t₀ * g x) ^ (p - 1) * g x) μ := by
    refine (((hf.aemeasurable.add (hg.aemeasurable.const_mul t₀)).pow_const
      (p - 1)).const_mul p).mul hg.aemeasurable |>.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ t ∈ s,
      ‖p * (f x + t * g x) ^ (p - 1) * g x‖ ≤ bound x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_le : t ≤ R := by dsimp [R]; linarith [ht.2]
    have hbase_nn : 0 ≤ f x + t * g x := by positivity
    have hnum_nn : 0 ≤ p * (f x + t * g x) ^ (p - 1) * g x :=
      mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg hbase_nn _)) hgx
    rw [Real.norm_of_nonneg hnum_nn]
    dsimp only [bound]
    calc
      p * (f x + t * g x) ^ (p - 1) * g x
          = p * (g x * (f x + t * g x) ^ (p - 1)) := by ring
      _ ≤ p * (g x * (f x + R * g x) ^ (p - 1)) := by
          gcongr
  have h_diff : ∀ᵐ x ∂μ, ∀ t ∈ s,
      HasDerivAt (fun r : ℝ ↦ (f x + r * g x) ^ p)
        (p * (f x + t * g x) ^ (p - 1) * g x) t := by
    filter_upwards [hf_nn, hg_nn] with x _ _ t _
    have hlin : HasDerivAt (fun r : ℝ ↦ f x + r * g x) (g x) t := by
      simpa using ((hasDerivAt_id t).mul_const (g x)).const_add (f x)
    convert hlin.rpow_const (Or.inr hp.le) using 1
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hconst_mul : ∫ x, p * (f x + t₀ * g x) ^ (p - 1) * g x ∂μ =
      p * ∫ x, g x * (f x + t₀ * g x) ^ (p - 1) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rwa [hconst_mul] at hderiv

end ParametricIntegral

end Papers.arxiv_2601_21594
