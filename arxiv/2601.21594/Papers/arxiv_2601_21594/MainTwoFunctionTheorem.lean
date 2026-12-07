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

public import Papers.arxiv_2601_21594.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2601_21594.ReverseLp
import Papers.arxiv_2601_21594.TwoFunctionBounds

/-!
# Theorem 1.1: Sharp Two-Sided $L^p$ Sum Bounds and Equality Cases

This module formalizes Theorem 1.1 of Aghajani and Kinnunen
(`arXiv:2601.21594`, Section 1 & Section 2), including both exponent regimes (`2 ≤ p` and
`1 < p ≤ 2`) and all proportional-support and disjoint-support equality characterizations.

## Main declarations

* `Papers.arxiv_2601_21594.lowerJ_le_lpNorm_add_rpow_div_of_two_le`,
  `Papers.arxiv_2601_21594.lpNorm_add_rpow_div_le_upperJ_of_two_le`,
  `Papers.arxiv_2601_21594.main_ineq_of_two_le`: Theorem 1.1 for `2 ≤ p`.
* `Papers.arxiv_2601_21594.upperJ_le_lpNorm_add_rpow_div_of_le_two`,
  `Papers.arxiv_2601_21594.lpNorm_add_rpow_div_le_lowerJ_of_le_two`,
  `Papers.arxiv_2601_21594.main_ineq_of_le_two`: Theorem 1.1 for `1 < p ≤ 2`.
* `Papers.arxiv_2601_21594.main_ineq_eq_of_proportional_right`,
  `Papers.arxiv_2601_21594.main_ineq_eq_of_proportional_left`,
  `Papers.arxiv_2601_21594.main_ineq_eq_of_disjoint`,
  `Papers.arxiv_2601_21594.main_ineq_eq_of_proportional_of_le_two`:
  equality cases of Theorem 1.1.

## Source correspondence

* `pams.tex` (`arXiv:2601.21594`):
  * Theorem 1.1 (lines 251--259) and proof (lines 361--425).
  * Equality characterizations (lines 256--258 and Remark 2.4 lines 552--555).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2601_21594

section Helpers

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private lemma lpNorm_ae_eq {r : ℝ≥0∞} {f₁ f₂ : α → ℝ} (h : f₁ =ᵐ[μ] f₂) :
    lpNorm f₁ r μ = lpNorm f₂ r μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private lemma integral_mul_rpow_add_mul_eq_lpNorm {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, g x * (f x + t * g x) ^ (p - 1) ∂μ =
      lpNorm ((fun x ↦ f x * g x ^ (1 / (p - 1))) +
        t • (fun x ↦ g x ^ conjExpReal p)) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp
  let A : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
  let B : α → ℝ := fun x ↦ g x ^ conjExpReal p
  have hA_mem : MemLp A (ENNReal.ofReal (p - 1)) μ :=
    memLp_mul_rpow_inv_sub_one hp hf hg hf_nn hg_nn
  have hB_mem : MemLp B (ENNReal.ofReal (p - 1)) μ := by
    dsimp only [B]; rw [conjExpReal_def]; exact memLp_rpow_conj_sub_one hp hg hg_nn
  have hAB_mem : MemLp (A + t • B) (ENNReal.ofReal (p - 1)) μ := hA_mem.add (hB_mem.const_smul t)
  have hAB_nn : ∀ᵐ x ∂μ, 0 ≤ (A + t • B) x := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    dsimp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    positivity
  have hae : (fun x ↦ g x * (f x + t * g x) ^ (p - 1)) =ᵐ[μ]
      fun x ↦ (A + t • B) x ^ (p - 1) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx
    dsimp only [A, B, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
    · rw [← hgx0, one_div]
      simp [Real.zero_rpow (inv_ne_zero hp1.ne'), Real.zero_rpow hq0.ne',
        Real.zero_rpow hp1.ne']
    · have h_id : f x * g x ^ (1 / (p - 1)) + t * g x ^ conjExpReal p =
          g x ^ (1 / (p - 1)) * (f x + t * g x) := by
        have hq_split : conjExpReal p = 1 / (p - 1) + 1 := by
          rw [conjExpReal_def]
          field_simp [hp1.ne']
          ring
        rw [hq_split, Real.rpow_add hgx_pos, Real.rpow_one]
        ring
      rw [h_id, Real.mul_rpow (Real.rpow_nonneg hgx_pos.le _) (by positivity),
        ← Real.rpow_mul hgx_pos.le, one_div_mul_cancel hp1.ne', Real.rpow_one]
  rw [integral_congr_ae hae, lpNorm_rpow_eq_integral_of_nonneg hp1 hAB_nn hAB_mem]

private lemma hasDerivAt_linear_rpow_div {p a b c t : ℝ} (hp : 1 < p) :
    HasDerivAt (fun s : ℝ ↦ (a + s * b) ^ p / c) (p * (a + t * b) ^ (p - 1) * b / c) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  convert (HasDerivAt.rpow_const hlin (Or.inr hp.le)).div_const c using 1
  ring

private lemma lpNorm_add_one_eq_of_nonneg {f g : α → ℝ}
    (hf : MemLp f 1 μ) (hg : MemLp g 1 μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) :
    lpNorm (f + g) 1 μ = lpNorm f 1 μ + lpNorm g 1 μ := by
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
  have hf' : MemLp f (ENNReal.ofReal 1) μ := by rwa [← h1]
  have hg' : MemLp g (ENNReal.ofReal 1) μ := by rwa [← h1]
  have hfg' : MemLp (f + g) (ENNReal.ofReal 1) μ := hf'.add hg'
  have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
    filter_upwards [hf_nn, hg_nn] with x h1 h2
    exact add_nonneg h1 h2
  have h_eq1 := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hf_nn hf'
  have h_eq2 := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hg_nn hg'
  have h_eq12 := lpNorm_rpow_eq_integral_of_nonneg zero_lt_one hfg_nn hfg'
  simp only [Real.rpow_one, ← h1] at h_eq1 h_eq2 h_eq12
  rw [h_eq12, h_eq1, h_eq2]
  exact integral_add (memLp_one_iff_integrable.1 hf) (memLp_one_iff_integrable.1 hg)

private lemma upperJ_diff_identity {p fn gn sn a b : ℝ}
    (hp : 1 < p) (hfn : 0 ≤ fn) (hgn : 0 < gn) (ha : 0 ≤ a)
    (hb_eq : b = gn ^ conjExpReal p) :
    sn ^ p / (fn ^ p + gn ^ p) -
        (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) / (1 + (fn / gn) ^ p)) =
      ((sn ^ p - (a + b) ^ p / b) - (fn ^ p - a ^ p / b)) / (fn ^ p + gn ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hb_pos : 0 < b := by rw [hb_eq]; exact Real.rpow_pos_of_pos hgn _
  have hgp_pos : 0 < gn ^ p := Real.rpow_pos_of_pos hgn _
  have hden_pos : 0 < fn ^ p + gn ^ p := by positivity
  have h1_den : 1 + (fn / gn) ^ p = (fn ^ p + gn ^ p) / gn ^ p := by
    rw [Real.div_rpow hfn hgn.le, one_add_div hgp_pos.ne', add_comm]
  have hbp_eq : b ^ p / b = gn ^ p := by
    rw [hb_eq, ← Real.rpow_mul hgn.le, ← Real.rpow_sub hgn,
      show conjExpReal p * p - conjExpReal p = conjExpReal p * (p - 1) by ring,
      conjExpReal_mul_sub_one hp.ne']
  have hab_diff : (a + b) ^ p / b - a ^ p / b =
      gn ^ p * (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) := by
    have h_ab : a + b = b * (1 + a / b) := by field_simp [hb_pos.ne']; ring
    have h_a : a = b * (a / b) := by field_simp [hb_pos.ne']
    calc
      (a + b) ^ p / b - a ^ p / b
          = (b * (1 + a / b)) ^ p / b - a ^ p / b := by rw [h_ab]
      _ = (b * (1 + a / b)) ^ p / b - (b * (a / b)) ^ p / b := by nth_rw 2 [h_a]
      _ = (b ^ p / b) * ((1 + a / b) ^ p - (a / b) ^ p) := by
            rw [Real.mul_rpow hb_pos.le (by positivity), Real.mul_rpow hb_pos.le (by positivity)]
            ring
      _ = gn ^ p * (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) := by
            rw [hbp_eq]; ring
  have h_quot : (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) / (1 + (fn / gn) ^ p) =
      ((a + b) ^ p / b - a ^ p / b) / (fn ^ p + gn ^ p) := by
    rw [h1_den, div_div_eq_mul_div,
      show (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) * gn ^ p =
        gn ^ p * (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) by ring,
      ← hab_diff]
  have h_one_div : 1 / (1 + (fn / gn) ^ p) = gn ^ p / (fn ^ p + gn ^ p) := by
    rw [h1_den, one_div_div]
  calc
    sn ^ p / (fn ^ p + gn ^ p) -
        (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) / (1 + (fn / gn) ^ p))
        = sn ^ p / (fn ^ p + gn ^ p) - 1 + 1 / (1 + (fn / gn) ^ p) -
            (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p)) / (1 + (fn / gn) ^ p) := by
          ring
    _ = ((sn ^ p - (a + b) ^ p / b) - (fn ^ p - a ^ p / b)) / (fn ^ p + gn ^ p) := by
          rw [h_one_div, h_quot]
          have h1 : (1 : ℝ) = (fn ^ p + gn ^ p) / (fn ^ p + gn ^ p) := (div_self hden_pos.ne').symm
          nth_rw 1 [h1]
          ring

private lemma lowerJ_diff_identity {p fn gn sn m1 : ℝ}
    (hp : 1 < p) (hfn : 0 ≤ fn) (hgn : 0 < gn) (hm1 : 0 ≤ m1) :
    sn ^ p / (fn ^ p + gn ^ p) -
        (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) / (1 + (fn / gn) ^ p)) =
      ((sn ^ p - (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1))) -
        (fn ^ p - m1 ^ p / gn ^ (p * (p - 1)))) / (fn ^ p + gn ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgp_pos : 0 < gn ^ p := Real.rpow_pos_of_pos hgn _
  have hden_pos : 0 < fn ^ p + gn ^ p := by positivity
  have h1_den : 1 + (fn / gn) ^ p = (fn ^ p + gn ^ p) / gn ^ p := by
    rw [Real.div_rpow hfn hgn.le, one_add_div hgp_pos.ne', add_comm]
  have hgpp_eq : (gn ^ p) ^ p / gn ^ (p * (p - 1)) = gn ^ p := by
    rw [← Real.rpow_mul hgn.le, ← Real.rpow_sub hgn]
    congr 1; ring
  have hm_diff : (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1)) - m1 ^ p / gn ^ (p * (p - 1)) =
      gn ^ p * (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) := by
    have h_m1 : m1 + gn ^ p = gn ^ p * (1 + m1 / gn ^ p) := by field_simp [hgp_pos.ne']; ring
    have h_m : m1 = gn ^ p * (m1 / gn ^ p) := by field_simp [hgp_pos.ne']
    calc
      (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1)) - m1 ^ p / gn ^ (p * (p - 1))
          = (gn ^ p * (1 + m1 / gn ^ p)) ^ p / gn ^ (p * (p - 1)) -
              m1 ^ p / gn ^ (p * (p - 1)) := by rw [h_m1]
      _ = (gn ^ p * (1 + m1 / gn ^ p)) ^ p / gn ^ (p * (p - 1)) -
              (gn ^ p * (m1 / gn ^ p)) ^ p / gn ^ (p * (p - 1)) := by nth_rw 2 [h_m]
      _ = ((gn ^ p) ^ p / gn ^ (p * (p - 1))) *
            ((1 + m1 / gn ^ p) ^ p - (m1 / gn ^ p) ^ p) := by
            rw [Real.mul_rpow hgp_pos.le (by positivity), Real.mul_rpow hgp_pos.le (by positivity)]
            ring
      _ = gn ^ p * (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) := by
            rw [hgpp_eq]; ring
  have h_quot : (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) / (1 + (fn / gn) ^ p) =
      ((m1 + gn ^ p) ^ p / gn ^ (p * (p - 1)) -
        m1 ^ p / gn ^ (p * (p - 1))) / (fn ^ p + gn ^ p) := by
    rw [h1_den, div_div_eq_mul_div,
      show (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) * gn ^ p =
        gn ^ p * (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) by ring,
      ← hm_diff]
  have h_one_div : 1 / (1 + (fn / gn) ^ p) = gn ^ p / (fn ^ p + gn ^ p) := by
    rw [h1_den, one_div_div]
  calc
    sn ^ p / (fn ^ p + gn ^ p) -
        (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) / (1 + (fn / gn) ^ p))
        = sn ^ p / (fn ^ p + gn ^ p) - 1 + 1 / (1 + (fn / gn) ^ p) -
            (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p)) / (1 + (fn / gn) ^ p) := by
          ring
    _ = ((sn ^ p - (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1))) -
          (fn ^ p - m1 ^ p / gn ^ (p * (p - 1)))) / (fn ^ p + gn ^ p) := by
          rw [h_one_div, h_quot]
          have h1 : (1 : ℝ) = (fn ^ p + gn ^ p) / (fn ^ p + gn ^ p) := (div_self hden_pos.ne').symm
          nth_rw 1 [h1]
          ring

private lemma lowerJ_deriv_algebra {p gn m1 b t : ℝ}
    (hp : 1 < p) (hgn : 0 < gn) (hm1 : 0 ≤ m1) (ht : 0 ≤ t) (hb_eq : b = gn ^ conjExpReal p) :
    p * (m1 + t * gn ^ p) ^ (p - 1) * gn ^ p / gn ^ (p * (p - 1)) =
      p * (t * b + m1 / b ^ (p - 2)) ^ (p - 1) := by
  have hb_pos : 0 < b := by rw [hb_eq]; exact Real.rpow_pos_of_pos hgn _
  have hbp2_pos : 0 < b ^ (p - 2) := Real.rpow_pos_of_pos hb_pos _
  have hbp1_eq : b ^ (p - 1) = gn ^ p := by
    rw [hb_eq, ← Real.rpow_mul hgn.le, conjExpReal_mul_sub_one hp.ne']
  have hb_prod : b * b ^ (p - 2) = gn ^ p := by
    rw [← hbp1_eq, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hb_pos, Real.rpow_one]
  have h_in : t * b + m1 / b ^ (p - 2) = (m1 + t * gn ^ p) / b ^ (p - 2) := by
    rw [← hb_prod]
    field_simp [hb_pos.ne', hbp2_pos.ne']
    ring
  have h_den : gn ^ p / gn ^ (p * (p - 1)) = ((b ^ (p - 2)) ^ (p - 1))⁻¹ := by
    rw [hb_eq, ← Real.rpow_mul hgn.le, ← Real.rpow_mul hgn.le, ← Real.rpow_sub hgn,
      ← Real.rpow_neg hgn.le]
    congr 1
    have hc : conjExpReal p * (p - 1) = p := conjExpReal_mul_sub_one hp.ne'
    calc
      p - p * (p - 1) = -(p * (p - 2)) := by ring
      _ = -(conjExpReal p * (p - 1) * (p - 2)) := by rw [hc]
      _ = -(conjExpReal p * (p - 2) * (p - 1)) := by ring
  rw [h_in, Real.div_rpow (by positivity) hbp2_pos.le,
    show p * ((m1 + t * gn ^ p) ^ (p - 1) / (b ^ (p - 2)) ^ (p - 1)) =
      p * (m1 + t * gn ^ p) ^ (p - 1) * ((b ^ (p - 2)) ^ (p - 1))⁻¹ by ring,
    ← h_den]
  ring

end Helpers

section MainTheorem

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Theorem 1.1 upper bound (`2 ≤ p`).**
For `2 ≤ p` and nonnegative `f, g ∈ L^p(μ)` with `‖g‖_p ≠ 0`,
`‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p) ≤ upperJ p μ f g`. -/
theorem lpNorm_add_rpow_div_le_upperJ_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
      upperJ p μ f g := by
  have hp1_gt : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1_gt
  have hp1_ge : 1 ≤ p - 1 := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1_gt
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let A : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
  let B : α → ℝ := fun x ↦ g x ^ conjExpReal p
  let a : ℝ := lpNorm A (ENNReal.ofReal (p - 1)) μ
  let b : ℝ := lpNorm B (ENNReal.ofReal (p - 1)) μ
  have hA_mem : MemLp A (ENNReal.ofReal (p - 1)) μ :=
    memLp_mul_rpow_inv_sub_one hp1_gt hf hg hf_nn hg_nn
  have hb_eq : b = lpNorm g (ENNReal.ofReal p) μ ^ conjExpReal p := by
    dsimp only [b, B]; rw [conjExpReal_def]
    exact lpNorm_rpow_conj_sub_one hp1_gt hg_nn hg.aestronglyMeasurable
  have hb_pos : 0 < b := by rw [hb_eq]; exact Real.rpow_pos_of_pos hg_pos _
  let G : ℝ → ℝ := fun t ↦ (∫ x, (f x + t * g x) ^ p ∂μ) - (a + t * b) ^ p / b
  have hG_cont : ContinuousOn G (Ici 0) := by
    refine (continuousOn_integral_add_mul_rpow hp1_gt hf hg hf_nn hg_nn).sub ?_
    exact (((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      fun _ ↦ Or.inr hp0.le).div_const b).continuousOn
  have hG_anti : AntitoneOn G (Ici 0) := by
    let G' : ℝ → ℝ := fun t ↦
      p * lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) - p * (a + t * b) ^ (p - 1)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := G') (convex_Ici (0 : ℝ)) hG_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd1 := hasDerivAt_integral_add_mul_rpow hp1_gt hf hg hf_nn hg_nn ht_pos
      rw [integral_mul_rpow_add_mul_eq_lpNorm hp1_gt hf hg hf_nn hg_nn ht_pos.le] at hd1
      have hd2 := hasDerivAt_linear_rpow_div (p := p) (a := a) (b := b) (c := b) (t := t) hp1_gt
      have h_simp : p * (a + t * b) ^ (p - 1) * b / b = p * (a + t * b) ^ (p - 1) :=
        mul_div_cancel_right₀ _ hb_pos.ne'
      rw [h_simp] at hd2
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hmink : lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ≤ a + t * b := by
        calc
          lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ
              ≤ lpNorm A (ENNReal.ofReal (p - 1)) μ +
                  lpNorm (t • B) (ENNReal.ofReal (p - 1)) μ :=
                lpNorm_add_le hA_mem (ENNReal.one_le_ofReal.2 hp1_ge)
          _ = a + t * b := by
                simp [a, b, lpNorm_const_smul, Real.norm_of_nonneg ht_pos.le]
      have hrpow_le : lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) ≤
          (a + t * b) ^ (p - 1) :=
        Real.rpow_le_rpow lpNorm_nonneg hmink hp1_pos.le
      dsimp only [G']
      nlinarith
  have hG1_le_G0 : G 1 ≤ G 0 := hG_anti (Set.mem_Ici.2 le_rfl) zero_le_one zero_le_one
  have hG0 : G 0 = lpNorm f (ENNReal.ofReal p) μ ^ p - a ^ p / b := by
    dsimp only [G]
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
  have hG1 : G 1 = lpNorm (f + g) (ENNReal.ofReal p) μ ^ p - (a + b) ^ p / b := by
    dsimp only [G]
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x h1 h2; exact add_nonneg h1 h2
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hfg_nn (hf.add hg)]
  rw [hG0, hG1] at hG1_le_G0
  have hid := upperJ_diff_identity (fn := lpNorm f (ENNReal.ofReal p) μ)
    (sn := lpNorm (f + g) (ENNReal.ofReal p) μ) (a := a) (b := b)
    hp1_gt lpNorm_nonneg hg_pos lpNorm_nonneg hb_eq
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_pos _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg lpNorm_nonneg _) hgp_pos
  have hsub_le : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) -
      (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)) ≤ 0 := by
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hG1_le_G0) hden_pos.le
  rw [upperJ_def, upperJRatio_def]
  change lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
    1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) /
      (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)
  linarith

private lemma aux_ab_setup {p : ℝ} (hp1 : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ) :
    MemLp (fun x ↦ f x * g x ^ (1 / (p - 1))) (ENNReal.ofReal (p - 1)) μ ∧
      MemLp (fun x ↦ g x ^ conjExpReal p) (ENNReal.ofReal (p - 1)) μ ∧
      (∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (1 / (p - 1))) ∧
      (∀ᵐ x ∂μ, 0 ≤ g x ^ conjExpReal p) ∧
      lpNorm (fun x ↦ g x ^ conjExpReal p) (ENNReal.ofReal (p - 1)) μ =
        lpNorm g (ENNReal.ofReal p) μ ^ conjExpReal p ∧
      0 < lpNorm (fun x ↦ g x ^ conjExpReal p) (ENNReal.ofReal (p - 1)) μ := by
  have hB_mem : MemLp (fun x ↦ g x ^ conjExpReal p) (ENNReal.ofReal (p - 1)) μ := by
    rw [conjExpReal_def]; exact memLp_rpow_conj_sub_one hp1 hg hg_nn
  have hA_nn : ∀ᵐ x ∂μ, 0 ≤ f x * g x ^ (1 / (p - 1)) := by
    filter_upwards [hf_nn, hg_nn] with x hfx hgx; positivity
  have hB_nn : ∀ᵐ x ∂μ, 0 ≤ g x ^ conjExpReal p := by
    filter_upwards [hg_nn] with x hgx; positivity
  have hb_eq : lpNorm (fun x ↦ g x ^ conjExpReal p) (ENNReal.ofReal (p - 1)) μ =
      lpNorm g (ENNReal.ofReal p) μ ^ conjExpReal p := by
    rw [conjExpReal_def]; exact lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable
  exact ⟨memLp_mul_rpow_inv_sub_one hp1 hf hg hf_nn hg_nn, hB_mem, hA_nn, hB_nn, hb_eq,
    by rw [hb_eq]; exact Real.rpow_pos_of_pos hg_pos _⟩

/-- **Lower bound in Theorem 1.1 (`2 ≤ p`).**
For `2 ≤ p` and nonnegative `f, g ∈ L^p(μ)` with `‖g‖_p ≠ 0`,
`lowerJ p μ f g ≤ ‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p)`. -/
theorem lowerJ_le_lpNorm_add_rpow_div_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lowerJ p μ f g ≤
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  have hp1_gt : 1 < p := by linarith
  have hp0 : 0 < p := zero_lt_one.trans hp1_gt
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1_gt
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp1_gt
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let gn : ℝ := lpNorm g (ENNReal.ofReal p) μ
  let m1 : ℝ := lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ
  let A : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
  let B : α → ℝ := fun x ↦ g x ^ conjExpReal p
  let b : ℝ := lpNorm B (ENNReal.ofReal (p - 1)) μ
  obtain ⟨hA_mem, hB_mem, hA_nn, hB_nn, hb_eq, hb_pos⟩ :=
    aux_ab_setup hp1_gt hf hg hf_nn hg_nn hg_pos
  let F : ℝ → ℝ := fun t ↦
    (∫ x, (f x + t * g x) ^ p ∂μ) - (m1 + t * gn ^ p) ^ p / gn ^ (p * (p - 1))
  have hF_cont : ContinuousOn F (Ici 0) := by
    refine (continuousOn_integral_add_mul_rpow hp1_gt hf hg hf_nn hg_nn).sub ?_
    exact (((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      fun _ ↦ Or.inr hp0.le).div_const _).continuousOn
  have hF_mono : MonotoneOn F (Ici 0) := by
    let F' : ℝ → ℝ := fun t ↦
      p * lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) -
        p * (t * b + m1 / b ^ (p - 2)) ^ (p - 1)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Ici (0 : ℝ)) hF_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd1 := hasDerivAt_integral_add_mul_rpow hp1_gt hf hg hf_nn hg_nn ht_pos
      rw [integral_mul_rpow_add_mul_eq_lpNorm hp1_gt hf hg hf_nn hg_nn ht_pos.le] at hd1
      have hd2 := hasDerivAt_linear_rpow_div (p := p) (a := m1) (b := gn ^ p)
        (c := gn ^ (p * (p - 1))) (t := t) hp1_gt
      rw [lowerJ_deriv_algebra hp1_gt hg_pos lpNorm_nonneg ht_pos.le hb_eq] at hd2
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have h_low : t * b + m1 / b ^ (p - 2) ≤
          lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ := by
        rcases eq_or_lt_of_le hp with rfl | hp2_lt
        · have h1 : (ENNReal.ofReal ((2 : ℝ) - 1)) = 1 := by norm_num
          have hAB_1 : lpNorm (A + t • B) 1 μ = lpNorm A 1 μ + lpNorm (t • B) 1 μ :=
            lpNorm_add_one_eq_of_nonneg (by rwa [← h1]) (by rw [← h1]; exact hB_mem.const_smul t)
              hA_nn (hB_nn.mono fun _ hx ↦ mul_nonneg ht_pos.le hx)
          have h_a_eq_m1 : lpNorm A (ENNReal.ofReal (2 - 1)) μ = m1 := by
            dsimp only [A, m1]
            rw [h1]
            congr 1; ext x; norm_num
          rw [h1, hAB_1, ← h1, h_a_eq_m1]
          simp only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht_pos.le]
          change t * lpNorm B (ENNReal.ofReal (2 - 1)) μ + m1 / b ^ (2 - 2) ≤
            m1 + t * lpNorm B (ENNReal.ofReal (2 - 1)) μ
          norm_num
          linarith
        · have hr1 : 1 < p - 1 := by linarith
          have hrev := (reverse_minkowski_of_one_lt hr1 hA_mem (hB_mem.const_smul t) hA_nn
            (hB_nn.mono fun _ hx ↦ mul_nonneg ht_pos.le hx)).1
          have hprod_eq : lpNorm (fun x ↦ A x * (t • B) x ^ (p - 1 - 1)) 1 μ =
              t ^ (p - 2) * m1 := by
            have hae : (fun x ↦ A x * (t • B) x ^ (p - 1 - 1)) =ᵐ[μ]
                (t ^ (p - 2)) • (fun x ↦ f x * g x ^ (p - 1)) := by
              filter_upwards [hf_nn, hg_nn] with x hfx hgx
              dsimp only [A, B, Pi.smul_apply, smul_eq_mul]
              rw [show p - 1 - 1 = p - 2 by ring,
                Real.mul_rpow ht_pos.le (Real.rpow_nonneg hgx _)]
              rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
              · rw [← hgx0, one_div]
                simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'),
                  Real.zero_rpow hq0.ne', Real.zero_rpow hp1_pos.ne']
              · rw [← Real.rpow_mul hgx_pos.le]
                have hexp : 1 / (p - 1) + conjExpReal p * (p - 2) = p - 1 := by
                  rw [conjExpReal_def]
                  field_simp [hp1_pos.ne']
                  ring
                calc
                  f x * g x ^ (1 / (p - 1)) * (t ^ (p - 2) * g x ^ (conjExpReal p * (p - 2)))
                      = t ^ (p - 2) * (f x * (g x ^ (1 / (p - 1)) *
                          g x ^ (conjExpReal p * (p - 2)))) := by ring
                  _ = t ^ (p - 2) * (f x * g x ^ (p - 1)) := by
                          rw [← Real.rpow_add hgx_pos, hexp]
            rw [lpNorm_ae_eq hae, lpNorm_const_smul, coe_nnNorm,
              Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _)]
          rw [hprod_eq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht_pos.le,
            show p - 1 - 1 = p - 2 by ring, Real.mul_rpow ht_pos.le hb_pos.le,
            mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht_pos _).ne'] at hrev
          exact hrev
      have hrpow_le : (t * b + m1 / b ^ (p - 2)) ^ (p - 1) ≤
          lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) :=
        Real.rpow_le_rpow
          (add_nonneg (mul_nonneg ht_pos.le hb_pos.le)
            (div_nonneg lpNorm_nonneg (Real.rpow_nonneg hb_pos.le _)))
          h_low hp1_pos.le
      nlinarith
  have hF0_le_F1 : F 0 ≤ F 1 := hF_mono (Set.mem_Ici.2 le_rfl) zero_le_one zero_le_one
  have hF0 : F 0 = lpNorm f (ENNReal.ofReal p) μ ^ p - m1 ^ p / gn ^ (p * (p - 1)) := by
    dsimp only [F]
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
  have hF1 : F 1 = lpNorm (f + g) (ENNReal.ofReal p) μ ^ p -
      (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1)) := by
    dsimp only [F]
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x h1 h2; exact add_nonneg h1 h2
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hfg_nn (hf.add hg)]
  rw [hF0, hF1] at hF0_le_F1
  have hid := lowerJ_diff_identity (fn := lpNorm f (ENNReal.ofReal p) μ)
    (sn := lpNorm (f + g) (ENNReal.ofReal p) μ) (m1 := m1) hp1_gt lpNorm_nonneg hg_pos
    lpNorm_nonneg
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_pos _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg lpNorm_nonneg _) hgp_pos
  have hsub_ge : 0 ≤ lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) -
      (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)) := by
    rw [hid]
    exact div_nonneg (sub_nonneg.2 hF0_le_F1) hden_pos.le
  rw [lowerJ_def, lowerJRatio_def]
  change 1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) /
      (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) ≤
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)
  linarith

/-- **Theorem 1.1 (`2 ≤ p`).**
For `2 ≤ p` and nonnegative `f, g ∈ L^p(μ)` with `‖f‖_p ≠ 0` and `‖g‖_p ≠ 0`,
`max (lowerJ p μ f g) (lowerJ p μ g f) ≤ ‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p) ≤`
`min (upperJ p μ f g) (upperJ p μ g f)`. -/
theorem main_ineq_of_two_le {p : ℝ} (hp : 2 ≤ p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    max (lowerJ p μ f g) (lowerJ p μ g f) ≤
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
        min (upperJ p μ f g) (upperJ p μ g f) := by
  have h_comm : lpNorm (g + f) (ENNReal.ofReal p) μ ^ p /
      (lpNorm g (ENNReal.ofReal p) μ ^ p + lpNorm f (ENNReal.ofReal p) μ ^ p) =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    rw [add_comm g f, add_comm (lpNorm g _ _ ^ p)]
  refine ⟨max_le (lowerJ_le_lpNorm_add_rpow_div_of_two_le hp hf hg hf_nn hg_nn hg_ne) ?_,
    le_min (lpNorm_add_rpow_div_le_upperJ_of_two_le hp hf hg hf_nn hg_nn hg_ne) ?_⟩
  · rw [← h_comm]; exact lowerJ_le_lpNorm_add_rpow_div_of_two_le hp hg hf hg_nn hf_nn hf_ne
  · rw [← h_comm]; exact lpNorm_add_rpow_div_le_upperJ_of_two_le hp hg hf hg_nn hf_nn hf_ne

/-- **Lower bound in Theorem 1.1 (`1 < p ≤ 2`).**
For `1 < p ≤ 2` and nonnegative `f, g ∈ L^p(μ)` with `‖g‖_p ≠ 0`,
`upperJ p μ f g ≤ ‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p)`. -/
theorem upperJ_le_lpNorm_add_rpow_div_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    upperJ p μ f g ≤
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let A : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
  let B : α → ℝ := fun x ↦ g x ^ conjExpReal p
  let a : ℝ := lpNorm A (ENNReal.ofReal (p - 1)) μ
  let b : ℝ := lpNorm B (ENNReal.ofReal (p - 1)) μ
  obtain ⟨hA_mem, hB_mem, hA_nn, hB_nn, hb_eq, hb_pos⟩ :=
    aux_ab_setup hp1 hf hg hf_nn hg_nn hg_pos
  let G : ℝ → ℝ := fun t ↦ (∫ x, (f x + t * g x) ^ p ∂μ) - (a + t * b) ^ p / b
  have hG_cont : ContinuousOn G (Ici 0) := by
    refine (continuousOn_integral_add_mul_rpow hp1 hf hg hf_nn hg_nn).sub ?_
    exact (((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      fun _ ↦ Or.inr hp0.le).div_const b).continuousOn
  have hG_mono : MonotoneOn G (Ici 0) := by
    let G' : ℝ → ℝ := fun t ↦
      p * lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) - p * (a + t * b) ^ (p - 1)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G') (convex_Ici (0 : ℝ)) hG_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd1 := hasDerivAt_integral_add_mul_rpow hp1 hf hg hf_nn hg_nn ht_pos
      rw [integral_mul_rpow_add_mul_eq_lpNorm hp1 hf hg hf_nn hg_nn ht_pos.le] at hd1
      have hd2 := hasDerivAt_linear_rpow_div (p := p) (a := a) (b := b) (c := b) (t := t) hp1
      have h_simp : p * (a + t * b) ^ (p - 1) * b / b = p * (a + t * b) ^ (p - 1) :=
        mul_div_cancel_right₀ _ hb_pos.ne'
      rw [h_simp] at hd2
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hmink : a + t * b ≤ lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ := by
        rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
        · have h1 : (ENNReal.ofReal ((2 : ℝ) - 1)) = 1 := by norm_num
          have hAB_1 : lpNorm (A + t • B) 1 μ = lpNorm A 1 μ + lpNorm (t • B) 1 μ :=
            lpNorm_add_one_eq_of_nonneg (by rwa [← h1]) (by rw [← h1]; exact hB_mem.const_smul t)
              hA_nn (hB_nn.mono fun _ hx ↦ mul_nonneg ht_pos.le hx)
          rw [h1, hAB_1, ← h1, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht_pos.le]
        · have hr1 : p - 1 < 1 := by linarith
          have hrev := lpNorm_add_lpNorm_le_lpNorm_add hp1_pos hr1 hA_mem (hB_mem.const_smul t)
            hA_nn (hB_nn.mono fun _ hx ↦ mul_nonneg ht_pos.le hx)
          rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht_pos.le] at hrev
          exact hrev
      have hrpow_le : (a + t * b) ^ (p - 1) ≤
          lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) :=
        Real.rpow_le_rpow (add_nonneg lpNorm_nonneg (mul_nonneg ht_pos.le hb_pos.le))
          hmink hp1_pos.le
      dsimp only [G']
      nlinarith
  have hG0_le_G1 : G 0 ≤ G 1 := hG_mono (Set.mem_Ici.2 le_rfl) zero_le_one zero_le_one
  have hG0 : G 0 = lpNorm f (ENNReal.ofReal p) μ ^ p - a ^ p / b := by
    dsimp only [G]
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
  have hG1 : G 1 = lpNorm (f + g) (ENNReal.ofReal p) μ ^ p - (a + b) ^ p / b := by
    dsimp only [G]
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x h1 h2; exact add_nonneg h1 h2
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hfg_nn (hf.add hg)]
  rw [hG0, hG1] at hG0_le_G1
  have hid := upperJ_diff_identity (fn := lpNorm f (ENNReal.ofReal p) μ)
    (sn := lpNorm (f + g) (ENNReal.ofReal p) μ) (a := a) (b := b)
    hp1 lpNorm_nonneg hg_pos lpNorm_nonneg hb_eq
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_pos _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg lpNorm_nonneg _) hgp_pos
  have hsub_ge : 0 ≤ lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) -
      (1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)) := by
    rw [hid]
    exact div_nonneg (sub_nonneg.2 hG0_le_G1) hden_pos.le
  rw [upperJ_def, upperJRatio_def]
  change 1 + ((1 + a / b) ^ p - 1 - (a / b) ^ p) /
      (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p) ≤
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)
  linarith

/-- **Upper bound in Theorem 1.1 (`1 < p ≤ 2`).**
For `1 < p ≤ 2` and strictly positive `f, g ∈ L^p(μ)` a.e.,
`‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p) ≤ lowerJ p μ f g`. -/
theorem lpNorm_add_rpow_div_le_lowerJ_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
      lowerJ p μ f g := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := hf_pos.mono fun _ hx ↦ hx.le
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := hg_pos.mono fun _ hx ↦ hx.le
  have hg_norm_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let gn : ℝ := lpNorm g (ENNReal.ofReal p) μ
  let m1 : ℝ := lpNorm (fun x ↦ f x * g x ^ (p - 1)) 1 μ
  let A : α → ℝ := fun x ↦ f x * g x ^ (1 / (p - 1))
  let B : α → ℝ := fun x ↦ g x ^ conjExpReal p
  let b : ℝ := lpNorm B (ENNReal.ofReal (p - 1)) μ
  obtain ⟨hA_mem, hB_mem, hA_nn, hB_nn, hb_eq, hb_pos⟩ :=
    aux_ab_setup hp1 hf hg hf_nn hg_nn hg_norm_pos
  let F : ℝ → ℝ := fun t ↦
    (∫ x, (f x + t * g x) ^ p ∂μ) - (m1 + t * gn ^ p) ^ p / gn ^ (p * (p - 1))
  have hF_cont : ContinuousOn F (Ici 0) := by
    refine (continuousOn_integral_add_mul_rpow hp1 hf hg hf_nn hg_nn).sub ?_
    exact (((continuous_const.add (continuous_id.mul continuous_const)).rpow_const
      fun _ ↦ Or.inr hp0.le).div_const _).continuousOn
  have hF_anti : AntitoneOn F (Ici 0) := by
    let F' : ℝ → ℝ := fun t ↦
      p * lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) -
        p * (t * b + m1 / b ^ (p - 2)) ^ (p - 1)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Ici (0 : ℝ)) hF_cont
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have hd1 := hasDerivAt_integral_add_mul_rpow hp1 hf hg hf_nn hg_nn ht_pos
      rw [integral_mul_rpow_add_mul_eq_lpNorm hp1 hf hg hf_nn hg_nn ht_pos.le] at hd1
      have hd2 := hasDerivAt_linear_rpow_div (p := p) (a := m1) (b := gn ^ p)
        (c := gn ^ (p * (p - 1))) (t := t) hp1
      rw [lowerJ_deriv_algebra hp1 hg_norm_pos lpNorm_nonneg ht_pos.le hb_eq] at hd2
      exact (hd1.sub hd2).hasDerivWithinAt
    · rw [interior_Ici] at ht
      have ht_pos : 0 < t := ht
      have h_up : lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ≤
          t * b + m1 / b ^ (p - 2) := by
        rcases eq_or_lt_of_le hp2 with rfl | hp2_lt
        · have h1 : (ENNReal.ofReal ((2 : ℝ) - 1)) = 1 := by norm_num
          have hAB_1 : lpNorm (A + t • B) 1 μ = lpNorm A 1 μ + lpNorm (t • B) 1 μ :=
            lpNorm_add_one_eq_of_nonneg (by rwa [← h1]) (by rw [← h1]; exact hB_mem.const_smul t)
              hA_nn (hB_nn.mono fun _ hx ↦ mul_nonneg ht_pos.le hx)
          have h_a_eq_m1 : lpNorm A (ENNReal.ofReal (2 - 1)) μ = m1 := by
            dsimp only [A, m1]
            rw [h1]
            congr 1; ext x; norm_num
          rw [h1, hAB_1, ← h1, h_a_eq_m1]
          simp only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ht_pos.le]
          change m1 + t * lpNorm B (ENNReal.ofReal (2 - 1)) μ ≤
            t * lpNorm B (ENNReal.ofReal (2 - 1)) μ + m1 / b ^ (2 - 2)
          norm_num
          linarith
        · have hr1 : p - 1 < 1 := by linarith
          have hrev := (reverse_minkowski_of_lt_one hp1_pos hr1 hA_mem (hB_mem.const_smul t)
            hA_nn (by
              filter_upwards [hg_pos] with x hgx
              dsimp only [B, Pi.smul_apply, smul_eq_mul]
              exact mul_pos ht_pos (Real.rpow_pos_of_pos hgx _)) (by
              have hprod_ae : (fun x ↦ A x * (t • B) x ^ (p - 1 - 1)) =ᵐ[μ]
                  (t ^ (p - 2)) • (fun x ↦ f x * g x ^ (p - 1)) := by
                filter_upwards [hf_pos, hg_pos] with x hfx hgx
                dsimp only [A, B, Pi.smul_apply, smul_eq_mul]
                rw [show p - 1 - 1 = p - 2 by ring,
                  Real.mul_rpow ht_pos.le (Real.rpow_nonneg hgx.le _),
                  ← Real.rpow_mul hgx.le]
                have hexp : 1 / (p - 1) + conjExpReal p * (p - 2) = p - 1 := by
                  rw [conjExpReal_def]
                  field_simp [hp1_pos.ne']
                  ring
                calc
                  f x * g x ^ (1 / (p - 1)) * (t ^ (p - 2) * g x ^ (conjExpReal p * (p - 2)))
                      = t ^ (p - 2) * (f x * (g x ^ (1 / (p - 1)) *
                          g x ^ (conjExpReal p * (p - 2)))) := by ring
                  _ = t ^ (p - 2) * (f x * g x ^ (p - 1)) := by
                          rw [← Real.rpow_add hgx, hexp]
              exact ((integrable_mul_rpow_sub_one hp1 hf hg hg_nn).smul (t ^ (p - 2))).congr
                hprod_ae.symm)).2
          have hprod_ae : (fun x ↦ A x * (t • B) x ^ (p - 1 - 1)) =ᵐ[μ]
              (t ^ (p - 2)) • (fun x ↦ f x * g x ^ (p - 1)) := by
            filter_upwards [hf_pos, hg_pos] with x hfx hgx
            dsimp only [A, B, Pi.smul_apply, smul_eq_mul]
            rw [show p - 1 - 1 = p - 2 by ring,
              Real.mul_rpow ht_pos.le (Real.rpow_nonneg hgx.le _),
              ← Real.rpow_mul hgx.le]
            have hexp : 1 / (p - 1) + conjExpReal p * (p - 2) = p - 1 := by
              rw [conjExpReal_def]
              field_simp [hp1_pos.ne']
              ring
            calc
              f x * g x ^ (1 / (p - 1)) * (t ^ (p - 2) * g x ^ (conjExpReal p * (p - 2)))
                  = t ^ (p - 2) * (f x * (g x ^ (1 / (p - 1)) *
                      g x ^ (conjExpReal p * (p - 2)))) := by ring
              _ = t ^ (p - 2) * (f x * g x ^ (p - 1)) := by
                      rw [← Real.rpow_add hgx, hexp]
          rw [lpNorm_ae_eq hprod_ae, lpNorm_const_smul (t ^ (p - 2)), coe_nnNorm,
            Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _),
            lpNorm_const_smul t, coe_nnNorm, Real.norm_of_nonneg ht_pos.le,
            show p - 1 - 1 = p - 2 by ring,
            Real.mul_rpow ht_pos.le hb_pos.le,
            mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht_pos _).ne'] at hrev
          exact hrev
      have hrpow_le : lpNorm (A + t • B) (ENNReal.ofReal (p - 1)) μ ^ (p - 1) ≤
          (t * b + m1 / b ^ (p - 2)) ^ (p - 1) :=
        Real.rpow_le_rpow lpNorm_nonneg h_up hp1_pos.le
      dsimp only [F']
      nlinarith
  have hF1_le_F0 : F 1 ≤ F 0 := hF_anti (Set.mem_Ici.2 le_rfl) zero_le_one zero_le_one
  have hF0 : F 0 = lpNorm f (ENNReal.ofReal p) μ ^ p - m1 ^ p / gn ^ (p * (p - 1)) := by
    dsimp only [F]
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
  have hF1 : F 1 = lpNorm (f + g) (ENNReal.ofReal p) μ ^ p -
      (m1 + gn ^ p) ^ p / gn ^ (p * (p - 1)) := by
    dsimp only [F]
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x h1 h2; exact add_nonneg h1 h2
    simp [lpNorm_rpow_eq_integral_of_nonneg hp0 hfg_nn (hf.add hg)]
  rw [hF0, hF1] at hF1_le_F0
  have hid := lowerJ_diff_identity (fn := lpNorm f (ENNReal.ofReal p) μ)
    (sn := lpNorm (f + g) (ENNReal.ofReal p) μ) (m1 := m1) hp1 lpNorm_nonneg hg_norm_pos
    lpNorm_nonneg
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p := Real.rpow_pos_of_pos hg_norm_pos _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg lpNorm_nonneg _) hgp_pos
  have hsub_le : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) -
      (1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) /
        (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)) ≤ 0 := by
    rw [hid]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hF1_le_F0) hden_pos.le
  rw [lowerJ_def, lowerJRatio_def]
  change lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
    1 + ((1 + m1 / gn ^ p) ^ p - 1 - (m1 / gn ^ p) ^ p) /
      (1 + (lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ) ^ p)
  linarith

/-- **Theorem 1.1 (`1 < p ≤ 2`).**
For `1 < p ≤ 2` and strictly positive `f, g ∈ L^p(μ)` a.e. with `‖f‖_p ≠ 0` and `‖g‖_p ≠ 0`,
`max (upperJ p μ f g) (upperJ p μ g f) ≤ ‖f + g‖_p^p / (‖f‖_p^p + ‖g‖_p^p) ≤`
`min (lowerJ p μ f g) (lowerJ p μ g f)`. -/
theorem main_ineq_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0) :
    max (upperJ p μ f g) (upperJ p μ g f) ≤
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ≤
        min (lowerJ p μ f g) (lowerJ p μ g f) := by
  have hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x := hf_pos.mono fun _ hx ↦ hx.le
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x := hg_pos.mono fun _ hx ↦ hx.le
  have h_comm : lpNorm (g + f) (ENNReal.ofReal p) μ ^ p /
      (lpNorm g (ENNReal.ofReal p) μ ^ p + lpNorm f (ENNReal.ofReal p) μ ^ p) =
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) := by
    rw [add_comm g f, add_comm (lpNorm g _ _ ^ p)]
  refine ⟨max_le (upperJ_le_lpNorm_add_rpow_div_of_le_two hp1 hp2 hf hg hf_nn hg_nn hg_ne) ?_,
    le_min (lpNorm_add_rpow_div_le_lowerJ_of_le_two hp1 hp2 hf hg hf_pos hg_pos hg_ne) ?_⟩
  · rw [← h_comm]; exact upperJ_le_lpNorm_add_rpow_div_of_le_two hp1 hp2 hg hf hg_nn hf_nn hf_ne
  · rw [← h_comm]; exact lpNorm_add_rpow_div_le_lowerJ_of_le_two hp1 hp2 hg hf hg_pos hf_pos hf_ne

end MainTheorem

section EqualityCases

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Equality in Theorem 1.1 (`2 ≤ p`) when `α f = β g` a.e. on `{g ≠ 0}`.** -/
theorem main_ineq_eq_of_proportional_right {p α' β' : ℝ} (hp : 2 ≤ p)
    (hα : 0 < α') (hβ : 0 < β') {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0)
    (hprop : ∀ᵐ x ∂μ, g x ≠ 0 → α' * f x = β' * g x) :
    max (lowerJ p μ f g) (lowerJ p μ g f) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        min (upperJ p μ f g) (upperJ p μ g f) := by
  have hp1_gt : 1 < p := by linarith
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1_gt
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp1_gt
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let c : ℝ := β' / α'
  have hc_pos : 0 < c := div_pos hβ hα
  have hfg1_ae : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] c • (fun x ↦ g x ^ p) := by
    filter_upwards [hg_nn, hprop] with x hgx hp_x
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
    · rw [← hgx0]
      simp [Real.zero_rpow hp1_pos.ne', Real.zero_rpow (by linarith : p ≠ 0)]
    · have hfx_eq : f x = c * g x := by
        have h1 := hp_x hgx_pos.ne'
        dsimp [c]; field_simp [hα.ne']; linarith
      rw [hfx_eq, mul_assoc]
      congr 1
      conv_lhs => lhs; rw [← Real.rpow_one (g x)]
      rw [← Real.rpow_add hgx_pos, show (1 : ℝ) + (p - 1) = p by ring]
  have hfg2_ae : (fun x ↦ f x * g x ^ (1 / (p - 1))) =ᵐ[μ] c • (fun x ↦ g x ^ conjExpReal p) := by
    filter_upwards [hg_nn, hprop] with x hgx hp_x
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
    · rw [← hgx0, one_div]
      simp [Real.zero_rpow (inv_ne_zero hp1_pos.ne'), Real.zero_rpow hq0.ne']
    · have hfx_eq : f x = c * g x := by
        have h1 := hp_x hgx_pos.ne'
        dsimp [c]; field_simp [hα.ne']; linarith
      have hexp : (1 : ℝ) + 1 / (p - 1) = conjExpReal p := by
        rw [conjExpReal_def]; field_simp [hp1_pos.ne']; ring
      rw [hfx_eq, mul_assoc]
      congr 1
      conv_lhs => lhs; rw [← Real.rpow_one (g x)]
      rw [← Real.rpow_add hgx_pos, hexp]
  have h_low_ratio : lowerJRatio p μ f g = c := by
    have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    have hgp_mem : MemLp (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ := by
      have hint : Integrable (fun x ↦ g x ^ p) μ := by
        have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 (by linarith)).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal (by linarith)] at h2
        exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
      rw [← h1]; exact memLp_one_iff_integrable.2 hint
    rw [lowerJRatio_def, lpNorm_ae_eq hfg1_ae, lpNorm_const_smul,
      coe_nnNorm, Real.norm_of_nonneg hc_pos.le, h1,
      ← Real.rpow_one (lpNorm (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ),
      lpNorm_rpow_eq_integral_of_nonneg zero_lt_one
        (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hgp_mem]
    simp only [Real.rpow_one]
    rw [lpNorm_rpow_eq_integral_of_nonneg (by linarith : 0 < p) hg_nn hg]
    exact mul_div_cancel_right₀ _ (by
      rw [← lpNorm_rpow_eq_integral_of_nonneg (by linarith : 0 < p) hg_nn hg]
      exact (Real.rpow_pos_of_pos hg_pos _).ne')
  have h_up_ratio : upperJRatio p μ f g = c := by
    rw [upperJRatio_def, lpNorm_ae_eq hfg2_ae, lpNorm_const_smul,
      coe_nnNorm, Real.norm_of_nonneg hc_pos.le]
    have hb_ne : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≠ 0 := by
      rw [lpNorm_rpow_conj_sub_one hp1_gt hg_nn hg.aestronglyMeasurable]
      exact (Real.rpow_pos_of_pos hg_pos _).ne'
    have h_conj_eq : (fun x ↦ g x ^ conjExpReal p) = fun x ↦ g x ^ (p / (p - 1)) := rfl
    rw [h_conj_eq]
    exact mul_div_cancel_right₀ _ hb_ne
  have hJ_eq : lowerJ p μ f g = upperJ p μ f g := by
    rw [lowerJ_def, upperJ_def, h_low_ratio, h_up_ratio]
  have hmain := main_ineq_of_two_le hp hf hg hf_nn hg_nn hf_ne hg_ne
  have h1 : lowerJ p μ f g ≤ max (lowerJ p μ f g) (lowerJ p μ g f) := le_max_left _ _
  have h2 : min (upperJ p μ f g) (upperJ p μ g f) ≤ upperJ p μ f g := min_le_left _ _
  refine ⟨by linarith [hmain.1, hmain.2], by linarith [hmain.1, hmain.2]⟩

/-- **Equality in Theorem 1.1 (`2 ≤ p`) when `α f = β g` a.e. on `{f ≠ 0}`.** -/
theorem main_ineq_eq_of_proportional_left {p α' β' : ℝ} (hp : 2 ≤ p)
    (hα : 0 < α') (hβ : 0 < β') {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0)
    (hprop : ∀ᵐ x ∂μ, f x ≠ 0 → α' * f x = β' * g x) :
    max (lowerJ p μ f g) (lowerJ p μ g f) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        min (upperJ p μ f g) (upperJ p μ g f) := by
  have hswap := main_ineq_eq_of_proportional_right hp hβ hα hg hf hg_nn hf_nn hg_ne hf_ne
    (hprop.mono fun x hx hfx ↦ (hx hfx).symm)
  rw [max_comm, min_comm, add_comm g f, add_comm (lpNorm g _ _ ^ p)] at hswap
  exact hswap

/-- **Equality in Theorem 1.1 (`1 < p`) for disjoint supports (`f * g = 0` a.e.).** -/
theorem main_ineq_eq_of_disjoint {p : ℝ} (hp : 1 < p) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0)
    (hdisj : ∀ᵐ x ∂μ, f x * g x = 0) :
    max (lowerJ p μ f g) (lowerJ p μ g f) = 1 ∧
      min (upperJ p μ f g) (upperJ p μ g f) = 1 ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
        (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have _ := hf_ne
  have hfg_ae : f * g =ᵐ[μ] 0 := hdisj
  have hgf_ae : g * f =ᵐ[μ] 0 := hdisj.mono fun _ hx ↦ by dsimp [Pi.mul_apply]; linarith
  have h_fg : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p =
      lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p := by
    have hfg_nn : ∀ᵐ x ∂μ, 0 ≤ (f + g) x := by
      filter_upwards [hf_nn, hg_nn] with x h1 h2; exact add_nonneg h1 h2
    have hae : (fun x ↦ (f + g) x ^ p) =ᵐ[μ] fun x ↦ f x ^ p + g x ^ p := by
      filter_upwards [hf_nn, hg_nn, hdisj] with x hfx hgx h0
      dsimp only [Pi.add_apply]
      rcases mul_eq_zero.mp h0 with hfx0 | hgx0
      · rw [hfx0]; simp [Real.zero_rpow hp0.ne']
      · rw [hgx0]; simp [Real.zero_rpow hp0.ne']
    have hint_f : Integrable (fun x ↦ f x ^ p) μ := by
      have h1 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (hf_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
    have hint_g : Integrable (fun x ↦ g x ^ p) μ := by
      have h1 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at h1
      exact h1.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
    rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hfg_nn (hf.add hg),
      lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf,
      lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg,
      integral_congr_ae hae, integral_add hint_f hint_g]
  have hgp_pos : 0 < lpNorm g (ENNReal.ofReal p) μ ^ p :=
    Real.rpow_pos_of_pos (lt_of_le_of_ne lpNorm_nonneg hg_ne.symm) _
  have hden_pos : 0 < lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p :=
    add_pos_of_nonneg_of_pos (Real.rpow_nonneg lpNorm_nonneg _) hgp_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerJ_eq_one_of_mul_ae_eq_zero hp0.ne' hp.ne' hfg_ae,
      lowerJ_eq_one_of_mul_ae_eq_zero hp0.ne' hp.ne' hgf_ae, max_self]
  · rw [upperJ_eq_one_of_mul_ae_eq_zero hp0.ne' hfg_ae,
      upperJ_eq_one_of_mul_ae_eq_zero hp0.ne' hgf_ae, min_self]
  · rw [h_fg, div_self hden_pos.ne']

/-- **Equality in Theorem 1.1 (`1 < p ≤ 2`) when `α f = β g` a.e.** -/
theorem main_ineq_eq_of_proportional_of_le_two {p α' β' : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hα : 0 < α') (hβ : 0 < β') {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ)
    (hf_nn : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hf_ne : lpNorm f (ENNReal.ofReal p) μ ≠ 0)
    (hg_ne : lpNorm g (ENNReal.ofReal p) μ ≠ 0)
    (hprop : ∀ᵐ x ∂μ, α' * f x = β' * g x) :
    max (upperJ p μ f g) (upperJ p μ g f) =
        lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) ∧
      lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
          (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
        min (lowerJ p μ f g) (lowerJ p μ g f) := by
  have _ := hp2
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_pos : 0 < p - 1 := sub_pos.2 hp1
  have hq0 : 0 < conjExpReal p := conjExpReal_pos hp1
  have hg_pos : 0 < lpNorm g (ENNReal.ofReal p) μ :=
    lt_of_le_of_ne lpNorm_nonneg hg_ne.symm
  let c : ℝ := β' / α'
  have hc_pos : 0 < c := div_pos hβ hα
  have hf_eq : f =ᵐ[μ] c • g := by
    filter_upwards [hprop] with x hx
    dsimp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp [hα.ne']; linarith
  have hfn_eq : lpNorm f (ENNReal.ofReal p) μ = c * lpNorm g (ENNReal.ofReal p) μ := by
    rw [lpNorm_ae_eq hf_eq, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc_pos.le]
  have hsum_eq : lpNorm (f + g) (ENNReal.ofReal p) μ =
      (c + 1) * lpNorm g (ENNReal.ofReal p) μ := by
    have hae : f + g =ᵐ[μ] (c + 1) • g := by
      filter_upwards [hf_eq] with x hx
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [hx]; ring
    rw [lpNorm_ae_eq hae, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
  have hquot_val : lpNorm (f + g) (ENNReal.ofReal p) μ ^ p /
      (lpNorm f (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p) =
      (1 + c) ^ p / (1 + c ^ p) := by
    rw [hsum_eq, hfn_eq, Real.mul_rpow (by positivity) lpNorm_nonneg,
      Real.mul_rpow hc_pos.le lpNorm_nonneg]
    have hgp_ne : lpNorm g (ENNReal.ofReal p) μ ^ p ≠ 0 :=
      (Real.rpow_pos_of_pos hg_pos _).ne'
    calc
      (c + 1) ^ p * lpNorm g (ENNReal.ofReal p) μ ^ p /
          (c ^ p * lpNorm g (ENNReal.ofReal p) μ ^ p + lpNorm g (ENNReal.ofReal p) μ ^ p)
          = ((1 + c) ^ p * lpNorm g (ENNReal.ofReal p) μ ^ p) /
              ((1 + c ^ p) * lpNorm g (ENNReal.ofReal p) μ ^ p) := by
            rw [add_comm c 1]; ring
      _ = (1 + c) ^ p / (1 + c ^ p) := mul_div_mul_right _ _ hgp_ne
  have h_fg_J : lowerJ p μ f g = (1 + c) ^ p / (1 + c ^ p) ∧
      upperJ p μ f g = (1 + c) ^ p / (1 + c ^ p) := by
    have h1_ae : (fun x ↦ f x * g x ^ (p - 1)) =ᵐ[μ] c • (fun x ↦ g x ^ p) := by
      filter_upwards [hf_eq, hg_nn] with x hfx hgx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hfx ⊢
      rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
      · rw [← hgx0]; simp [hfx, Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne']
      · rw [hfx, mul_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (g x)]
        rw [← Real.rpow_add hgx_pos, show (1 : ℝ) + (p - 1) = p by ring]
    have h2_ae : (fun x ↦ f x * g x ^ (1 / (p - 1))) =ᵐ[μ] c • (fun x ↦ g x ^ conjExpReal p) := by
      filter_upwards [hf_eq, hg_nn] with x hfx hgx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hfx ⊢
      rcases eq_or_lt_of_le hgx with hgx0 | hgx_pos
      · rw [← hgx0, one_div]
        simp [hfx, Real.zero_rpow (inv_ne_zero hp1_pos.ne'), Real.zero_rpow hq0.ne']
      · have hexp : (1 : ℝ) + 1 / (p - 1) = conjExpReal p := by
          rw [conjExpReal_def]; field_simp [hp1_pos.ne']; ring
        rw [hfx, mul_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (g x)]
        rw [← Real.rpow_add hgx_pos, hexp]
    have hr1 : lowerJRatio p μ f g = c := by
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      have hgp_mem : MemLp (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ := by
        have hint : Integrable (fun x ↦ g x ^ p) μ := by
          have h2 := hg.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hp0.le] at h2
          exact h2.congr (hg_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
        rw [← h1]; exact memLp_one_iff_integrable.2 hint
      rw [lowerJRatio_def, lpNorm_ae_eq h1_ae, lpNorm_const_smul,
        coe_nnNorm, Real.norm_of_nonneg hc_pos.le, h1,
        ← Real.rpow_one (lpNorm (fun x ↦ g x ^ p) (ENNReal.ofReal 1) μ),
        lpNorm_rpow_eq_integral_of_nonneg zero_lt_one
          (hg_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hgp_mem]
      simp only [Real.rpow_one]
      rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg]
      exact mul_div_cancel_right₀ _ (by
        rw [← lpNorm_rpow_eq_integral_of_nonneg hp0 hg_nn hg]
        exact (Real.rpow_pos_of_pos hg_pos _).ne')
    have hr2 : upperJRatio p μ f g = c := by
      rw [upperJRatio_def, lpNorm_ae_eq h2_ae, lpNorm_const_smul,
        coe_nnNorm, Real.norm_of_nonneg hc_pos.le]
      have hb_ne : lpNorm (fun x ↦ g x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≠ 0 := by
        rw [lpNorm_rpow_conj_sub_one hp1 hg_nn hg.aestronglyMeasurable]
        exact (Real.rpow_pos_of_pos hg_pos _).ne'
      have h_conj_eq : (fun x ↦ g x ^ conjExpReal p) = fun x ↦ g x ^ (p / (p - 1)) := rfl
      rw [h_conj_eq]
      exact mul_div_cancel_right₀ _ hb_ne
    have hfr : lpNorm f (ENNReal.ofReal p) μ / lpNorm g (ENNReal.ofReal p) μ = c := by
      rw [hfn_eq]; exact mul_div_cancel_right₀ _ hg_pos.ne'
    have hc_den : 1 + c ^ p ≠ 0 := by positivity
    have hval : 1 + ((1 + c) ^ p - 1 - c ^ p) / (1 + c ^ p) = (1 + c) ^ p / (1 + c ^ p) := by
      field_simp [hc_den]; ring
    refine ⟨?_, ?_⟩
    · rw [lowerJ_def, hr1, hfr, hval]
    · rw [upperJ_def, hr2, hfr, hval]
  have h_gf_J : lowerJ p μ g f = (1 + c) ^ p / (1 + c ^ p) ∧
      upperJ p μ g f = (1 + c) ^ p / (1 + c ^ p) := by
    have hg_eq_inv : g =ᵐ[μ] c⁻¹ • f := by
      filter_upwards [hf_eq] with x hx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      rw [hx, inv_mul_cancel_left₀ hc_pos.ne']
    have hfn_pos : 0 < lpNorm f (ENNReal.ofReal p) μ :=
      lt_of_le_of_ne lpNorm_nonneg hf_ne.symm
    have h1_ae : (fun x ↦ g x * f x ^ (p - 1)) =ᵐ[μ] c⁻¹ • (fun x ↦ f x ^ p) := by
      filter_upwards [hg_eq_inv, hf_nn] with x hgx hfx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hgx ⊢
      rcases eq_or_lt_of_le hfx with hfx0 | hfx_pos
      · rw [← hfx0]; simp [hgx, Real.zero_rpow hp1_pos.ne', Real.zero_rpow hp0.ne']
      · rw [hgx, mul_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (f x)]
        rw [← Real.rpow_add hfx_pos, show (1 : ℝ) + (p - 1) = p by ring]
    have h2_ae : (fun x ↦ g x * f x ^ (1 / (p - 1))) =ᵐ[μ] c⁻¹ • (fun x ↦ f x ^ conjExpReal p) := by
      filter_upwards [hg_eq_inv, hf_nn] with x hgx hfx
      dsimp only [Pi.smul_apply, smul_eq_mul] at hgx ⊢
      rcases eq_or_lt_of_le hfx with hfx0 | hfx_pos
      · rw [← hfx0, one_div]
        simp [hgx, Real.zero_rpow (inv_ne_zero hp1_pos.ne'), Real.zero_rpow hq0.ne']
      · have hexp : (1 : ℝ) + 1 / (p - 1) = conjExpReal p := by
          rw [conjExpReal_def]; field_simp [hp1_pos.ne']; ring
        rw [hgx, mul_assoc]
        congr 1
        conv_lhs => lhs; rw [← Real.rpow_one (f x)]
        rw [← Real.rpow_add hfx_pos, hexp]
    have hr1 : lowerJRatio p μ g f = c⁻¹ := by
      have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      have hfp_mem : MemLp (fun x ↦ f x ^ p) (ENNReal.ofReal 1) μ := by
        have hint : Integrable (fun x ↦ f x ^ p) μ := by
          have h2 := hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hp0.le] at h2
          exact h2.congr (hf_nn.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])
        rw [← h1]; exact memLp_one_iff_integrable.2 hint
      rw [lowerJRatio_def, lpNorm_ae_eq h1_ae, lpNorm_const_smul,
        coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), h1,
        ← Real.rpow_one (lpNorm (fun x ↦ f x ^ p) (ENNReal.ofReal 1) μ),
        lpNorm_rpow_eq_integral_of_nonneg zero_lt_one
          (hf_nn.mono fun _ hx ↦ Real.rpow_nonneg hx _) hfp_mem]
      simp only [Real.rpow_one]
      rw [lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
      exact mul_div_cancel_right₀ _ (by
        rw [← lpNorm_rpow_eq_integral_of_nonneg hp0 hf_nn hf]
        exact (Real.rpow_pos_of_pos hfn_pos _).ne')
    have hr2 : upperJRatio p μ g f = c⁻¹ := by
      rw [upperJRatio_def, lpNorm_ae_eq h2_ae, lpNorm_const_smul,
        coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le)]
      have hb_ne : lpNorm (fun x ↦ f x ^ (p / (p - 1))) (ENNReal.ofReal (p - 1)) μ ≠ 0 := by
        rw [lpNorm_rpow_conj_sub_one hp1 hf_nn hf.aestronglyMeasurable]
        exact (Real.rpow_pos_of_pos hfn_pos _).ne'
      have h_conj_eq : (fun x ↦ f x ^ conjExpReal p) = fun x ↦ f x ^ (p / (p - 1)) := rfl
      rw [h_conj_eq]
      exact mul_div_cancel_right₀ _ hb_ne
    have hgr : lpNorm g (ENNReal.ofReal p) μ / lpNorm f (ENNReal.ofReal p) μ = c⁻¹ := by
      rw [hfn_eq]
      field_simp [hg_pos.ne', hc_pos.ne']
    have hval : 1 + ((1 + c⁻¹) ^ p - 1 - (c⁻¹) ^ p) / (1 + (c⁻¹) ^ p) =
        (1 + c) ^ p / (1 + c ^ p) := by
      have h1 : 1 + c⁻¹ = (1 + c) / c := by field_simp [hc_pos.ne']; ring
      have h2 : (c⁻¹) ^ p = 1 / c ^ p := by rw [inv_rpow hc_pos.le, one_div]
      rw [h1, h2, Real.div_rpow (by positivity) hc_pos.le]
      have hcp_pos : 0 < c ^ p := Real.rpow_pos_of_pos hc_pos _
      field_simp [hcp_pos.ne', (by positivity : 1 + c ^ p ≠ 0)]
      ring
    refine ⟨?_, ?_⟩
    · rw [lowerJ_def, hr1, hgr, hval]
    · rw [upperJ_def, hr2, hgr, hval]
  rw [hquot_val, h_fg_J.1, h_fg_J.2, h_gf_J.1, h_gf_J.2, max_self, min_self]
  exact ⟨rfl, rfl⟩

end EqualityCases

end Papers.arxiv_2601_21594
