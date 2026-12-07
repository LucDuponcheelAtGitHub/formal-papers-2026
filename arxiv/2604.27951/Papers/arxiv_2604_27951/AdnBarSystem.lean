module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jules Flin, "Stationary Distribution of
   Brownian Motion in the Half-Plane with Two-sided Reflections", arXiv:2604.27951,
   https://arxiv.org/abs/2604.27951. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2604_27951.OriginAsymptotics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stationary BAR to Agmon--Douglis--Nirenberg Elliptic BVP (Remark 2.2)

This module derives the pointwise Agmon--Douglis--Nirenberg (ADN) elliptic boundary value
system `SatisfiesAdnEllipticSystem` from the
stationary Basic Adjoint Relationship (`IsBasicAdjointMeasureTriple`) and Corollary 2.3
(`lateral_density_eq_half_boundary_density`) via smooth polynomial bump integration by parts.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2604_27951

/-! ### 2. Smooth Polynomial Bump and Integration-by-Parts Derivation of ADN System -/

section BarToAdnSystem

/-- Open slit-plane neighborhood $\mathbb{R}^2 \setminus \{(0, y) \mid y \le 0\}$ of the punctured
closed upper half-plane $\mathbb{H}_+ \setminus \{(0, 0)\}$. -/
@[expose] def puncturedHalfPlaneNhd : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∨ p.1 ≠ 0}

lemma isOpen_puncturedHalfPlaneNhd : IsOpen puncturedHalfPlaneNhd :=
  (isOpen_lt continuous_const continuous_snd).union (isOpen_ne_fun continuous_fst continuous_const)

private def bump0 (t : ℝ) : ℝ := if |t| < 1 then (1 - t ^ 2) ^ 3 else 0
private def bump1 (t : ℝ) : ℝ := if |t| < 1 then -6 * t * (1 - t ^ 2) ^ 2 else 0
private def bump2 (t : ℝ) : ℝ := if |t| < 1 then 6 * (1 - t ^ 2) * (5 * t ^ 2 - 1) else 0

private lemma hasDerivAt_bump0 (t : ℝ) : HasDerivAt bump0 (bump1 t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : bump0 =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s ^ 2) ^ 3 := by
      filter_upwards [hopen.mem_nhds hlt] with s (hs : |s| < 1)
      simp [bump0, hs]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) ^ 3) (-6 * t * (1 - t ^ 2) ^ 2) t := by
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).pow 3
      exact h2.congr_deriv (by simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring)
    simpa [bump1, hlt] using hd.congr_of_eventuallyEq hev
  · have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hb0 : bump0 t = 0 := by simp [bump0, heq]
    have hb1 : bump1 t = 0 := by simp [bump1, heq]
    rw [hb1, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun h : ℝ ↦ |h| ^ 2 * |2 * t + h| ^ 3) (fun h ↦ ?_) ?_
    · rw [hb0, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hh : h = 0
      · simp [hh]
      · by_cases hlt : |t + h| < 1
        · have hid : 1 - (t + h) ^ 2 = -h * (2 * t + h) := by linear_combination -hsq
          rw [bump0, ite_eq_left hlt, hid,
            show (-h * (2 * t + h)) ^ 3 = -h ^ 3 * (2 * t + h) ^ 3 by ring,
            show h⁻¹ * (-h ^ 3 * (2 * t + h) ^ 3) = -(h ^ 2 * (2 * t + h) ^ 3) by
              field_simp [hh],
            abs_neg, abs_mul, abs_pow, abs_pow]
        · rw [bump0, ite_eq_right hlt, mul_zero, abs_zero]
          positivity
    · have hc : Continuous (fun h : ℝ ↦ |h| ^ 2 * |2 * t + h| ^ 3) := by fun_prop
      have h0 : |(0 : ℝ)| ^ 2 * |2 * t + 0| ^ 3 = 0 := by simp
      exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : bump0 =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with s (hs : 1 < |s|)
      simp [bump0, not_lt.mpr hs.le]
    have hb1 : bump1 t = 0 := by simp [bump1, not_lt.mpr hgt.le]
    rw [hb1]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump1 (t : ℝ) : HasDerivAt bump1 (bump2 t) t := by
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hev : bump1 =ᶠ[𝓝 t] fun s : ℝ ↦ -6 * s * (1 - s ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with s (hs : |s| < 1)
      simp [bump1, hs]
    have hd : HasDerivAt (fun s : ℝ ↦ -6 * s * (1 - s ^ 2) ^ 2)
        (6 * (1 - t ^ 2) * (5 * t ^ 2 - 1)) t := by
      have h1 := (hasDerivAt_id t).const_mul (-6 : ℝ)
      have h2 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2)).pow 2
      exact (h1.mul h2).congr_deriv (by simp only [Pi.sub_apply, Pi.pow_apply, id_eq]; ring)
    simpa [bump2, hlt] using hd.congr_of_eventuallyEq hev
  · have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hb1 : bump1 t = 0 := by simp [bump1, heq]
    have hb2 : bump2 t = 0 := by simp [bump2, heq]
    rw [hb2, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm
      (a := fun h : ℝ ↦ 6 * |t + h| * |h| * |2 * t + h| ^ 2) (fun h ↦ ?_) ?_
    · rw [hb1, sub_zero, smul_eq_mul, Real.norm_eq_abs]
      by_cases hh : h = 0
      · simp [hh]
      · by_cases hlt : |t + h| < 1
        · have hid : 1 - (t + h) ^ 2 = -h * (2 * t + h) := by linear_combination -hsq
          rw [bump1, ite_eq_left hlt, hid,
            show h⁻¹ * (-6 * (t + h) * (-h * (2 * t + h)) ^ 2) =
              -(6 * (t + h) * h * (2 * t + h) ^ 2) by field_simp [hh],
            abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
        · rw [bump1, ite_eq_right hlt, mul_zero, abs_zero]
          positivity
    · have hc : Continuous (fun h : ℝ ↦ 6 * |t + h| * |h| * |2 * t + h| ^ 2) := by fun_prop
      have h0 : 6 * |t + (0 : ℝ)| * |(0 : ℝ)| * |2 * t + 0| ^ 2 = 0 := by simp
      exact (h0 ▸ hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : bump1 =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with s (hs : 1 < |s|)
      simp [bump1, not_lt.mpr hs.le]
    have hb2 : bump2 t = 0 := by simp [bump2, not_lt.mpr hgt.le]
    rw [hb2]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_bump0 : Continuous bump0 :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bump0 t).continuousAt

private lemma continuous_bump1 : Continuous bump1 :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bump1 t).continuousAt

private lemma continuous_bump2 : Continuous bump2 := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy |t| 1 with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s| < 1} := isOpen_lt continuous_abs continuous_const
    have hc : Continuous (fun s : ℝ ↦ 6 * (1 - s ^ 2) * (5 * s ^ 2 - 1)) := by fun_prop
    exact hc.continuousAt.congr (Filter.eventuallyEq_of_mem (hopen.mem_nhds hlt) fun s hs ↦ by
      simp [bump2, show |s| < 1 from hs])
  · have hsq : t ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    rw [ContinuousAt, show bump2 t = 0 by simp [bump2, heq]]
    refine squeeze_zero_norm (a := fun s : ℝ ↦ |6 * (1 - s ^ 2) * (5 * s ^ 2 - 1)|)
      (fun s ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      by_cases hs : |s| < 1
      · rw [bump2, ite_eq_left hs]
      · rw [bump2, ite_eq_right hs, abs_zero]; positivity
    · have hc : Continuous (fun s : ℝ ↦ |6 * (1 - s ^ 2) * (5 * s ^ 2 - 1)|) := by fun_prop
      have h0 : |6 * (1 - t ^ 2) * (5 * t ^ 2 - 1)| = 0 := by rw [hsq]; norm_num
      exact h0 ▸ hc.continuousAt.tendsto
  · have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem (hopen.mem_nhds hgt) fun s hs ↦ by
        simp [bump2, not_lt.mpr (show 1 < |s| from hs).le])

private lemma bump0_bounds :
    (∀ t : ℝ, 0 ≤ bump0 t ∧ bump0 t ≤ 1) ∧
    (∀ t : ℝ, |bump1 t| ≤ 6) ∧
    (∀ t : ℝ, |bump2 t| ≤ 24) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp [bump0]
    split_ifs with h
    · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp h]
      have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      exact ⟨by positivity, by nlinarith [sq_nonneg (1 - t ^ 2)]⟩
    · norm_num
  · dsimp [bump1]
    split_ifs with h
    · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp h]
      have h2 : (1 - t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t, sq_nonneg (1 - t ^ 2)]
      rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-6 : ℝ) < 0), neg_neg, abs_pow,
        abs_of_nonneg h1]
      nlinarith [h.le, abs_nonneg t]
    · norm_num
  · dsimp [bump2]
    split_ifs with h
    · have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_lt.mp h]
      have h2 : 1 - t ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have h5 : |5 * t ^ 2 - 1| ≤ 4 := abs_le.mpr ⟨by nlinarith [sq_nonneg t], by nlinarith⟩
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg h1]
      nlinarith [abs_nonneg (5 * t ^ 2 - 1)]
    · norm_num

private def bumpScale (c δ x : ℝ) : ℝ := bump0 ((x - c) / δ)
private def bumpScale1 (c δ x : ℝ) : ℝ := δ⁻¹ * bump1 ((x - c) / δ)
private def bumpScale2 (c δ x : ℝ) : ℝ := δ⁻¹ ^ 2 * bump2 ((x - c) / δ)

private lemma bumpScale_props {c δ : ℝ} (hδ : 0 < δ) :
    (∀ x : ℝ, HasDerivAt (bumpScale c δ) (bumpScale1 c δ x) x) ∧
    (∀ x : ℝ, deriv (bumpScale c δ) x = bumpScale1 c δ x) ∧
    (∀ x : ℝ, HasDerivAt (bumpScale1 c δ) (bumpScale2 c δ x) x) ∧
    (∀ x : ℝ, deriv (deriv (bumpScale c δ)) x = bumpScale2 c δ x) ∧
    Continuous (bumpScale c δ) ∧ Continuous (bumpScale1 c δ) ∧ Continuous (bumpScale2 c δ) ∧
    (∀ x : ℝ, x ≤ c - δ ∨ c + δ ≤ x →
      bumpScale c δ x = 0 ∧ bumpScale1 c δ x = 0 ∧ bumpScale2 c δ x = 0) ∧
    bumpScale c δ c = 1 ∧ bumpScale1 c δ c = 0 ∧
    ∫ x in (c - δ)..(c + δ), bumpScale c δ x = (32 / 35 : ℝ) * δ := by
  have hlin : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ (r - c) / δ) δ⁻¹ x := fun x ↦ by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const c).mul_const δ⁻¹
  have hd1 : ∀ x : ℝ, HasDerivAt (bumpScale c δ) (bumpScale1 c δ x) x := fun x ↦ by
    have h := (hasDerivAt_bump0 ((x - c) / δ)).comp x (hlin x)
    exact h.congr_deriv (by dsimp [bumpScale1]; ring)
  have hd1_eq : ∀ x : ℝ, deriv (bumpScale c δ) x = bumpScale1 c δ x := fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (bumpScale1 c δ) (bumpScale2 c δ x) x := fun x ↦ by
    have h := ((hasDerivAt_bump1 ((x - c) / δ)).comp x (hlin x)).const_mul δ⁻¹
    exact h.congr_deriv (by dsimp [bumpScale2]; ring)
  have hd2_eq : ∀ x : ℝ, deriv (deriv (bumpScale c δ)) x = bumpScale2 c δ x := fun x ↦ by
    rw [funext hd1_eq]; exact (hd2 x).deriv
  have hc0 : Continuous (bumpScale c δ) := continuous_bump0.comp (by fun_prop)
  have hc1 : Continuous (bumpScale1 c δ) :=
    continuous_const.mul (continuous_bump1.comp (by fun_prop))
  have hc2 : Continuous (bumpScale2 c δ) :=
    continuous_const.mul (continuous_bump2.comp (by fun_prop))
  have hsupp : ∀ x : ℝ, x ≤ c - δ ∨ c + δ ≤ x →
      bumpScale c δ x = 0 ∧ bumpScale1 c δ x = 0 ∧ bumpScale2 c δ x = 0 := fun x hx ↦ by
    have hge : 1 ≤ |(x - c) / δ| := by
      rw [abs_div, abs_of_pos hδ, one_le_div hδ, le_abs]
      rcases hx with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    have hnot : ¬ |(x - c) / δ| < 1 := not_lt.mpr hge
    simp [bumpScale, bumpScale1, bumpScale2, bump0, bump1, bump2, hnot]
  have hat_c : bumpScale c δ c = 1 ∧ bumpScale1 c δ c = 0 := by
    simp [bumpScale, bumpScale1, bump0, bump1]
  have hint : ∫ x in (c - δ)..(c + δ), bumpScale c δ x = (32 / 35 : ℝ) * δ := by
    let P : ℝ → ℝ := fun t ↦ t - t ^ 3 + (3 / 5 : ℝ) * t ^ 5 - (1 / 7 : ℝ) * t ^ 7
    let G : ℝ → ℝ := fun x ↦ δ * P ((x - c) / δ)
    have hP_d : ∀ t : ℝ, HasDerivAt P ((1 - t ^ 2) ^ 3) t := fun t ↦ by
      dsimp [P]
      have h := (((hasDerivAt_id t).sub ((hasDerivAt_id t).pow 3)).add
        (((hasDerivAt_id t).pow 5).const_mul (3 / 5 : ℝ))).sub
        (((hasDerivAt_id t).pow 7).const_mul (1 / 7 : ℝ))
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hG_d : ∀ x : ℝ, HasDerivAt G ((1 - ((x - c) / δ) ^ 2) ^ 3) x := fun x ↦ by
      have h := ((hP_d ((x - c) / δ)).comp x (hlin x)).const_mul δ
      exact h.congr_deriv (by field_simp [hδ.ne'])
    have heq_on : EqOn (bumpScale c δ) (fun x ↦ (1 - ((x - c) / δ) ^ 2) ^ 3)
        (uIcc (c - δ) (c + δ)) := by
      rw [Set.uIcc_of_le (by linarith)]
      intro x hx
      dsimp [bumpScale, bump0]
      split_ifs with hlt
      · rfl
      · have hle : |(x - c) / δ| ≤ 1 := by
          rw [abs_div, abs_of_pos hδ, div_le_one hδ, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have heq1 : |(x - c) / δ| = 1 := le_antisymm hle (not_lt.mp hlt)
        have hsq : ((x - c) / δ) ^ 2 = 1 := by rw [← sq_abs, heq1, one_pow]
        rw [hsq]; norm_num
    rw [intervalIntegral.integral_congr heq_on,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_d x)
        ((by fun_prop : Continuous fun x : ℝ ↦ (1 - ((x - c) / δ) ^ 2) ^ 3).intervalIntegrable _ _)]
    dsimp [G, P]
    have h1 : (c + δ - c) / δ = 1 := by field_simp [hδ.ne']; ring
    have h2 : (c - δ - c) / δ = -1 := by field_simp [hδ.ne']; ring
    rw [h1, h2]; ring
  exact ⟨hd1, hd1_eq, hd2, hd2_eq, hc0, hc1, hc2, hsupp, hat_c.1, hat_c.2, hint⟩

private lemma partial_derivs_of_contDiffOn2 {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F puncturedHalfPlaneNhd) :
    let dU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ F (r, p.2)) p.1
    let dUU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (r, p.2)) s) p.1
    let dV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ F (p.1, r)) p.2
    let dVV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ F (p.1, r)) s) p.2
    (∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun r : ℝ ↦ F (r, p.2)) (dU p) p.1) ∧
    (∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun s : ℝ ↦ dU (s, p.2)) (dUU p) p.1) ∧
    (∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun r : ℝ ↦ F (p.1, r)) (dV p) p.2) ∧
    (∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun s : ℝ ↦ dV (p.1, s)) (dVV p) p.2) ∧
    ContinuousOn F puncturedHalfPlaneNhd ∧
    ContinuousOn dU puncturedHalfPlaneNhd ∧ ContinuousOn dUU puncturedHalfPlaneNhd ∧
    ContinuousOn dV puncturedHalfPlaneNhd ∧ ContinuousOn dVV puncturedHalfPlaneNhd := by
  intro dU dUU dV dVV
  have hslice_u : ∀ (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ G p →
      HasDerivAt (fun r : ℝ ↦ G (r, p.2)) (fderiv ℝ G p (1, 0)) p.1 := fun G ⟨x, y⟩ hd ↦ by
    have hin : HasFDerivAt (fun r : ℝ ↦ (r, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x := by
      simpa using (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt.add_const ((0 : ℝ), y)
    simpa [Function.comp_def] using (hd.hasFDerivAt.comp x hin).hasDerivAt
  have hslice_v : ∀ (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ G p →
      HasDerivAt (fun r : ℝ ↦ G (p.1, r)) (fderiv ℝ G p (0, 1)) p.2 := fun G ⟨x, y⟩ hd ↦ by
    have hin : HasFDerivAt (fun r : ℝ ↦ (x, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ) y := by
      simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt).const_add (x, (0 : ℝ))
    simpa [Function.comp_def] using (hd.hasFDerivAt.comp y hin).hasDerivAt
  have hdU_hd : ∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun r : ℝ ↦ F (r, p.2)) (dU p) p.1 :=
    fun p hp ↦ by
      have hd := ((hF p hp).contDiffAt
        (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
      have h := hslice_u F p hd
      exact h.congr_deriv (h.deriv.symm)
  have hdU_eq : EqOn dU (fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
      (fderiv ℝ F p)) puncturedHalfPlaneNhd := fun p hp ↦ by
    have hd := ((hF p hp).contDiffAt
      (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
    exact (hslice_u F p hd).deriv
  have hdU_cd1 : ContDiffOn ℝ 1 dU puncturedHalfPlaneNhd := by
    refine ContDiffOn.congr (f := fun q ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ F q))
      (fun p hp ↦ ?_) (fun p hp ↦ hdU_eq hp)
    have hf2 := (hF p hp).contDiffAt (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp p
      (hf2.fderiv_right (𝕜 := ℝ) (m := 1) (by norm_num))).contDiffWithinAt
  have hdUU_hd : ∀ p ∈ puncturedHalfPlaneNhd,
      HasDerivAt (fun s : ℝ ↦ dU (s, p.2)) (dUU p) p.1 := fun p hp ↦ by
    have hd := ((hdU_cd1 p hp).contDiffAt
      (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
    have h := hslice_u dU p hd
    exact h.congr_deriv (h.deriv.symm)
  have hdUU_cont : ContinuousOn dUU puncturedHalfPlaneNhd := by
    refine ContinuousOn.congr (f := fun q ↦
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) (fderiv ℝ dU q))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hf1 := (hdU_cd1 p hp).contDiffAt (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)
      exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff
        (𝕜 := ℝ)).contDiffAt.comp p
        (hf1.fderiv_right (𝕜 := ℝ) (m := 0) (by norm_num))).continuousAt.continuousWithinAt
    · have hd := ((hdU_cd1 p hp).contDiffAt
        (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
      exact (hslice_u dU p hd).deriv
  have hdV_hd : ∀ p ∈ puncturedHalfPlaneNhd, HasDerivAt (fun r : ℝ ↦ F (p.1, r)) (dV p) p.2 :=
    fun p hp ↦ by
      have hd := ((hF p hp).contDiffAt
        (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
      have h := hslice_v F p hd
      exact h.congr_deriv (h.deriv.symm)
  have hdV_eq : EqOn dV (fun p ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
      (fderiv ℝ F p)) puncturedHalfPlaneNhd := fun p hp ↦ by
    have hd := ((hF p hp).contDiffAt
      (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
    exact (hslice_v F p hd).deriv
  have hdV_cd1 : ContDiffOn ℝ 1 dV puncturedHalfPlaneNhd := by
    refine ContDiffOn.congr (f := fun q ↦
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ F q))
      (fun p hp ↦ ?_) (fun p hp ↦ hdV_eq hp)
    have hf2 := (hF p hp).contDiffAt (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp p
      (hf2.fderiv_right (𝕜 := ℝ) (m := 1) (by norm_num))).contDiffWithinAt
  have hdVV_hd : ∀ p ∈ puncturedHalfPlaneNhd,
      HasDerivAt (fun s : ℝ ↦ dV (p.1, s)) (dVV p) p.2 := fun p hp ↦ by
    have hd := ((hdV_cd1 p hp).contDiffAt
      (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
    have h := hslice_v dV p hd
    exact h.congr_deriv (h.deriv.symm)
  have hdVV_cont : ContinuousOn dVV puncturedHalfPlaneNhd := by
    refine ContinuousOn.congr (f := fun q ↦
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) (fderiv ℝ dV q))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · have hf1 := (hdV_cd1 p hp).contDiffAt (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)
      exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff
        (𝕜 := ℝ)).contDiffAt.comp p
        (hf1.fderiv_right (𝕜 := ℝ) (m := 0) (by norm_num))).continuousAt.continuousWithinAt
    · have hd := ((hdV_cd1 p hp).contDiffAt
        (isOpen_puncturedHalfPlaneNhd.mem_nhds hp)).differentiableAt (by norm_num)
      exact (hslice_v dV p hd).deriv
  exact ⟨hdU_hd, hdUU_hd, hdV_hd, hdVV_hd, hF.continuousOn,
    hdU_cd1.continuousOn, hdUU_cont, hdV_cd1.continuousOn, hdVV_cont⟩

private lemma integral_eq_intervalIntegral_of_supp {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsupp : ∀ x : ℝ, x < a ∨ b ≤ x → g x = 0) :
    (∫ x : ℝ, g x) = ∫ x in a..b, g x := by
  have heq : g =ᵐ[volume] Set.indicator (Ioc a b) g := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with x (hxa : x ≠ a)
    by_cases hx : x ∈ Ioc a b
    · exact (Set.indicator_of_mem hx g).symm
    · rw [Set.indicator_of_notMem hx]
      rcases lt_or_gt_of_ne hxa with hlt | hgt
      · exact hsupp x (Or.inl hlt)
      · exact hsupp x (Or.inr (not_lt.mp fun hltb ↦ hx ⟨hgt, hltb.le⟩))
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hab]

private lemma ibp_first {η η' φ φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hη : ∀ x : ℝ, HasDerivAt η (η' x) x) (hη'_cont : Continuous η')
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x) (hφ'_cont : ContinuousOn φ' (Icc a b)) :
    ∫ x in a..b, η' x * φ x = η b * φ b - η a * φ a - ∫ x in a..b, η x * φ' x := by
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun x ↦ (hη x).continuousAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have huIcc : uIcc a b = Icc a b := Set.uIcc_of_le hab
  have hprod := intervalIntegral.integral_deriv_mul_eq_sub
    (u := η) (v := φ) (u' := η') (v' := φ')
    (fun x _ ↦ hη x) (fun x hx ↦ hφ x (huIcc ▸ hx))
    (hη'_cont.intervalIntegrable a b) (hφ'_cont.intervalIntegrable_of_Icc hab)
  have h1 : IntervalIntegrable (fun x ↦ η' x * φ x) volume a b :=
    (hη'_cont.continuousOn.mul hφ_cont).intervalIntegrable_of_Icc hab
  have h2 : IntervalIntegrable (fun x ↦ η x * φ' x) volume a b :=
    (hη_cont.continuousOn.mul hφ'_cont).intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_add h1 h2] at hprod
  linarith

private lemma ibp_second {η η' η'' φ φ' φ'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hη : ∀ x : ℝ, HasDerivAt η (η' x) x) (hη' : ∀ x : ℝ, HasDerivAt η' (η'' x) x)
    (hη''_cont : Continuous η'')
    (hφ : ∀ x ∈ Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Icc a b, HasDerivAt φ' (φ'' x) x)
    (hφ''_cont : ContinuousOn φ'' (Icc a b)) :
    ∫ x in a..b, η'' x * φ x =
      (η' b * φ b - η' a * φ a) - (η b * φ' b - η a * φ' a) + ∫ x in a..b, η x * φ'' x := by
  have hη'_cont : Continuous η' := continuous_iff_continuousAt.mpr fun x ↦ (hη' x).continuousAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun x hx ↦ (hφ' x hx).continuousAt.continuousWithinAt
  rw [ibp_first hab hη' hη''_cont hφ hφ'_cont, ibp_first hab hη hη'_cont hφ' hφ''_cont]
  ring

private lemma eq_zero_of_bump_integral_zero_1d {g : ℝ → ℝ} {u₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hg : ContinuousOn g (Icc (u₀ - δ₀) (u₀ + δ₀)))
    (hint : ∀ δ ∈ Ioo 0 δ₀, ∫ u in (u₀ - δ)..(u₀ + δ), bumpScale u₀ δ u * g u = 0) :
    g u₀ = 0 := by
  have hnonpos : ∀ h : ℝ → ℝ, ContinuousOn h (Icc (u₀ - δ₀) (u₀ + δ₀)) →
      (∀ δ ∈ Ioo 0 δ₀, ∫ u in (u₀ - δ)..(u₀ + δ), bumpScale u₀ δ u * h u = 0) → h u₀ ≤ 0 := by
    intro h hh hz
    by_contra hpos_not
    have hpos : 0 < h u₀ := not_le.mp hpos_not
    have hh_at : ContinuousAt h u₀ :=
      (hh u₀ ⟨by linarith, by linarith⟩).continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨r, hr_pos, hr_bd⟩ := Metric.continuousAt_iff.mp hh_at (h u₀ / 2) (half_pos hpos)
    set δ : ℝ := min (δ₀ / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hr_pos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    obtain ⟨_, _, _, _, hc0, _, _, _, _, _, hint_b⟩ := bumpScale_props (c := u₀) hδ_pos
    have hle_on : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ),
        bumpScale u₀ δ u * (h u₀ / 2) ≤ bumpScale u₀ δ u * h u := fun u hu ↦ by
      have hdist : dist u u₀ < r := by
        rw [Real.dist_eq, abs_lt]
        have hδr : δ ≤ r / 2 := min_le_right _ _
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hhu : h u₀ / 2 ≤ h u := by
        have hd := hr_bd hdist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      exact mul_le_mul_of_nonneg_left hhu (bump0_bounds.1 _).1
    have hh_sub : ContinuousOn h (Icc (u₀ - δ) (u₀ + δ)) :=
      hh.mono fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hi_rhs : IntervalIntegrable (fun u ↦ bumpScale u₀ δ u * h u) volume (u₀ - δ) (u₀ + δ) :=
      (hc0.continuousOn.mul hh_sub).intervalIntegrable_of_Icc (by linarith)
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      ((hc0.intervalIntegrable (μ := volume) _ _).mul_const (h u₀ / 2)) hi_rhs hle_on
    rw [intervalIntegral.integral_mul_const, hint_b, hz δ ⟨hδ_pos, hδ_lt⟩] at hmono
    have hgt : 0 < ((32 / 35 : ℝ) * δ) * (h u₀ / 2) := by positivity
    linarith
  have hle : g u₀ ≤ 0 := hnonpos g hg hint
  have hge : -g u₀ ≤ 0 := hnonpos (fun u ↦ -g u) hg.neg fun δ hδ ↦ by
    have heq : (fun u : ℝ ↦ bumpScale u₀ δ u * -g u) = fun u ↦ -(bumpScale u₀ δ u * g u) :=
      funext fun _ ↦ mul_neg _ _
    rw [heq, intervalIntegral.integral_neg, hint δ hδ, neg_zero]
  linarith

private lemma intervalIntegral_swap {G : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hG : ContinuousOn G (Icc a b ×ˢ Icc c d)) :
    (∫ u in a..b, ∫ v in c..d, G (u, v)) = ∫ v in c..d, ∫ u in a..b, G (u, v) := by
  have hint_K : IntegrableOn G (Icc a b ×ˢ Icc c d) volume :=
    hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_S : Integrable G
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_K.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  exact (integral_prod G hint_S).symm.trans (integral_prod_symm G hint_S)

private lemma eq_zero_of_bump_integral_zero_2d {g : ℝ × ℝ → ℝ} {u₀ v₀ δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hg : ContinuousOn g (Icc (u₀ - δ₀) (u₀ + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)))
    (hint : ∀ δ ∈ Ioo 0 δ₀, ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (v₀ - δ)..(v₀ + δ),
      bumpScale u₀ δ u * bumpScale v₀ δ v * g (u, v) = 0) :
    g (u₀, v₀) = 0 := by
  have hnonpos : ∀ h : ℝ × ℝ → ℝ,
      ContinuousOn h (Icc (u₀ - δ₀) (u₀ + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀)) →
      (∀ δ ∈ Ioo 0 δ₀, ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (v₀ - δ)..(v₀ + δ),
        bumpScale u₀ δ u * bumpScale v₀ δ v * h (u, v) = 0) →
      h (u₀, v₀) ≤ 0 := by
    intro h hh hz
    by_contra hpos_not
    have hpos : 0 < h (u₀, v₀) := not_le.mp hpos_not
    have hnhds : Icc (u₀ - δ₀) (u₀ + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) ∈ 𝓝 (u₀, v₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
        (Icc_mem_nhds (by linarith) (by linarith))
    have hh_at : ContinuousAt h (u₀, v₀) :=
      (hh (u₀, v₀) ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩).continuousAt hnhds
    obtain ⟨r, hr_pos, hr_bd⟩ :=
      Metric.continuousAt_iff.mp hh_at (h (u₀, v₀) / 2) (half_pos hpos)
    set δ : ℝ := min (δ₀ / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hr_pos)
    have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
    obtain ⟨_, _, _, _, hc_u, _, _, _, _, _, hint_bu⟩ := bumpScale_props (c := u₀) hδ_pos
    obtain ⟨_, _, _, _, hc_v, _, _, _, _, _, hint_bv⟩ := bumpScale_props (c := v₀) hδ_pos
    set Kδ : Set (ℝ × ℝ) := Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (v₀ - δ) (v₀ + δ)
    set Sδ : Set (ℝ × ℝ) := Ioc (u₀ - δ) (u₀ + δ) ×ˢ Ioc (v₀ - δ) (v₀ + δ)
    have hsub_K : Kδ ⊆ Icc (u₀ - δ₀) (u₀ + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) :=
      fun p hp ↦ ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hsub_S : Sδ ⊆ Kδ := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    let L : ℝ × ℝ → ℝ := fun p ↦
      bumpScale u₀ δ p.1 * bumpScale v₀ δ p.2 * (h (u₀, v₀) / 2)
    let R : ℝ × ℝ → ℝ := fun p ↦ bumpScale u₀ δ p.1 * bumpScale v₀ δ p.2 * h p
    have hL_cont : ContinuousOn L Kδ :=
      (((hc_u.comp continuous_fst).mul (hc_v.comp continuous_snd)).continuousOn).mul
        (continuousOn_const (c := h (u₀, v₀) / 2))
    have hR_cont : ContinuousOn R Kδ :=
      (((hc_u.comp continuous_fst).mul (hc_v.comp continuous_snd)).continuousOn).mul
        (hh.mono hsub_K)
    have hfub : ∀ Φ : ℝ × ℝ → ℝ, ContinuousOn Φ Kδ →
        (∫ p in Sδ, Φ p ∂volume) =
          ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (v₀ - δ)..(v₀ + δ), Φ (u, v) := fun Φ hΦ ↦ by
      have hp : Integrable Φ
          ((volume.restrict (Ioc (u₀ - δ) (u₀ + δ))).prod
            (volume.restrict (Ioc (v₀ - δ) (v₀ + δ)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hΦ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_S
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod Φ hp]
      simp only [intervalIntegral.integral_of_le (by linarith : u₀ - δ ≤ u₀ + δ),
        intervalIntegral.integral_of_le (by linarith : v₀ - δ ≤ v₀ + δ)]
    have hle_S : ∀ p ∈ Sδ, L p ≤ R p := fun p hp ↦ by
      have hpK : p ∈ Kδ := hsub_S hp
      have hδr : δ ≤ r / 2 := min_le_right _ _
      have hdu : dist p.1 u₀ < r := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hpK.1.1], by linarith [hpK.1.2]⟩
      have hdv : dist p.2 v₀ < r := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hpK.2.1], by linarith [hpK.2.2]⟩
      have hdp : dist p (u₀, v₀) < r := by
        rw [Prod.dist_eq]; exact max_lt hdu hdv
      have hhp : h (u₀, v₀) / 2 ≤ h p := by
        have hd := hr_bd hdp
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      exact mul_le_mul_of_nonneg_left hhp
        (mul_nonneg (bump0_bounds.1 _).1 (bump0_bounds.1 _).1)
    have hmono := setIntegral_mono_on
      ((hL_cont.integrableOn_compact (μ := volume)
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_S)
      ((hR_cont.integrableOn_compact (μ := volume)
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_S)
      (measurableSet_Ioc.prod measurableSet_Ioc) hle_S
    rw [hfub L hL_cont, hfub R hR_cont, hz δ ⟨hδ_pos, hδ_lt⟩] at hmono
    have hL_val : (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (v₀ - δ)..(v₀ + δ), L (u, v)) =
        ((32 / 35 : ℝ) * δ) * ((32 / 35 : ℝ) * δ) * (h (u₀, v₀) / 2) := by
      have hin : ∀ u : ℝ, (∫ v in (v₀ - δ)..(v₀ + δ), L (u, v)) =
          bumpScale u₀ δ u * (((32 / 35 : ℝ) * δ) * (h (u₀, v₀) / 2)) := fun u ↦ by
        have heq : (fun v : ℝ ↦ L (u, v)) =
            fun v : ℝ ↦ (bumpScale u₀ δ u * (h (u₀, v₀) / 2)) * bumpScale v₀ δ v :=
          funext fun _ ↦ by dsimp [L]; ring
        rw [heq, intervalIntegral.integral_const_mul, hint_bv]
        ring
      simp_rw [hin, intervalIntegral.integral_mul_const, hint_bu]
      ring
    rw [hL_val] at hmono
    have hgt : 0 < ((32 / 35 : ℝ) * δ) * ((32 / 35 : ℝ) * δ) * (h (u₀, v₀) / 2) := by positivity
    linarith
  have hle : g (u₀, v₀) ≤ 0 := hnonpos g hg hint
  have hge : -g (u₀, v₀) ≤ 0 := hnonpos (fun p ↦ -g p) hg.neg fun δ hδ ↦ by
    have hin : ∀ u : ℝ, (∫ v in (v₀ - δ)..(v₀ + δ),
        bumpScale u₀ δ u * bumpScale v₀ δ v * -g (u, v)) =
        -∫ v in (v₀ - δ)..(v₀ + δ), bumpScale u₀ δ u * bumpScale v₀ δ v * g (u, v) := fun u ↦ by
      have heq : (fun v : ℝ ↦ bumpScale u₀ δ u * bumpScale v₀ δ v * -g (u, v)) =
          fun v ↦ -(bumpScale u₀ δ u * bumpScale v₀ δ v * g (u, v)) :=
        funext fun _ ↦ mul_neg _ _
      rw [heq, intervalIntegral.integral_neg]
    simp_rw [hin, intervalIntegral.integral_neg, hint δ hδ, neg_zero]
  linarith

private lemma bar_product_bump {rPos rNeg mu1 mu2 : ℝ}
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    (pi : ℝ → ℝ → ℝ) (piPos piNeg : ℝ → ℝ)
    (hπ_eq : πMeasure = volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (pi p.1 p.2)))
    (hπ_meas : Measurable (fun p : ℝ × ℝ ↦ pi p.1 p.2))
    (hπ_nonneg : ∀ u v : ℝ, 0 ≤ pi u v)
    (hpiPos_meas : Measurable piPos) (hpiNeg_meas : Measurable piNeg)
    (hpiPos_int : Integrable piPos) (hpiNeg_int : Integrable piNeg)
    (hpiPos_nonneg : ∀ u, 0 ≤ piPos u) (hpiNeg_nonneg : ∀ u, 0 ≤ piNeg u)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u)))
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u))))
    {c₁ δ₁ c₂ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    let L_real : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2 +
        bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2) +
      mu1 * (bumpScale1 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2) +
      mu2 * (bumpScale c₁ δ₁ p.1 * bumpScale1 c₂ δ₂ p.2)
    let bPos_real : ℝ → ℝ := fun u ↦
      rPos * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0) +
        bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0
    let bNeg_real : ℝ → ℝ := fun u ↦
      rNeg * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0) +
        bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0
    (∫ u : ℝ, ∫ v : ℝ, L_real (u, v) * pi u v) +
      (∫ u : ℝ, bPos_real u * piPos u) +
      (∫ u : ℝ, bNeg_real u * piNeg u) = 0 := by
  intro L_real bPos_real bNeg_real
  obtain ⟨hd1_u, _, hd2_u, _, hc0_u, hc1_u, hc2_u, _, _, _, _⟩ :=
    bumpScale_props (c := c₁) hδ₁
  obtain ⟨hd1_v, _, hd2_v, _, hc0_v, hc1_v, hc2_v, _, _, _, _⟩ :=
    bumpScale_props (c := c₂) hδ₂
  let πPos := volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u))
  let πNeg := volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u))
  have : IsFiniteMeasure πPos := isFiniteMeasure_withDensity_ofReal hpiPos_int.2
  have : IsFiniteMeasure πNeg := isFiniteMeasure_withDensity_ofReal hpiNeg_int.2
  let f : ℝ × ℝ → ℂ := fun p ↦ ((bumpScale c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2 : ℝ) : ℂ)
  let Lf : ℝ × ℝ → ℂ := fun p ↦ (L_real p : ℂ)
  let bPos : ℝ → ℂ := fun u ↦ (bPos_real u : ℂ)
  let bNeg : ℝ → ℂ := fun u ↦ (bNeg_real u : ℂ)
  have hdf_u1 : ∀ u v : ℝ,
      deriv (fun r : ℝ ↦ f (r, v)) u = ((bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ v : ℝ) : ℂ) :=
    fun u v ↦ (((hd1_u u).mul_const (bumpScale c₂ δ₂ v)).ofReal_comp).deriv
  have hdf_u2 : ∀ u v : ℝ,
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u =
        ((bumpScale2 c₁ δ₁ u * bumpScale c₂ δ₂ v : ℝ) : ℂ) := fun u v ↦ by
    rw [funext fun s ↦ hdf_u1 s v]
    exact (((hd2_u u).mul_const (bumpScale c₂ δ₂ v)).ofReal_comp).deriv
  have hdf_v1 : ∀ u v : ℝ,
      deriv (fun r : ℝ ↦ f (u, r)) v = ((bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ v : ℝ) : ℂ) :=
    fun u v ↦ (((hd1_v v).const_mul (bumpScale c₁ δ₁ u)).ofReal_comp).deriv
  have hdf_v2 : ∀ u v : ℝ,
      deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v =
        ((bumpScale c₁ δ₁ u * bumpScale2 c₂ δ₂ v : ℝ) : ℂ) := fun u v ↦ by
    rw [funext fun s ↦ hdf_v1 u s]
    exact (((hd2_v v).const_mul (bumpScale c₁ δ₁ u)).ofReal_comp).deriv
  have hLf_eq : ∀ u v : ℝ, Lf (u, v) =
      (1 / 2 : ℂ) * (deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (r, v)) s) u +
        deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ f (u, r)) s) v) +
      (mu1 : ℂ) * deriv (fun r : ℝ ↦ f (r, v)) u +
      (mu2 : ℂ) * deriv (fun r : ℝ ↦ f (u, r)) v := fun u v ↦ by
    rw [hdf_u2, hdf_v2, hdf_u1, hdf_v1]
    dsimp [Lf, L_real]; push_cast; ring
  have hbPos_eq : ∀ u : ℝ, bPos u =
      (rPos : ℂ) * deriv (fun r : ℝ ↦ f (r, 0)) u + deriv (fun r : ℝ ↦ f (u, r)) 0 := fun u ↦ by
    rw [hdf_u1, hdf_v1]; dsimp [bPos, bPos_real]; push_cast; ring
  have hbNeg_eq : ∀ u : ℝ, bNeg u =
      (rNeg : ℂ) * deriv (fun r : ℝ ↦ f (r, 0)) u + deriv (fun r : ℝ ↦ f (u, r)) 0 := fun u ↦ by
    rw [hdf_u1, hdf_v1]; dsimp [bNeg, bNeg_real]; push_cast; ring
  obtain ⟨hb0, hb1, hb2⟩ := bump0_bounds
  have hbs0_u : ∀ x : ℝ, |bumpScale c₁ δ₁ x| ≤ 1 := fun x ↦ by
    rw [bumpScale, abs_of_nonneg (hb0 _).1]; exact (hb0 _).2
  have hbs1_u : ∀ x : ℝ, |bumpScale1 c₁ δ₁ x| ≤ 6 * δ₁⁻¹ := fun x ↦ by
    rw [bumpScale1, abs_mul, abs_of_pos (inv_pos.mpr hδ₁)]
    nlinarith [hb1 ((x - c₁) / δ₁), inv_pos.mpr hδ₁]
  have hbs2_u : ∀ x : ℝ, |bumpScale2 c₁ δ₁ x| ≤ 24 * (δ₁⁻¹ ^ 2) := fun x ↦ by
    rw [bumpScale2, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ₁)]
    nlinarith [hb2 ((x - c₁) / δ₁), sq_nonneg δ₁⁻¹]
  have hbs0_v : ∀ x : ℝ, |bumpScale c₂ δ₂ x| ≤ 1 := fun x ↦ by
    rw [bumpScale, abs_of_nonneg (hb0 _).1]; exact (hb0 _).2
  have hbs1_v : ∀ x : ℝ, |bumpScale1 c₂ δ₂ x| ≤ 6 * δ₂⁻¹ := fun x ↦ by
    rw [bumpScale1, abs_mul, abs_of_pos (inv_pos.mpr hδ₂)]
    nlinarith [hb1 ((x - c₂) / δ₂), inv_pos.mpr hδ₂]
  have hbs2_v : ∀ x : ℝ, |bumpScale2 c₂ δ₂ x| ≤ 24 * (δ₂⁻¹ ^ 2) := fun x ↦ by
    rw [bumpScale2, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr hδ₂)]
    nlinarith [hb2 ((x - c₂) / δ₂), sq_nonneg δ₂⁻¹]
  set ML : ℝ := 12 * (δ₁⁻¹ ^ 2 + δ₂⁻¹ ^ 2) + 6 * |mu1| * δ₁⁻¹ + 6 * |mu2| * δ₂⁻¹
  have hL_bd : ∀ p : ℝ × ℝ, |L_real p| ≤ ML := fun p ↦ by
    dsimp [L_real, ML]
    have h1 : |bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2| ≤ 24 * δ₁⁻¹ ^ 2 := by
      rw [abs_mul]; nlinarith [hbs2_u p.1, hbs0_v p.2, abs_nonneg (bumpScale2 c₁ δ₁ p.1)]
    have h2 : |bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2| ≤ 24 * δ₂⁻¹ ^ 2 := by
      rw [abs_mul]; nlinarith [hbs0_u p.1, hbs2_v p.2, abs_nonneg (bumpScale2 c₂ δ₂ p.2)]
    have h3 : |mu1 * (bumpScale1 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2)| ≤ 6 * |mu1| * δ₁⁻¹ := by
      rw [abs_mul, abs_mul]
      have hp : |bumpScale1 c₁ δ₁ p.1| * |bumpScale c₂ δ₂ p.2| ≤ 6 * δ₁⁻¹ := by
        nlinarith [hbs1_u p.1, hbs0_v p.2, abs_nonneg (bumpScale1 c₁ δ₁ p.1)]
      nlinarith [abs_nonneg mu1]
    have h4 : |mu2 * (bumpScale c₁ δ₁ p.1 * bumpScale1 c₂ δ₂ p.2)| ≤ 6 * |mu2| * δ₂⁻¹ := by
      rw [abs_mul, abs_mul]
      have hp : |bumpScale c₁ δ₁ p.1| * |bumpScale1 c₂ δ₂ p.2| ≤ 6 * δ₂⁻¹ := by
        nlinarith [hbs0_u p.1, hbs1_v p.2, abs_nonneg (bumpScale1 c₂ δ₂ p.2)]
      nlinarith [abs_nonneg mu2]
    have ht1 := abs_add_le
      ((1 / 2 : ℝ) * (bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2 +
        bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2) +
        mu1 * (bumpScale1 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2))
      (mu2 * (bumpScale c₁ δ₁ p.1 * bumpScale1 c₂ δ₂ p.2))
    have ht2 := abs_add_le
      ((1 / 2 : ℝ) * (bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2 +
        bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2))
      (mu1 * (bumpScale1 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2))
    have ht3 : |(1 / 2 : ℝ) * (bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2 +
        bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2)| ≤
        12 * (δ₁⁻¹ ^ 2 + δ₂⁻¹ ^ 2) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (bumpScale2 c₁ δ₁ p.1 * bumpScale c₂ δ₂ p.2)
        (bumpScale c₁ δ₁ p.1 * bumpScale2 c₂ δ₂ p.2)]
    linarith
  set MP : ℝ := 6 * |rPos| * δ₁⁻¹ + 6 * δ₂⁻¹
  have hbP_bd : ∀ u : ℝ, |bPos_real u| ≤ MP := fun u ↦ by
    dsimp [bPos_real, MP]
    have h1 : |rPos * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0)| ≤ 6 * |rPos| * δ₁⁻¹ := by
      rw [abs_mul, abs_mul]
      have hp : |bumpScale1 c₁ δ₁ u| * |bumpScale c₂ δ₂ 0| ≤ 6 * δ₁⁻¹ := by
        nlinarith [hbs1_u u, hbs0_v 0, abs_nonneg (bumpScale1 c₁ δ₁ u)]
      nlinarith [abs_nonneg rPos]
    have h2 : |bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0| ≤ 6 * δ₂⁻¹ := by
      rw [abs_mul]; nlinarith [hbs0_u u, hbs1_v 0, abs_nonneg (bumpScale1 c₂ δ₂ 0)]
    linarith [abs_add_le (rPos * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0))
      (bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0)]
  set MN : ℝ := 6 * |rNeg| * δ₁⁻¹ + 6 * δ₂⁻¹
  have hbN_bd : ∀ u : ℝ, |bNeg_real u| ≤ MN := fun u ↦ by
    dsimp [bNeg_real, MN]
    have h1 : |rNeg * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0)| ≤ 6 * |rNeg| * δ₁⁻¹ := by
      rw [abs_mul, abs_mul]
      have hp : |bumpScale1 c₁ δ₁ u| * |bumpScale c₂ δ₂ 0| ≤ 6 * δ₁⁻¹ := by
        nlinarith [hbs1_u u, hbs0_v 0, abs_nonneg (bumpScale1 c₁ δ₁ u)]
      nlinarith [abs_nonneg rNeg]
    have h2 : |bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0| ≤ 6 * δ₂⁻¹ := by
      rw [abs_mul]; nlinarith [hbs0_u u, hbs1_v 0, abs_nonneg (bumpScale1 c₂ δ₂ 0)]
    linarith [abs_add_le (rNeg * (bumpScale1 c₁ δ₁ u * bumpScale c₂ δ₂ 0))
      (bumpScale c₁ δ₁ u * bumpScale1 c₂ δ₂ 0)]
  have hL_cont : Continuous L_real := by
    dsimp [L_real]
    exact (((continuous_const.mul ((hc2_u.comp continuous_fst).mul (hc0_v.comp continuous_snd)
      |>.add ((hc0_u.comp continuous_fst).mul (hc2_v.comp continuous_snd)))).add
      (continuous_const.mul ((hc1_u.comp continuous_fst).mul (hc0_v.comp continuous_snd)))).add
      (continuous_const.mul ((hc0_u.comp continuous_fst).mul (hc1_v.comp continuous_snd))))
  have hbP_cont : Continuous bPos_real := by
    dsimp [bPos_real]
    exact (continuous_const.mul (hc1_u.mul continuous_const)).add (hc0_u.mul continuous_const)
  have hbN_cont : Continuous bNeg_real := by
    dsimp [bNeg_real]
    exact (continuous_const.mul (hc1_u.mul continuous_const)).add (hc0_u.mul continuous_const)
  have hL_int : Integrable L_real πMeasure :=
    (integrable_const ML).mono' hL_cont.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hL_bd p)
  have hbP_int : Integrable bPos_real πPos :=
    (integrable_const MP).mono' hbP_cont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hbP_bd u)
  have hbN_int : Integrable bNeg_real πNeg :=
    (integrable_const MN).mono' hbN_cont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact hbN_bd u)
  have hcd_bump : ∀ {c δ : ℝ}, 0 < δ → ContDiff ℝ 2 (bumpScale c δ) := fun {c δ} hδ ↦ by
    obtain ⟨hd1, hd1_eq, hd2, _, _, _, hc2, _, _, _, _⟩ := bumpScale_props (c := c) hδ
    have hcd1 : ContDiff ℝ 1 (bumpScale1 c δ) :=
      contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd2 x).differentiableAt,
        (funext fun x ↦ (hd2 x).deriv) ▸ hc2⟩
    exact (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun x ↦ (hd1 x).differentiableAt, by simp, (funext hd1_eq) ▸ hcd1⟩
  have hf_cb2 : IsCb2TestFun f := by
    refine isCb2TestFun_of_bounded_support ?_ ⟨max (|c₁| + δ₁) (|c₂| + δ₂), fun p hp ↦ ?_⟩
    · exact Complex.ofRealCLM.contDiff.comp
        (((hcd_bump hδ₁).comp contDiff_fst).mul ((hcd_bump hδ₂).comp contDiff_snd))
    · have hnorm_gt : |c₁| + δ₁ < |p.1| ∨ |c₂| + δ₂ < |p.2| := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp
        rcases lt_max_iff.mp hp with h1 | h2
        · exact Or.inl (lt_of_le_of_lt (le_max_left _ _) h1)
        · exact Or.inr (lt_of_le_of_lt (le_max_right _ _) h2)
      obtain ⟨_, _, _, _, _, _, _, hsupp_u, _, _, _⟩ := bumpScale_props (c := c₁) hδ₁
      obtain ⟨_, _, _, _, _, _, _, hsupp_v, _, _, _⟩ := bumpScale_props (c := c₂) hδ₂
      rcases hnorm_gt with h1 | h2
      · have hu : p.1 ≤ c₁ - δ₁ ∨ c₁ + δ₁ ≤ p.1 := by
          rcases le_or_gt 0 p.1 with hnn | hneg
          · right; rw [abs_of_nonneg hnn] at h1; linarith [le_abs_self c₁]
          · left; rw [abs_of_neg hneg] at h1; linarith [neg_le_abs c₁]
        simp [f, (hsupp_u p.1 hu).1]
      · have hv : p.2 ≤ c₂ - δ₂ ∨ c₂ + δ₂ ≤ p.2 := by
          rcases le_or_gt 0 p.2 with hnn | hneg
          · right; rw [abs_of_nonneg hnn] at h2; linarith [le_abs_self c₂]
          · left; rw [abs_of_neg hneg] at h2; linarith [neg_le_abs c₂]
        simp [f, (hsupp_v p.2 hv).1]
  have h0_c := hbar f Lf bPos bNeg hf_cb2 hLf_eq hbPos_eq hbNeg_eq
    hL_int.ofReal hbP_int.ofReal hbN_int.ofReal
  have hc1 : (∫ p : ℝ × ℝ, Lf p ∂πMeasure) = ((∫ p : ℝ × ℝ, L_real p ∂πMeasure : ℝ) : ℂ) := by
    simpa only [Lf, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hL_int
  have hc2 : (∫ u : ℝ, bPos u ∂πPos) = ((∫ u : ℝ, bPos_real u ∂πPos : ℝ) : ℂ) := by
    simpa only [bPos, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hbP_int
  have hc3 : (∫ u : ℝ, bNeg u ∂πNeg) = ((∫ u : ℝ, bNeg_real u ∂πNeg : ℝ) : ℂ) := by
    simpa only [bNeg, Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hbN_int
  rw [hc1, hc2, hc3] at h0_c
  have h0_r : (∫ p : ℝ × ℝ, L_real p ∂πMeasure) +
      (∫ u : ℝ, bPos_real u ∂πPos) + (∫ u : ℝ, bNeg_real u ∂πNeg) = 0 :=
    Complex.ofReal_injective (by push_cast; simpa using h0_c)
  have hwd1 : (∫ p : ℝ × ℝ, L_real p ∂πMeasure) = ∫ p : ℝ × ℝ, L_real p * pi p.1 p.2 ∂volume := by
    rw [hπ_eq, integral_withDensity_eq_integral_toReal_smul hπ_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hπ_nonneg p.1 p.2), smul_eq_mul, mul_comm]
  have hwd2 : (∫ u : ℝ, bPos_real u ∂πPos) = ∫ u : ℝ, bPos_real u * piPos u ∂volume := by
    dsimp [πPos]
    rw [integral_withDensity_eq_integral_toReal_smul hpiPos_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hpiPos_nonneg u), smul_eq_mul, mul_comm]
  have hwd3 : (∫ u : ℝ, bNeg_real u ∂πNeg) = ∫ u : ℝ, bNeg_real u * piNeg u ∂volume := by
    dsimp [πNeg]
    rw [integral_withDensity_eq_integral_toReal_smul hpiNeg_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hpiNeg_nonneg u), smul_eq_mul, mul_comm]
  have hpi_int : Integrable (fun p : ℝ × ℝ ↦ pi p.1 p.2) volume := by
    refine ⟨hπ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p : ℝ × ℝ ↦ hπ_nonneg p.1 p.2)]
    have hlt : πMeasure univ < ⊤ := measure_lt_top πMeasure univ
    simpa [hπ_eq, withDensity_apply _ MeasurableSet.univ] using hlt
  have hLpi_int : Integrable (fun p : ℝ × ℝ ↦ L_real p * pi p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine (hpi_int.const_mul ML).mono'
      (hL_cont.measurable.mul hπ_meas).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hπ_nonneg p.1 p.2)]
    exact mul_le_mul_of_nonneg_right (hL_bd p) (hπ_nonneg p.1 p.2)
  rw [hwd1, hwd2, hwd3, Measure.volume_eq_prod,
    integral_prod (fun p : ℝ × ℝ ↦ L_real p * pi p.1 p.2) hLpi_int] at h0_r
  exact h0_r

private lemma ibp_rect_pde {mu1 mu2 u₀ δ c₂ δ₂ a b : ℝ} {πFn : ℝ × ℝ → ℝ}
    (hπ_smooth : ContDiffOn ℝ 2 πFn puncturedHalfPlaneNhd)
    (hδ : 0 < δ) (hδ₂ : 0 < δ₂) (hab : a < b)
    (hK_sub : Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc a b ⊆ puncturedHalfPlaneNhd)
    (hb1_a : bumpScale1 c₂ δ₂ a = 0)
    (hb0_b : bumpScale c₂ δ₂ b = 0) (hb1_b : bumpScale1 c₂ δ₂ b = 0) :
    let dU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ πFn (r, p.2)) p.1
    let dUU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (r, p.2)) s) p.1
    let dV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ πFn (p.1, r)) p.2
    let dVV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (p.1, r)) s) p.2
    let L_real : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (bumpScale2 u₀ δ p.1 * bumpScale c₂ δ₂ p.2 +
        bumpScale u₀ δ p.1 * bumpScale2 c₂ δ₂ p.2) +
      mu1 * (bumpScale1 u₀ δ p.1 * bumpScale c₂ δ₂ p.2) +
      mu2 * (bumpScale u₀ δ p.1 * bumpScale1 c₂ δ₂ p.2)
    let pdeOp : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (dUU p + dVV p) - (mu1 * dU p + mu2 * dV p)
    (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, L_real (u, v) * πFn (u, v)) =
      (∫ u in (u₀ - δ)..(u₀ + δ),
        bumpScale u₀ δ u * (bumpScale c₂ δ₂ a * ((1 / 2 : ℝ) * dV (u, a) - mu2 * πFn (u, a)))) +
      (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b,
        bumpScale u₀ δ u * bumpScale c₂ δ₂ v * pdeOp (u, v)) := by
  intro dU dUU dV dVV L_real pdeOp
  obtain ⟨hdU, hdUU, hdV, hdVV, hF_c, hdU_c, hdUU_c, hdV_c, hdVV_c⟩ :=
    partial_derivs_of_contDiffOn2 hπ_smooth
  obtain ⟨hd1_u, _, hd2_u, _, hc0_u, hc1_u, hc2_u, hsupp_u, _, _, _⟩ :=
    bumpScale_props (c := u₀) hδ
  obtain ⟨hd1_v, _, hd2_v, _, hc0_v, hc1_v, hc2_v, _, _, _, _⟩ :=
    bumpScale_props (c := c₂) hδ₂
  obtain ⟨hbu0_a, hbu1_a, _⟩ := hsupp_u (u₀ - δ) (Or.inl le_rfl)
  obtain ⟨hbu0_b, hbu1_b, _⟩ := hsupp_u (u₀ + δ) (Or.inr le_rfl)
  have hu_le : u₀ - δ ≤ u₀ + δ := by linarith
  have hab_le : a ≤ b := hab.le
  set K := Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc a b
  set S := Ioc (u₀ - δ) (u₀ + δ) ×ˢ Ioc a b
  have hsub_S : S ⊆ K := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hfub : ∀ Φ : ℝ × ℝ → ℝ, ContinuousOn Φ K →
      (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, Φ (u, v)) = ∫ p in S, Φ p ∂volume :=
    fun Φ hΦ ↦ by
      have hp : Integrable Φ
          ((volume.restrict (Ioc (u₀ - δ) (u₀ + δ))).prod (volume.restrict (Ioc a b))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact (hΦ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_S
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod Φ hp]
      simp only [intervalIntegral.integral_of_le hu_le, intervalIntegral.integral_of_le hab_le]
  let GU : ℝ × ℝ → ℝ := fun p ↦
    ((1 / 2 : ℝ) * (bumpScale2 u₀ δ p.1 * bumpScale c₂ δ₂ p.2) +
      mu1 * (bumpScale1 u₀ δ p.1 * bumpScale c₂ δ₂ p.2)) * πFn p
  let GV : ℝ × ℝ → ℝ := fun p ↦
    ((1 / 2 : ℝ) * (bumpScale u₀ δ p.1 * bumpScale2 c₂ δ₂ p.2) +
      mu2 * (bumpScale u₀ δ p.1 * bumpScale1 c₂ δ₂ p.2)) * πFn p
  let RU : ℝ × ℝ → ℝ := fun p ↦
    bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * ((1 / 2 : ℝ) * dUU p - mu1 * dU p)
  let RV : ℝ × ℝ → ℝ := fun p ↦
    bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * ((1 / 2 : ℝ) * dVV p - mu2 * dV p)
  let B : ℝ → ℝ := fun u ↦
    bumpScale u₀ δ u * (bumpScale c₂ δ₂ a * ((1 / 2 : ℝ) * dV (u, a) - mu2 * πFn (u, a)))
  let B2 : ℝ × ℝ → ℝ := fun p ↦ (b - a)⁻¹ * B p.1
  have hGU_c : ContinuousOn GU K :=
    (((continuousOn_const.mul ((hc2_u.comp continuous_fst).continuousOn.mul
      (hc0_v.comp continuous_snd).continuousOn)).add
      (continuousOn_const.mul ((hc1_u.comp continuous_fst).continuousOn.mul
        (hc0_v.comp continuous_snd).continuousOn))).mul (hF_c.mono hK_sub))
  have hGV_c : ContinuousOn GV K :=
    (((continuousOn_const.mul ((hc0_u.comp continuous_fst).continuousOn.mul
      (hc2_v.comp continuous_snd).continuousOn)).add
      (continuousOn_const.mul ((hc0_u.comp continuous_fst).continuousOn.mul
        (hc1_v.comp continuous_snd).continuousOn))).mul (hF_c.mono hK_sub))
  have hRU_c : ContinuousOn RU K :=
    (((hc0_u.comp continuous_fst).continuousOn.mul
      (hc0_v.comp continuous_snd).continuousOn).mul
      ((continuousOn_const.mul (hdUU_c.mono hK_sub)).sub
        (continuousOn_const.mul (hdU_c.mono hK_sub))))
  have hRV_c : ContinuousOn RV K :=
    (((hc0_u.comp continuous_fst).continuousOn.mul
      (hc0_v.comp continuous_snd).continuousOn).mul
      ((continuousOn_const.mul (hdVV_c.mono hK_sub)).sub
        (continuousOn_const.mul (hdV_c.mono hK_sub))))
  have hB_c : ContinuousOn B (Icc (u₀ - δ) (u₀ + δ)) := by
    have hp_a : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), (u, a) ∈ puncturedHalfPlaneNhd :=
      fun u hu ↦ hK_sub ⟨hu, ⟨le_rfl, hab_le⟩⟩
    exact hc0_u.continuousOn.mul (continuousOn_const.mul
      ((continuousOn_const.mul (hdV_c.comp (Continuous.prodMk_left a).continuousOn hp_a)).sub
        (continuousOn_const.mul (hF_c.comp (Continuous.prodMk_left a).continuousOn hp_a))))
  have hB2_c : ContinuousOn B2 K :=
    continuousOn_const.mul (hB_c.comp continuous_fst.continuousOn fun p hp ↦ hp.1)
  have hGU_eq : (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, GU (u, v)) =
      ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, RU (u, v) := by
    rw [intervalIntegral_swap hu_le hab_le hGU_c, intervalIntegral_swap hu_le hab_le hRU_c]
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [Set.uIcc_of_le hab_le] at hv
    have hp_u : ∀ u ∈ Icc (u₀ - δ) (u₀ + δ), (u, v) ∈ puncturedHalfPlaneNhd :=
      fun u hu ↦ hK_sub ⟨hu, hv⟩
    have hφ_c : ContinuousOn (fun u ↦ πFn (u, v)) (Icc (u₀ - δ) (u₀ + δ)) :=
      hF_c.comp (Continuous.prodMk_left v).continuousOn hp_u
    have hdU_cv : ContinuousOn (fun u ↦ dU (u, v)) (Icc (u₀ - δ) (u₀ + δ)) :=
      hdU_c.comp (Continuous.prodMk_left v).continuousOn hp_u
    have hdUU_cv : ContinuousOn (fun u ↦ dUU (u, v)) (Icc (u₀ - δ) (u₀ + δ)) :=
      hdUU_c.comp (Continuous.prodMk_left v).continuousOn hp_u
    have heq1 : (fun u : ℝ ↦ GU (u, v)) =
        fun u ↦ ((1 / 2 : ℝ) * bumpScale c₂ δ₂ v) * (bumpScale2 u₀ δ u * πFn (u, v)) +
          (mu1 * bumpScale c₂ δ₂ v) * (bumpScale1 u₀ δ u * πFn (u, v)) :=
      funext fun _ ↦ by dsimp [GU]; ring
    have hi1 : IntervalIntegrable
        (fun u ↦ ((1 / 2 : ℝ) * bumpScale c₂ δ₂ v) * (bumpScale2 u₀ δ u * πFn (u, v)))
        volume (u₀ - δ) (u₀ + δ) :=
      (continuousOn_const.mul (hc2_u.continuousOn.mul hφ_c)).intervalIntegrable_of_Icc hu_le
    have hi2 : IntervalIntegrable
        (fun u ↦ (mu1 * bumpScale c₂ δ₂ v) * (bumpScale1 u₀ δ u * πFn (u, v)))
        volume (u₀ - δ) (u₀ + δ) :=
      (continuousOn_const.mul (hc1_u.continuousOn.mul hφ_c)).intervalIntegrable_of_Icc hu_le
    rw [heq1, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ibp_second hu_le hd1_u hd2_u hc2_u (fun u hu ↦ hdU (u, v) (hp_u u hu))
        (fun u hu ↦ hdUU (u, v) (hp_u u hu)) hdUU_cv,
      ibp_first hu_le hd1_u hc1_u (fun u hu ↦ hdU (u, v) (hp_u u hu)) hdU_cv]
    simp only [hbu0_a, hbu1_a, hbu0_b, hbu1_b, zero_mul, sub_zero, zero_sub, zero_add]
    have heq2 : (1 / 2 : ℝ) * bumpScale c₂ δ₂ v *
          (∫ u in (u₀ - δ)..(u₀ + δ), bumpScale u₀ δ u * dUU (u, v)) +
        mu1 * bumpScale c₂ δ₂ v *
          -(∫ u in (u₀ - δ)..(u₀ + δ), bumpScale u₀ δ u * dU (u, v)) =
        (∫ u in (u₀ - δ)..(u₀ + δ),
          ((1 / 2 : ℝ) * bumpScale c₂ δ₂ v) * (bumpScale u₀ δ u * dUU (u, v))) -
        ∫ u in (u₀ - δ)..(u₀ + δ),
          (mu1 * bumpScale c₂ δ₂ v) * (bumpScale u₀ δ u * dU (u, v)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have hi3 : IntervalIntegrable
        (fun u ↦ ((1 / 2 : ℝ) * bumpScale c₂ δ₂ v) * (bumpScale u₀ δ u * dUU (u, v)))
        volume (u₀ - δ) (u₀ + δ) :=
      (continuousOn_const.mul (hc0_u.continuousOn.mul hdUU_cv)).intervalIntegrable_of_Icc hu_le
    have hi4 : IntervalIntegrable
        (fun u ↦ (mu1 * bumpScale c₂ δ₂ v) * (bumpScale u₀ δ u * dU (u, v)))
        volume (u₀ - δ) (u₀ + δ) :=
      (continuousOn_const.mul (hc0_u.continuousOn.mul hdU_cv)).intervalIntegrable_of_Icc hu_le
    rw [heq2, ← intervalIntegral.integral_sub hi3 hi4]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [RU]; ring
  have hGV_eq : (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, GV (u, v)) =
      ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in a..b, (B2 (u, v) + RV (u, v)) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le hu_le] at hu
    have hp_v : ∀ v ∈ Icc a b, (u, v) ∈ puncturedHalfPlaneNhd :=
      fun v hv ↦ hK_sub ⟨hu, hv⟩
    have hφ_c : ContinuousOn (fun v ↦ πFn (u, v)) (Icc a b) :=
      hF_c.comp (Continuous.prodMk_right u).continuousOn hp_v
    have hdV_cu : ContinuousOn (fun v ↦ dV (u, v)) (Icc a b) :=
      hdV_c.comp (Continuous.prodMk_right u).continuousOn hp_v
    have hdVV_cu : ContinuousOn (fun v ↦ dVV (u, v)) (Icc a b) :=
      hdVV_c.comp (Continuous.prodMk_right u).continuousOn hp_v
    have heq1 : (fun v : ℝ ↦ GV (u, v)) =
        fun v ↦ ((1 / 2 : ℝ) * bumpScale u₀ δ u) * (bumpScale2 c₂ δ₂ v * πFn (u, v)) +
          (mu2 * bumpScale u₀ δ u) * (bumpScale1 c₂ δ₂ v * πFn (u, v)) :=
      funext fun _ ↦ by dsimp [GV]; ring
    have hi1 : IntervalIntegrable
        (fun v ↦ ((1 / 2 : ℝ) * bumpScale u₀ δ u) * (bumpScale2 c₂ δ₂ v * πFn (u, v)))
        volume a b :=
      (continuousOn_const.mul (hc2_v.continuousOn.mul hφ_c)).intervalIntegrable_of_Icc hab_le
    have hi2 : IntervalIntegrable
        (fun v ↦ (mu2 * bumpScale u₀ δ u) * (bumpScale1 c₂ δ₂ v * πFn (u, v)))
        volume a b :=
      (continuousOn_const.mul (hc1_v.continuousOn.mul hφ_c)).intervalIntegrable_of_Icc hab_le
    rw [heq1, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ibp_second hab_le hd1_v hd2_v hc2_v (fun v hv ↦ hdV (u, v) (hp_v v hv))
        (fun v hv ↦ hdVV (u, v) (hp_v v hv)) hdVV_cu,
      ibp_first hab_le hd1_v hc1_v (fun v hv ↦ hdV (u, v) (hp_v v hv)) hdV_cu]
    simp only [hb1_a, hb0_b, hb1_b, zero_mul, sub_zero, zero_sub, sub_neg_eq_add, zero_add]
    have hi3 : IntervalIntegrable
        (fun v ↦ ((1 / 2 : ℝ) * bumpScale u₀ δ u) * (bumpScale c₂ δ₂ v * dVV (u, v)))
        volume a b :=
      (continuousOn_const.mul (hc0_v.continuousOn.mul hdVV_cu)).intervalIntegrable_of_Icc hab_le
    have hi4 : IntervalIntegrable
        (fun v ↦ (mu2 * bumpScale u₀ δ u) * (bumpScale c₂ δ₂ v * dV (u, v)))
        volume a b :=
      (continuousOn_const.mul (hc0_v.continuousOn.mul hdV_cu)).intervalIntegrable_of_Icc hab_le
    have hrv_eq : (∫ v in a..b, RV (u, v)) =
        (1 / 2 : ℝ) * bumpScale u₀ δ u * (∫ v in a..b, bumpScale c₂ δ₂ v * dVV (u, v)) -
        mu2 * bumpScale u₀ δ u * (∫ v in a..b, bumpScale c₂ δ₂ v * dV (u, v)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hi3 hi4]
      exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [RV]; ring
    have hb2_int : (∫ v in a..b, B2 (u, v)) = B u := by
      dsimp [B2]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      field_simp [(sub_pos.mpr hab).ne']
    have hi_b2 : IntervalIntegrable (fun v ↦ B2 (u, v)) volume a b :=
      (continuousOn_const (c := B2 (u, 0))).intervalIntegrable_of_Icc hab_le
    have hi_rv : IntervalIntegrable (fun v ↦ RV (u, v)) volume a b :=
      (hRV_c.comp (Continuous.prodMk_right u).continuousOn
        fun v hv ↦ ⟨hu, hv⟩).intervalIntegrable_of_Icc hab_le
    rw [intervalIntegral.integral_add hi_b2 hi_rv, hb2_int]
    dsimp [B]; linarith
  have hB2_u : (∫ p in S, B2 p ∂volume) = ∫ u in (u₀ - δ)..(u₀ + δ), B u := by
    rw [← hfub B2 hB2_c]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [B2]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [(sub_pos.mpr hab).ne']
  have hintK : ∀ {Φ : ℝ × ℝ → ℝ}, ContinuousOn Φ K → IntegrableOn Φ S volume :=
    fun hΦ ↦ (hΦ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub_S
  have hint_BR : IntegrableOn (fun p ↦ B2 p + RV p) S volume := hintK (hB2_c.add hRV_c)
  simp_rw [show ∀ u v, L_real (u, v) * πFn (u, v) = GU (u, v) + GV (u, v) from
    fun u v ↦ by dsimp [L_real, GU, GV]; ring]
  rw [hfub (fun p ↦ GU p + GV p) (hGU_c.add hGV_c),
    integral_add (hintK hGU_c) (hintK hGV_c),
    ← hfub GU hGU_c, ← hfub GV hGV_c, hGU_eq, hGV_eq,
    hfub RU hRU_c, hfub (fun p ↦ B2 p + RV p) (hB2_c.add hRV_c),
    ← integral_add (hintK hRU_c) hint_BR,
    show (fun p : ℝ × ℝ ↦ RU p + (B2 p + RV p)) =
      fun p ↦ B2 p + bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * pdeOp p from
      funext fun p ↦ by dsimp [RU, RV, pdeOp]; ring]
  have hpde_c : ContinuousOn (fun p ↦ bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * pdeOp p) K := by
    have heq : (fun p : ℝ × ℝ ↦ bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * pdeOp p) =
        fun p ↦ RU p + RV p := funext fun p ↦ by dsimp [RU, RV, pdeOp]; ring
    rw [heq]; exact hRU_c.add hRV_c
  have hint_pde : IntegrableOn
      (fun p ↦ bumpScale u₀ δ p.1 * bumpScale c₂ δ₂ p.2 * pdeOp p) S volume := hintK hpde_c
  rw [integral_add (hintK hB2_c) hint_pde, hB2_u, ← hfub _ hpde_c]

/-- **Stationary BAR Implies the ADN Elliptic Boundary Value System**:
if a finite stationary measure $\boldsymbol{\pi}$ has a nonnegative $C^2$ density representative
$\pi$ on `puncturedHalfPlaneNhd` with local $L^1(\mathbb{R})$ dominance near $v = 0^+$, and
$(\boldsymbol{\pi}, \pi_+\,du, \pi_-\,du)$ satisfies the Basic Adjoint Relationship
`IsBasicAdjointMeasureTriple`, then $\pi$ satisfies `SatisfiesAdnEllipticSystem` pointwise on
$\overset{\circ}{\mathbb{H}}_+$ and on $\mathbb{R}_\pm \times \{0\}$. -/
theorem satisfiesAdnEllipticSystem_of_bar {rPos rNeg mu1 mu2 : ℝ}
    {πMeasure : Measure (ℝ × ℝ)} [IsFiniteMeasure πMeasure]
    (πFn : ℝ × ℝ → ℝ) (piPos piNeg : ℝ → ℝ)
    (hπ_smooth : ContDiffOn ℝ 2 πFn puncturedHalfPlaneNhd)
    (hπ_meas : Measurable πFn)
    (hπ_nonneg : ∀ p : ℝ × ℝ, 0 ≤ p.2 → 0 ≤ πFn p)
    (hπ_eq : πMeasure = volume.withDensity
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal (if 0 ≤ p.2 then πFn p else 0)))
    (hπ_dom : ∃ δ > 0, ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ v ∈ Ioo 0 δ, ∀ᵐ u ∂volume, πFn (u, v) ≤ dom u)
    (hpiPos_meas : Measurable piPos) (hpiNeg_meas : Measurable piNeg)
    (hpiPos_int : Integrable piPos) (hpiNeg_int : Integrable piNeg)
    (hpiPos_supp : ∀ u < 0, piPos u = 0) (hpiNeg_supp : ∀ u > 0, piNeg u = 0)
    (hpiPos_nonneg : ∀ u, 0 ≤ piPos u) (hpiNeg_nonneg : ∀ u, 0 ≤ piNeg u)
    (hbar : IsBasicAdjointMeasureTriple rPos rNeg mu1 mu2 πMeasure
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piPos u)))
      (volume.withDensity (fun u ↦ ENNReal.ofReal (piNeg u)))) :
    SatisfiesAdnEllipticSystem rPos rNeg mu1 mu2 πFn := by
  obtain ⟨hdU, hdUU, hdV, hdVV, hF_c, hdU_c, hdUU_c, hdV_c, hdVV_c⟩ :=
    partial_derivs_of_contDiffOn2 hπ_smooth
  set dU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ πFn (r, p.2)) p.1
  set dUU : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (r, p.2)) s) p.1
  set dV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun r : ℝ ↦ πFn (p.1, r)) p.2
  set dVV : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ πFn (p.1, r)) s) p.2
  let pi : ℝ → ℝ → ℝ := fun u v ↦ if 0 ≤ v then πFn (u, v) else 0
  have hpi_meas : Measurable (Function.uncurry pi) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd) hπ_meas measurable_const
  have hpi_nonneg : ∀ u v : ℝ, 0 ≤ pi u v := fun u v ↦ by
    dsimp [pi]; split_ifs with hv; exacts [hπ_nonneg (u, v) hv, le_rfl]
  have hpi_supp : ∀ u v : ℝ, v < 0 → pi u v = 0 := fun u v hv ↦ ite_eq_right (not_le.mpr hv)
  have hpi_trace : ∀ᵐ u ∂volume, Tendsto (fun v : ℝ ↦ pi u v) (𝓝[>] 0) (𝓝 (pi u 0)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu : u ≠ 0)
    have hca : ContinuousAt πFn (u, 0) :=
      (hF_c (u, 0) (Or.inr hu)).continuousAt (isOpen_puncturedHalfPlaneNhd.mem_nhds (Or.inr hu))
    have hv_ca : ContinuousAt (fun v : ℝ ↦ πFn (u, v)) 0 :=
      hca.comp (Continuous.prodMk_right u).continuousAt
    have ht : Tendsto (fun v : ℝ ↦ πFn (u, v)) (𝓝[>] 0) (𝓝 (pi u 0)) := by
      simpa [pi] using hv_ca.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v (hv : 0 < v)
    simp [pi, hv.le]
  have hpi_dom : ∃ δ > 0, ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ v ∈ Ioo 0 δ, ∀ᵐ u ∂volume, pi u v ≤ dom u := by
    obtain ⟨δ, hδ, dom, hdom_int, hdom_le⟩ := hπ_dom
    refine ⟨δ, hδ, dom, hdom_int, fun v hv ↦ ?_⟩
    filter_upwards [hdom_le v hv] with u hu
    simpa [pi, hv.1.le] using hu
  obtain ⟨_, _, _, hae_bdry⟩ := lateral_density_eq_half_boundary_density pi piPos piNeg
    hπ_eq hpi_meas hpi_nonneg hpi_supp hpi_trace hpi_dom hpiPos_meas hpiNeg_meas
    hpiPos_int hpiNeg_int hpiPos_supp hpiNeg_supp hpiPos_nonneg hpiNeg_nonneg hbar
  set pdeOp : ℝ × ℝ → ℝ := fun p ↦
    (1 / 2 : ℝ) * (dUU p + dVV p) - (mu1 * dU p + mu2 * dV p)
  have hpdeOp_c : ContinuousOn pdeOp puncturedHalfPlaneNhd :=
    ((continuousOn_const.mul (hdUU_c.add hdVV_c)).sub
      ((continuousOn_const.mul hdU_c).add (continuousOn_const.mul hdV_c)))
  -- Step A: Interior PDE on {v > 0}
  have hpde_int : ∀ u₀ v₀ : ℝ, 0 < v₀ → pdeOp (u₀, v₀) = 0 := fun u₀ v₀ hv₀ ↦ by
    let δ₀ : ℝ := v₀ / 2
    have hδ₀ : 0 < δ₀ := half_pos hv₀
    have hK₀_sub : Icc (u₀ - δ₀) (u₀ + δ₀) ×ˢ Icc (v₀ - δ₀) (v₀ + δ₀) ⊆
        puncturedHalfPlaneNhd := fun p hp ↦ Or.inl (by dsimp [δ₀] at hp; linarith [hp.2.1])
    refine eq_zero_of_bump_integral_zero_2d hδ₀ (hpdeOp_c.mono hK₀_sub) fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, hsupp_u, _, _, _⟩ := bumpScale_props (c := u₀) hδ_pos
    obtain ⟨_, _, _, _, _, _, _, hsupp_v, _, _, _⟩ := bumpScale_props (c := v₀) hδ_pos
    have h0_r := bar_product_bump pi piPos piNeg hπ_eq hpi_meas hpi_nonneg
      hpiPos_meas hpiNeg_meas hpiPos_int hpiNeg_int hpiPos_nonneg hpiNeg_nonneg hbar
      (c₁ := u₀) (c₂ := v₀) hδ_pos hδ_pos
    dsimp only at h0_r
    obtain ⟨hbv0_0, hbv1_0, _⟩ := hsupp_v 0 (Or.inl (by dsimp [δ₀] at hδ_lt; linarith))
    obtain ⟨hbv0_a, hbv1_a, _⟩ := hsupp_v (v₀ - δ) (Or.inl le_rfl)
    obtain ⟨hbv0_b, hbv1_b, _⟩ := hsupp_v (v₀ + δ) (Or.inr le_rfl)
    have hbP_zero : (∫ u : ℝ,
        (rPos * (bumpScale1 u₀ δ u * bumpScale v₀ δ 0) +
          bumpScale u₀ δ u * bumpScale1 v₀ δ 0) * piPos u) = 0 := by simp [hbv0_0, hbv1_0]
    have hbN_zero : (∫ u : ℝ,
        (rNeg * (bumpScale1 u₀ δ u * bumpScale v₀ δ 0) +
          bumpScale u₀ δ u * bumpScale1 v₀ δ 0) * piNeg u) = 0 := by simp [hbv0_0, hbv1_0]
    rw [hbP_zero, hbN_zero, add_zero, add_zero] at h0_r
    let L_real : ℝ × ℝ → ℝ := fun p ↦
      (1 / 2 : ℝ) * (bumpScale2 u₀ δ p.1 * bumpScale v₀ δ p.2 +
        bumpScale u₀ δ p.1 * bumpScale2 v₀ δ p.2) +
      mu1 * (bumpScale1 u₀ δ p.1 * bumpScale v₀ δ p.2) +
      mu2 * (bumpScale u₀ δ p.1 * bumpScale1 v₀ δ p.2)
    have hu_le : u₀ - δ ≤ u₀ + δ := by linarith
    have hv_le : v₀ - δ ≤ v₀ + δ := by linarith
    have hK_sub : Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (v₀ - δ) (v₀ + δ) ⊆ puncturedHalfPlaneNhd :=
      fun p hp ↦ hK₀_sub ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hbox : (∫ u : ℝ, ∫ v : ℝ, L_real (u, v) * pi u v) =
        ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (v₀ - δ)..(v₀ + δ), L_real (u, v) * πFn (u, v) := by
      rw [integral_eq_intervalIntegral_of_supp hu_le fun u hu ↦ by
        obtain ⟨h0, h1, h2⟩ := hsupp_u u (hu.imp le_of_lt id); simp [L_real, h0, h1, h2]]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [integral_eq_intervalIntegral_of_supp hv_le fun v hv ↦ by
        obtain ⟨h0, h1, h2⟩ := hsupp_v v (hv.imp le_of_lt id); simp [L_real, h0, h1, h2]]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [Set.uIcc_of_le hv_le] at hv
      simp [pi, show 0 ≤ v by dsimp [δ₀] at hδ_lt; linarith [hv.1]]
    have hibp := ibp_rect_pde (mu1 := mu1) (mu2 := mu2) hπ_smooth hδ_pos hδ_pos
      (by linarith : v₀ - δ < v₀ + δ) hK_sub hbv1_a hbv0_b hbv1_b
    dsimp only at hibp
    rw [hbox, hibp, hbv0_a] at h0_r
    simp only [zero_mul, mul_zero, intervalIntegral.integral_zero, zero_add] at h0_r
    exact h0_r
  -- Step B: Boundary oblique conditions on {u > 0} and {u < 0}
  have hbc_both : (∀ u₀ : ℝ, 0 < u₀ →
      dV (u₀, 0) - rPos * dU (u₀, 0) - 2 * mu2 * πFn (u₀, 0) = 0) ∧
    (∀ u₀ : ℝ, u₀ < 0 →
      dV (u₀, 0) - rNeg * dU (u₀, 0) - 2 * mu2 * πFn (u₀, 0) = 0) := by
    have hgen : ∀ (u₀ rSlope : ℝ) (piLat : ℝ → ℝ),
        u₀ ≠ 0 →
        (∀ u ∈ Icc (u₀ - |u₀| / 2) (u₀ + |u₀| / 2), (0 < u₀ → 0 < u) ∧ (u₀ < 0 → u < 0)) →
        (∀ᵐ u ∂volume, u ∈ Icc (u₀ - |u₀| / 2) (u₀ + |u₀| / 2) → piLat u = πFn (u, 0) / 2) →
        (∀ δ ∈ Ioo (0 : ℝ) (|u₀| / 2),
          let L_real : ℝ × ℝ → ℝ := fun p ↦
            (1 / 2 : ℝ) * (bumpScale2 u₀ δ p.1 * bumpScale 0 1 p.2 +
              bumpScale u₀ δ p.1 * bumpScale2 0 1 p.2) +
            mu1 * (bumpScale1 u₀ δ p.1 * bumpScale 0 1 p.2) +
            mu2 * (bumpScale u₀ δ p.1 * bumpScale1 0 1 p.2)
          (∫ u : ℝ, ∫ v : ℝ, L_real (u, v) * pi u v) +
            (∫ u : ℝ, rSlope * bumpScale1 u₀ δ u * piLat u) = 0) →
        dV (u₀, 0) - rSlope * dU (u₀, 0) - 2 * mu2 * πFn (u₀, 0) = 0 := by
      intro u₀ rSlope piLat hu₀ hsign hae_lat hsum0
      let δ₀ : ℝ := |u₀| / 2
      have hδ₀ : 0 < δ₀ := half_pos (abs_pos.mpr hu₀)
      have hp0_sub : ∀ u ∈ Icc (u₀ - δ₀) (u₀ + δ₀), (u, (0 : ℝ)) ∈ puncturedHalfPlaneNhd := by
        intro u hu
        refine Or.inr fun h0 ↦ ?_
        rcases lt_or_gt_of_ne hu₀ with hneg | hpos
        · exact ((hsign u hu).2 hneg).ne h0
        · exact ((hsign u hu).1 hpos).ne' h0
      let g : ℝ → ℝ := fun u ↦ dV (u, 0) - rSlope * dU (u, 0) - 2 * mu2 * πFn (u, 0)
      have hg_c : ContinuousOn g (Icc (u₀ - δ₀) (u₀ + δ₀)) :=
        ((hdV_c.comp (Continuous.prodMk_left 0).continuousOn hp0_sub).sub
          (continuousOn_const.mul
            (hdU_c.comp (Continuous.prodMk_left 0).continuousOn hp0_sub))).sub
          (continuousOn_const.mul (hF_c.comp (Continuous.prodMk_left 0).continuousOn hp0_sub))
      change g u₀ = 0
      refine eq_zero_of_bump_integral_zero_1d hδ₀ hg_c fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_
      obtain ⟨hd1_u, _, _, _, hc0_u, hc1_u, _, hsupp_u, _, _, _⟩ :=
        bumpScale_props (c := u₀) hδ_pos
      obtain ⟨_, _, _, _, _, _, _, hsupp_v, hbv0_0, hbv1_0, _⟩ :=
        bumpScale_props (c := 0) zero_lt_one
      obtain ⟨hbv0_1, hbv1_1, _⟩ := hsupp_v 1 (Or.inr (by norm_num))
      obtain ⟨hbu0_a, _⟩ := hsupp_u (u₀ - δ) (Or.inl le_rfl)
      obtain ⟨hbu0_b, _⟩ := hsupp_u (u₀ + δ) (Or.inr le_rfl)
      have hu_le : u₀ - δ ≤ u₀ + δ := by linarith
      have hsub_u : Icc (u₀ - δ) (u₀ + δ) ⊆ Icc (u₀ - δ₀) (u₀ + δ₀) :=
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hK_sub : Icc (u₀ - δ) (u₀ + δ) ×ˢ Icc (0 : ℝ) 1 ⊆ puncturedHalfPlaneNhd :=
        fun p hp ↦ Or.inr fun h0 ↦ by
          rcases hp0_sub p.1 (hsub_u hp.1) with hlt0 | hne0
          · linarith [show (p.1, (0 : ℝ)).2 = 0 from rfl]
          · exact hne0 h0
      let L_real : ℝ × ℝ → ℝ := fun p ↦
        (1 / 2 : ℝ) * (bumpScale2 u₀ δ p.1 * bumpScale 0 1 p.2 +
          bumpScale u₀ δ p.1 * bumpScale2 0 1 p.2) +
        mu1 * (bumpScale1 u₀ δ p.1 * bumpScale 0 1 p.2) +
        mu2 * (bumpScale u₀ δ p.1 * bumpScale1 0 1 p.2)
      have hbox : (∫ u : ℝ, ∫ v : ℝ, L_real (u, v) * pi u v) =
          ∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (0 : ℝ)..1, L_real (u, v) * πFn (u, v) := by
        rw [integral_eq_intervalIntegral_of_supp hu_le fun u hu ↦ by
          obtain ⟨h0, h1, h2⟩ := hsupp_u u (hu.imp le_of_lt id); simp [L_real, h0, h1, h2]]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        rw [integral_eq_intervalIntegral_of_supp zero_le_one fun v hv ↦ by
          rcases hv with hneg | hge1
          · simp [pi, not_le.mpr hneg]
          · obtain ⟨h0, h1, h2⟩ := hsupp_v v (Or.inr (by linarith)); simp [L_real, h0, h1, h2]]
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hv
        simp [pi, hv.1]
      have hibp := ibp_rect_pde (mu1 := mu1) (mu2 := mu2) hπ_smooth hδ_pos zero_lt_one
        zero_lt_one hK_sub hbv1_0 hbv0_1 hbv1_1
      dsimp only at hibp
      have hpde_zero : (∫ u in (u₀ - δ)..(u₀ + δ), ∫ v in (0 : ℝ)..1,
          bumpScale u₀ δ u * bumpScale 0 1 v * pdeOp (u, v)) = 0 := by
        refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans intervalIntegral.integral_zero
        rw [intervalIntegral.integral_of_le zero_le_one]
        have hcon : EqOn (fun v ↦ bumpScale u₀ δ u * bumpScale 0 1 v * pdeOp (u, v))
            (fun _ ↦ 0) (Ioc 0 1) := fun v hv ↦ by simp [hpde_int u v hv.1]
        rw [setIntegral_congr_fun measurableSet_Ioc hcon, integral_zero]
      have hint_L : (∫ u : ℝ, ∫ v : ℝ, L_real (u, v) * pi u v) =
          ∫ u in (u₀ - δ)..(u₀ + δ),
            bumpScale u₀ δ u * ((1 / 2 : ℝ) * dV (u, 0) - mu2 * πFn (u, 0)) := by
        rw [hbox, hibp, hpde_zero, add_zero, hbv0_0]
        simp only [one_mul]; rfl
      have hlat_ae : (fun u : ℝ ↦ rSlope * bumpScale1 u₀ δ u * piLat u) =ᵐ[volume]
          fun u : ℝ ↦ rSlope * bumpScale1 u₀ δ u * (πFn (u, 0) / 2) := by
        filter_upwards [hae_lat] with u hu
        by_cases hmem : u ∈ Icc (u₀ - δ) (u₀ + δ)
        · rw [hu (hsub_u hmem)]
        · have hout : u ≤ u₀ - δ ∨ u₀ + δ ≤ u := by
            rcases le_or_gt u (u₀ - δ) with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (le_of_not_ge fun h2 ↦ hmem ⟨h1.le, h2⟩)
          obtain ⟨_, hb1, _⟩ := hsupp_u u hout
          simp [hb1]
      have hint_lat : (∫ u : ℝ, rSlope * bumpScale1 u₀ δ u * piLat u) =
          ∫ u in (u₀ - δ)..(u₀ + δ),
            bumpScale u₀ δ u * (-(1 / 2 : ℝ) * rSlope * dU (u, 0)) := by
        rw [integral_congr_ae hlat_ae,
          integral_eq_intervalIntegral_of_supp hu_le fun u hu ↦ by
            obtain ⟨_, hb1, _⟩ := hsupp_u u (hu.imp le_of_lt id); simp [hb1]]
        have heq1 : (fun u : ℝ ↦ rSlope * bumpScale1 u₀ δ u * (πFn (u, 0) / 2)) =
            fun u ↦ ((1 / 2 : ℝ) * rSlope) * (bumpScale1 u₀ δ u * πFn (u, 0)) :=
          funext fun _ ↦ by ring
        have hdU0_c : ContinuousOn (fun u ↦ dU (u, 0)) (Icc (u₀ - δ) (u₀ + δ)) :=
          hdU_c.comp (Continuous.prodMk_left 0).continuousOn fun u hu ↦ hp0_sub u (hsub_u hu)
        rw [heq1, intervalIntegral.integral_const_mul,
          ibp_first hu_le hd1_u hc1_u (fun u hu ↦ hdU (u, 0) (hp0_sub u (hsub_u hu))) hdU0_c]
        simp only [hbu0_a, hbu0_b, zero_mul, sub_zero, zero_sub]
        rw [mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun u _ ↦ by ring
      have h0 := hsum0 δ ⟨hδ_pos, hδ_lt⟩
      dsimp only at h0
      rw [hint_L, hint_lat] at h0
      have hc_a : ContinuousOn (fun u ↦
          bumpScale u₀ δ u * ((1 / 2 : ℝ) * dV (u, 0) - mu2 * πFn (u, 0)))
          (Icc (u₀ - δ) (u₀ + δ)) :=
        hc0_u.continuousOn.mul
          ((continuousOn_const.mul (hdV_c.comp (Continuous.prodMk_left 0).continuousOn
              fun u hu ↦ hp0_sub u (hsub_u hu))).sub
            (continuousOn_const.mul (hF_c.comp (Continuous.prodMk_left 0).continuousOn
              fun u hu ↦ hp0_sub u (hsub_u hu))))
      have hc_b : ContinuousOn (fun u ↦
          bumpScale u₀ δ u * (-(1 / 2 : ℝ) * rSlope * dU (u, 0)))
          (Icc (u₀ - δ) (u₀ + δ)) :=
        hc0_u.continuousOn.mul (continuousOn_const.mul
          (hdU_c.comp (Continuous.prodMk_left 0).continuousOn fun u hu ↦ hp0_sub u (hsub_u hu)))
      rw [← intervalIntegral.integral_add (hc_a.intervalIntegrable_of_Icc hu_le)
        (hc_b.intervalIntegrable_of_Icc hu_le)] at h0
      have heq_g : (fun u : ℝ ↦ bumpScale u₀ δ u * g u) =
          fun u ↦ (2 : ℝ) * (bumpScale u₀ δ u * ((1 / 2 : ℝ) * dV (u, 0) - mu2 * πFn (u, 0)) +
            bumpScale u₀ δ u * (-(1 / 2 : ℝ) * rSlope * dU (u, 0))) :=
        funext fun _ ↦ by dsimp [g]; ring
      rw [heq_g, intervalIntegral.integral_const_mul, h0, mul_zero]
    refine ⟨fun u₀ hu₀ ↦ hgen u₀ rPos piPos hu₀.ne'
      (fun u hu ↦ ⟨fun _ ↦ by rw [abs_of_pos hu₀] at hu; linarith [hu.1],
        fun hneg ↦ absurd hu₀ (not_lt.mpr hneg.le)⟩)
      (by filter_upwards [hae_bdry] with u hu hmem
          simpa [pi] using hu.1 (by rw [abs_of_pos hu₀] at hmem; linarith [hmem.1]))
      (fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_),
      fun u₀ hu₀ ↦ hgen u₀ rNeg piNeg hu₀.ne
      (fun u hu ↦ ⟨fun hpos ↦ absurd hu₀ (not_lt.mpr hpos.le),
        fun _ ↦ by rw [abs_of_neg hu₀] at hu; linarith [hu.2]⟩)
      (by filter_upwards [hae_bdry] with u hu hmem
          simpa [pi] using hu.2 (by rw [abs_of_neg hu₀] at hmem; linarith [hmem.2]))
      (fun δ ⟨hδ_pos, hδ_lt⟩ ↦ ?_)⟩
    · obtain ⟨_, _, _, _, _, _, _, hsupp_u, _, _, _⟩ := bumpScale_props (c := u₀) hδ_pos
      obtain ⟨_, _, _, _, _, _, _, _, hbv0_0, hbv1_0, _⟩ := bumpScale_props (c := 0) zero_lt_one
      have h0_r := bar_product_bump pi piPos piNeg hπ_eq hpi_meas hpi_nonneg
        hpiPos_meas hpiNeg_meas hpiPos_int hpiNeg_int hpiPos_nonneg hpiNeg_nonneg hbar
        (c₁ := u₀) (c₂ := 0) hδ_pos zero_lt_one
      dsimp only at h0_r
      have hbN_zero : (∫ u : ℝ,
          (rNeg * (bumpScale1 u₀ δ u * bumpScale 0 1 0) +
            bumpScale u₀ δ u * bumpScale1 0 1 0) * piNeg u) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu_pos : 0 < u
        · simp [hpiNeg_supp u hu_pos]
        · rw [abs_of_pos hu₀] at hδ_lt
          obtain ⟨h0, h1, _⟩ := hsupp_u u (Or.inl (by linarith [not_lt.mp hu_pos]))
          simp [h0, h1]
      rw [hbN_zero, add_zero] at h0_r
      simpa [hbv0_0, hbv1_0] using h0_r
    · obtain ⟨_, _, _, _, _, _, _, hsupp_u, _, _, _⟩ := bumpScale_props (c := u₀) hδ_pos
      obtain ⟨_, _, _, _, _, _, _, _, hbv0_0, hbv1_0, _⟩ := bumpScale_props (c := 0) zero_lt_one
      have h0_r := bar_product_bump pi piPos piNeg hπ_eq hpi_meas hpi_nonneg
        hpiPos_meas hpiNeg_meas hpiPos_int hpiNeg_int hpiPos_nonneg hpiNeg_nonneg hbar
        (c₁ := u₀) (c₂ := 0) hδ_pos zero_lt_one
      dsimp only at h0_r
      have hbP_zero : (∫ u : ℝ,
          (rPos * (bumpScale1 u₀ δ u * bumpScale 0 1 0) +
            bumpScale u₀ δ u * bumpScale1 0 1 0) * piPos u) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu_neg : u < 0
        · simp [hpiPos_supp u hu_neg]
        · rw [abs_of_neg hu₀] at hδ_lt
          obtain ⟨h0, h1, _⟩ := hsupp_u u (Or.inr (by linarith [not_lt.mp hu_neg]))
          simp [h0, h1]
      rw [hbP_zero, add_zero] at h0_r
      simpa [hbv0_0, hbv1_0] using h0_r
  have hπ_uhp : ContDiffOn ℝ 2 πFn (upperHalfPlane2D \ {(0, 0)}) := by
    refine hπ_smooth.mono fun q ⟨hq2, hne⟩ ↦ ?_
    rcases lt_or_eq_of_le (mem_upperHalfPlane2D_iff.mp hq2) with hgt | heq
    · exact Or.inl hgt
    · refine Or.inr fun hq1 ↦ hne ?_
      ext; exacts [hq1, heq.symm]
  have hderiv_eq : ∀ u : ℝ, u ≠ 0 →
      derivWithin (fun r : ℝ ↦ πFn (u, r)) (Ici 0) 0 =
        deriv (fun r : ℝ ↦ πFn (u, r)) 0 := by
    intro u hu
    have hdiff_pt : DifferentiableAt ℝ πFn (u, 0) :=
      (hπ_smooth.differentiableOn (by norm_num)).differentiableAt
        (isOpen_puncturedHalfPlaneNhd.mem_nhds (Or.inr hu))
    have hdiff_r : DifferentiableAt ℝ (fun r : ℝ ↦ πFn (u, r)) 0 :=
      hdiff_pt.comp 0 ((differentiableAt_const u).prodMk differentiableAt_id)
    exact hdiff_r.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  exact ⟨hπ_uhp, hpde_int,
    fun u hu ↦ by rw [hderiv_eq u hu.ne']; exact hbc_both.1 u hu,
    fun u hu ↦ by rw [hderiv_eq u hu.ne]; exact hbc_both.2 u hu⟩

end BarToAdnSystem

end Papers.arxiv_2604_27951
