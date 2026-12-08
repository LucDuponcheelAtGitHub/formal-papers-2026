module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.LinearizedOperator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Roots, Linear Lower Bounds, and Branch Change of Variables for $F^-$

Formalizes the sharp root localization and linear lower bounds for
`PhononBoltzmann.fputDenominatorMinus` together with the quasi-measure-preservation and
change-of-variables bounds for the resonant map section $\xi_2 \mapsto h(\xi_0, \xi_2)$ from
Section 8.4 of Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory
of oscillator chains* (`arXiv:2606.01358v1`), under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosDenomMinus : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Sharp Roots and Lower Bound on `fputDenominatorMinus` -/

section DenominatorMinusBounds

/-- Real-variable proxy $F^-(x_0, x_1)$ for `fputDenominatorMinus` on $[0, 2\pi)^2$. -/
def phiMinus (x₀ x₁ : ℝ) : ℝ :=
  (Real.cos (x₀ / 2) + Real.cos (x₁ / 2)) ^ 2 - 4 * Real.sin (x₀ / 2) * Real.sin (x₁ / 2)

theorem phiMinus_def (x₀ x₁ : ℝ) :
    phiMinus x₀ x₁ = (Real.cos (x₀ / 2) + Real.cos (x₁ / 2)) ^ 2 -
      4 * Real.sin (x₀ / 2) * Real.sin (x₁ / 2) := by rfl

private def dphiMinus (x₀ x₁ : ℝ) : ℝ :=
  -Real.sin (x₁ / 2) * (Real.cos (x₀ / 2) + Real.cos (x₁ / 2)) -
    2 * Real.sin (x₀ / 2) * Real.cos (x₁ / 2)

theorem phiMinus_reflect (x₀ x₁ : ℝ) :
    phiMinus (2 * Real.pi - x₀) (2 * Real.pi - x₁) = phiMinus x₀ x₁ := by
  dsimp only [phiMinus]
  rw [show (2 * Real.pi - x₀) / 2 = Real.pi - x₀ / 2 by ring,
    show (2 * Real.pi - x₁) / 2 = Real.pi - x₁ / 2 by ring,
    Real.cos_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub]
  ring

theorem fputDenominatorMinus_eq_phiMinus {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ Ico 0 (2 * Real.pi)) (hx₁ : x₁ ∈ Ico 0 (2 * Real.pi)) :
    fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi)) =
      phiMinus x₀ x₁ := by
  rw [fputDenominatorMinus_def, toIcoTwoPi_coe_of_mem hx₀, toIcoTwoPi_coe_of_mem hx₁]; rfl

theorem continuous_phiMinus (x₀ : ℝ) : Continuous (phiMinus x₀) := by
  unfold phiMinus; fun_prop

private lemma hasDerivAt_phiMinus (x₀ x₁ : ℝ) :
    HasDerivAt (phiMinus x₀) (dphiMinus x₀ x₁) x₁ := by
  have hc : HasDerivAt (fun x ↦ Real.cos (x₀ / 2) + Real.cos (x / 2))
      (-(1 / 2) * Real.sin (x₁ / 2)) x₁ :=
    (((hasDerivAt_id' x₁).div_const 2).cos.const_add (Real.cos (x₀ / 2))).congr_deriv (by ring)
  have hs : HasDerivAt (fun x ↦ Real.sin (x / 2)) ((1 / 2) * Real.cos (x₁ / 2)) x₁ :=
    ((hasDerivAt_id' x₁).div_const 2).sin.congr_deriv (by ring)
  exact ((hc.pow 2).sub (hs.const_mul (4 * Real.sin (x₀ / 2)))).congr_deriv (by
    dsimp only [dphiMinus]; ring)

private lemma dphiMinus_le_neg_of_nonneg {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ Ioc 0 Real.pi) (hx₁ : x₁ ∈ Ico 0 (2 * Real.pi - x₀))
    (hphi : 0 ≤ phiMinus x₀ x₁) :
    dphiMinus x₀ x₁ ≤ -(2 * Real.sin (x₀ / 2)) := by
  set a := Real.sin (x₀ / 2); set b := Real.cos (x₀ / 2)
  set s := Real.sin (x₁ / 2); set c := Real.cos (x₁ / 2)
  have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1])
    (by linarith [hx₀.2, Real.pi_pos])
  have hb_lt : b < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by linarith [hx₀.1], by linarith [hx₀.2, Real.pi_pos]⟩ (by linarith [hx₀.1] : 0 < x₀ / 2)
    simpa [b] using this
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₁.1])
    (by linarith [hx₁.2, hx₀.1])
  have hbc : 0 < b + c := by
    have hlt := Real.strictAntiOn_cos ⟨by linarith [hx₁.1], by linarith [hx₁.2, hx₀.1]⟩
      ⟨by linarith [hx₀.2, Real.pi_pos], by linarith [hx₀.1]⟩
      (by linarith [hx₁.2] : x₁ / 2 < Real.pi - x₀ / 2)
    rw [Real.cos_pi_sub] at hlt; linarith
  have hmul : 0 ≤ (1 + c) * (-dphiMinus x₀ x₁ - 2 * a) := by
    have hid : (1 + c) * (-dphiMinus x₀ x₁ - 2 * a) = s * ((b + c) * (1 + c) - 2 * a * s) := by
      dsimp only [dphiMinus]; linear_combination 2 * a * (Real.sin_sq_add_cos_sq (x₁ / 2))
    rw [hid]
    have h1 : (b + c) ^ 2 ≤ (b + c) * (1 + c) := by nlinarith
    have h2 : 4 * a * s ≤ (b + c) ^ 2 := by dsimp only [phiMinus] at hphi; linarith
    exact mul_nonneg hs (by nlinarith)
  linarith [nonneg_of_mul_nonneg_right hmul (by linarith : 0 < 1 + c)]

private lemma dphiMinus_ge_pos_of_nonneg {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ Ioc 0 Real.pi) (hx₁ : x₁ ∈ Ioc (2 * Real.pi - x₀) (2 * Real.pi))
    (hphi : 0 ≤ phiMinus x₀ x₁) :
    2 * Real.sin (x₀ / 2) ≤ dphiMinus x₀ x₁ := by
  set a := Real.sin (x₀ / 2); set b := Real.cos (x₀ / 2)
  set s := Real.sin (x₁ / 2); set c' := -Real.cos (x₁ / 2)
  have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1])
    (by linarith [hx₀.2, Real.pi_pos])
  have hb : 0 ≤ b := Real.cos_nonneg_of_mem_Icc (x := x₀ / 2)
    ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩
  have hs : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx₁.1, hx₀.2, Real.pi_pos])
    (by linarith [hx₁.2])
  have hcb : 0 < c' - b := by
    have hlt := Real.strictAntiOn_cos ⟨by linarith [hx₀.2, Real.pi_pos], by linarith [hx₀.1]⟩
      ⟨by linarith [hx₁.1, hx₀.2, Real.pi_pos], by linarith [hx₁.2]⟩
      (by linarith [hx₁.1] : Real.pi - x₀ / 2 < x₁ / 2)
    rw [Real.cos_pi_sub] at hlt; dsimp only [c']; linarith
  have hmul : 0 ≤ (1 + c') * (dphiMinus x₀ x₁ - 2 * a) := by
    have hid : (1 + c') * (dphiMinus x₀ x₁ - 2 * a) =
        s * ((c' - b) * (1 + c') - 2 * a * s) := by
      dsimp only [dphiMinus, c']; linear_combination 2 * a * (Real.sin_sq_add_cos_sq (x₁ / 2))
    rw [hid]
    have h1 : (c' - b) ^ 2 ≤ (c' - b) * (1 + c') := by nlinarith
    have h2 : 4 * a * s ≤ (c' - b) ^ 2 := by
      dsimp only [phiMinus] at hphi; dsimp only [c']; linarith
    exact mul_nonneg hs (by nlinarith)
  linarith [nonneg_of_mul_nonneg_right hmul (by linarith : 0 < 1 + c')]

private lemma root_mvt_zero_neg {f f' : ℝ → ℝ} {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hcont : Continuous f) (hderiv : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : 0 < f 0) (hfL : f L < 0) (hbound : ∀ x ∈ Ico 0 L, 0 ≤ f x → f' x ≤ -c) :
    ∃ r ∈ Ioo 0 L, f r = 0 ∧ (∀ x ∈ Ico 0 r, 0 < f x) ∧
      (∀ x ∈ Icc 0 r, c * (r - x) ≤ f x) ∧ (∀ x ∈ Ioo r L, f x < 0) := by
  set S : Set ℝ := {t | t ∈ Icc 0 L ∧ f t ≤ 0}
  set r : ℝ := sInf S
  have hS_ne : S.Nonempty := ⟨L, ⟨hL.le, le_rfl⟩, hfL.le⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ (ht : _ ∈ S) ↦ ht.1.1⟩
  have hr_mem : r ∈ Icc 0 L :=
    ⟨le_csInf hS_ne fun _ (ht : _ ∈ S) ↦ ht.1.1, csInf_le hS_bdd ⟨⟨hL.le, le_rfl⟩, hfL.le⟩⟩
  have hr_pos_on : ∀ t ∈ Ico 0 r, 0 < f t := fun t ht ↦ by
    by_contra hle; push Not at hle
    exact absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans hr_mem.2⟩, hle⟩) (not_le.mpr ht.2)
  have hr_le0 : f r ≤ 0 :=
    (isClosed_le hcont continuous_const).closure_subset_iff.mpr (fun _ (ht : _ ∈ S) ↦ ht.2)
      (csInf_mem_closure hS_ne hS_bdd)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ by rw [← h] at hr_le0; linarith
  have hr_eq0 : f r = 0 := by
    refine le_antisymm hr_le0 ?_; by_contra hlt; push Not at hlt
    obtain ⟨t, ht_neg, ht_mem⟩ :=
      (Filter.Eventually.and
        (hcont.continuousWithinAt.preimage_mem_nhdsWithin (Iio_mem_nhds hlt))
        (Ioo_mem_nhdsLT hr_pos)).exists
    exact absurd (hr_pos_on t ⟨ht_mem.1.le, ht_mem.2⟩) (not_lt.mpr (by exact ht_neg.le))
  have hr_lt : r < L := lt_of_le_of_ne hr_mem.2 fun h ↦ by rw [h] at hr_eq0; linarith
  have hlb : ∀ x ∈ Icc 0 r, c * (r - x) ≤ f x := fun x hx ↦ by
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc x r) hcont.continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hderiv t).deriv]
        exact hbound t ⟨hx.1.trans ht.1.le, ht.2.trans hr_lt⟩
          (hr_pos_on t ⟨hx.1.trans ht.1.le, ht.2⟩).le) x ⟨le_rfl, hx.2⟩ r ⟨hx.2, le_rfl⟩ hx.2
    linarith
  have hneg : ∀ t ∈ Ioo r L, f t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    have hgt : ∃ w ∈ Ioo r L, 0 < f w := by
      rcases eq_or_lt_of_le hge with _ | hp
      · have hneg_d : f' t < 0 := by linarith [hbound t ⟨(hr_pos.trans ht.1).le, ht.2⟩ hge]
        have hlt_ev : ∀ᶠ z in 𝓝[<] t, f t < f z := by
          have hmem := ((hasDerivAt_iff_tendsto_slope.mp (hderiv t)).mono_left
            (nhdsWithin_mono t fun _ (h : _ ∈ Iio t) ↦ ne_of_lt h)) (Iio_mem_nhds hneg_d)
          filter_upwards [hmem, Ioo_mem_nhdsLT ht.1] with z hz hzx
          have hq : (f z - f t) / (z - t) < 0 := by simpa [slope_def_field] using hz
          have hzt : z - t < 0 := sub_neg.mpr hzx.2
          have hmul : 0 < ((f z - f t) / (z - t)) * (z - t) := mul_pos_of_neg_of_neg hq hzt
          rw [div_mul_cancel₀ _ hzt.ne] at hmul
          linarith
        obtain ⟨w, hw1, hw2⟩ := (hlt_ev.and (Ioo_mem_nhdsLT ht.1)).exists
        exact ⟨w, ⟨hw2.1, hw2.2.trans ht.2⟩, by linarith⟩
      · exact ⟨t, ht, hp⟩
    obtain ⟨w, hw, hpw⟩ := hgt
    set T₁ : Set ℝ := {z | z ∈ Icc r w ∧ f z ≤ 0}; set z₀ : ℝ := sSup T₁
    have hT₁_ne : T₁.Nonempty := ⟨r, ⟨le_rfl, hw.1.le⟩, hr_eq0.le⟩
    have hT₁_bdd : BddAbove T₁ := ⟨w, fun _ (hz : _ ∈ T₁) ↦ hz.1.2⟩
    have hz₀_mem : z₀ ∈ Icc r w :=
      ⟨le_csSup hT₁_bdd ⟨⟨le_rfl, hw.1.le⟩, hr_eq0.le⟩,
        csSup_le hT₁_ne fun _ (hz : _ ∈ T₁) ↦ hz.1.2⟩
    have hz₀_le0 : f z₀ ≤ 0 :=
      (isClosed_le hcont continuous_const).closure_subset_iff.mpr (fun _ (hz : _ ∈ T₁) ↦ hz.2)
        (csSup_mem_closure hT₁_ne hT₁_bdd)
    have hz₀_lt : z₀ < w := lt_of_le_of_ne hz₀_mem.2 fun h ↦ by rw [← h] at hpw; linarith
    have hz₀_pos_on : ∀ y ∈ Ioc z₀ w, 0 < f y := fun y hy ↦ by
      by_contra hle; push Not at hle
      exact absurd (le_csSup hT₁_bdd ⟨⟨hz₀_mem.1.trans hy.1.le, hy.2⟩, hle⟩) (not_le.mpr hy.1)
    have hz₀_ge0 : 0 ≤ f z₀ := by
      by_contra hlt; push Not at hlt
      obtain ⟨y, hy_neg, hy_mem⟩ :=
        (Filter.Eventually.and
          (hcont.continuousWithinAt.preimage_mem_nhdsWithin (Iio_mem_nhds hlt))
          (Ioo_mem_nhdsGT hz₀_lt)).exists
      exact absurd (hz₀_pos_on y ⟨hy_mem.1, hy_mem.2.le⟩) (not_lt.mpr (by exact hy_neg.le))
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc z₀ w) hcont.continuousOn
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt) (fun y hy ↦ by
        rw [interior_Icc] at hy; rw [(hderiv y).deriv]
        exact hbound y ⟨(hr_pos.trans_le hz₀_mem.1).trans hy.1 |>.le, hy.2.trans hw.2⟩
          (hz₀_pos_on y ⟨hy.1, hy.2.le⟩).le) z₀ ⟨le_rfl, hz₀_lt.le⟩ w ⟨hz₀_lt.le, le_rfl⟩
      hz₀_lt.le
    nlinarith
  exact ⟨r, ⟨hr_pos, hr_lt⟩, hr_eq0, hr_pos_on, hlb, hneg⟩

private lemma phiMinus_roots_and_lower_bound_le_pi {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc 0 Real.pi) :
    let m := 2 * Real.pi - x₀
    ∃ x₁' x₁'' : ℝ,
      0 < x₁' ∧ x₁' < m ∧ m < x₁'' ∧ x₁'' < 2 * Real.pi ∧
      phiMinus x₀ x₁' = 0 ∧ phiMinus x₀ x₁'' = 0 ∧
      (∀ x₁ ∈ Icc 0 x₁', 2 * Real.sin (x₀ / 2) * (x₁' - x₁) ≤ phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Ico 0 x₁', 0 < phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Ioo x₁' x₁'', phiMinus x₀ x₁ < 0) ∧
      (∀ x₁ ∈ Ioc x₁'' (2 * Real.pi), 0 < phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Icc x₁'' (2 * Real.pi), 2 * Real.sin (x₀ / 2) * (x₁ - x₁'') ≤ phiMinus x₀ x₁) := by
  intro m; set a := Real.sin (x₀ / 2)
  have ha : 0 < a := Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1])
    (by linarith [hx₀.2, Real.pi_pos])
  have h0_pos : 0 < phiMinus x₀ 0 := by
    dsimp [phiMinus]; simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
    have hc0 := Real.cos_nonneg_of_mem_Icc (x := x₀ / 2)
      ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩
    exact sq_pos_of_pos (by linarith)
  have hm_neg : phiMinus x₀ m < 0 := by
    dsimp [phiMinus, m]
    rw [show (2 * Real.pi - x₀) / 2 = Real.pi - x₀ / 2 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      add_neg_cancel, sq, zero_mul, zero_sub]
    nlinarith [sq_pos_of_pos ha]
  have h2pi_pos : 0 < phiMinus x₀ (2 * Real.pi) := by
    dsimp [phiMinus]
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi, mul_zero, sub_zero]
    have hlt1 : Real.cos (x₀ / 2) < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by linarith [hx₀.1], by linarith [hx₀.2, Real.pi_pos]⟩ (by linarith [hx₀.1] : 0 < x₀ / 2)
    exact sq_pos_of_ne_zero (by linarith)
  obtain ⟨x₁', hx₁', hx₁'0, hpos₁, hlb₁, hneg₁⟩ := root_mvt_zero_neg (c := 2 * a)
    (by dsimp [m]; linarith [hx₀.2, Real.pi_pos]) (by positivity) (continuous_phiMinus x₀)
    (hasDerivAt_phiMinus x₀) h0_pos hm_neg fun x hx hnn ↦ dphiMinus_le_neg_of_nonneg hx₀ hx hnn
  let g : ℝ → ℝ := fun t ↦ phiMinus x₀ (2 * Real.pi - t)
  let g' : ℝ → ℝ := fun t ↦ -dphiMinus x₀ (2 * Real.pi - t)
  have hg_cont : Continuous g := (continuous_phiMinus x₀).comp (continuous_const.sub continuous_id)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := fun t ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi - s) (-1 : ℝ) t :=
      ((hasDerivAt_const t (2 * Real.pi)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact ((hasDerivAt_phiMinus x₀ (2 * Real.pi - t)).comp t hsub).congr_deriv (by dsimp [g']; ring)
  obtain ⟨y₁, hy₁, hy₁0, hpos₂, hlb₂, hneg₂⟩ := root_mvt_zero_neg (c := 2 * a)
    (by dsimp [m]; linarith [hx₀.1] : 0 < 2 * Real.pi - m) (by positivity) hg_cont hg_deriv
    (by change 0 < phiMinus x₀ (2 * Real.pi - 0); rw [sub_zero]; exact h2pi_pos)
    (by change phiMinus x₀ (2 * Real.pi - (2 * Real.pi - m)) < 0
        rw [sub_sub_cancel]; exact hm_neg)
    fun t ht hnn ↦ by
      have hge := dphiMinus_ge_pos_of_nonneg hx₀ ⟨by linarith [ht.2], by linarith [ht.1]⟩ hnn
      dsimp only [g']; linarith
  have hg_eq : ∀ x₁, g (2 * Real.pi - x₁) = phiMinus x₀ x₁ := fun x₁ ↦ by
    dsimp only [g]; rw [sub_sub_cancel]
  refine ⟨x₁', 2 * Real.pi - y₁, hx₁'.1, hx₁'.2, by linarith [hy₁.2], by linarith [hy₁.1],
    hx₁'0, ?_, hlb₁, hpos₁, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
  · rw [← hg_eq (2 * Real.pi - y₁), sub_sub_cancel]; exact hy₁0
  · rcases lt_trichotomy x₁ m with hlt | rfl | hgt
    · exact hneg₁ x₁ ⟨hx₁.1, hlt⟩
    · exact hm_neg
    · rw [← hg_eq x₁]; exact hneg₂ (2 * Real.pi - x₁) ⟨by linarith [hx₁.2], by linarith⟩
  · rw [← hg_eq x₁]; exact hpos₂ (2 * Real.pi - x₁) ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
  · rw [← hg_eq x₁, show x₁ - (2 * Real.pi - y₁) = y₁ - (2 * Real.pi - x₁) by ring]
    exact hlb₂ (2 * Real.pi - x₁) ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩

theorem phiMinus_roots_and_lower_bound {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    let m := 2 * Real.pi - x₀
    ∃ x₁' x₁'' : ℝ,
      0 < x₁' ∧ x₁' < m ∧ m < x₁'' ∧ x₁'' < 2 * Real.pi ∧
      phiMinus x₀ x₁' = 0 ∧ phiMinus x₀ x₁'' = 0 ∧
      (∀ x₁ ∈ Icc 0 x₁', 2 * Real.sin (x₀ / 2) * (x₁' - x₁) ≤ phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Ico 0 x₁', 0 < phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Ioo x₁' x₁'', phiMinus x₀ x₁ < 0) ∧
      (∀ x₁ ∈ Ioc x₁'' (2 * Real.pi), 0 < phiMinus x₀ x₁) ∧
      (∀ x₁ ∈ Icc x₁'' (2 * Real.pi), 2 * Real.sin (x₀ / 2) * (x₁ - x₁'') ≤ phiMinus x₀ x₁) := by
  by_cases hle : x₀ ≤ Real.pi
  · exact phiMinus_roots_and_lower_bound_le_pi ⟨hx₀.1, hle⟩
  · push Not at hle
    obtain ⟨y₁', y₁'', hy1, hy2, hy3, hy4, hyz1, hyz2, hlb1, hpos1, hneg, hpos2, hlb2⟩ :=
      phiMinus_roots_and_lower_bound_le_pi
        (show 2 * Real.pi - x₀ ∈ Ioc 0 Real.pi from ⟨by linarith [hx₀.2], by linarith⟩)
    set x₁' := 2 * Real.pi - y₁''; set x₁'' := 2 * Real.pi - y₁'
    have hsin_eq : Real.sin (x₀ / 2) = Real.sin ((2 * Real.pi - x₀) / 2) := by
      rw [show (2 * Real.pi - x₀) / 2 = Real.pi - x₀ / 2 by ring, Real.sin_pi_sub]
    refine ⟨x₁', x₁'', by dsimp [x₁']; linarith, by dsimp [x₁']; linarith,
      by dsimp [x₁'']; linarith, by dsimp [x₁'']; linarith,
      by rw [← phiMinus_reflect, show 2 * Real.pi - x₁' = y₁'' by dsimp [x₁']; ring]; exact hyz2,
      by rw [← phiMinus_reflect, show 2 * Real.pi - x₁'' = y₁' by dsimp [x₁'']; ring]; exact hyz1,
      fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ ↦ ?_⟩
    · rw [← phiMinus_reflect, hsin_eq, show x₁' - x₁ = 2 * Real.pi - x₁ - y₁'' by
        dsimp [x₁']; ring]
      exact hlb2 _ ⟨by dsimp [x₁'] at hx₁; linarith [hx₁.2], by linarith [hx₁.1]⟩
    · rw [← phiMinus_reflect]
      exact hpos2 _ ⟨by dsimp [x₁'] at hx₁; linarith [hx₁.2], by linarith [hx₁.1]⟩
    · rw [← phiMinus_reflect]
      exact hneg _ ⟨by dsimp [x₁''] at hx₁; linarith [hx₁.2],
        by dsimp [x₁'] at hx₁; linarith [hx₁.1]⟩
    · rw [← phiMinus_reflect]
      exact hpos1 _ ⟨by linarith [hx₁.2], by dsimp [x₁''] at hx₁; linarith [hx₁.1]⟩
    · rw [← phiMinus_reflect, hsin_eq, show x₁ - x₁'' = y₁' - (2 * Real.pi - x₁) by
        dsimp [x₁'']; ring]
      exact hlb1 _ ⟨by linarith [hx₁.2], by dsimp [x₁''] at hx₁; linarith [hx₁.1]⟩

/-- Sharp root localization and linear lower bounds for `fputDenominatorMinus` when
$x_0 \in (0, \pi]$. -/
theorem fputDenominatorMinus_roots_and_lower_bound {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc 0 Real.pi) :
    ∃ x₁' x₁'' : ℝ,
      0 < x₁' ∧ x₁' < 2 * Real.pi - x₀ ∧ 2 * Real.pi - x₀ < x₁'' ∧ x₁'' < 2 * Real.pi ∧
      fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁' : AddCircle (2 * Real.pi)) = 0 ∧
      fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁'' : AddCircle (2 * Real.pi)) = 0 ∧
      (∀ x₁ ∈ Ico 0 x₁' ∪ Ioc x₁'' (2 * Real.pi),
        0 < fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) ∧
      (∀ x₁ ∈ Icc x₁' x₁'',
        fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi)) ≤ 0) ∧
      (∀ x₁ ∈ Ioo x₁' x₁'',
        fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi)) < 0) ∧
      (∀ x₁ ∈ Icc 0 x₁',
        2 * fputDispersion (x₀ : AddCircle (2 * Real.pi)) * (x₁' - x₁) ≤
          fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) ∧
      (∀ x₁ ∈ Icc x₁'' (2 * Real.pi),
        2 * fputDispersion (x₀ : AddCircle (2 * Real.pi)) * (x₁ - x₁'') ≤
          fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) := by
  obtain ⟨x₁', x₁'', h1, h2, h3, h4, hz1, hz2, hlb1, hpos1, hneg, hpos2, hlb2⟩ :=
    phiMinus_roots_and_lower_bound_le_pi hx₀
  have hx₀_mem : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨hx₀.1.le, by linarith [hx₀.2, Real.pi_pos]⟩
  have hω₀ : fputDispersion (x₀ : T) = Real.sin (x₀ / 2) := by
    rw [fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem hx₀_mem]
  have hm_lt : 2 * Real.pi - x₀ < 2 * Real.pi := by linarith [hx₀.1]
  have h2pi_eq :
      phiMinus x₀ (2 * Real.pi) ≤ fputDenominatorMinus (x₀ : T) ((2 * Real.pi : ℝ) : T) := by
    rw [show ((2 * Real.pi : ℝ) : T) = 0 from AddCircle.coe_period (2 * Real.pi),
      fputDenominatorMinus_def, toIcoTwoPi_coe_of_mem hx₀_mem, toIcoTwoPi_zero, zero_div,
      Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
    dsimp [phiMinus]
    rw [show (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi, Real.sin_pi, mul_zero, sub_zero]
    have hc := Real.cos_nonneg_of_mem_Icc (x := x₀ / 2)
      ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩
    linarith [show (Real.cos (x₀ / 2) + 1) ^ 2 - (Real.cos (x₀ / 2) + -1) ^ 2 =
      4 * Real.cos (x₀ / 2) by ring]
  refine ⟨x₁', x₁'', h1, h2, h3, h4,
    (fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨h1.le, h2.trans hm_lt⟩).trans hz1,
    (fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).le, h4⟩).trans hz2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x₁ (hx₁ | hx₁)
    · rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨hx₁.1, hx₁.2.trans (h2.trans hm_lt)⟩]
      exact hpos1 x₁ hx₁
    · rcases eq_or_lt_of_le hx₁.2 with rfl | hlt
      · exact (hpos2 _ ⟨hx₁.1, le_rfl⟩).trans_le h2pi_eq
      · rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).trans hx₁.1 |>.le,
          hlt⟩]
        exact hpos2 x₁ hx₁
  · intro x₁ hx₁
    rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨h1.le.trans hx₁.1, hx₁.2.trans_lt h4⟩]
    rcases eq_or_lt_of_le hx₁.1 with rfl | hl
    · exact hz1.le
    · rcases eq_or_lt_of_le hx₁.2 with rfl | hr
      · exact hz2.le
      · exact (hneg x₁ ⟨hl, hr⟩).le
  · intro x₁ hx₁
    rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans hx₁.1).le, hx₁.2.trans h4⟩]
    exact hneg x₁ hx₁
  · intro x₁ hx₁
    rw [hω₀, fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨hx₁.1, hx₁.2.trans_lt (h2.trans hm_lt)⟩]
    exact hlb1 x₁ hx₁
  · intro x₁ hx₁; rw [hω₀]
    rcases eq_or_lt_of_le hx₁.2 with rfl | hlt
    · exact (hlb2 _ hx₁).trans h2pi_eq
    · rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).le.trans hx₁.1, hlt⟩]
      exact hlb2 x₁ hx₁

/-- Symmetric sharp root localization and linear lower bounds for `fputDenominatorMinus` when
$x_0 \in (\pi, 2\pi)$. -/
theorem fputDenominatorMinus_roots_and_lower_bound_gt_pi {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo Real.pi (2 * Real.pi)) :
    ∃ x₁' x₁'' : ℝ,
      0 < x₁' ∧ x₁' < 2 * Real.pi - x₀ ∧ 2 * Real.pi - x₀ < x₁'' ∧ x₁'' < 2 * Real.pi ∧
      fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁' : AddCircle (2 * Real.pi)) = 0 ∧
      fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁'' : AddCircle (2 * Real.pi)) = 0 ∧
      (∀ x₁ ∈ Ico 0 x₁' ∪ Ioo x₁'' (2 * Real.pi),
        0 < fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) ∧
      (∀ x₁ ∈ Icc x₁' x₁'',
        fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi)) ≤ 0) ∧
      (∀ x₁ ∈ Ioo x₁' x₁'',
        fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi)) < 0) ∧
      (∀ x₁ ∈ Icc 0 x₁',
        2 * fputDispersion (x₀ : AddCircle (2 * Real.pi)) * (x₁' - x₁) ≤
          fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) ∧
      (∀ x₁ ∈ Ico x₁'' (2 * Real.pi),
        2 * fputDispersion (x₀ : AddCircle (2 * Real.pi)) * (x₁ - x₁'') ≤
          fputDenominatorMinus (x₀ : AddCircle (2 * Real.pi)) (x₁ : AddCircle (2 * Real.pi))) := by
  obtain ⟨x₁', x₁'', h1, h2, h3, h4, hz1, hz2, hlb1, hpos1, hneg, hpos2, hlb2⟩ :=
    phiMinus_roots_and_lower_bound ⟨Real.pi_pos.trans hx₀.1, hx₀.2⟩
  have hx₀_mem : x₀ ∈ Ico 0 (2 * Real.pi) := ⟨(Real.pi_pos.trans hx₀.1).le, hx₀.2⟩
  have hω₀ : fputDispersion (x₀ : T) = Real.sin (x₀ / 2) := by
    rw [fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem hx₀_mem]
  have hm_lt : 2 * Real.pi - x₀ < 2 * Real.pi := by linarith [Real.pi_pos, hx₀.1]
  refine ⟨x₁', x₁'', h1, h2, h3, h4,
    (fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨h1.le, h2.trans hm_lt⟩).trans hz1,
    (fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).le, h4⟩).trans hz2,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro x₁ (hx₁ | hx₁)
    · rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨hx₁.1, hx₁.2.trans (h2.trans hm_lt)⟩]
      exact hpos1 x₁ hx₁
    · rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).trans hx₁.1 |>.le,
        hx₁.2⟩]
      exact hpos2 x₁ ⟨hx₁.1, hx₁.2.le⟩
  · intro x₁ hx₁
    rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨h1.le.trans hx₁.1, hx₁.2.trans_lt h4⟩]
    rcases eq_or_lt_of_le hx₁.1 with rfl | hl
    · exact hz1.le
    · rcases eq_or_lt_of_le hx₁.2 with rfl | hr
      · exact hz2.le
      · exact (hneg x₁ ⟨hl, hr⟩).le
  · intro x₁ hx₁
    rw [fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans hx₁.1).le, hx₁.2.trans h4⟩]
    exact hneg x₁ hx₁
  · intro x₁ hx₁
    rw [hω₀, fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨hx₁.1, hx₁.2.trans_lt (h2.trans hm_lt)⟩]
    exact hlb1 x₁ hx₁
  · intro x₁ hx₁
    rw [hω₀, fputDenominatorMinus_eq_phiMinus hx₀_mem ⟨(h1.trans (h2.trans h3)).le.trans hx₁.1,
      hx₁.2⟩]
    exact hlb2 x₁ ⟨hx₁.1, hx₁.2.le⟩

end DenominatorMinusBounds

/-! ### 2. $K_1$ Cutoff-to-$L^\infty + L^2$ and Small-$F^-$ Bounds -/

section KernelK1Bounds

/-- Resonant collision kernel weight $\omega_0 \omega_1 \omega_2 \omega_3 / \sqrt{F^+_{0,2}}$. -/
def fputResonantWeight (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
    fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)

theorem fputResonantWeight_def (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputResonantWeight ξ₀ ξ₂ =
      fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
        fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂) := by rfl

theorem fputResonantWeight_nonneg (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    0 ≤ fputResonantWeight ξ₀ ξ₂ := by
  dsimp only [fputResonantWeight]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (fputDispersion_nonneg _)
    (fputDispersion_nonneg _)) (fputDispersion_nonneg _)) (fputDispersion_nonneg _))
    (Real.sqrt_nonneg _)

theorem fputResonantMap_neg {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputResonantMap (-ξ₀) (-ξ₂) = -fputResonantMap ξ₀ ξ₂ := by
  rw [fputResonantMap_def, fputResonantMap_def, toIcoTwoPi_neg_of_ne_zero h₀,
    toIcoTwoPi_neg_of_ne_zero h₂, fputResonantReal_def, fputResonantReal_def,
    ← QuotientAddGroup.mk_neg]
  congr 1; set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  rw [show (2 * Real.pi - x₂) - (2 * Real.pi - x₀) = -(x₂ - x₀) by ring, abs_neg,
    show (2 * Real.pi - x₀ + (2 * Real.pi - x₂)) / 4 = Real.pi - (x₀ + x₂) / 4 by ring,
    Real.cos_pi_sub, mul_neg, Real.arcsin_neg]; ring

theorem fputFourthFreq_neg {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputFourthFreq (-ξ₀) (-ξ₂) = -fputFourthFreq ξ₀ ξ₂ := by
  rw [fputFourthFreq_def, fputFourthFreq_def, fputResonantMap_neg h₀ h₂]; abel

theorem fputDenominatorPlus_neg {ξ₀ ξ₂ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) :
    fputDenominatorPlus (-ξ₀) (-ξ₂) = fputDenominatorPlus ξ₀ ξ₂ := by
  rw [fputDenominatorPlus_def, fputDenominatorPlus_def, toIcoTwoPi_neg_of_ne_zero h₀,
    toIcoTwoPi_neg_of_ne_zero h₂]
  set x₀ := toIcoTwoPi ξ₀; set x₂ := toIcoTwoPi ξ₂
  rw [show (2 * Real.pi - x₀) / 2 = Real.pi - x₀ / 2 by ring,
    show (2 * Real.pi - x₂) / 2 = Real.pi - x₂ / 2 by ring,
    Real.cos_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_pi_sub]; ring

theorem fputResonantWeight_neg (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputResonantWeight (-ξ₀) (-ξ₂) = fputResonantWeight ξ₀ ξ₂ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputResonantWeight]
  · by_cases h₂ : ξ₂ = 0
    · subst h₂; simp [fputResonantWeight]
    · dsimp only [fputResonantWeight]
      rw [fputResonantMap_neg h₀ h₂, fputFourthFreq_neg h₀ h₂, fputDenominatorPlus_neg h₀ h₂,
        fputDispersion_neg, fputDispersion_neg, fputDispersion_neg, fputDispersion_neg]

private lemma lintegral_const_sub_eq (c : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f (c - x) ∂volume = ∫⁻ x, f x ∂volume := by
  let g : ℝ → ℝ := fun x ↦ c - x
  have himg : g '' univ = univ := by
    rw [image_univ]; exact range_eq_univ.mpr fun y ↦ ⟨c - y, by dsimp [g]; ring⟩
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul (f := g) (f' := fun _ ↦ (-1 : ℝ))
    MeasurableSet.univ (fun x _ ↦ (((hasDerivAt_const x c).sub
      (hasDerivAt_id x)).congr_deriv (by norm_num)).hasDerivWithinAt)
    (fun x _ y _ hxy ↦ by dsimp [g] at hxy; linarith) f
  simpa [g, himg] using hcov.symm

theorem setLIntegral_const_sub_Ioo (c a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a b, f (c - x) ∂volume = ∫⁻ y in Ioo (c - b) (c - a), f y ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_const_sub_eq c (fun y ↦ (Ioo (c - b) (c - a)).indicator f y)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx, indicator_of_mem (⟨by linarith [hx.2], by linarith [hx.1]⟩ :
      c - x ∈ Ioo (c - b) (c - a))]
  · rw [indicator_of_notMem hx, indicator_of_notMem
      fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩]

theorem setLIntegral_add_left_Ioo (c a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo a b, f (c + x) ∂volume = ∫⁻ y in Ioo (c + a) (c + b), f y ∂volume := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_add_left_eq_self (μ := volume) (fun y ↦ (Ioo (c + a) (c + b)).indicator f y) c]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ Ioo a b
  · rw [indicator_of_mem hx, indicator_of_mem (⟨by linarith [hx.1], by linarith [hx.2]⟩ :
      c + x ∈ Ioo (c + a) (c + b))]
  · rw [indicator_of_notMem hx, indicator_of_notMem
      fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩]

theorem measurePreserving_neg_brillouin :
    MeasurePreserving (fun ξ : AddCircle (2 * Real.pi) ↦ -ξ) brillouinMeasure brillouinMeasure := by
  classical
  refine ⟨measurable_neg, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_neg hs, ← lintegral_indicator_one hs,
    ← lintegral_indicator_one (measurable_neg hs),
    lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0,
    lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 (2 * Real.pi)
    (fun y : ℝ ↦ s.indicator (1 : T → ℝ≥0∞) (y : T))
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
  rw [indicator_apply, indicator_apply, mem_preimage, Pi.one_apply, Pi.one_apply,
    show -((y : ℝ) : T) = ((2 * Real.pi - y : ℝ) : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]

theorem fputDispersion_coe_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (2 * Real.pi)) :
    fputDispersion (x : AddCircle (2 * Real.pi)) = Real.sin (x / 2) := by
  rw [fputDispersion_eq_sin_half, toIcoTwoPi_coe_of_mem ⟨hx.1.le, hx.2⟩]

theorem brillouinMeasure_singleton (ξ₀ : AddCircle (2 * Real.pi)) :
    brillouinMeasure ({ξ₀} : Set (AddCircle (2 * Real.pi))) = 0 := by
  have hsub : ((↑) : ℝ → T) ⁻¹' {ξ₀} ∩ Ioo 0 (2 * Real.pi) ⊆ {toIcoTwoPi ξ₀} :=
    fun x ⟨hx1, hx2⟩ ↦ by
      rw [mem_singleton_iff, ← toIcoTwoPi_coe_of_mem ⟨hx2.1.le, hx2.2⟩, mem_preimage.mp hx1]
  rw [← measurePreserving_coe_Ioo.measure_preimage (measurableSet_singleton ξ₀).nullMeasurableSet,
    Measure.restrict_apply (QuotientAddGroup.continuous_mk.measurable (measurableSet_singleton ξ₀))]
  exact measure_mono_null hsub (Real.volume_singleton)

theorem fputResonantWeight_pos {ξ₀ ξ₂ : AddCircle (2 * Real.pi)}
    (h₀ : ξ₀ ≠ 0) (h₂ : ξ₂ ≠ 0) (hne : ξ₀ ≠ ξ₂) :
    0 < fputResonantWeight ξ₀ ξ₂ := by
  have hw₀ := (fputDispersion_pos_iff ξ₀).2 h₀; have hw₂ := (fputDispersion_pos_iff ξ₂).2 h₂
  have hdiff_ne : toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀ ≠ 0 := fun h ↦ hne <| by
    rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₂, show toIcoTwoPi ξ₀ = toIcoTwoPi ξ₂ by linarith]
  have htan_ne : Real.tan ((toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4) ≠ 0 := by
    rw [Real.tan_eq_sin_div_cos]
    refine div_ne_zero (Real.sin_ne_zero_iff.mpr fun k hk ↦ ?_)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [toIcoTwoPi_nonneg ξ₂, toIcoTwoPi_lt_two_pi ξ₀],
        by linarith [toIcoTwoPi_nonneg ξ₀, toIcoTwoPi_lt_two_pi ξ₂]⟩).ne'
    have hlt : |(toIcoTwoPi ξ₂ - toIcoTwoPi ξ₀) / 4| < Real.pi / 2 := abs_lt.2
      ⟨by linarith [toIcoTwoPi_nonneg ξ₂, toIcoTwoPi_lt_two_pi ξ₀],
       by linarith [toIcoTwoPi_nonneg ξ₀, toIcoTwoPi_lt_two_pi ξ₂]⟩
    rcases le_or_gt k (-1) with hk1 | hk1
    · have : (k : ℝ) * Real.pi ≤ -Real.pi := by
        nlinarith [Real.pi_pos, show (k : ℝ) ≤ -1 by exact_mod_cast hk1]
      linarith [abs_lt.mp hlt]
    · rcases le_or_gt 1 k with hk2 | hk2
      · have : Real.pi ≤ (k : ℝ) * Real.pi := by
          nlinarith [Real.pi_pos, show (1 : ℝ) ≤ k by exact_mod_cast hk2]
        linarith [abs_lt.mp hlt]
      · rw [show k = 0 by omega, Int.cast_zero, zero_mul] at hk
        exact hdiff_ne (by linarith)
  have h13 : 0 < fputDispersion (fputResonantMap ξ₀ ξ₂) *
      fputDispersion (fputFourthFreq ξ₀ ξ₂) := by
    rw [fputDispersion_mul_resonant_eq]; exact mul_pos (sq_pos_of_ne_zero htan_ne) (mul_pos hw₀ hw₂)
  have hw₁ : 0 < fputDispersion (fputResonantMap ξ₀ ξ₂) :=
    lt_of_le_of_ne (fputDispersion_nonneg _) fun h ↦ by simp [← h] at h13
  have hw₃ : 0 < fputDispersion (fputFourthFreq ξ₀ ξ₂) :=
    lt_of_le_of_ne (fputDispersion_nonneg _) fun h ↦ by simp [← h] at h13
  dsimp only [fputResonantWeight]
  exact div_pos (by positivity) (Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _))

theorem trig_id_k1_jacobian {x₀ x₁ x₂ x₃ : ℝ}
    (hmom : x₀ + x₁ = x₂ + x₃ + 2 * Real.pi)
    (hen : Real.sin (x₀ / 2) + Real.sin (x₁ / 2) = Real.sin (x₂ / 2) + Real.sin (x₃ / 2)) :
    (Real.cos (x₂ / 2) - Real.cos (x₃ / 2)) ^ 2 = phiMinus x₀ x₁ ∧
      (Real.cos (x₁ / 2) - Real.cos (x₃ / 2)) ^ 2 =
        (Real.cos (x₀ / 2) + Real.cos (x₂ / 2)) ^ 2 +
          4 * Real.sin (x₀ / 2) * Real.sin (x₂ / 2) := by
  set s₀ := Real.sin (x₀ / 2); set c₀ := Real.cos (x₀ / 2)
  set s₁ := Real.sin (x₁ / 2); set c₁ := Real.cos (x₁ / 2)
  set s₂ := Real.sin (x₂ / 2); set c₂ := Real.cos (x₂ / 2)
  set s₃ := Real.sin (x₃ / 2); set c₃ := Real.cos (x₃ / 2)
  have hcos_sum : c₀ * c₁ - s₀ * s₁ = -(c₂ * c₃ - s₂ * s₃) := by
    have h := congrArg Real.cos (show (x₀ + x₁) / 2 = (x₂ + x₃) / 2 + Real.pi by linarith)
    rw [Real.cos_add_pi, show (x₀ + x₁) / 2 = x₀ / 2 + x₁ / 2 by ring,
      show (x₂ + x₃) / 2 = x₂ / 2 + x₃ / 2 by ring, Real.cos_add, Real.cos_add] at h
    exact h
  have hcos_diff : c₁ * c₃ + s₁ * s₃ = -(c₀ * c₂ + s₀ * s₂) := by
    have h := congrArg Real.cos (show (x₁ - x₃) / 2 = (x₂ - x₀) / 2 + Real.pi by linarith)
    rw [Real.cos_add_pi, show (x₁ - x₃) / 2 = x₁ / 2 - x₃ / 2 by ring,
      show (x₂ - x₀) / 2 = x₂ / 2 - x₀ / 2 by ring, Real.cos_sub, Real.cos_sub] at h
    linarith
  have hsc0 : s₀ ^ 2 + c₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₀ / 2)
  have hsc1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₁ / 2)
  have hsc2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₂ / 2)
  have hsc3 : s₃ ^ 2 + c₃ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₃ / 2)
  have hen' : s₀ + s₁ - s₂ - s₃ = 0 := by linarith
  refine ⟨?_, ?_⟩
  · dsimp only [phiMinus]; change (c₂ - c₃) ^ 2 = (c₀ + c₁) ^ 2 - 4 * s₀ * s₁
    linear_combination -2 * hcos_sum - hsc0 - hsc1 + hsc2 + hsc3 + (s₀ + s₁ + s₂ + s₃) * hen'
  · linear_combination -2 * hcos_diff - hsc0 + hsc1 - hsc2 + hsc3 + (s₀ - s₁ - s₂ + s₃) * hen'

theorem branch_gt_partition {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    let ξ₁ : ℝ → ℝ := fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi
    ∃ x₂Star ∈ Ioo 0 x₀,
      (∀ x₂ ∈ Ioo 0 x₀, HasDerivAt ξ₁ (deriv ξ₁ x₂) x₂ ∧
        |deriv ξ₁ x₂| *
            Real.sqrt (fputDenominatorPlus (x₀ : AddCircle (2 * Real.pi))
              (x₂ : AddCircle (2 * Real.pi))) =
          Real.sqrt (phiMinus x₀ (ξ₁ x₂)) ∧
        ξ₁ x₂ ∈ Ioo 0 (2 * Real.pi) ∧
        fputResonantMap (x₀ : AddCircle (2 * Real.pi)) (x₂ : AddCircle (2 * Real.pi)) =
          (ξ₁ x₂ : AddCircle (2 * Real.pi))) ∧
      (∀ x₂ ∈ Ioo 0 x₂Star, deriv ξ₁ x₂ < 0 ∧ 0 < phiMinus x₀ (ξ₁ x₂)) ∧
      (∀ x₂ ∈ Ioo x₂Star x₀, 0 < deriv ξ₁ x₂ ∧ 0 < phiMinus x₀ (ξ₁ x₂)) ∧
      InjOn ξ₁ (Ioo 0 x₂Star) ∧ InjOn ξ₁ (Ioo x₂Star x₀) := by
  intro ξ₁
  let ξ₃ : ℝ → ℝ := fun x₂ ↦ x₀ + fputBranchGt x₀ x₂ - x₂
  let d : ℝ → ℝ := fun x₂ ↦ ξ₃ x₂ - x₂
  have hξ₁_coe : ∀ x₂ ∈ Ioo 0 x₀, fputResonantMap (x₀ : T) (x₂ : T) = (ξ₁ x₂ : T) := by
    intro x₂ hx₂
    rw [fputResonantMap_def, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
      toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2.trans hx₀.2⟩,
      ← fputBranchGt_eq_fputResonantReal hx₂.2.le]
    dsimp only [ξ₁]; rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  have hξ₃_coe : ∀ x₂ ∈ Ioo 0 x₀, fputFourthFreq (x₀ : T) (x₂ : T) = (ξ₃ x₂ : T) := by
    intro x₂ hx₂
    rw [fputFourthFreq_def, hξ₁_coe x₂ hx₂]; dsimp only [ξ₁, ξ₃]
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
  have hmem₁₃ : ∀ x₂ ∈ Ioo 0 x₀, ξ₁ x₂ ∈ Ioo 0 (2 * Real.pi) ∧ ξ₃ x₂ ∈ Ioo 0 (2 * Real.pi) :=
    fun x₂ hx₂ ↦ by
      have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 hx₀.2
      exact ⟨⟨hx₂.1.trans hb.1.1, hb.1.2⟩, ⟨hb.2.1, hb.2.2.trans hx₀.2⟩⟩
  have hderiv_rel : ∀ x₂ ∈ Ioo 0 x₀, HasDerivAt ξ₁ (deriv ξ₁ x₂) x₂ ∧
      (Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2)) * deriv ξ₁ x₂ =
        Real.cos (x₂ / 2) - Real.cos (ξ₃ x₂ / 2) ∧
      (Real.cos (x₂ / 2) - Real.cos (ξ₃ x₂ / 2)) ^ 2 = phiMinus x₀ (ξ₁ x₂) ∧
      (Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2)) ^ 2 =
        fputDenominatorPlus (x₀ : T) (x₂ : T) ∧
      Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2) < 0 ∧
      deriv ξ₁ x₂ < 1 := fun x₂ hx₂ ↦ by
    have hhd := (hasDerivAt_fputBranchGt_snd
      (mem_fputSmoothDom_of_triangle hx₂.1 hx₂.2 hx₀.2)).differentiableAt.hasDerivAt
    have h1d : HasDerivAt ξ₁ (deriv (fputBranchGt x₀) x₂) x₂ := by
      have : ξ₁ = fun y ↦ fputBranchGt x₀ y + 2 * Real.pi := rfl
      exact (hhd.add_const (2 * Real.pi)).congr_deriv hhd.deriv
    have h3d : HasDerivAt ξ₃ (deriv ξ₁ x₂ - 1) x₂ := by
      have : ξ₃ = fun y ↦ x₀ + (ξ₁ y - 2 * Real.pi) - y := funext fun y ↦ by
        dsimp [ξ₁, ξ₃]; ring
      rw [this]
      exact (((hasDerivAt_const x₂ x₀).add
        ((h1d.deriv ▸ h1d).sub_const (2 * Real.pi))).sub (hasDerivAt_id' x₂)).congr_deriv (by ring)
    have h_lhs : HasDerivAt (fun y ↦ Real.sin (x₀ / 2) + Real.sin (ξ₁ y / 2))
        (1 / 2 * Real.cos (ξ₁ x₂ / 2) * deriv ξ₁ x₂) x₂ :=
      (((h1d.deriv ▸ h1d).div_const 2).sin.const_add (Real.sin (x₀ / 2))).congr_deriv (by ring)
    have h_rhs : HasDerivAt (fun y ↦ Real.sin (y / 2) + Real.sin (ξ₃ y / 2))
        (1 / 2 * Real.cos (x₂ / 2) + 1 / 2 * Real.cos (ξ₃ x₂ / 2) * (deriv ξ₁ x₂ - 1)) x₂ :=
      (((hasDerivAt_id' x₂).div_const 2).sin.add ((h3d.div_const 2).sin)).congr_deriv (by ring)
    have hev : (fun y ↦ Real.sin (y / 2) + Real.sin (ξ₃ y / 2)) =ᶠ[𝓝 x₂]
        fun y ↦ Real.sin (x₀ / 2) + Real.sin (ξ₁ y / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx₂] with y hy
      have hen := (fputResonantMap_energy_conservation (x₀ : T) (y : T)).symm
      rw [hξ₁_coe y hy, hξ₃_coe y hy, fputDispersion_coe_Ioo hx₀,
        fputDispersion_coe_Ioo (hmem₁₃ y hy).1, fputDispersion_coe_Ioo ⟨hy.1, hy.2.trans hx₀.2⟩,
        fputDispersion_coe_Ioo (hmem₁₃ y hy).2] at hen
      exact hen
    have hdeq := (h_lhs.congr_of_eventuallyEq hev).unique h_rhs
    have hen_pt := fputResonantMap_energy_conservation (x₀ : T) (x₂ : T)
    rw [hξ₁_coe x₂ hx₂, hξ₃_coe x₂ hx₂, fputDispersion_coe_Ioo hx₀,
      fputDispersion_coe_Ioo (hmem₁₃ x₂ hx₂).1, fputDispersion_coe_Ioo ⟨hx₂.1, hx₂.2.trans hx₀.2⟩,
      fputDispersion_coe_Ioo (hmem₁₃ x₂ hx₂).2] at hen_pt
    have htid := trig_id_k1_jacobian (by dsimp [ξ₁, ξ₃]; ring) hen_pt
    have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 hx₀.2
    have hcos_13 : Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2) < 0 := by
      have hcos := Real.strictAntiOn_cos
        ⟨by linarith [(hmem₁₃ x₂ hx₂).2.1], by linarith [(hmem₁₃ x₂ hx₂).2.2]⟩
        ⟨by linarith [(hmem₁₃ x₂ hx₂).1.1], by linarith [(hmem₁₃ x₂ hx₂).1.2]⟩
        (by dsimp [ξ₁, ξ₃]; linarith [hx₂.1, hx₂.2, hx₀.2] : ξ₃ x₂ / 2 < ξ₁ x₂ / 2)
      linarith
    have hcos_12 : Real.cos (ξ₁ x₂ / 2) < Real.cos (x₂ / 2) :=
      Real.strictAntiOn_cos ⟨by linarith [hx₂.1], by linarith [hx₂.2, hx₀.2]⟩
        ⟨by linarith [(hmem₁₃ x₂ hx₂).1.1], by linarith [(hmem₁₃ x₂ hx₂).1.2]⟩
        (by dsimp [ξ₁]; linarith [hb.1.1])
    have hrel : (Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2)) * deriv ξ₁ x₂ =
        Real.cos (x₂ / 2) - Real.cos (ξ₃ x₂ / 2) := by linarith
    have hd_lt : deriv ξ₁ x₂ < 1 := by
      nlinarith [show (Real.cos (ξ₁ x₂ / 2) - Real.cos (ξ₃ x₂ / 2)) * (deriv ξ₁ x₂ - 1) =
        Real.cos (x₂ / 2) - Real.cos (ξ₁ x₂ / 2) by linear_combination hrel]
    rw [fputDenominatorPlus_def, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
      toIcoTwoPi_coe_of_mem ⟨hx₂.1.le, hx₂.2.trans hx₀.2⟩]
    exact ⟨h1d.deriv ▸ h1d, hrel, htid.1, htid.2, hcos_13, hd_lt⟩
  have hd_cont : ContinuousOn d (Icc 0 x₀) := fun x₂ hx₂ ↦ by
    have hsub : Real.cos ((x₀ - x₂) / 4) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀.1, Real.pi_pos, hx₂.2],
        by linarith [hx₂.1, hx₀.2]⟩).ne'
    have htan : ContinuousAt (fun y : ℝ ↦ Real.tan ((x₀ - y) / 4)) x₂ :=
      ContinuousAt.comp (g := Real.tan) (f := fun y : ℝ ↦ (x₀ - y) / 4)
        (Real.continuousAt_tan.mpr hsub)
        (((continuousAt_const (x := x₂) (y := x₀)).sub continuousAt_id).div_const 4)
    have hcosB : ContinuousAt (fun y : ℝ ↦ Real.cos ((x₀ + y) / 4)) x₂ :=
      ContinuousAt.comp (g := Real.cos) (f := fun y : ℝ ↦ (x₀ + y) / 4)
        Real.continuous_cos.continuousAt
        (((continuousAt_const (x := x₂) (y := x₀)).add continuousAt_id).div_const 4)
    have hbr : ContinuousAt (fputBranchGt x₀) x₂ := by
      rw [show fputBranchGt x₀ = fun y ↦ (y - x₀) / 2 +
          2 * Real.arcsin (Real.tan ((x₀ - y) / 4) * Real.cos ((x₀ + y) / 4)) from
        funext (fputBranchGt_def x₀)]
      exact ((continuousAt_id.sub (continuousAt_const (x := x₂) (y := x₀))).div_const 2).add
        (continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp (htan.mul hcosB)))
    exact ((((continuousAt_const (x := x₂) (y := x₀)).add hbr).sub
      (continuousAt_id.const_mul 2)).congr
      (Eventually.of_forall fun y ↦ by dsimp [d, ξ₃]; ring)).continuousWithinAt
  have hd0 : d 0 = x₀ := by
    have hb0 : fputBranchGt x₀ 0 = 0 := by
      rw [fputBranchGt_def, zero_sub, sub_zero, add_zero, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀.1, Real.pi_pos], by linarith [hx₀.2]⟩).ne',
        Real.arcsin_sin (by linarith [hx₀.1, Real.pi_pos]) (by linarith [hx₀.2])]
      ring
    dsimp [d, ξ₃]; rw [hb0]; ring
  have hdx₀ : d x₀ = -x₀ := by
    have hbx : fputBranchGt x₀ x₀ = 0 := by simp [fputBranchGt_def]
    dsimp [d, ξ₃]; rw [hbx]; ring
  have hd_anti : StrictAntiOn d (Icc 0 x₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 x₀) hd_cont fun x₂ hx₂ ↦ by
      rw [interior_Icc] at hx₂
      obtain ⟨h1d, _, _, _, _, hd_lt⟩ := hderiv_rel x₂ hx₂
      have hd_d : HasDerivAt d (deriv ξ₁ x₂ - 2) x₂ := by
        rw [show d = fun y ↦ x₀ + (ξ₁ y - 2 * Real.pi) - 2 * y from funext fun y ↦ by
          dsimp [d, ξ₁, ξ₃]; ring]
        exact (((hasDerivAt_const x₂ x₀).add (h1d.sub_const (2 * Real.pi))).sub
          ((hasDerivAt_id x₂).const_mul 2)).congr_deriv (by ring)
      rw [hd_d.deriv]; linarith
  obtain ⟨x₂Star, hx₂S_mem, hx₂S_zero⟩ := intermediate_value_Icc' hx₀.1.le hd_cont
    (show (0 : ℝ) ∈ Icc (d x₀) (d 0) from ⟨by linarith [hx₀.1, hdx₀], by linarith [hx₀.1, hd0]⟩)
  have hx₂S_Ioo : x₂Star ∈ Ioo 0 x₀ :=
    ⟨lt_of_le_of_ne hx₂S_mem.1 fun h ↦ by rw [← h, hd0] at hx₂S_zero; linarith [hx₀.1],
      lt_of_le_of_ne hx₂S_mem.2 fun h ↦ by rw [h, hdx₀] at hx₂S_zero; linarith [hx₀.1]⟩
  have hneg : ∀ x₂ ∈ Ioo 0 x₂Star, deriv ξ₁ x₂ < 0 ∧ 0 < phiMinus x₀ (ξ₁ x₂) := fun x₂ hx₂ ↦ by
    have hx₂0 : x₂ ∈ Ioo 0 x₀ := ⟨hx₂.1, hx₂.2.trans hx₂S_Ioo.2⟩
    obtain ⟨_, hrel, hphi, _, hdn, _⟩ := hderiv_rel x₂ hx₂0
    have hd_pos : 0 < d x₂ := hx₂S_zero ▸ hd_anti ⟨hx₂.1.le, hx₂0.2.le⟩ hx₂S_mem hx₂.2
    have hcos_pos : 0 < Real.cos (x₂ / 2) - Real.cos (ξ₃ x₂ / 2) := by
      have hcos := Real.strictAntiOn_cos ⟨by linarith [hx₂.1], by linarith [hx₂0.2, hx₀.2]⟩
        ⟨by linarith [(hmem₁₃ x₂ hx₂0).2.1], by linarith [(hmem₁₃ x₂ hx₂0).2.2]⟩
        (by dsimp [d] at hd_pos; linarith : x₂ / 2 < ξ₃ x₂ / 2)
      linarith
    exact ⟨by nlinarith, by rw [← hphi]; exact sq_pos_of_pos hcos_pos⟩
  have hpos : ∀ x₂ ∈ Ioo x₂Star x₀, 0 < deriv ξ₁ x₂ ∧ 0 < phiMinus x₀ (ξ₁ x₂) := fun x₂ hx₂ ↦ by
    have hx₂0 : x₂ ∈ Ioo 0 x₀ := ⟨hx₂S_Ioo.1.trans hx₂.1, hx₂.2⟩
    obtain ⟨_, hrel, hphi, _, hdn, _⟩ := hderiv_rel x₂ hx₂0
    have hd_neg : d x₂ < 0 := hx₂S_zero ▸ hd_anti hx₂S_mem ⟨hx₂0.1.le, hx₂.2.le⟩ hx₂.1
    have hcos_neg : Real.cos (x₂ / 2) - Real.cos (ξ₃ x₂ / 2) < 0 := by
      have hcos := Real.strictAntiOn_cos
        ⟨by linarith [(hmem₁₃ x₂ hx₂0).2.1], by linarith [(hmem₁₃ x₂ hx₂0).2.2]⟩
        ⟨by linarith [hx₂0.1], by linarith [hx₂.2, hx₀.2]⟩
        (by dsimp [d] at hd_neg; linarith : ξ₃ x₂ / 2 < x₂ / 2)
      linarith
    exact ⟨by nlinarith, by rw [← hphi]; exact sq_pos_of_ne_zero hcos_neg.ne⟩
  refine ⟨x₂Star, hx₂S_Ioo, fun x₂ hx₂ ↦ ?_, hneg, hpos, ?_, ?_⟩
  · obtain ⟨hd1, hrel, hphi, hFp, _, _⟩ := hderiv_rel x₂ hx₂
    have hsq : (deriv ξ₁ x₂) ^ 2 * fputDenominatorPlus (x₀ : T) (x₂ : T) = phiMinus x₀ (ξ₁ x₂) := by
      rw [← hFp, ← hphi, ← mul_pow, mul_comm (deriv ξ₁ x₂), hrel]
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs] at hrt
    exact ⟨hd1, hrt, (hmem₁₃ x₂ hx₂).1, hξ₁_coe x₂ hx₂⟩
  · exact (strictAntiOn_of_deriv_neg (convex_Ioo 0 x₂Star) (fun x hx ↦
      (hderiv_rel x ⟨hx.1, hx.2.trans hx₂S_Ioo.2⟩).1.continuousAt.continuousWithinAt)
      fun x hx ↦ (hneg x (by simpa using hx)).1).injOn
  · exact (strictMonoOn_of_deriv_pos (convex_Ioo x₂Star x₀) (fun x hx ↦
      (hderiv_rel x ⟨hx₂S_Ioo.1.trans hx.1, hx.2⟩).1.continuousAt.continuousWithinAt)
      fun x hx ↦ (hpos x (by simpa using hx)).1).injOn

private lemma lintegral_Ioo_lt_fputWeight (G : T → ℝ≥0∞) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    ∫⁻ x₂ in Ioo 0 x₀, ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) *
        G (fputResonantMap (x₀ : T) (x₂ : T)) ∂volume ≤
      ENNReal.ofReal (8 * fputDispersion (x₀ : T) ^ 2) *
        ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁},
          G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)) ∂volume := by
  let ξ₁ : ℝ → ℝ := fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi
  obtain ⟨x₂Star, hx₂S, hgen, hneg, hpos, hinj₁, hinj₂⟩ := branch_gt_partition hx₀
  set S_pos := {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁}
  set H : ℝ → ℝ≥0∞ := fun x₁ ↦ G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁))
  have hpiece : ∀ {s : Set ℝ}, MeasurableSet s → s ⊆ Ioo 0 x₀ → InjOn ξ₁ s →
      (∀ x₂ ∈ s, 0 < phiMinus x₀ (ξ₁ x₂)) →
      ∫⁻ x₂ in s, ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) *
          G (fputResonantMap (x₀ : T) (x₂ : T)) ∂volume ≤
        ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume := by
    intro s hs hs_sub hinj hphi_pos
    have himg : ξ₁ '' s ⊆ S_pos := by
      rintro _ ⟨x₂, hx₂, rfl⟩; exact ⟨(hgen x₂ (hs_sub hx₂)).2.2.1, hphi_pos x₂ hx₂⟩
    have hcov := lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x₂ hx₂ ↦ (hgen x₂ (hs_sub hx₂)).1.hasDerivWithinAt) hinj H
    have hmono : ∫⁻ x₂ in s, ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) *
          G (fputResonantMap (x₀ : T) (x₂ : T)) ∂volume ≤
        ∫⁻ x₂ in s, ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) *
          (ENNReal.ofReal |deriv ξ₁ x₂| * H (ξ₁ x₂)) ∂volume := by
      refine setLIntegral_mono_ae' hs (ae_of_all _ fun x₂ hx₂ ↦ ?_)
      have h2 := hgen x₂ (hs_sub hx₂)
      have hrt_Fp : 0 < Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) :=
        Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _)
      have hrt_phi : 0 < Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := Real.sqrt_pos.2 (hphi_pos x₂ hx₂)
      have hwt_le : fputResonantWeight (x₀ : T) (x₂ : T) ≤
          4 * fputDispersion (x₀ : T) ^ 2 * (|deriv ξ₁ x₂| / Real.sqrt (phiMinus x₀ (ξ₁ x₂))) := by
        have hdiv_eq : (Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)))⁻¹ =
            |deriv ξ₁ x₂| / Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := by
          have h21 : |deriv ξ₁ x₂| * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
              Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := h2.2.1
          rw [eq_div_iff hrt_phi.ne', inv_mul_eq_iff_eq_mul₀ hrt_Fp.ne', mul_comm _ |deriv ξ₁ x₂|,
            h21]
        dsimp only [fputResonantWeight]; rw [div_eq_mul_inv, hdiv_eq]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (abs_nonneg _) hrt_phi.le)
        nlinarith [fputDispersion_nonneg (x₀ : T), fputDispersion_triple_le (x₀ : T) (x₂ : T)]
      have heq_rhs : ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) *
            (ENNReal.ofReal |deriv ξ₁ x₂| * H (ξ₁ x₂)) =
          ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2 *
            (|deriv ξ₁ x₂| / Real.sqrt (phiMinus x₀ (ξ₁ x₂)))) *
            G (fputResonantMap (x₀ : T) (x₂ : T)) := by
        have h24 : fputResonantMap (x₀ : T) (x₂ : T) = (ξ₁ x₂ : T) := h2.2.2.2
        dsimp only [H]; rw [h24]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * fputDispersion (x₀ : T) ^ 2),
          ENNReal.ofReal_div_of_pos hrt_phi, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring
      rw [heq_rhs]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hwt_le) zero_le
    calc _ ≤ ∫⁻ x₂ in s, ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) *
            (ENNReal.ofReal |deriv ξ₁ x₂| * H (ξ₁ x₂)) ∂volume := hmono
      _ = ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) *
            ∫⁻ x₂ in s, ENNReal.ofReal |deriv ξ₁ x₂| * H (ξ₁ x₂) ∂volume :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in ξ₁ '' s, H x₁ ∂volume := by
          rw [hcov]
      _ ≤ ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume :=
          mul_le_mul_of_nonneg_left (lintegral_mono_set himg) zero_le
  have hsub : Ioo 0 x₀ ⊆ Ioo 0 x₂Star ∪ ({x₂Star} ∪ Ioo x₂Star x₀) := fun x hx ↦ by
    rcases lt_trichotomy x x₂Star with h1 | rfl | h2
    exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have h1 := hpiece measurableSet_Ioo (Ioo_subset_Ioo_right hx₂S.2.le) hinj₁
    fun x₂ hx₂ ↦ (hneg x₂ hx₂).2
  have h2 := hpiece measurableSet_Ioo (Ioo_subset_Ioo_left hx₂S.1.le) hinj₂
    fun x₂ hx₂ ↦ (hpos x₂ hx₂).2
  have hadd : ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume +
      ENNReal.ofReal (4 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume =
      ENNReal.ofReal (8 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume := by
    rw [← add_mul, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two, show (2 : ℝ) * (4 * fputDispersion (x₀ : T) ^ 2) =
        8 * fputDispersion (x₀ : T) ^ 2 by ring]
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add h1 ((lintegral_union_le _ _ _).trans ?_)).trans_eq hadd
  simpa using h2

theorem fputK1_lintegral_le_setLIntegral_phiMinus (G : AddCircle (2 * Real.pi) → ℝ≥0∞) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight (x₀ : AddCircle (2 * Real.pi)) ξ₂) *
        G (fputResonantMap (x₀ : AddCircle (2 * Real.pi)) ξ₂) ∂brillouinMeasure ≤
      ENNReal.ofReal (16 * fputDispersion (x₀ : AddCircle (2 * Real.pi)) ^ 2) *
        ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁},
          G (x₁ : AddCircle (2 * Real.pi)) /
            ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)) ∂volume := by
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 x₀ ∪ ({x₀} ∪ Ioo x₀ (2 * Real.pi)) := fun x hx ↦ by
    rcases lt_trichotomy x x₀ with h1 | rfl | h2
    exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  set S_pos := {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁}
  set H : ℝ → ℝ≥0∞ := fun x₁ ↦ G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁))
  have hleft := lintegral_Ioo_lt_fputWeight G hx₀
  set y₀ := 2 * Real.pi - x₀
  have hy₀ : y₀ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hy₀_coe : (y₀ : T) = -(x₀ : T) := by
    dsimp only [y₀]; rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
  have hx₀_ne : (x₀ : T) ≠ 0 := by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1
  have hright_eq : ∫⁻ x₂ in Ioo x₀ (2 * Real.pi),
        ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) *
          G (fputResonantMap (x₀ : T) (x₂ : T)) ∂volume =
      ∫⁻ y₂ in Ioo 0 y₀, ENNReal.ofReal (fputResonantWeight (y₀ : T) (y₂ : T)) *
          G (-fputResonantMap (y₀ : T) (y₂ : T)) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 y₀
      (fun x₂ : ℝ ↦ ENNReal.ofReal (fputResonantWeight (x₀ : T) (x₂ : T)) *
        G (fputResonantMap (x₀ : T) (x₂ : T)))
    rw [show 2 * Real.pi - y₀ = x₀ by dsimp [y₀]; ring, sub_zero] at hsub
    rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y₂ hy₂ ↦ ?_
    have hy₂_ne : (y₂ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hy₂.1.le, hy₂.2.trans hy₀.2⟩]; exact hy₂.1
    have hy₀_ne : (y₀ : T) ≠ 0 := by rw [hy₀_coe]; exact neg_ne_zero.2 hx₀_ne
    rw [show ((2 * Real.pi - y₂ : ℝ) : T) = -(y₂ : T) by
        rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub],
      show (x₀ : T) = -(y₀ : T) by rw [hy₀_coe, neg_neg],
      fputResonantWeight_neg (y₀ : T) (y₂ : T), fputResonantMap_neg hy₀_ne hy₂_ne]
  have href_int : ∫⁻ y₁ in {y₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus y₀ y₁},
        G (-(y₁ : T)) / ENNReal.ofReal (Real.sqrt (phiMinus y₀ y₁)) ∂volume =
      ∫⁻ x₁ in S_pos, H x₁ ∂volume := by
    have hm1 : MeasurableSet {y₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus y₀ y₁} :=
      measurableSet_Ioo.inter
        (measurableSet_lt measurable_const (continuous_phiMinus y₀).measurable)
    have hm2 : MeasurableSet S_pos :=
      measurableSet_Ioo.inter
        (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable)
    rw [← lintegral_indicator hm1, ← lintegral_indicator hm2,
      ← lintegral_const_sub_eq (2 * Real.pi)]
    refine lintegral_congr fun x₁ ↦ ?_
    by_cases hx₁ : x₁ ∈ S_pos
    · have hy₁ : 2 * Real.pi - x₁ ∈ {y₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus y₀ y₁} :=
        ⟨⟨by linarith [hx₁.1.2], by linarith [hx₁.1.1]⟩, by
          rw [show y₀ = 2 * Real.pi - x₀ from rfl, phiMinus_reflect]; exact hx₁.2⟩
      rw [indicator_of_mem hy₁, indicator_of_mem hx₁]
      dsimp only [H]
      rw [show -((2 * Real.pi - x₁ : ℝ) : T) = (x₁ : T) by
          rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, neg_neg],
        show y₀ = 2 * Real.pi - x₀ from rfl, phiMinus_reflect]
    · have hy₁ : 2 * Real.pi - x₁ ∉ {y₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus y₀ y₁} := by
        rintro ⟨⟨h1, h2⟩, hp⟩; apply hx₁; refine ⟨⟨by linarith, by linarith⟩, ?_⟩
        rwa [show y₀ = 2 * Real.pi - x₀ from rfl, phiMinus_reflect] at hp
      rw [indicator_of_notMem hy₁, indicator_of_notMem hx₁]
  have hright := (lintegral_Ioo_lt_fputWeight (fun ξ ↦ G (-ξ)) hy₀).trans_eq (by
    rw [hy₀_coe, fputDispersion_neg, href_int])
  rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  have hadd : ENNReal.ofReal (8 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume +
      ENNReal.ofReal (8 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume =
      ENNReal.ofReal (16 * fputDispersion (x₀ : T) ^ 2) * ∫⁻ x₁ in S_pos, H x₁ ∂volume := by
    rw [← add_mul, ← two_mul, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul zero_le_two, show (2 : ℝ) * (8 * fputDispersion (x₀ : T) ^ 2) =
        16 * fputDispersion (x₀ : T) ^ 2 by ring]
  refine (add_le_add hleft ((lintegral_union_le _ _ _).trans ?_)).trans_eq hadd
  rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, hright_eq]
  exact hright

theorem measurable_fputResonantMap_fst (ξ₀ : AddCircle (2 * Real.pi)) :
    Measurable (fputResonantMap ξ₀) := by
  have htan : Measurable Real.tan :=
    (show Real.tan = fun x ↦ Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos) ▸
      Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hreal : Measurable (fputResonantReal (toIcoTwoPi ξ₀)) := by
    rw [show fputResonantReal (toIcoTwoPi ξ₀) = fun x₂ ↦ (x₂ - toIcoTwoPi ξ₀) / 2 +
        2 * Real.arcsin (Real.tan (|x₂ - toIcoTwoPi ξ₀| / 4) *
          Real.cos ((toIcoTwoPi ξ₀ + x₂) / 4)) from funext (fputResonantReal_def _)]
    fun_prop
  rw [show fputResonantMap ξ₀ = (fun r : ℝ ↦ (r : T)) ∘ fputResonantReal (toIcoTwoPi ξ₀) ∘
      toIcoTwoPi from funext (fputResonantMap_def ξ₀)]
  exact QuotientAddGroup.continuous_mk.measurable.comp (hreal.comp measurable_toIcoTwoPi)

theorem measurable_fputResonantWeight_fst (ξ₀ : AddCircle (2 * Real.pi)) :
    Measurable (fputResonantWeight ξ₀) := by
  have h1 := measurable_fputResonantMap_fst ξ₀
  have h3 : Measurable (fputFourthFreq ξ₀) :=
    (show fputFourthFreq ξ₀ = fun ξ₂ ↦ ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ from
      funext (fputFourthFreq_def ξ₀)) ▸ ((measurable_const.add h1).sub measurable_id)
  have hF : Measurable (fputDenominatorPlus ξ₀) := by
    rw [show fputDenominatorPlus ξ₀ = fun ξ₂ ↦ (Real.cos (toIcoTwoPi ξ₀ / 2) +
        Real.cos (toIcoTwoPi ξ₂ / 2)) ^ 2 + 4 * Real.sin (toIcoTwoPi ξ₀ / 2) *
        Real.sin (toIcoTwoPi ξ₂ / 2) from funext (fputDenominatorPlus_def ξ₀)]
    have hm2 : Measurable (fun ξ₂ ↦ toIcoTwoPi ξ₂ / 2) := measurable_toIcoTwoPi.div_const 2
    fun_prop
  have hd1 := measurable_fputDispersion.comp h1; have hd3 := measurable_fputDispersion.comp h3
  have hd2 := measurable_fputDispersion; have hsF := Real.continuous_sqrt.measurable.comp hF
  change Measurable fun ξ₂ ↦ fputResonantWeight ξ₀ ξ₂; dsimp only [fputResonantWeight]; fun_prop

/-- For every nonzero $\xi_0 \in \mathbb{T}$, the single-variable resonant section
$\xi_2 \mapsto h(\xi_0, \xi_2)$ is quasi-measure-preserving for `brillouinMeasure`. -/
theorem quasiMeasurePreserving_fputResonantMap_fst {ξ₀ : AddCircle (2 * Real.pi)} (h₀ : ξ₀ ≠ 0) :
    QuasiMeasurePreserving (fputResonantMap ξ₀) brillouinMeasure brillouinMeasure := by
  refine ⟨(measurable_fputResonantMap_fst ξ₀).aemeasurable,
    Measure.AbsolutelyContinuous.mk fun N hNm hN0 ↦ ?_⟩
  rw [Measure.map_apply (measurable_fputResonantMap_fst ξ₀) hNm,
    ← lintegral_indicator_one ((measurable_fputResonantMap_fst ξ₀) hNm)]
  set x₀ := toIcoTwoPi ξ₀
  have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) := ⟨(toIcoTwoPi_pos_iff ξ₀).2 h₀, toIcoTwoPi_lt_two_pi ξ₀⟩
  have hN_coe : ∀ᵐ x₁ : ℝ ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      N.indicator (1 : T → ℝ≥0∞) (x₁ : T) = 0 :=
    (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae
      (ae_iff.mpr (by simpa using hN0) : ∀ᵐ ξ : T ∂brillouinMeasure, ξ ∉ N)).mono
      fun x₁ hx₁ ↦ indicator_of_notMem hx₁ 1
  have hcov := fputK1_lintegral_le_setLIntegral_phiMinus (N.indicator (1 : T → ℝ≥0∞)) hx₀
  rw [coe_toIcoTwoPi ξ₀] at hcov
  have hrhs0 : ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁},
      N.indicator (1 : T → ℝ≥0∞) (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁))
        ∂volume = 0 := by
    refine le_antisymm ((lintegral_mono_set (sep_subset (Ioo 0 (2 * Real.pi)) _)).trans ?_) bot_le
    exact (lintegral_mono_ae (hN_coe.mono fun x₁ hx₁ ↦ by rw [hx₁, ENNReal.zero_div])).trans_eq
      (by simp)
  rw [hrhs0, mul_zero] at hcov
  have hlhs0 : ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      N.indicator (1 : T → ℝ≥0∞) (fputResonantMap ξ₀ ξ₂) ∂brillouinMeasure = 0 :=
    le_antisymm hcov bot_le
  have hae_prod_zero : ∀ᵐ ξ₂ ∂brillouinMeasure, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) *
      N.indicator (1 : T → ℝ≥0∞) (fputResonantMap ξ₀ ξ₂) = 0 := by
    refine (lintegral_eq_zero_iff ?_).mp hlhs0
    exact (ENNReal.measurable_ofReal.comp (measurable_fputResonantWeight_fst ξ₀)).mul
      ((measurable_const.indicator hNm).comp (measurable_fputResonantMap_fst ξ₀))
  have hae_ne : ∀ᵐ ξ₂ ∂brillouinMeasure, ξ₂ ≠ 0 ∧ ξ₀ ≠ ξ₂ :=
    (ae_ne_zero_brillouinMeasure).and
      (ae_iff.mpr (by simpa [ne_comm] using brillouinMeasure_singleton ξ₀))
  have hae_ind0 : ∀ᵐ ξ₂ ∂brillouinMeasure,
      N.indicator (1 : T → ℝ≥0∞) (fputResonantMap ξ₀ ξ₂) = 0 := by
    filter_upwards [hae_prod_zero, hae_ne] with ξ₂ hprod ⟨h₂, hne⟩
    have hwt : ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (fputResonantWeight_pos h₀ h₂ hne)).ne'
    exact (mul_eq_zero.mp hprod).resolve_left hwt
  exact (lintegral_congr_ae hae_ind0).trans (by simp)


end KernelK1Bounds

end Papers.arxiv_2606_01358

end
end
