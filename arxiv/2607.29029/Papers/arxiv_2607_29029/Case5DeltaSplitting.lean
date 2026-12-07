module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.Case5Kinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Cauchy and Distributional Weak Solution Verification in Case 5

This module proves that the delta-contact splitting solution (`case5SolV`, `case5SolWMeasure`)
constructed in `Case5Kinematics` is a global Cauchy and distributional weak solution of the
perturbed Riemann problem for all `0 ≤ vMinus`, `vMid = 0`, `0 < vPlus`, and `0 < ε`.

## Main declarations

* `Papers.arxiv_2607_29029.isCauchyWeakSolution_case5Sol`: global Cauchy weak solution
  verification for Case 5 (`0 ≤ vMinus`, `vMid = 0`, `0 < vPlus`, `0 < ε`).
* `Papers.arxiv_2607_29029.isDistributionalWeakSolution_case5Sol`: global distributional weak
  solution verification in Case 5.

## Source correspondence

* Case 5 global weak-solution verification via the weak formulation Eqs. (30a)–(30b):
  Section 3, Case 5 (Eq. (27)–Eq. (32), `main.tex`, lines 737–887).

## Formalization Notes

* Uses the normalized post-interaction singular weight `2 \epsilon w_\sim h(t)` (repaired from the
  unnormalized `\alpha(t_{*1}) h(t)` formula at `main.tex`, lines 810, 825, 838); see
  `Case5Stability.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 4. Global Cauchy and Distributional Weak Solution Verification in Case 5 -/

lemma tendsto_rareBranch_shifted {σ : ℝ → ℝ} (hσ : Continuous σ) (r x₀ x t₀ : ℝ)
    (hx0 : x₀ < x) :
    Tendsto (fun t ↦ dampingFactor σ t *
      (r * rarefactionStateV x₀ x (max (rescaledTime σ t) 0)))
      (nhdsWithin t₀ (Set.Ici 0))
      (𝓝 (dampingFactor σ t₀ * (r * rarefactionStateV x₀ x (max (rescaledTime σ t₀) 0)))) := by
  simp_rw [rarefactionStateV_def]
  exact ((continuous_dampingFactor hσ).continuousAt.mul (continuousAt_const.mul
    ((((((continuous_rescaledTime hσ).max continuous_const).continuousAt.div continuousAt_const
      (sub_ne_zero.mpr hx0.ne')).sqrt).sub continuousAt_const)))).continuousWithinAt

private lemma continuousOn_slice_case5SolV {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus vPlus ε : ℝ} (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, case5SolV σ vMinus vPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε) hψ.continuous hsupp
    fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{case5Curve0 vMinus vPlus ε (τ t₀), case5Curve1 vMinus vPlus ε (τ t₀),
    case5Curve2 vPlus ε (τ t₀), contactCurve2 ε vPlus (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hne0, hne1, hne2, hne3⟩
  have hc2 : ContinuousAt (fun t ↦ contactCurve2 ε vPlus (τ t)) t₀ :=
    ((continuous_contactCurve2_tau ε vPlus).comp hτ_cont).continuousAt
  change Tendsto (fun t ↦ case5SolV σ vMinus vPlus ε x t) _ _
  rcases hvMinus.eq_or_lt with rfl | hvm
  · simp only [case5SolV_def, hε, ↓reduceIte]
    exact tendsto_ite_lt_nhdsWithin hc2 hne3 (fun _ ↦ tendsto_const_nhds)
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
  · have hc0 : ContinuousAt (fun t ↦ case5Curve0 vMinus vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve0 vMinus vPlus ε).comp hτ_cont).continuousAt
    have hc1 : ContinuousAt (fun t ↦ case5Curve1 vMinus vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve1 hvm hvPlus hε).comp hτ_cont).continuousAt
    have hc2' : ContinuousAt (fun t ↦ case5Curve2 vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve2 hvPlus ε).comp hτ_cont).continuousAt
    have hfn (t : ℝ) : case5SolV σ vMinus vPlus ε x t =
        if x < case5Curve0 vMinus vPlus ε (τ t) then dampingFactor σ t * vMinus
        else if x < case5Curve1 vMinus vPlus ε (τ t) then
          dampingFactor σ t * (1 * rarefactionStateV (-ε) x (τ t))
        else if x < case5Curve2 vPlus ε (τ t) then dampingFactor σ t * vPlus
        else if x < contactCurve2 ε vPlus (τ t) then 0
        else dampingFactor σ t * vPlus := by
      simp only [case5SolV_def, hε, hvm.ne', ↓reduceIte, τ, one_mul]
    simp_rw [hfn]
    refine tendsto_ite_lt_nhdsWithin hc0 hne0
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx0 ↦ tendsto_ite_lt_nhdsWithin hc1 hne1 (fun hx1 ↦ ?_)
        (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2' hne2
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2 hne3 (fun _ ↦ tendsto_const_nhds)
            (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))))
    have hx_gt : -ε < x := by
      by_cases hv2 : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ t₀
      · have hnot1 : ¬ τ t₀ < case5Tau1 vPlus ε :=
          not_lt.mpr ((case5Tau1_lt_case5Tau2 hvm hv2.1 hε).le.trans hv2.2)
        simp only [case5Curve0_def, case5Curve1_def, hnot1, hv2, ↓reduceIte] at hx0 hx1
        exact (lt_asymm hx0 hx1).elim
      · simp only [case5Curve0_def, hv2, ↓reduceIte, charCurve1_def] at hx0
        have : 0 ≤ τ t₀ / (1 + vMinus) ^ 2 := div_nonneg (le_max_right _ _) (sq_nonneg _)
        linarith
    exact tendsto_rareBranch_shifted hσ 1 (-ε) x t₀ hx_gt

private lemma continuousOn_slice_case5SolWReg {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ContinuousOn
      (fun t : ℝ ↦ ∫ x : ℝ, case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t * ψ (x, t))
      (Set.Ici 0) := by
  refine continuousOn_sliceIntegral_of_tendsto_off_finite
    (isLocallyBoundedOnHalfPlane_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus ε)
    hψ.continuous hsupp fun t₀ _ ↦ ?_
  let τ : ℝ → ℝ := fun t ↦ max (rescaledTime σ t) 0
  have hτ_cont : Continuous τ := (continuous_rescaledTime hσ).max continuous_const
  have hh : ContinuousAt (dampingFactor σ) t₀ := (continuous_dampingFactor hσ).continuousAt
  refine ⟨{min (-ε + τ t₀) (contactCurve2 ε vPlus (τ t₀)),
    case5Curve0 vMinus vPlus ε (τ t₀), case5Curve1 vMinus vPlus ε (τ t₀),
    case5Curve2 vPlus ε (τ t₀), contactCurve2 ε vPlus (τ t₀)}, fun x hxF ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxF
  rcases hxF with ⟨hnem, hne0, hne1, hne2, hne3⟩
  have hc2 : ContinuousAt (fun t ↦ contactCurve2 ε vPlus (τ t)) t₀ :=
    ((continuous_contactCurve2_tau ε vPlus).comp hτ_cont).continuousAt
  change Tendsto (fun t ↦ case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x t) _ _
  rcases hvMinus.eq_or_lt with rfl | hvm
  · simp only [case5SolWReg_def, hε, ↓reduceIte]
    have hmin_c : ContinuousAt (fun t ↦ min (-ε + τ t) (contactCurve2 ε vPlus (τ t))) t₀ :=
      ((continuous_const.add hτ_cont).min
        ((continuous_contactCurve2_tau ε vPlus).comp hτ_cont)).continuousAt
    exact tendsto_ite_lt_nhdsWithin hmin_c hnem
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2 hne3
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
        (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))
  · have hc0 : ContinuousAt (fun t ↦ case5Curve0 vMinus vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve0 vMinus vPlus ε).comp hτ_cont).continuousAt
    have hc1 : ContinuousAt (fun t ↦ case5Curve1 vMinus vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve1 hvm hvPlus hε).comp hτ_cont).continuousAt
    have hc2' : ContinuousAt (fun t ↦ case5Curve2 vPlus ε (τ t)) t₀ :=
      ((continuous_case5Curve2 hvPlus ε).comp hτ_cont).continuousAt
    simp only [case5SolWReg_def, hε, hvm.ne', ↓reduceIte]
    refine tendsto_ite_lt_nhdsWithin hc0 hne0
      (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
      (fun hx0 ↦ tendsto_ite_lt_nhdsWithin hc1 hne1 (fun hx1 ↦ ?_)
        (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2' hne2
          (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
          (fun _ ↦ tendsto_ite_lt_nhdsWithin hc2 hne3
            (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt)
            (fun _ ↦ (hh.mul continuousAt_const).continuousWithinAt))))
    have hx_gt : -ε < x := by
      by_cases hv2 : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ τ t₀
      · have hnot1 : ¬ τ t₀ < case5Tau1 vPlus ε :=
          not_lt.mpr ((case5Tau1_lt_case5Tau2 hvm hv2.1 hε).le.trans hv2.2)
        simp only [τ, case5Curve0_def, case5Curve1_def, hnot1, hv2, ↓reduceIte] at hx0 hx1
        exact (lt_asymm hx0 hx1).elim
      · simp only [τ, case5Curve0_def, hv2, ↓reduceIte, charCurve1_def] at hx0
        have : 0 ≤ max (rescaledTime σ t₀) 0 / (1 + vMinus) ^ 2 :=
          div_nonneg (le_max_right _ _) (sq_nonneg _)
        linarith
    exact tendsto_rareBranch_shifted hσ (wMinus / vMinus) (-ε) x t₀ hx_gt

private lemma hasDerivAt_case5PostShock2X_rescaledTime {σ : ℝ → ℝ} (hσ : Continuous σ)
    (vMinus vPlus ε t : ℝ) :
    HasDerivAt (fun s ↦ case5PostShock2X vMinus vPlus ε (rescaledTime σ s))
      (1 / ((1 + vMinus) * (1 + vPlus) * dampingFactor σ t)) t := by
  have heq : (fun s ↦ case5PostShock2X vMinus vPlus ε (rescaledTime σ s)) =
      fun s ↦ case5X2 vMinus vPlus ε +
        (rescaledTime σ s - case5Tau2 vMinus vPlus ε) / ((1 + vPlus) * (1 + vMinus)) :=
    funext fun s ↦ case5PostShock2X_def _ _ _ _
  rw [heq]
  exact (((hasDerivAt_rescaledTime hσ t).sub_const _).div_const _).const_add _ |>.congr_deriv
    (by rw [inv_eq_one_div, div_div]; ring)

private lemma case5_v_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus vPlus ε : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (case5SolV σ vMinus vPlus ε x t * partialT ψ x t +
        langmuirFluxV (dampingFactor σ t) (case5SolV σ vMinus vPlus ε x t) * partialX ψ x t -
        σ t * case5SolV σ vMinus vPlus ε x t * ψ (x, t))) +
      ∫ x : ℝ, perturbedInitV vMinus 0 vPlus ε x * ψ (x, 0) = 0 := by
  classical
  have hv_bdd := isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case5SolV σ vMinus vPlus ε x t :=
    fun x t _ ↦ case5SolV_nonneg σ hvMinus hvPlus ε x t
  let E : Finset ℝ := invRescaledFinset σ (case5Tau1 vPlus ε) ∪
    invRescaledFinset σ (case5Tau2 vMinus vPlus ε)
  refine cauchy_v_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn
    (case5SolV_zero σ hvMinus hvPlus hε) hψ hsupp
    (continuousOn_slice_case5SolV hσ hvMinus hvPlus hε hψ hsupp) E fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  simp only [E, Finset.coe_union, mem_union, not_or] at ht_not
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_pos := dampingFactor_pos σ t; have hh_ne := hh_pos.ne'
  have h1vp : 1 + vPlus ≠ 0 := by linarith
  have hv_int := integrable_mul_psi_of_bound hv_bdd hψ hsupp (abs_case5SolV_le σ hvMinus hvPlus ε)
  have hg_int : Integrable (fun x ↦ case5SolV σ vMinus vPlus ε x t * partialT ψ x t +
      langmuirFluxV (dampingFactor σ t) (case5SolV σ vMinus vPlus ε x t) * partialX ψ x t -
      σ t * case5SolV σ vMinus vPlus ε x t * ψ (x, t)) := by
    simpa [langmuirFluxV_def, langmuirFluxW_def] using
      integrable_slice_bulkTest hσ hv_bdd hv_nn hv_bdd hψ hsupp ht_pos.le
  have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.1
  have hne2 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.2
  let fV : ℝ → ℝ → ℝ := fun x s ↦ langmuirFluxV (dampingFactor σ s) (case5SolV σ vMinus vPlus ε x s)
  rcases hvMinus.eq_or_lt with rfl | hvm
  · have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
        case5SolV σ 0 vPlus ε x s = if x < contactCurve2 ε vPlus (rescaledTime σ s) then
          dampingFactor σ s * 0 else dampingFactor σ s * vPlus := by
      filter_upwards [hev_pos] with s hs x _
      have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
      simp only [case5SolV_def, hε, ↓reduceIte, hmax, mul_zero]
    refine (hasDerivAt_slab_twoConst hσ (f := fV) hψ hsupp hv_int hg_int
      (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hu
      (Φ₀ := 0) (Φ₁ := auxFluxV vPlus) fun x hx ↦ ?_).congr_deriv ?_
    · dsimp only [fV]; simp only [(hu.self_of_nhds) x hx, mul_zero]; split_ifs
      · exact langmuirFluxV_zero_right _
      · exact langmuirFluxV_mul_eq (dampingFactor_ne_zero σ t) vPlus
    · dsimp only [fV]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
      rw [auxFluxV_def, charSpeed2_def]; field_simp [h1vp, hh_ne]; ring
  · have h1vm : 1 + vMinus ≠ 0 := by linarith
    have hx0_lt : -ε < charCurve1 (-ε) vMinus (rescaledTime σ t) := by
      rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith : 0 < 1 + vMinus))]
    rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
    · have hord : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
            contactCurve2 (-ε) 0 (rescaledTime σ s) ∧
          contactCurve2 (-ε) 0 (rescaledTime σ s) ≤ contactCurve2 ε vPlus (rescaledTime σ s) := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        have hm := case5Curves_mono hvm hvPlus hε ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) :=
          fun h ↦ (not_le_of_gt (hs1.trans (case5Tau1_lt_case5Tau2 hvm h.1 hε))) h.2
        simp only [case5Curve0_def, case5Curve1_def, case5Curve2_def, hs1, hnot2, ↓reduceIte] at hm
        have hc1 : contactCurve2 (-ε) 0 (rescaledTime σ s) = -ε + rescaledTime σ s := by
          simp [contactCurve2_def]
        rw [hc1]; exact ⟨hm.1, hm.2.2⟩
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
          x ≠ contactCurve2 (-ε) 0 (rescaledTime σ s) →
          x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case5SolV σ vMinus vPlus ε x s =
            if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then dampingFactor σ s * vMinus
            else if x < contactCurve2 (-ε) 0 (rescaledTime σ s) then
              dampingFactor σ s * (1 * rarefactionStateV (-ε) x (rescaledTime σ s))
            else if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * 0
            else dampingFactor σ s * vPlus := by
        filter_upwards [hev_pos, hev1] with s hs hs1 x _ _ _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) :=
          fun h ↦ (not_le_of_gt (hs1.trans (case5Tau1_lt_case5Tau2 hvm h.1 hε))) h.2
        have hc1 : contactCurve2 (-ε) 0 (rescaledTime σ s) = -ε + rescaledTime σ s := by
          simp [contactCurve2_def]
        simp only [case5SolV_def, hε, hvm.ne', ↓reduceIte, hmax, case5Curve0_def, case5Curve1_def,
          case5Curve2_def, hs1, hnot2, hc1, one_mul, mul_zero]
        by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ s)
        · simp [h0]
        · by_cases h1 : x < -ε + rescaledTime σ s
          · simp [h0, h1]
          · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ s) <;> simp [h0, h1, h2]
      refine (hasDerivAt_slab_rareLeft hσ (f := fV) hψ hsupp (x₀ := -ε) (r := 1) ht_pos hx0_lt
        hv_int hg_int
        (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) 0 t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxV vMinus) (Φ₁ := 0) (Φ₂ := auxFluxV vPlus)
        fun x hx0 hx1 hx2 ↦ ?_).congr_deriv ?_
      · dsimp only [fV]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]; split_ifs
        · exact langmuirFluxV_mul_eq hh_ne vMinus
        · rw [one_mul, one_mul]; exact langmuirFluxV_mul_eq hh_ne _
        · simp
        · exact langmuirFluxV_mul_eq hh_ne vPlus
      · have hV0 := rarefactionStateV_charCurve1 (-ε) hvm.le hτ_pos
        have hV1 : rarefactionStateV (-ε) (contactCurve2 (-ε) 0 (rescaledTime σ t))
            (rescaledTime σ t) = 0 := by
          rw [← charCurve1_zero_state]; exact rarefactionStateV_charCurve1 (-ε) le_rfl hτ_pos
        dsimp only [fV]; rw [add_assoc, add_assoc]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]
        congrm (∫ x : ℝ, _) + ?_
        rw [hV0, hV1, auxFluxV_zero, auxFluxV_def vPlus, charSpeed2_def (dampingFactor σ t) vPlus]
        field_simp [h1vp, hh_ne]; ring
    · by_cases hv2_branch : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε < rescaledTime σ t
      · have hev2 : ∀ᶠ s in 𝓝 t, case5Tau2 vMinus vPlus ε < rescaledTime σ s :=
          (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv2_branch.2)
        have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
            x ≠ case5PostShock2X vMinus vPlus ε (rescaledTime σ s) →
            case5SolV σ vMinus vPlus ε x s =
              if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ s) then
                dampingFactor σ s * vMinus else dampingFactor σ s * vPlus := by
          filter_upwards [hev2] with s hs2 x _
          exact (case5Sol_postExit_subcase51 hσ 0 0 0 hvm hv2_branch.1 hε hs2.le).1
        refine (hasDerivAt_slab_twoConst hσ (f := fV) hψ hsupp hv_int hg_int
          (hasDerivAt_case5PostShock2X_rescaledTime hσ vMinus vPlus ε t) hu
          (Φ₀ := auxFluxV vMinus) (Φ₁ := auxFluxV vPlus) fun x hx ↦ ?_).congr_deriv ?_
        · dsimp only [fV]; rw [(hu.self_of_nhds) x hx]; split_ifs <;>
            exact langmuirFluxV_mul_eq hh_ne _
        · dsimp only [fV]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]; congrm (∫ x : ℝ, _) + ?_
          rw [auxFluxV_def, auxFluxV_def]; field_simp [h1vm, h1vp, hh_ne]; ring
      · have hev_pen : ∀ᶠ s in 𝓝 t, ¬ (vMinus < vPlus ∧
            case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) ∧
            charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
              case5ShockPenetrationX vPlus ε (rescaledTime σ s) := by
          by_cases hv : vMinus < vPlus
          · have hlt2 : rescaledTime σ t < case5Tau2 vMinus vPlus ε :=
              lt_of_le_of_ne (not_lt.mp fun hgt2 ↦ hv2_branch ⟨hv, hgt2⟩) hne2
            filter_upwards [hev_pos,
              (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt2)]
              with s hs hs2
            exact ⟨fun h ↦ (not_le_of_gt hs2) h.2,
              (charCurve1_lt_case5ShockPenetrationX_of_lt_tau2 hvm.le hv hε
                ((rescaledTime_pos_iff hσ).mpr hs).le hs2).le⟩
          · filter_upwards [hev_pos] with s hs
            exact ⟨fun h ↦ hv h.1, (charCurve1_lt_case5ShockPenetrationX_of_le hvPlus
              (not_lt.mp hv) hε ((rescaledTime_pos_iff hσ).mpr hs).le).le⟩
        have hord : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
              case5ShockPenetrationX vPlus ε (rescaledTime σ s) ∧
            case5ShockPenetrationX vPlus ε (rescaledTime σ s) ≤
              case5ShockPenetrationX vPlus ε (rescaledTime σ s) :=
          hev_pen.mono fun _ h ↦ ⟨h.2, le_rfl⟩
        have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
            x ≠ case5ShockPenetrationX vPlus ε (rescaledTime σ s) →
            x ≠ case5ShockPenetrationX vPlus ε (rescaledTime σ s) →
            case5SolV σ vMinus vPlus ε x s =
              if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then dampingFactor σ s * vMinus
              else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ s) then
                dampingFactor σ s * (1 * rarefactionStateV (-ε) x (rescaledTime σ s))
              else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ s) then
                dampingFactor σ s * vPlus else dampingFactor σ s * vPlus := by
          filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp x _ _ _
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          have hnot1 : ¬ rescaledTime σ s < case5Tau1 vPlus ε := not_lt.mpr hs1.le
          have hlt_c2 := case5ShockPenetrationX_lt_contactCurve2 hvPlus hε hs1
          by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ s)
          · simp [case5SolV_def, hε, hvm.ne', hmax, case5Curve0_def, hp.1, h0]
          · by_cases h1 : x < case5ShockPenetrationX vPlus ε (rescaledTime σ s)
            · simp [case5SolV_def, hε, hvm.ne', hmax, case5Curve0_def, case5Curve1_def,
                hnot1, hp.1, h0, h1]
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ s) <;>
                simp [case5SolV_def, hε, hvm.ne', hmax, case5Curve0_def, case5Curve1_def,
                  case5Curve2_def,
                  hnot1, hp.1, h0, h1, h2]
        refine (hasDerivAt_slab_rareLeft hσ (f := fV) hψ hsupp (x₀ := -ε) (r := 1) ht_pos hx0_lt
          hv_int hg_int (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
          (hasDerivAt_case5ShockPenetrationX_rescaledTime hσ hvPlus hε ht_pos)
          (hasDerivAt_case5ShockPenetrationX_rescaledTime hσ hvPlus hε ht_pos) hord hu
          (Φ₀ := auxFluxV vMinus) (Φ₁ := auxFluxV vPlus) (Φ₂ := auxFluxV vPlus)
          fun x hx0 hx1 hx2 ↦ ?_).congr_deriv ?_
        · dsimp only [fV]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]; split_ifs
          · exact langmuirFluxV_mul_eq hh_ne vMinus
          · rw [one_mul, one_mul]; exact langmuirFluxV_mul_eq hh_ne _
          · exact langmuirFluxV_mul_eq hh_ne vPlus
        · have hV0 := rarefactionStateV_charCurve1 (-ε) hvm.le hτ_pos
          let V := rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε (rescaledTime σ t))
            (rescaledTime σ t)
          have h1V : 1 + V ≠ 0 := by
            linarith [rarefactionStateV_case5ShockPenetrationX_nonneg hvPlus hε hgt1.le]
          dsimp only [fV]; rw [add_assoc, add_assoc]; nth_rw 2 [← add_zero (∫ x : ℝ, _)]
          congrm (∫ x : ℝ, _) + ?_
          rw [hV0]
          change ((1 * auxFluxV vMinus - _) - _) * _ +
            (((auxFluxV vPlus -
                dampingFactor σ t * vPlus * (1 / ((1 + vPlus) * (1 + V) * dampingFactor σ t))) -
              (1 * auxFluxV V - dampingFactor σ t * (1 * V) *
                (1 / ((1 + vPlus) * (1 + V) * dampingFactor σ t)))) * _ +
              ((auxFluxV vPlus - _) - (auxFluxV vPlus - _)) * _) = 0
          rw [auxFluxV_def vPlus, auxFluxV_def V]; field_simp [h1vp, h1V, hh_ne]; ring

private lemma case5_w_cauchy_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {vMinus : ℝ}
    (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    ((case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + case5SolV σ vMinus vPlus ε p.1.1 p.1.2)) *
            partialX ψ p.1.1 p.1.2 - σ p.1.2 * ψ p.1)) +
      ∫ x : ℝ, perturbedInitW wMinus wMid wPlus ε x * ψ (x, 0) = 0 := by
  classical
  rw [case5SolWMeasure_def]
  have hv_bdd := isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε
  have hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ case5SolV σ vMinus vPlus ε x t :=
    fun x t _ ↦ case5SolV_nonneg σ hvMinus hvPlus ε x t
  have hw_bdd := isLocallyBoundedOnHalfPlane_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus ε
  have hα_bdd := isLocallyBoundedCurveWeight_case5Delta hσ vMinus wMinus wMid hvPlus ε
  let E : Finset ℝ := invRescaledFinset σ (case5Tau1 vPlus ε) ∪
    invRescaledFinset σ (case5Tau2 vMinus vPlus ε)
  refine cauchy_w_identity_of_hasDerivAt_off_finset hσ hv_bdd hv_nn hw_bdd hα_bdd
    (continuous_case5DeltaCurve hσ vPlus ε)
    (continuous_case5DeltaWeight hσ vMinus wMinus wMid hvPlus ε)
    (case5SolWReg_zero σ wMinus wMid wPlus hvMinus hvPlus hε)
    (case5DeltaWeight_zero σ vMinus wMinus wMid hvPlus ε) hψ hsupp
    (continuousOn_slice_case5SolWReg hσ wMinus wMid wPlus hvMinus hvPlus hε hψ hsupp) E
    fun t ht ↦ ?_
  rcases ht with ⟨ht_pos, ht_not⟩
  simp only [E, Finset.coe_union, mem_union, not_or] at ht_not
  have hτ_pos : 0 < rescaledTime σ t := (rescaledTime_pos_iff hσ).mpr ht_pos
  have hev_pos : ∀ᶠ s in 𝓝 t, 0 < s := Ioi_mem_nhds ht_pos
  have hh_pos := dampingFactor_pos σ t; have hh_ne := hh_pos.ne'
  have h1vp : 1 + vPlus ≠ 0 := by linarith
  have hw_int := integrable_mul_psi_of_bound hw_bdd hψ hsupp
    (abs_case5SolWReg_le σ wMinus wMid wPlus hvMinus hvPlus ε)
  have hg_int := integrable_slice_bulkTest hσ hv_bdd hv_nn hw_bdd hψ hsupp ht_pos.le
  have hne1 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.1
  have hne2 := rescaledTime_ne_of_notMem_invRescaledFinset hσ ht_not.2
  let fW : ℝ → ℝ → ℝ := fun x s ↦ langmuirFluxW (dampingFactor σ s)
    (case5SolV σ vMinus vPlus ε x s) (case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x s)
  have hγδ_ev : case5DeltaCurve σ vPlus ε =ᶠ[𝓝 t]
      fun s ↦ contactCurve2 ε vPlus (rescaledTime σ s) := by
    filter_upwards [hev_pos] with s hs
    simp [case5DeltaCurve_def, hε, max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le]
  have hd_γδ : HasDerivAt (case5DeltaCurve σ vPlus ε) (charSpeed2 (dampingFactor σ t) vPlus) t :=
    (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t).congr_of_eventuallyEq hγδ_ev
  have hv_on_δ := case5SolV_on_deltaCurve σ hvMinus hvPlus hε t
  have hγδ_t : case5DeltaCurve σ vPlus ε t = contactCurve2 ε vPlus (rescaledTime σ t) :=
    hγδ_ev.self_of_nhds
  have hspeed_eq : charSpeed2 (dampingFactor σ t) vPlus =
      1 / (dampingFactor σ t +
        case5SolV σ vMinus vPlus ε (case5DeltaCurve σ vPlus ε t) t) := by
    rw [hv_on_δ, charSpeed2_def]; field_simp [h1vp, hh_ne]
  have hspeed_c2 : 1 / (dampingFactor σ t +
      case5SolV σ vMinus vPlus ε (contactCurve2 ε vPlus (rescaledTime σ t)) t) =
      1 / ((1 + vPlus) * dampingFactor σ t) := by
    rw [← hγδ_t, hv_on_δ]; field_simp [h1vp, hh_ne]
  rcases hvMinus.eq_or_lt with rfl | hvm
  · rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
    · have hord : ∀ᶠ s in 𝓝 t, contactCurve2 (-ε) 0 (rescaledTime σ s) ≤
          contactCurve2 ε vPlus (rescaledTime σ s) := by
        filter_upwards [hev1] with s hs1
        rw [contactCurve2_def, contactCurve2_def]
        rw [case5Tau1_def, lt_div_iff₀ hvPlus] at hs1
        have h1 : (rescaledTime σ s * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by linarith)
        have h2 : -ε + rescaledTime σ s / (1 + 0) - (ε + rescaledTime σ s / (1 + vPlus)) =
            (rescaledTime σ s * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) := by
          field_simp [h1vp]; ring
        linarith
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ contactCurve2 (-ε) 0 (rescaledTime σ s) →
          x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case5SolWReg σ 0 wMinus wMid vPlus wPlus ε x s =
            if x < contactCurve2 (-ε) 0 (rescaledTime σ s) then dampingFactor σ s * wMinus
            else if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * wMid
            else dampingFactor σ s * wPlus := by
        filter_upwards [hev_pos, hord] with s hs hs_ord x _ _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        have hc0 : -ε + rescaledTime σ s = contactCurve2 (-ε) 0 (rescaledTime σ s) := by
          simp [contactCurve2_def]
        simp only [case5SolWReg_def, hε, ↓reduceIte, hmax, hc0, min_eq_left hs_ord]
      have hd_bulk := hasDerivAt_slab_threeConst hσ (f := fW) hψ hsupp hw_int hg_int
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) 0 t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := wMinus) (Φ₁ := wMid) (Φ₂ := auxFluxW vPlus wPlus) fun x hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx1 hx2]
          have hmax := max_eq_left hτ_pos.le
          by_cases h1 : x < contactCurve2 (-ε) 0 (rescaledTime σ t)
          · have h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) := h1.trans_le hord.self_of_nhds
            simp only [h1, ↓reduceIte, case5SolV_def, hε, hmax, h2]
            simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t)
            · simp only [h1, h2, ↓reduceIte, case5SolV_def, hε, hmax]
              simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMid
            · simp only [h1, h2, ↓reduceIte, case5SolV_def, hε, hmax]
              exact langmuirFluxW_mul_eq hh_ne vPlus wPlus
      have hd_α : HasDerivAt (case5DeltaWeight σ 0 wMinus wMid vPlus ε)
          (-σ t * case5DeltaWeight σ 0 wMinus wMid vPlus ε t + wMid * vPlus / (1 + vPlus)) t := by
        let c := wMid * vPlus / (1 + vPlus)
        have heq : case5DeltaWeight σ 0 wMinus wMid vPlus ε =ᶠ[𝓝 t]
            fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case5DeltaWeight_def, hε, hs.le, hmax, hs1, c]
        have hprod := (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
          (hasDerivAt_rescaledTime hσ t)).congr_deriv
          (show (-σ t * dampingFactor σ t * c) * rescaledTime σ t +
              dampingFactor σ t * c * (dampingFactor σ t)⁻¹ =
              -σ t * (dampingFactor σ t * c * rescaledTime σ t) + c by field_simp [hh_ne])
        rw [heq.self_of_nhds]; exact hprod.congr_of_eventuallyEq heq
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      dsimp only [fW]
      rw [add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
      rw [hspeed_eq, hγδ_t, hspeed_c2, auxFluxW_def, charSpeed2_def]
      field_simp [h1vp, hh_ne]; ring
    · have hev_gt : ∀ᶠ s in 𝓝 t, contactCurve2 ε vPlus (rescaledTime σ s) <
          -ε + rescaledTime σ s := by
        filter_upwards [hev1] with s hs1
        rw [contactCurve2_def]; rw [case5Tau1_def, div_lt_iff₀ hvPlus] at hs1
        have h1 : 0 < (rescaledTime σ s * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) :=
          div_pos (by linarith) (by linarith)
        have h2 : -ε + rescaledTime σ s - (ε + rescaledTime σ s / (1 + vPlus)) =
            (rescaledTime σ s * vPlus - 2 * ε * (1 + vPlus)) / (1 + vPlus) := by
          field_simp [h1vp]; ring
        linarith
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case5SolWReg σ 0 wMinus wMid vPlus wPlus ε x s =
            if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * wMinus
            else dampingFactor σ s * wPlus := by
        filter_upwards [hev_pos, hev_gt] with s hs hgt x _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        simp only [case5SolWReg_def, hε, ↓reduceIte, hmax, min_eq_right hgt.le]
        by_cases hx : x < contactCurve2 ε vPlus (rescaledTime σ s) <;> simp [hx]
      have hd_bulk := hasDerivAt_slab_twoConst hσ (f := fW) hψ hsupp hw_int hg_int
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hu
        (Φ₀ := wMinus) (Φ₁ := auxFluxW vPlus wPlus) fun x hx ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx]
          have hmax := max_eq_left hτ_pos.le
          by_cases h1 : x < contactCurve2 ε vPlus (rescaledTime σ t)
          · simp only [h1, ↓reduceIte, case5SolV_def, hε, hmax]
            simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMinus
          · simp only [h1, ↓reduceIte, case5SolV_def, hε, hmax]
            exact langmuirFluxW_mul_eq hh_ne vPlus wPlus
      have hd_α : HasDerivAt (case5DeltaWeight σ 0 wMinus wMid vPlus ε)
          (-σ t * case5DeltaWeight σ 0 wMinus wMid vPlus ε t + wMinus * vPlus / (1 + vPlus)) t := by
        let c := wMinus * vPlus / (1 + vPlus)
        have heq : case5DeltaWeight σ 0 wMinus wMid vPlus ε =ᶠ[𝓝 t] fun s ↦
            2 * ε * wMid * dampingFactor σ s +
              dampingFactor σ s * c * (rescaledTime σ s - case5Tau1 vPlus ε) := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case5DeltaWeight_def, hε, hs.le, hmax, not_lt.mpr hs1.le, c]
        have h1 := ((hasDerivAt_dampingFactor hσ t).const_mul (2 * ε * wMid)).add
          (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
            ((hasDerivAt_rescaledTime hσ t).sub_const (case5Tau1 vPlus ε)))
        rw [heq.self_of_nhds]; refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
        dsimp only [c]; field_simp [hh_ne]; ring
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      dsimp only [fW]; rw [add_assoc]; congrm (∫ x : ℝ, _) + ?_
      rw [hspeed_eq, hγδ_t, hspeed_c2, auxFluxW_def]; field_simp [h1vp, hh_ne]; ring
  · have hvm_ne := hvm.ne'; have h1vm : 1 + vMinus ≠ 0 := by linarith
    have hx0_lt : -ε < charCurve1 (-ε) vMinus (rescaledTime σ t) := by
      rw [charCurve1_def]; linarith [div_pos hτ_pos (sq_pos_of_pos (by linarith : 0 < 1 + vMinus))]
    rcases eventually_rescaledTime_lt_or_gt hσ hne1 with ⟨hlt1, hev1⟩ | ⟨hgt1, hev1⟩
    · have hord : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
            contactCurve2 (-ε) 0 (rescaledTime σ s) ∧
          contactCurve2 (-ε) 0 (rescaledTime σ s) ≤ contactCurve2 ε vPlus (rescaledTime σ s) := by
        filter_upwards [hev_pos, hev1] with s hs hs1
        have hm := case5Curves_mono hvm hvPlus hε ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) :=
          fun h ↦ (not_le_of_gt (hs1.trans (case5Tau1_lt_case5Tau2 hvm h.1 hε))) h.2
        simp only [case5Curve0_def, case5Curve1_def, case5Curve2_def, hs1, hnot2, ↓reduceIte] at hm
        have hc1 : contactCurve2 (-ε) 0 (rescaledTime σ s) = -ε + rescaledTime σ s := by
          simp [contactCurve2_def]
        rw [hc1]; exact ⟨hm.1, hm.2.2⟩
      have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
          x ≠ contactCurve2 (-ε) 0 (rescaledTime σ s) →
          x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
          case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x s =
            if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then dampingFactor σ s * wMinus
            else if x < contactCurve2 (-ε) 0 (rescaledTime σ s) then
                dampingFactor σ s *
                  ((wMinus / vMinus) * rarefactionStateV (-ε) x (rescaledTime σ s))
            else if x < contactCurve2 ε vPlus (rescaledTime σ s) then dampingFactor σ s * wMid
            else dampingFactor σ s * wPlus := by
        filter_upwards [hev_pos, hev1] with s hs hs1 x _ _ _
        have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
        have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) :=
          fun h ↦ (not_le_of_gt (hs1.trans (case5Tau1_lt_case5Tau2 hvm h.1 hε))) h.2
        have hc1 : contactCurve2 (-ε) 0 (rescaledTime σ s) = -ε + rescaledTime σ s := by
          simp [contactCurve2_def]
        simp only [case5SolWReg_def, hε, hvm_ne, ↓reduceIte, hmax, case5Curve0_def, case5Curve1_def,
          case5Curve2_def, hs1, hnot2, hc1]
        by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ s)
        · simp [h0]
        · by_cases h1 : x < -ε + rescaledTime σ s
          · simp [h0, h1]
          · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ s) <;> simp [h0, h1, h2]
      have hd_bulk := hasDerivAt_slab_rareLeft hσ (f := fW) hψ hsupp (x₀ := -ε)
        (r := wMinus / vMinus) ht_pos hx0_lt hw_int hg_int
        (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
        (hasDerivAt_contactCurve2_rescaledTime hσ (-ε) 0 t)
        (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
        (Φ₀ := auxFluxW vMinus wMinus) (Φ₁ := wMid) (Φ₂ := auxFluxW vPlus wPlus)
        fun x hx0 hx1 hx2 ↦ by
          dsimp only [fW]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]
          have hmax := max_eq_left hτ_pos.le
          have hnot2 : ¬ (vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε ≤ rescaledTime σ t) :=
            fun h ↦ (not_le_of_gt (hlt1.trans (case5Tau1_lt_case5Tau2 hvm h.1 hε))) h.2
          have hc1 : -ε + rescaledTime σ t = contactCurve2 (-ε) 0 (rescaledTime σ t) := by
            simp [contactCurve2_def]
          by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ t)
          · simp only [h0, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def, hnot2]
            exact langmuirFluxW_mul_eq hh_ne vMinus wMinus
          · by_cases h1 : x < contactCurve2 (-ε) 0 (rescaledTime σ t)
            · simp only [h0, h1, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def,
                case5Curve1_def,
                hlt1, hnot2, hc1]
              rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]; ring
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t)
              · simp only [h0, h1, h2, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def,
                  case5Curve1_def, case5Curve2_def, hlt1, hnot2, hc1]
                simpa [auxFluxW_def] using langmuirFluxW_mul_eq hh_ne 0 wMid
              · simp only [h0, h1, h2, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def,
                  case5Curve1_def, case5Curve2_def, hlt1, hnot2, hc1]
                exact langmuirFluxW_mul_eq hh_ne vPlus wPlus
      have hd_α : HasDerivAt (case5DeltaWeight σ vMinus wMinus wMid vPlus ε)
          (-σ t * case5DeltaWeight σ vMinus wMinus wMid vPlus ε t +
            wMid * vPlus / (1 + vPlus)) t := by
        let c := wMid * vPlus / (1 + vPlus)
        have heq : case5DeltaWeight σ vMinus wMinus wMid vPlus ε =ᶠ[𝓝 t]
            fun s ↦ dampingFactor σ s * c * rescaledTime σ s := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case5DeltaWeight_def, hε, hs.le, hmax, hs1, c]
        have hprod := (((hasDerivAt_dampingFactor hσ t).mul_const c).mul
          (hasDerivAt_rescaledTime hσ t)).congr_deriv
          (show (-σ t * dampingFactor σ t * c) * rescaledTime σ t +
              dampingFactor σ t * c * (dampingFactor σ t)⁻¹ =
              -σ t * (dampingFactor σ t * c * rescaledTime σ t) + c by field_simp [hh_ne])
        rw [heq.self_of_nhds]; exact hprod.congr_of_eventuallyEq heq
      refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
      have hV0 := rarefactionStateV_charCurve1 (-ε) hvm.le hτ_pos
      have hV1 : rarefactionStateV (-ε) (contactCurve2 (-ε) 0 (rescaledTime σ t))
          (rescaledTime σ t) = 0 := by
        rw [← charCurve1_zero_state]; exact rarefactionStateV_charCurve1 (-ε) le_rfl hτ_pos
      dsimp only [fW] at hd_bulk ⊢
      rw [add_assoc, add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
      rw [hV0, hV1, auxFluxV_zero, hspeed_eq, hγδ_t, hspeed_c2, auxFluxV_def, auxFluxW_def,
        auxFluxW_def, charSpeed1_def, charSpeed2_def]
      field_simp [hvm_ne, h1vm, h1vp, hh_ne]; ring
    · have hd_α : HasDerivAt (case5DeltaWeight σ vMinus wMinus wMid vPlus ε)
          (-σ t * case5DeltaWeight σ vMinus wMinus wMid vPlus ε t) t := by
        have heq : case5DeltaWeight σ vMinus wMinus wMid vPlus ε =ᶠ[𝓝 t]
            fun s ↦ 2 * ε * wMid * dampingFactor σ s := by
          filter_upwards [hev_pos, hev1] with s hs hs1
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          simp [case5DeltaWeight_def, hε, hs.le, hmax, not_lt.mpr hs1.le, hvm_ne]
        rw [heq.self_of_nhds]
        exact ((hasDerivAt_dampingFactor hσ t).const_mul (2 * ε * wMid)).congr_of_eventuallyEq heq
          |>.congr_deriv (by ring)
      by_cases hv2_branch : vMinus < vPlus ∧ case5Tau2 vMinus vPlus ε < rescaledTime σ t
      · have hev2 : ∀ᶠ s in 𝓝 t, case5Tau2 vMinus vPlus ε < rescaledTime σ s :=
          (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hv2_branch.2)
        have hord : ∀ᶠ s in 𝓝 t, case5PostShock2X vMinus vPlus ε (rescaledTime σ s) ≤
            contactCurve2 ε vPlus (rescaledTime σ s) :=
          hev2.mono fun s hs2 ↦
            (case5PostShock2X_lt_contactCurve2 hvm hv2_branch.1 hε hs2.le).le
        have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ,
            x ≠ case5PostShock2X vMinus vPlus ε (rescaledTime σ s) →
            x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
            case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x s =
              if x < case5PostShock2X vMinus vPlus ε (rescaledTime σ s) then
                dampingFactor σ s * wMinus
              else if x < contactCurve2 ε vPlus (rescaledTime σ s) then
                dampingFactor σ s * (vPlus * wMinus / vMinus)
              else dampingFactor σ s * wPlus := by
          filter_upwards [hev2] with s hs2 x _ _
          exact (case5Sol_postExit_subcase51 hσ wMinus wMid wPlus hvm hv2_branch.1 hε hs2.le).2.1
        have hd_bulk := hasDerivAt_slab_threeConst hσ (f := fW) hψ hsupp hw_int hg_int
          (hasDerivAt_case5PostShock2X_rescaledTime hσ vMinus vPlus ε t)
          (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
          (Φ₀ := auxFluxW vMinus wMinus) (Φ₁ := auxFluxW vPlus (vPlus * wMinus / vMinus))
          (Φ₂ := auxFluxW vPlus wPlus) fun x hx1 hx2 ↦ by
            dsimp only [fW]; rw [(hu.self_of_nhds) x hx1 hx2,
              (case5Sol_postExit_subcase51 hσ wMinus wMid wPlus hvm hv2_branch.1 hε
                hv2_branch.2.le).1]
            by_cases h1 : x < case5PostShock2X vMinus vPlus ε (rescaledTime σ t)
            · simp only [h1, ↓reduceIte]; exact langmuirFluxW_mul_eq hh_ne vMinus wMinus
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
                simp only [h1, h2, ↓reduceIte] <;> exact langmuirFluxW_mul_eq hh_ne vPlus _
        refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
        dsimp only [fW]; rw [add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
        rw [hspeed_eq, hγδ_t, hspeed_c2, auxFluxW_def, auxFluxW_def, auxFluxW_def]
        field_simp [hvm_ne, h1vm, h1vp, hh_ne]; ring
      · have hev_pen : ∀ᶠ s in 𝓝 t, ¬ (vMinus < vPlus ∧
            case5Tau2 vMinus vPlus ε ≤ rescaledTime σ s) ∧
            charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
              case5ShockPenetrationX vPlus ε (rescaledTime σ s) := by
          by_cases hv : vMinus < vPlus
          · have hlt2 : rescaledTime σ t < case5Tau2 vMinus vPlus ε :=
              lt_of_le_of_ne (not_lt.mp fun hgt2 ↦ hv2_branch ⟨hv, hgt2⟩) hne2
            filter_upwards [hev_pos,
              (continuous_rescaledTime hσ).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt2)]
              with s hs hs2
            exact ⟨fun h ↦ (not_le_of_gt hs2) h.2,
              (charCurve1_lt_case5ShockPenetrationX_of_lt_tau2 hvm.le hv hε
                ((rescaledTime_pos_iff hσ).mpr hs).le hs2).le⟩
          · filter_upwards [hev_pos] with s hs
            exact ⟨fun h ↦ hv h.1, (charCurve1_lt_case5ShockPenetrationX_of_le hvPlus
              (not_lt.mp hv) hε ((rescaledTime_pos_iff hσ).mpr hs).le).le⟩
        have hord : ∀ᶠ s in 𝓝 t, charCurve1 (-ε) vMinus (rescaledTime σ s) ≤
              case5ShockPenetrationX vPlus ε (rescaledTime σ s) ∧
            case5ShockPenetrationX vPlus ε (rescaledTime σ s) ≤
              contactCurve2 ε vPlus (rescaledTime σ s) := by
          filter_upwards [hev1, hev_pen] with s hs1 hp
          exact ⟨hp.2, (case5ShockPenetrationX_lt_contactCurve2 hvPlus hε hs1).le⟩
        have hu : ∀ᶠ s in 𝓝 t, ∀ x : ℝ, x ≠ charCurve1 (-ε) vMinus (rescaledTime σ s) →
            x ≠ case5ShockPenetrationX vPlus ε (rescaledTime σ s) →
            x ≠ contactCurve2 ε vPlus (rescaledTime σ s) →
            case5SolWReg σ vMinus wMinus wMid vPlus wPlus ε x s =
              if x < charCurve1 (-ε) vMinus (rescaledTime σ s) then dampingFactor σ s * wMinus
              else if x < case5ShockPenetrationX vPlus ε (rescaledTime σ s) then
                dampingFactor σ s *
                  ((wMinus / vMinus) * rarefactionStateV (-ε) x (rescaledTime σ s))
              else if x < contactCurve2 ε vPlus (rescaledTime σ s) then
                dampingFactor σ s * (vPlus * wMinus / vMinus)
              else dampingFactor σ s * wPlus := by
          filter_upwards [hev_pos, hev1, hev_pen] with s hs hs1 hp x _ _ _
          have hmax := max_eq_left ((rescaledTime_pos_iff hσ).mpr hs).le
          have hnot1 : ¬ rescaledTime σ s < case5Tau1 vPlus ε := not_lt.mpr hs1.le
          simp only [case5SolWReg_def, hε, hvm_ne, ↓reduceIte, hmax, case5Curve0_def,
            case5Curve1_def,
            case5Curve2_def, hnot1, hp.1]
          by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ s)
          · simp [h0]
          · by_cases h1 : x < case5ShockPenetrationX vPlus ε (rescaledTime σ s)
            · simp [h0, h1]
            · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ s) <;> simp [h0, h1, h2]
        have hd_bulk := hasDerivAt_slab_rareLeft hσ (f := fW) hψ hsupp (x₀ := -ε)
          (r := wMinus / vMinus) ht_pos hx0_lt hw_int hg_int
          (hasDerivAt_charCurve1_rescaledTime hσ (-ε) vMinus t)
          (hasDerivAt_case5ShockPenetrationX_rescaledTime hσ hvPlus hε ht_pos)
          (hasDerivAt_contactCurve2_rescaledTime hσ ε vPlus t) hord hu
          (Φ₀ := auxFluxW vMinus wMinus) (Φ₁ := auxFluxW vPlus (vPlus * wMinus / vMinus))
          (Φ₂ := auxFluxW vPlus wPlus) fun x hx0 hx1 hx2 ↦ by
            dsimp only [fW]; rw [(hu.self_of_nhds) x hx0 hx1 hx2]
            have hmax := max_eq_left hτ_pos.le
            have hnot1 : ¬ rescaledTime σ t < case5Tau1 vPlus ε := not_lt.mpr hgt1.le
            have hp_t := hev_pen.self_of_nhds.1
            by_cases h0 : x < charCurve1 (-ε) vMinus (rescaledTime σ t)
            · simp only [h0, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def, hp_t]
              exact langmuirFluxW_mul_eq hh_ne vMinus wMinus
            · by_cases h1 : x < case5ShockPenetrationX vPlus ε (rescaledTime σ t)
              · simp only [h0, h1, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax, case5Curve0_def,
                  case5Curve1_def, hnot1, hp_t]
                rw [langmuirFluxW_mul_eq hh_ne, auxFluxW_def, auxFluxV_def]; ring
              · by_cases h2 : x < contactCurve2 ε vPlus (rescaledTime σ t) <;>
                  simp only [h0, h1, h2, ↓reduceIte, case5SolV_def, hε, hvm_ne, hmax,
                    case5Curve0_def,
                    case5Curve1_def, case5Curve2_def, hnot1, hp_t] <;>
                  exact langmuirFluxW_mul_eq hh_ne vPlus _
        refine (hd_bulk.add (hasDerivAt_curveDirac_pairing σ hψ hd_γδ hd_α)).congr_deriv ?_
        have hV0 := rarefactionStateV_charCurve1 (-ε) hvm.le hτ_pos
        let V := rarefactionStateV (-ε) (case5ShockPenetrationX vPlus ε (rescaledTime σ t))
          (rescaledTime σ t)
        have h1V : 1 + V ≠ 0 := by
          linarith [rarefactionStateV_case5ShockPenetrationX_nonneg hvPlus hε hgt1.le]
        dsimp only [fW] at hd_bulk ⊢
        rw [add_assoc, add_assoc, add_assoc]; congrm (∫ x : ℝ, _) + ?_
        rw [hV0, hspeed_eq, hγδ_t, hspeed_c2]
        change (((wMinus / vMinus) * auxFluxV vMinus - _) - _) * _ +
          (((auxFluxW vPlus (vPlus * wMinus / vMinus) -
              dampingFactor σ t * (vPlus * wMinus / vMinus) *
                (1 / ((1 + vPlus) * (1 + V) * dampingFactor σ t))) -
            ((wMinus / vMinus) * auxFluxV V - dampingFactor σ t * ((wMinus / vMinus) * V) *
              (1 / ((1 + vPlus) * (1 + V) * dampingFactor σ t)))) * _ + _) = _
        rw [auxFluxV_def vMinus, auxFluxV_def V, auxFluxW_def, auxFluxW_def, auxFluxW_def,
          charSpeed1_def]
        field_simp [hvm_ne, h1vm, h1vp, h1V, hh_ne]; ring

/-- Global Cauchy weak-solution verification in Case 5 (`0 ≤ vMinus`, `vMid = 0`, `0 < vPlus`,
`0 < ε`). -/
theorem isCauchyWeakSolution_case5Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    IsCauchyWeakSolution σ (perturbedInitV vMinus 0 vPlus ε)
      (perturbedInitW wMinus wMid wPlus ε) (case5SolV σ vMinus vPlus ε)
      (case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε) :=
  isCauchyWeakSolution_of_cauchyIdentities hσ _ _
    (isLocallyBoundedOnHalfPlane_case5SolV hσ hvMinus hvPlus ε)
    (fun x t _ ↦ case5SolV_nonneg σ hvMinus hvPlus ε x t)
    (case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε)
    fun _ hψ hsupp ↦ ⟨case5_v_cauchy_eq hσ hvMinus hvPlus hε hψ hsupp,
      case5_w_cauchy_eq hσ wMinus wMid wPlus hvMinus hvPlus hε hψ hsupp⟩

/-- Global distributional weak-solution verification in Case 5 (`0 ≤ vMinus`, `vMid = 0`,
`0 < vPlus`, `0 < ε`). -/
theorem isDistributionalWeakSolution_case5Sol {σ : ℝ → ℝ} (hσ : Continuous σ)
    {vMinus : ℝ} (wMinus wMid : ℝ) {vPlus : ℝ} (wPlus : ℝ) {ε : ℝ}
    (hvMinus : 0 ≤ vMinus) (hvPlus : 0 < vPlus) (hε : 0 < ε) :
    IsDistributionalWeakSolution σ (case5SolV σ vMinus vPlus ε)
      (case5SolWMeasure hσ wMinus wMid wPlus hvMinus hvPlus ε) :=
  (isCauchyWeakSolution_case5Sol hσ wMinus wMid wPlus
    hvMinus hvPlus hε).isDistributionalWeakSolution


end Papers.arxiv_2607_29029
