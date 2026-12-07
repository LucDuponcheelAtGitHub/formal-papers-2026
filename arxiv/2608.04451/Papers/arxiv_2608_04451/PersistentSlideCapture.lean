module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04451.PersistentSlide

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Stratum Dynamics, No Off-Cross Activation, and Finite Capture (`arXiv:2608.04451`)

This module analyses the global ODE solution of `stratumField p γstar R C`, proves invariant
preservation along each stratum, establishes `lem_app_no_offcross` (off-cross preactivations remain
strictly negative), proves `lem_app_finite_capture` (all `2 * (p - 1)` cross gates reach `0` in
finitely many impacts at finite time), and splices the stratum solutions into a global
piecewise-smooth Clarke trajectory `exists_persistentSlideTrajectory`.

## Main declarations

* `isClarkeTrajectory_concat`: splicing a finite-horizon Clarke differential inclusion solution
  with a global Clarke trajectory.
* `stratum_flow_props`: global ODE invariants along `stratumField p γstar R C`.
* `lem_app_no_offcross`: strict negativity of off-cross gates `(i, j)` (`i ≠ 0, j ≠ 0`).
* `lem_app_finite_capture`, `exists_persistentSlideTrajectory`: finite-time cross-gate capture and
  construction of the global Clarke sliding trajectory from any `θ₀ ∈ slideRegion p γstar X`.

## Source correspondence

* `appendix.tex` (`\label{lem:app-no-offcross}`, `\label{lem:app-finite-capture}`,
  `\label{app:full-face}`, `\label{app:full-flow}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open VariationalAnalysis
open scoped InnerProductSpace NNReal Topology

public section

section ConcatAndStratumFlow

variable {p : ℕ} [NeZero p]

/-- Concatenating a finite-horizon Clarke solution on `[0, T]` with a global Clarke trajectory at
`θ₂ 0 = θ₁ T` yields a global `IsClarkeTrajectory`. -/
theorem isClarkeTrajectory_concat {T : ℝ} (hT : 0 ≤ T) {θ₁ θ₂ : ℝ → ParamSpace p}
    (h₁ : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T θ₁)
    (h₂ : IsClarkeTrajectory p θ₂) (hjoin : θ₂ 0 = θ₁ T) :
    IsClarkeTrajectory p (fun t ↦ if t ≤ T then θ₁ t else θ₂ (t - T)) := by
  let θc : ℝ → ParamSpace p := fun t ↦ if t ≤ T then θ₁ t else θ₂ (t - T)
  rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff] at h₂ ⊢
  obtain ⟨v₁, hv₁_int, hrep₁, hae₁⟩ := h₁
  have hθ₁_cont : ContinuousOn θ₁ (Icc 0 T) :=
    IsAbsolutelyContinuousOn.continuousOn hT ⟨v₁, hv₁_int, hrep₁⟩
  have hcont : ContinuousOn θc (Ici 0) := by
    have hU : Ici (0 : ℝ) = Icc 0 T ∪ Ici T := by
      ext t; simp only [mem_Ici, mem_union, mem_Icc]
      exact ⟨fun ht ↦ if h : t ≤ T then Or.inl ⟨ht, h⟩ else Or.inr (le_of_not_ge h),
        fun h ↦ h.elim And.left hT.trans⟩
    rw [hU]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact hθ₁_cont.congr fun t ht ↦ ite_eq_left ht.2
    · have hc₂ : ContinuousOn (fun t : ℝ ↦ θ₂ (t - T)) (Ici T) :=
        h₂.1.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ sub_nonneg.mpr ht
      exact hc₂.congr fun t ht ↦ by
        by_cases h : t ≤ T
        · have hEq : t = T := le_antisymm h ht
          change (if t ≤ T then θ₁ t else θ₂ (t - T)) = θ₂ (t - T)
          rw [ite_eq_right_iff]; intro _; rw [hEq, sub_self, hjoin]
        · exact ite_eq_right h
  refine ⟨hcont, fun M hM ↦ ?_⟩
  by_cases hMT : M ≤ T
  · refine ⟨v₁, hv₁_int.mono_set (uIcc_of_le hM.le ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right hMT),
      fun t ht ↦ ?_, ?_⟩
    · have htT : t ≤ T := ht.2.trans hMT
      change (if t ≤ T then θ₁ t else θ₂ (t - T)) =
        (if (0 : ℝ) ≤ T then θ₁ 0 else θ₂ (0 - T)) + ∫ s in (0 : ℝ)..t, v₁ s
      rw [ite_eq_left htT, ite_eq_left hT]
      exact hrep₁ t ⟨ht.1, htT⟩
    · have hsub : Icc 0 M ⊆ Icc 0 T := Icc_subset_Icc_right hMT
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae₁,
        ae_restrict_mem measurableSet_Icc] with t ht htm
      change -v₁ t ∈ clarkeGradSubdiff (lossFun p) (if t ≤ T then θ₁ t else θ₂ (t - T))
      rwa [ite_eq_left (htm.2.trans hMT)]
  · have hTM : T < M := lt_of_not_ge hMT
    obtain ⟨v₂, hv₂_int, hrep₂, hae₂⟩ := h₂.2 (M - T) (sub_pos.mpr hTM)
    let vs : ℝ → ParamSpace p := fun s ↦ if s ≤ T then v₁ s else v₂ (s - T)
    have hvs_int1 : IntervalIntegrable vs volume 0 T :=
      (hv₁_int.mono_set (uIcc_of_le hT ▸ subset_rfl)).congr fun s hs ↦
        (ite_eq_left (uIoc_of_le hT ▸ hs).2).symm
    have hv₂_shift : IntervalIntegrable (fun s ↦ v₂ (s - T)) volume T M := by
      have hi := hv₂_int.comp_sub_right T
      rwa [zero_add, sub_add_cancel] at hi
    have hvs_int2 : IntervalIntegrable vs volume T M :=
      hv₂_shift.congr fun s hs ↦ (ite_eq_right (not_le_of_gt (uIoc_of_le hTM.le ▸ hs).1)).symm
    have hvs_int : IntervalIntegrable vs volume 0 M := hvs_int1.trans hvs_int2
    have hvs_rep : ∀ t ∈ Icc 0 M, θc t = θc 0 + ∫ s in (0 : ℝ)..t, vs s := fun t ht ↦ by
      rw [show θc 0 = θ₁ 0 from ite_eq_left hT]
      by_cases htT : t ≤ T
      · have heq : ∫ s in (0 : ℝ)..t, vs s = ∫ s in (0 : ℝ)..t, v₁ s :=
          intervalIntegral.integral_congr fun s hs ↦
            ite_eq_left ((uIcc_of_le ht.1 ▸ hs).2.trans htT)
        rw [show θc t = θ₁ t from ite_eq_left htT, heq]
        exact hrep₁ t ⟨ht.1, htT⟩
      · have hTt : T < t := lt_of_not_ge htT
        have hsub2 : uIcc T t ⊆ uIcc T M :=
          uIcc_of_le hTt.le ▸ uIcc_of_le hTM.le ▸ Icc_subset_Icc_right ht.2
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          hvs_int1 (hvs_int2.mono_set hsub2)
        have hi1 : ∫ s in (0 : ℝ)..T, vs s = ∫ s in (0 : ℝ)..T, v₁ s :=
          intervalIntegral.integral_congr fun s hs ↦ ite_eq_left (uIcc_of_le hT ▸ hs).2
        have hi2 : ∫ s in T..t, vs s = ∫ u in (0 : ℝ)..(t - T), v₂ u := by
          have h1 : ∫ s in T..t, vs s = ∫ s in T..t, v₂ (s - T) := by
            refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
            have hs' : s ∈ Ioc T t := uIoc_of_le hTt.le ▸ hs
            dsimp only [vs]
            exact ite_eq_right (not_le_of_gt hs'.1)
          have hcomp := intervalIntegral.integral_comp_sub_right (f := v₂) T (a := T) (b := t)
          rw [sub_self] at hcomp
          exact h1.trans hcomp
        rw [show θc t = θ₂ (t - T) from ite_eq_right htT, ← hsplit, hi1, hi2, ← add_assoc,
          ← hrep₁ T ⟨hT, le_rfl⟩, ← hjoin,
          hrep₂ (t - T) ⟨sub_nonneg.mpr hTt.le, sub_le_sub_right ht.2 T⟩]
    refine ⟨vs, hvs_int, hvs_rep, ?_⟩
    have hmp : MeasurePreserving (fun s : ℝ ↦ -T + s)
        (volume.restrict (Icc T M)) (volume.restrict (Icc 0 (M - T))) := by
      have hpre : (fun s : ℝ ↦ -T + s) ⁻¹' Icc 0 (M - T) = Icc T M := by
        ext s; simp only [mem_preimage, mem_Icc]
        constructor <;> intro h <;> constructor <;> linarith
      simpa only [hpre] using
        (measurePreserving_add_left (volume : Measure ℝ) (-T)).restrict_preimage
          (s := Icc 0 (M - T)) measurableSet_Icc
    have hae₂_shift : ∀ᵐ t ∂(volume.restrict (Icc T M)),
        -v₂ (t - T) ∈ clarkeGradSubdiff (lossFun p) (θ₂ (t - T)) := by
      have h := hmp.quasiMeasurePreserving.ae hae₂
      filter_upwards [h] with t ht
      simpa only [neg_add_eq_sub] using ht
    have hae₁_m := (ae_restrict_iff' measurableSet_Icc).mp hae₁
    have hae₂_m := (ae_restrict_iff' measurableSet_Icc).mp hae₂_shift
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae₁_m, hae₂_m] with t h₁m h₂m htm
    by_cases htT : t ≤ T
    · simp only [vs, ite_eq_left htT]
      exact h₁m ⟨htm.1, htT⟩
    · have hTt : T < t := lt_of_not_ge htT
      simp only [vs, ite_eq_right htT]
      exact h₂m ⟨hTt.le, htm.2⟩

/-- Helper showing that `stratumAlpha` is unclamped in `[0, 1]` whenever `X ≤ x` and
`∀ j ≠ 0, γ_* ≤ γ_j`. -/
theorem stratumAlpha_unclamped_of_bounds (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {S : Finset (ZMod p)} {θ : ParamSpace p}
    (hx : X ≤ preact p θ 0 0) (hkink : ∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p θ)) :
    0 < slideGap p (preact p θ 0 0) (wPart p θ) ∧
    ∀ j : ZMod p, j ≠ 0 →
      stratumAlpha p γstar S θ j * kinkSlope p j (wPart p θ) =
        slideGap p (preact p θ 0 0) (wPart p θ) / ((S.card : ℝ) + 1) := by
  have hp2 : 2 ≤ p := by omega
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  have hx_pos : 0 < preact p θ 0 0 := lt_of_lt_of_le hX_pos hx
  have hd_pos : ∀ j : ZMod p, j ≠ 0 → 0 < wPart p θ 0 - wPart p θ j := fun j hj ↦ by
    have := w_zero_sub_ge_of_kinkSlope_ge hkink hj
    have hp_pos : (0 : ℝ) < p := by positivity
    linarith [mul_pos hp_pos hγ]
  have hA_pos : 0 < slideGap p (preact p θ 0 0) (wPart p θ) := slideGap_pos hp2 _ hd_pos
  have hA_le : slideGap p (preact p θ 0 0) (wPart p θ) ≤ ((p : ℝ) - 1) / (Real.exp 1 * X) :=
    (slideGap_le_of_pos hx_pos fun j hj ↦ (hd_pos j hj).le).trans
      (div_le_div_of_nonneg_left (by
        have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
        linarith) (mul_pos (Real.exp_pos 1) hX_pos)
        (mul_le_mul_of_nonneg_left hx (Real.exp_pos 1).le))
  refine ⟨hA_pos, fun j hj ↦ ?_⟩
  have hkj := hkink j hj
  have hmax : max (kinkSlope p j (wPart p θ)) (γstar / 2) = kinkSlope p j (wPart p θ) :=
    max_eq_left (by linarith)
  have hden_pos : 0 < ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) :=
    mul_pos (by positivity) (lt_of_lt_of_le hγ hkj)
  have h0 : 0 ≤ slideGap p (preact p θ 0 0) (wPart p θ) /
      (((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ)) := div_nonneg hA_pos.le hden_pos.le
  have h1 : slideGap p (preact p θ 0 0) (wPart p θ) /
      (((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ)) ≤ 1 := by
    rw [div_le_one hden_pos]
    have hprod1 : ((p : ℝ) - 1) / (Real.exp 1 * X) < γstar := by
      have heX : 0 < Real.exp 1 * X := mul_pos (Real.exp_pos 1) hX_pos
      have heγ : 0 < Real.exp 1 * γstar := mul_pos (Real.exp_pos 1) hγ
      rw [div_lt_iff₀ heX]
      calc (p : ℝ) - 1 < X * (Real.exp 1 * γstar) := (div_lt_iff₀ heγ).mp hX
        _ = γstar * (Real.exp 1 * X) := by ring
    have hprod2 : γstar ≤ ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) := by
      have h1' : (1 : ℝ) ≤ (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
      calc γstar = 1 * γstar := (one_mul γstar).symm
        _ ≤ ((S.card : ℝ) + 1) * kinkSlope p j (wPart p θ) :=
            mul_le_mul h1' hkj hγ.le (by positivity)
    linarith
  rw [stratumAlpha_def, hmax, clamp01_eq_self h0 h1]
  have hne : kinkSlope p j (wPart p θ) ≠ 0 := (lt_of_lt_of_le hγ hkj).ne'
  have hS1 : (S.card : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne, hS1]

private lemma const_of_hasDerivAt_zero_Ici {φ : ℝ → ℝ} (hd : ∀ t ≥ 0, HasDerivAt φ 0 t) :
    ∀ t ≥ 0, φ t = φ 0 := fun t ht ↦ by
  rcases eq_or_lt_of_le ht with rfl | _
  · rfl
  · have hc : ContinuousOn φ (Icc 0 t) := fun r hr ↦ (hd r hr.1).continuousAt.continuousWithinAt
    have h1 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hc
      (fun r hr ↦ (hd r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have h2 := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hc
      (fun r hr ↦ (hd r (interior_subset hr).1).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    exact le_antisymm (h2 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (h1 ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)

private lemma stratum_flow_derivs (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    (hR0 : (0 : ZMod p) ∉ R) (hC0 : (0 : ZMod p) ∉ C) {θ_in : ParamSpace p}
    {θ : ℝ → ParamSpace p} (hθ0 : θ 0 = θ_in)
    (hθd : ∀ t ≥ 0, HasDerivAt θ (stratumField p γstar R C (θ t)) t) :
    (∀ (c : ZMod p) (t : ℝ), 0 ≤ t → HasDerivAt (fun τ ↦ wPart p (θ τ) c)
      (-((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
        (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c -
          if c = 0 then 1 else 0))) t) ∧
    (∀ t ≥ 0, meanWeight p (wPart p (θ t)) = meanWeight p (wPart p θ_in)) ∧
    (∀ (j : ZMod p), j ≠ 0 → ∀ t ≥ 0, HasDerivAt (fun τ ↦ kinkSlope p j (wPart p (θ τ)))
      (preact p (θ t) 0 0 / (p : ℝ) ^ 2 *
        softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j) t) ∧
    (∀ {t : ℝ}, 0 ≤ t → X ≤ preact p (θ t) 0 0 →
      (∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p (θ t))) →
      HasDerivAt (fun τ ↦ uPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((R.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ vPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((C.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
        ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hw_d : ∀ (c : ZMod p) (t : ℝ), 0 ≤ t →
      HasDerivAt (fun τ ↦ wPart p (θ τ) c)
        (-((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c -
            if c = 0 then 1 else 0))) t := fun c t ht ↦ by
    refine (((EuclideanSpace.proj c).comp (wPart p)).hasFDerivAt.comp_hasDerivAt t
      (hθd t ht)).congr_deriv ?_
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
    rw [(stratumField_parts_eq hR0 hC0 (θ t)).2.2.2.2 c, centralSmoothField_def, gateGrad_def]
    simp [mkParam_def]
  have hmean_d : ∀ t ≥ 0, HasDerivAt (fun τ ↦ meanWeight p (wPart p (θ τ))) 0 t := fun t ht ↦ by
    have hsum : HasDerivAt (fun τ ↦ ∑ c : ZMod p, wPart p (θ τ) c)
        (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c -
            if c = 0 then 1 else 0))) t := by
      simpa only [Finset.sum_apply] using HasDerivAt.fun_sum fun c _ ↦ hw_d c t ht
    have h0 : (∑ c : ZMod p, -((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
        (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c -
          if c = 0 then 1 else 0))) = 0 := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_softmaxProb]
      simp
    have hm := (hsum.const_mul (p : ℝ)⁻¹).congr_deriv (by rw [h0, mul_zero])
    simpa only [meanWeight_def] using hm
  have hmean_eq : ∀ t ≥ 0, meanWeight p (wPart p (θ t)) = meanWeight p (wPart p θ_in) :=
    fun t ht ↦ (const_of_hasDerivAt_zero_Ici hmean_d t ht).trans (by rw [hθ0])
  have hkink_d : ∀ (j : ZMod p), j ≠ 0 → ∀ t ≥ 0,
      HasDerivAt (fun τ ↦ kinkSlope p j (wPart p (θ τ)))
        (preact p (θ t) 0 0 / (p : ℝ) ^ 2 *
          softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j) t := fun j hj t ht ↦ by
    have heq : (fun τ ↦ kinkSlope p j (wPart p (θ τ))) =
        fun τ ↦ meanWeight p (wPart p (θ τ)) - wPart p (θ τ) j := by
      ext τ; simp [kinkSlope_def]
    rw [heq]
    refine ((hmean_d t ht).sub (hw_d j t ht)).congr_deriv ?_
    rw [ite_eq_right hj, sub_zero, zero_sub]
    ring
  have hx_d_of : ∀ {t : ℝ}, 0 ≤ t → X ≤ preact p (θ t) 0 0 →
      (∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p (θ t))) →
      HasDerivAt (fun τ ↦ uPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((R.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ vPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((C.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
        ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t := fun {t} ht hxt hkt ↦ by
    obtain ⟨_, hR_u⟩ := stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := R) hxt hkt
    obtain ⟨_, hC_u⟩ := stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := C) hxt hkt
    have hparts := stratumField_parts_eq (γstar := γstar) hR0 hC0 (θ t)
    have hsumR : ∑ j ∈ R, stratumAlpha p γstar R (θ t) j * kinkSlope p j (wPart p (θ t)) =
        (R.card : ℝ) * (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          ((R.card : ℝ) + 1)) := by
      have hc : ∑ j ∈ R, stratumAlpha p γstar R (θ t) j * kinkSlope p j (wPart p (θ t)) =
          ∑ _ ∈ R, (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((R.card : ℝ) + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ hR_u j (fun h ↦ hR0 (h ▸ hj))
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hsumC : ∑ j ∈ C, stratumAlpha p γstar C (θ t) j * kinkSlope p j (wPart p (θ t)) =
        (C.card : ℝ) * (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          ((C.card : ℝ) + 1)) := by
      have hc : ∑ j ∈ C, stratumAlpha p γstar C (θ t) j * kinkSlope p j (wPart p (θ t)) =
          ∑ _ ∈ C, (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((C.card : ℝ) + 1)) :=
        Finset.sum_congr rfl fun j hj ↦ hC_u j (fun h ↦ hC0 (h ▸ hj))
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hu0 : HasDerivAt (fun τ ↦ uPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((R.card : ℝ) + 1) * (p : ℝ) ^ 2)) t := by
      refine (((EuclideanSpace.proj 0).comp (uPart p)).hasFDerivAt.comp_hasDerivAt t
        (hθd t ht)).congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
      rw [hparts.1, hsumR]
      have hR1 : (R.card : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp_ne, hR1]; ring
    have hv0 : HasDerivAt (fun τ ↦ vPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((C.card : ℝ) + 1) * (p : ℝ) ^ 2)) t := by
      refine (((EuclideanSpace.proj 0).comp (vPart p)).hasFDerivAt.comp_hasDerivAt t
        (hθd t ht)).congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
      rw [hparts.2.2.1, hsumC]
      have hC1 : (C.card : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp_ne, hC1]; ring
    have hx0' : HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
        ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t := by
      have heq : (fun τ ↦ preact p (θ τ) 0 0) = fun τ ↦ uPart p (θ τ) 0 + vPart p (θ τ) 0 := by
        ext τ; simp [preact_def]
      rw [heq]
      refine (hu0.add hv0).congr_deriv ?_
      have hR1 : (R.card : ℝ) + 1 ≠ 0 := by positivity
      have hC1 : (C.card : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hp_ne, hR1, hC1]
    exact ⟨hu0, hv0, hx0'⟩
  exact ⟨hw_d, hmean_eq, hkink_d, hx_d_of⟩

private lemma stratum_flow_keep (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    (hR0 : (0 : ZMod p) ∉ R) (hC0 : (0 : ZMod p) ∉ C) {θ_in : ParamSpace p}
    (hx0 : X < preact p θ_in 0 0)
    (hkink0 : ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p θ_in))
    {θ : ℝ → ParamSpace p} (hθ0 : θ 0 = θ_in) (hθc : Continuous θ)
    (hθd : ∀ t ≥ 0, HasDerivAt θ (stratumField p γstar R C (θ t)) t) :
    ∀ t ≥ 0, X < preact p (θ t) 0 0 ∧
      ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)) := by
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  obtain ⟨_, _, hkink_d, hx_d_of⟩ := stratum_flow_derivs hp5 hγ hX hR0 hC0 hθ0 hθd
  by_contra! hbad
  let S_ex : Set ℝ := {t : ℝ | 0 ≤ t ∧
    (preact p (θ t) 0 0 ≤ X ∨ ∃ j : ZMod p, j ≠ 0 ∧ kinkSlope p j (wPart p (θ t)) ≤ γstar)}
  have hS_ne : S_ex.Nonempty := by
    obtain ⟨t, ht, h⟩ := hbad
    by_cases hx : preact p (θ t) 0 0 ≤ X
    · exact ⟨t, ht, Or.inl hx⟩
    · obtain ⟨j, hj, hk⟩ := h (lt_of_not_ge hx)
      exact ⟨t, ht, Or.inr ⟨j, hj, hk⟩⟩
  have hS_bdd : BddBelow S_ex := ⟨0, fun _ h ↦ h.1⟩
  have hS_closed : IsClosed S_ex := by
    have heq : S_ex = Ici 0 ∩ ({t | preact p (θ t) 0 0 ≤ X} ∪
        ⋃ j ∈ (Finset.univ.erase (0 : ZMod p)), {t | kinkSlope p j (wPart p (θ t)) ≤ γstar}) := by
      ext t
      simp only [S_ex, mem_inter_iff, mem_Ici, mem_union, mem_ofPred_eq, mem_iUnion,
        Finset.mem_erase, Finset.mem_univ, and_true, exists_prop]
    rw [heq]
    refine isClosed_Ici.inter ((isClosed_Iic.preimage ((continuous_preact 0 0).comp hθc)).union
      (isClosed_biUnion_finset fun j _ ↦
        isClosed_Iic.preimage ((continuous_kinkSlope_wPart j).comp hθc)))
  let t₀ : ℝ := sInf S_ex
  have ht₀_mem : t₀ ∈ S_ex := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 fun h ↦ ?_
    have h0 : t₀ = 0 := h.symm
    have hm : preact p (θ t₀) 0 0 ≤ X ∨
        ∃ j : ZMod p, j ≠ 0 ∧ kinkSlope p j (wPart p (θ t₀)) ≤ γstar := ht₀_mem.2
    rw [h0, hθ0] at hm
    rcases hm with hle | ⟨j, hj, hle⟩
    · linarith only [hx0, hle]
    · linarith only [hkink0 j hj, hle]
  have hle_on : ∀ r ∈ Icc 0 t₀, X ≤ preact p (θ r) 0 0 ∧
      ∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p (θ r)) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · have hx_ge : X ≤ preact p (θ t₀) 0 0 := by
        have hev : ∀ᶠ s in 𝓝[<] t₀, X ≤ preact p (θ s) 0 0 :=
          Filter.Eventually.mono (Ico_mem_nhdsLT ht₀_pos) fun s hs ↦ by
            by_contra! hlt
            exact absurd (csInf_le hS_bdd ⟨hs.1, Or.inl hlt.le⟩) (not_le_of_gt hs.2)
        exact ge_of_tendsto (((continuous_preact 0 0).comp hθc).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) hev
      have hk_ge : ∀ j : ZMod p, j ≠ 0 → γstar ≤ kinkSlope p j (wPart p (θ t₀)) := fun j hj ↦ by
        have hev : ∀ᶠ s in 𝓝[<] t₀, γstar ≤ kinkSlope p j (wPart p (θ s)) :=
          Filter.Eventually.mono (Ico_mem_nhdsLT ht₀_pos) fun s hs ↦ by
            by_contra! hlt
            exact absurd (csInf_le hS_bdd ⟨hs.1, Or.inr ⟨j, hj, hlt.le⟩⟩) (not_le_of_gt hs.2)
        exact ge_of_tendsto (((continuous_kinkSlope_wPart j).comp
          hθc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
      exact ⟨hx_ge, hk_ge⟩
    · refine ⟨?_, fun j hj ↦ ?_⟩
      · by_contra! hlt'
        exact absurd (csInf_le hS_bdd ⟨hr.1, Or.inl hlt'.le⟩) (not_le_of_gt hlt)
      · by_contra! hlt'
        exact absurd (csInf_le hS_bdd ⟨hr.1, Or.inr ⟨j, hj, hlt'.le⟩⟩) (not_le_of_gt hlt)
  have hx_mono : MonotoneOn (fun r ↦ preact p (θ r) 0 0) (Icc 0 t₀) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
      ((continuous_preact 0 0).comp hθc).continuousOn
      (fun r hr ↦ ((hx_d_of (interior_subset hr).1 (hle_on r (interior_subset hr)).1
        (hle_on r (interior_subset hr)).2).2.2).hasDerivWithinAt)
      fun r hr ↦ by
        have hA := (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := R)
          (hle_on r (interior_subset hr)).1 (hle_on r (interior_subset hr)).2).1
        positivity
  have hk_mono : ∀ j : ZMod p, j ≠ 0 →
      MonotoneOn (fun r ↦ kinkSlope p j (wPart p (θ r))) (Icc 0 t₀) := fun j hj ↦
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t₀)
      ((continuous_kinkSlope_wPart j).comp hθc).continuousOn
      (fun r hr ↦ (hkink_d j hj r (interior_subset hr).1).hasDerivWithinAt)
      fun r hr ↦ by
        have hx_nn := hX_pos.le.trans (hle_on r (interior_subset hr)).1
        have hq := (softmaxProb_pos (preact p (θ r) 0 0) (wPart p (θ r)) j).le
        positivity
  have hx_gt : X < preact p (θ t₀) 0 0 := by
    have hm := hx_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
    dsimp only at hm
    rw [hθ0] at hm
    exact hx0.trans_le hm
  have hk_gt : ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t₀)) := fun j hj ↦ by
    have hm := hk_mono j hj ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
    dsimp only at hm
    rw [hθ0] at hm
    exact (hkink0 j hj).trans_le hm
  have hm : preact p (θ t₀) 0 0 ≤ X ∨
      ∃ j : ZMod p, j ≠ 0 ∧ kinkSlope p j (wPart p (θ t₀)) ≤ γstar := ht₀_mem.2
  rcases hm with hle | ⟨j, hj, hle⟩
  · linarith only [hx_gt, hle]
  · linarith only [hk_gt j hj, hle]

/-- Global ODE solution and sliding invariants along `stratumField p γstar R C` from any
`IsStratumState p γstar X R C θ_in`. -/
theorem stratum_flow_props (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    {θ_in : ParamSpace p} (h_state : IsStratumState p γstar X R C θ_in) :
    ∃ θ : ℝ → ParamSpace p, θ 0 = θ_in ∧ Continuous θ ∧
      (∀ t ≥ 0, HasDerivAt θ (stratumField p γstar R C (θ t)) t) ∧
      (∀ η : ℝ → ParamSpace p, η 0 = θ_in →
        (∀ t ≥ 0, HasDerivAt η (stratumField p γstar R C (η t)) t) → ∀ t ≥ 0, η t = θ t) ∧
      (∀ t ≥ 0, X < preact p (θ t) 0 0) ∧
      (∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t))) ∧
      (∀ t ≥ 0, 0 < slideGap p (preact p (θ t) 0 0) (wPart p (θ t))) ∧
      (∀ t ≥ 0, meanWeight p (wPart p (θ t)) = meanWeight p (wPart p θ_in)) ∧
      (∀ t ≥ 0, HasDerivAt (fun τ ↦ uPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((R.card : ℝ) + 1) * (p : ℝ) ^ 2)) t) ∧
      (∀ t ≥ 0, HasDerivAt (fun τ ↦ vPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((C.card : ℝ) + 1) * (p : ℝ) ^ 2)) t) ∧
      (∀ t ≥ 0, HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
        ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t) ∧
      (∀ j ∈ R, ∀ t ≥ 0, preact p (θ t) 0 j = 0) ∧
      (∀ j : ZMod p, j ≠ 0 → j ∉ R → ∀ t ≥ 0, vPart p (θ t) j = vPart p θ_in j) ∧
      (∀ j ∈ C, ∀ t ≥ 0, preact p (θ t) j 0 = 0) ∧
      (∀ j : ZMod p, j ≠ 0 → j ∉ C → ∀ t ≥ 0, uPart p (θ t) j = uPart p θ_in j) ∧
      (∀ c : ZMod p, ∀ t ≥ 0, HasDerivAt (fun τ ↦ wPart p (θ τ) c)
        (-((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c -
            if c = 0 then 1 else 0))) t) ∧
      (∀ j : ZMod p, j ≠ 0 → ∀ t ≥ 0, HasDerivAt (fun τ ↦ kinkSlope p j (wPart p (θ τ)))
        (preact p (θ t) 0 0 / (p : ℝ) ^ 2 *
          softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j) t) ∧
      (∀ j : ZMod p, j ≠ 0 →
        MonotoneOn (fun t ↦ wPart p (θ t) 0 - wPart p (θ t) j) (Ici 0)) ∧
      (∀ t ≥ 0, ((R.card : ℝ) + 1) * uPart p (θ t) 0 - ((C.card : ℝ) + 1) * vPart p (θ t) 0 =
        ((R.card : ℝ) + 1) * uPart p θ_in 0 - ((C.card : ℝ) + 1) * vPart p θ_in 0) := by
  obtain ⟨hR0, hC0, hx0, hRz0, _, hCz0, _, _, hkink0⟩ :=
    (isStratumState_iff _ _ _ _ _).mp h_state
  obtain ⟨C_g, hCg, hGrow⟩ := linearGrowth_stratumField (p := p) γstar R C
  obtain ⟨θ, hθ0, hθc, hθd, hθu⟩ := existsUnique_global_odeSol
    (fun R₀ _ ↦ lipschitzOnWith_stratumField hγ R C R₀) hCg le_rfl hGrow θ_in
  have hp_pos : (0 : ℝ) < p := by positivity
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  obtain ⟨hw_d, hmean_eq, hkink_d, hx_d_of⟩ :=
    stratum_flow_derivs hp5 hγ hX hR0 hC0 hθ0 hθd
  have hkeep := stratum_flow_keep hp5 hγ hX hR0 hC0 hx0 hkink0 hθ0 hθc hθd
  have hA_pos : ∀ t ≥ 0, 0 < slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) := fun t ht ↦
    (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := R) (hkeep t ht).1.le
      (fun j hj ↦ ((hkeep t ht).2 j hj).le)).1
  have hderivs : ∀ t ≥ 0, HasDerivAt (fun τ ↦ uPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((R.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ vPart p (θ τ) 0)
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) /
          (((C.card : ℝ) + 1) * (p : ℝ) ^ 2)) t ∧
      HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
        ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t := fun t ht ↦
    hx_d_of ht (hkeep t ht).1.le fun j hj ↦ ((hkeep t ht).2 j hj).le
  have hrow_z : ∀ j ∈ R, ∀ t ≥ 0, preact p (θ t) 0 j = 0 := fun j hjR t ht ↦ by
    have hj0 : j ≠ 0 := fun h ↦ hR0 (h ▸ hjR)
    have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ preact p (θ τ) 0 j) 0 r := fun r hr ↦ by
      have heq : (fun τ ↦ preact p (θ τ) 0 j) = fun τ ↦ uPart p (θ τ) 0 + vPart p (θ τ) j := by
        ext τ; simp [preact_def]
      have hvj : HasDerivAt (fun τ ↦ vPart p (θ τ) j)
          (-(slideGap p (preact p (θ r) 0 0) (wPart p (θ r)) /
            (((R.card : ℝ) + 1) * (p : ℝ) ^ 2))) r := by
        refine (((EuclideanSpace.proj j).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hθd r hr)).congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
        rw [(stratumField_parts_eq hR0 hC0 (θ r)).2.2.2.1 j hj0, ite_eq_left hjR]
        have hRu := (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := R) (hkeep r hr).1.le
          fun i hi ↦ ((hkeep r hr).2 i hi).le).2 j hj0
        rw [hRu]
        have hR1 : (R.card : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp_ne, hR1]
      rw [heq]
      refine ((hderivs r hr).1.add hvj).congr_deriv ?_
      ring
    exact (const_of_hasDerivAt_zero_Ici hd t ht).trans (by rw [hθ0]; exact hRz0 j hjR)
  have hv_const : ∀ j : ZMod p, j ≠ 0 → j ∉ R → ∀ t ≥ 0, vPart p (θ t) j = vPart p θ_in j :=
    fun j hj0 hjR t ht ↦ by
      have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ vPart p (θ τ) j) 0 r := fun r hr ↦ by
        refine (((EuclideanSpace.proj j).comp (vPart p)).hasFDerivAt.comp_hasDerivAt r
          (hθd r hr)).congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
        rw [(stratumField_parts_eq hR0 hC0 (θ r)).2.2.2.1 j hj0, ite_eq_right hjR]
      exact (const_of_hasDerivAt_zero_Ici hd t ht).trans (by rw [hθ0])
  have hcol_z : ∀ j ∈ C, ∀ t ≥ 0, preact p (θ t) j 0 = 0 := fun j hjC t ht ↦ by
    have hj0 : j ≠ 0 := fun h ↦ hC0 (h ▸ hjC)
    have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ preact p (θ τ) j 0) 0 r := fun r hr ↦ by
      have heq : (fun τ ↦ preact p (θ τ) j 0) = fun τ ↦ uPart p (θ τ) j + vPart p (θ τ) 0 := by
        ext τ; simp [preact_def]
      have huj : HasDerivAt (fun τ ↦ uPart p (θ τ) j)
          (-(slideGap p (preact p (θ r) 0 0) (wPart p (θ r)) /
            (((C.card : ℝ) + 1) * (p : ℝ) ^ 2))) r := by
        refine (((EuclideanSpace.proj j).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hθd r hr)).congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
        rw [(stratumField_parts_eq hR0 hC0 (θ r)).2.1 j hj0, ite_eq_left hjC]
        have hCu := (stratumAlpha_unclamped_of_bounds hp5 hγ hX (S := C) (hkeep r hr).1.le
          fun i hi ↦ ((hkeep r hr).2 i hi).le).2 j hj0
        rw [hCu]
        have hC1 : (C.card : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hp_ne, hC1]
      rw [heq]
      refine (huj.add (hderivs r hr).2.1).congr_deriv ?_
      ring
    exact (const_of_hasDerivAt_zero_Ici hd t ht).trans (by rw [hθ0]; exact hCz0 j hjC)
  have hu_const : ∀ j : ZMod p, j ≠ 0 → j ∉ C → ∀ t ≥ 0, uPart p (θ t) j = uPart p θ_in j :=
    fun j hj0 hjC t ht ↦ by
      have hd : ∀ r ≥ 0, HasDerivAt (fun τ ↦ uPart p (θ τ) j) 0 r := fun r hr ↦ by
        refine (((EuclideanSpace.proj j).comp (uPart p)).hasFDerivAt.comp_hasDerivAt r
          (hθd r hr)).congr_deriv ?_
        simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj]
        rw [(stratumField_parts_eq hR0 hC0 (θ r)).2.1 j hj0, ite_eq_right hjC]
      exact (const_of_hasDerivAt_zero_Ici hd t ht).trans (by rw [hθ0])
  have hwd_mono : ∀ j : ZMod p, j ≠ 0 →
      MonotoneOn (fun t ↦ wPart p (θ t) 0 - wPart p (θ t) j) (Ici 0) := fun j hj ↦ by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous).sub
        ((EuclideanSpace.proj j).continuous.comp (wPart p).continuous)).comp hθc).continuousOn
      (fun t ht ↦ ((hw_d 0 t (interior_subset ht)).sub
        (hw_d j t (interior_subset ht))).hasDerivWithinAt) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [ite_eq_left rfl, ite_eq_right hj, sub_zero]
    have hx_nn := (hX_pos.trans (hkeep t ht0).1).le
    have hq0_le := softmaxProb_le_one (preact p (θ t) 0 0) (wPart p (θ t)) 0
    have hqj_nn := (softmaxProb_pos (preact p (θ t) 0 0) (wPart p (θ t)) j).le
    have hsum : 0 ≤ 1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 +
        softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j := by linarith
    have heq : -((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 - 1)) -
        -((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j) =
        ((p : ℝ) ^ 2)⁻¹ * preact p (θ t) 0 0 *
          (1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 +
            softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j) := by ring
    rw [heq]; positivity
  have hrel : ∀ t ≥ 0,
      ((R.card : ℝ) + 1) * uPart p (θ t) 0 - ((C.card : ℝ) + 1) * vPart p (θ t) 0 =
      ((R.card : ℝ) + 1) * uPart p θ_in 0 - ((C.card : ℝ) + 1) * vPart p θ_in 0 := by
    have hd : ∀ t ≥ 0, HasDerivAt (fun τ ↦ ((R.card : ℝ) + 1) * uPart p (θ τ) 0 -
        ((C.card : ℝ) + 1) * vPart p (θ τ) 0) 0 t := fun t ht ↦ by
      refine ((((hderivs t ht).1.const_mul _)).sub (((hderivs t ht).2.1.const_mul _))).congr_deriv
        ?_
      have hR1 : (R.card : ℝ) + 1 ≠ 0 := by positivity
      have hC1 : (C.card : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hR1, hC1]; ring
    exact fun t ht ↦ (const_of_hasDerivAt_zero_Ici hd t ht).trans (by rw [hθ0])
  exact ⟨θ, hθ0, hθc, hθd, hθu, fun t ht ↦ (hkeep t ht).1, fun t ht ↦ (hkeep t ht).2, hA_pos,
    hmean_eq, fun t ht ↦ (hderivs t ht).1, fun t ht ↦ (hderivs t ht).2.1,
    fun t ht ↦ (hderivs t ht).2.2, hrow_z, hv_const, hcol_z, hu_const, hw_d, hkink_d, hwd_mono,
    hrel⟩

end ConcatAndStratumFlow

section NoOffcrossAndFiniteCapture

variable {p : ℕ} [NeZero p]

/-- **No off-cross activation (`lem:app-no-offcross`)**: if all uncaptured cross gates are `≤ 0`,
all captured cross gates equal `0`, off-cross uncaptured pairs remain strictly negative, and
`0 < u(0) + v(0)`, then every off-cross gate `(i, j)` (`i ≠ 0, j ≠ 0`) is strictly negative. -/
theorem lem_app_no_offcross {R C : Finset (ZMod p)} {θ_in θ : ParamSpace p}
    (hx : 0 < preact p θ 0 0)
    (hrow_z : ∀ j ∈ R, preact p θ 0 j = 0)
    (hcol_z : ∀ j ∈ C, preact p θ j 0 = 0)
    (hrow_le : ∀ j : ZMod p, j ≠ 0 → j ∉ R → preact p θ 0 j ≤ 0)
    (hcol_le : ∀ j : ZMod p, j ≠ 0 → j ∉ C → preact p θ j 0 ≤ 0)
    (hv_const : ∀ j : ZMod p, j ≠ 0 → j ∉ R → vPart p θ j = vPart p θ_in j)
    (hu_const : ∀ j : ZMod p, j ≠ 0 → j ∉ C → uPart p θ j = uPart p θ_in j)
    (hoff_in : ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p θ_in i j < 0) :
    ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p θ i j < 0 := by
  intro i j hi hj
  by_cases hiC : i ∈ C <;> by_cases hjR : j ∈ R
  · have h1 := hcol_z i hiC; have h2 := hrow_z j hjR
    simp only [preact_def] at hx h1 h2 ⊢; linarith
  · have h1 := hcol_z i hiC; have h2 := hrow_le j hj hjR
    simp only [preact_def] at hx h1 h2 ⊢; linarith
  · have h1 := hcol_le i hi hiC; have h2 := hrow_z j hjR
    simp only [preact_def] at hx h1 h2 ⊢; linarith
  · rw [preact_def, hu_const i hi hiC, hv_const j hj hjR, ← preact_def]
    exact hoff_in i j hi hj

private lemma stratum_isDiffInclusionSolOn (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    (hR0 : (0 : ZMod p) ∉ R) (hC0 : (0 : ZMod p) ∉ C) {T : ℝ} (hT : 0 ≤ T)
    {θ : ℝ → ParamSpace p} (hθc : Continuous θ)
    (hθd : ∀ t ≥ 0, HasDerivAt θ (stratumField p γstar R C (θ t)) t)
    (hkeep_x : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hkeep_k : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hrow_z : ∀ j ∈ R, ∀ t ≥ 0, preact p (θ t) 0 j = 0)
    (hcol_z : ∀ j ∈ C, ∀ t ≥ 0, preact p (θ t) j 0 = 0)
    (hrow_le : ∀ t ∈ Icc 0 T, ∀ j : ZMod p, j ≠ 0 → j ∉ R → preact p (θ t) 0 j ≤ 0)
    (hcol_le : ∀ t ∈ Icc 0 T, ∀ j : ZMod p, j ≠ 0 → j ∉ C → preact p (θ t) j 0 ≤ 0)
    (hoff : ∀ t ∈ Icc 0 T, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p (θ t) i j < 0) :
    IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T θ := by
  have hL : ∀ R₀ ≥ 0, ∃ K : ℝ≥0,
      LipschitzOnWith K (stratumField p γstar R C) (closedBall 0 R₀) :=
    fun R₀ _ ↦ lipschitzOnWith_stratumField hγ R C R₀
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθc.continuousOn (s := Icc 0 T))
  obtain ⟨K, hK⟩ := hL (max R₀ 0) (le_max_right _ _)
  have hcF_Icc : ContinuousOn (fun t ↦ stratumField p γstar R C (θ t)) (Icc 0 T) := by
    intro t ht
    have ht_in : θ t ∈ closedBall (0 : ParamSpace p) (max R₀ 0) :=
      mem_closedBall_zero_iff.mpr ((hR₀ t ht).trans (le_max_left _ _))
    exact (hK.continuousOn.continuousWithinAt ht_in).comp
      (hθc.continuousAt.continuousWithinAt)
      fun s hs ↦ mem_closedBall_zero_iff.mpr ((hR₀ s hs).trans (le_max_left _ _))
  refine ⟨fun t ↦ stratumField p γstar R C (θ t), ?_, fun t ht ↦ ?_, ?_⟩
  · have hcFu : ContinuousOn (fun t ↦ stratumField p γstar R C (θ t)) (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact hcF_Icc
    exact hcFu.intervalIntegrable
  · have hfd : ∀ s ∈ uIcc 0 t, HasDerivAt θ (stratumField p γstar R C (θ s)) s :=
      fun s hs ↦ hθd s (uIcc_of_le ht.1 ▸ hs).1
    have hsub : uIcc 0 t ⊆ Icc 0 T := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc_right ht.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfd (hcF_Icc.mono hsub).intervalIntegrable]
    abel
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t htm ↦ ?_
    exact (lem_app_sliding hp5 hγ hX hR0 hC0 (hkeep_x t htm.1).le
      (fun j hj ↦ ((hkeep_k t htm.1) j hj).le)
      (fun j hj ↦ hrow_z j hj t htm.1) (fun j hj ↦ hcol_z j hj t htm.1)
      (hrow_le t htm) (hcol_le t htm) (hoff t htm)).2.2.2

private lemma stratum_hit_nonempty (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {R C : Finset (ZMod p)}
    (hR_le : R.card ≤ p - 1) (hC_le : C.card ≤ p - 1)
    (h_not_full : R.card + C.card ≠ 2 * (p - 1)) {θ_in : ParamSpace p} {θ : ℝ → ParamSpace p}
    (hθ0 : θ 0 = θ_in) (hθc : Continuous θ)
    (hkeep_x : ∀ t ≥ 0, X < preact p (θ t) 0 0)
    (hkeep_k : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t)))
    (hx_d : ∀ t ≥ 0, HasDerivAt (fun τ ↦ preact p (θ τ) 0 0)
      ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
        (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1))) t)
    (hv_const : ∀ j : ZMod p, j ≠ 0 → j ∉ R → ∀ t ≥ 0, vPart p (θ t) j = vPart p θ_in j)
    (hu_const : ∀ j : ZMod p, j ≠ 0 → j ∉ C → ∀ t ≥ 0, uPart p (θ t) j = uPart p θ_in j)
    (hw_d : ∀ (c : ZMod p) (t : ℝ), 0 ≤ t → HasDerivAt (fun τ ↦ wPart p (θ τ) c)
      (-((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
        (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) c - if c = 0 then 1 else 0))) t)
    (hrel : ∀ t ≥ 0, ((R.card : ℝ) + 1) * uPart p (θ t) 0 - ((C.card : ℝ) + 1) * vPart p (θ t) 0 =
      ((R.card : ℝ) + 1) * uPart p θ_in 0 - ((C.card : ℝ) + 1) * vPart p θ_in 0) :
    ({t : ℝ | 0 ≤ t ∧
      ((∃ j ∈ Finset.univ.erase (0 : ZMod p) \ R, 0 ≤ preact p (θ t) 0 j) ∨
       (∃ j ∈ Finset.univ.erase (0 : ZMod p) \ C, 0 ≤ preact p (θ t) j 0))}).Nonempty := by
  let U0 : Finset (ZMod p) := Finset.univ.erase 0
  have hU0_card : U0.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hX_pos : 0 < X := lt_of_le_of_lt (by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    exact div_nonneg (by linarith) (by positivity)) hX
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
  by_contra hS_empty
  have hno : ∀ t ≥ 0, (∀ j ∈ U0 \ R, preact p (θ t) 0 j < 0) ∧
      (∀ j ∈ U0 \ C, preact p (θ t) j 0 < 0) := fun t ht ↦
    ⟨fun j hj ↦ not_le.mp fun hle ↦ hS_empty ⟨t, ht, Or.inl ⟨j, hj, hle⟩⟩,
      fun j hj ↦ not_le.mp fun hle ↦ hS_empty ⟨t, ht, Or.inr ⟨j, hj, hle⟩⟩⟩
  have hMx : ∃ M_x : ℝ, ∀ t ≥ 0, preact p (θ t) 0 0 ≤ M_x := by
    have hRC_lt : R.card < p - 1 ∨ C.card < p - 1 := by omega
    rcases hRC_lt with hR_lt | hC_lt
    · obtain ⟨j₀, hj₀U, hj₀R⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (hR_lt.trans_eq hU0_card.symm)
      have hj₀0 : j₀ ≠ 0 := (Finset.mem_erase.mp hj₀U).1
      have hj₀_diff : j₀ ∈ U0 \ R := Finset.mem_sdiff.mpr ⟨hj₀U, hj₀R⟩
      let B_u : ℝ := -vPart p θ_in j₀
      let B_v : ℝ := (((R.card : ℝ) + 1) * B_u -
        (((R.card : ℝ) + 1) * uPart p θ_in 0 - ((C.card : ℝ) + 1) * vPart p θ_in 0)) /
        ((C.card : ℝ) + 1)
      refine ⟨B_u + B_v, fun t ht ↦ ?_⟩
      have hlt := (hno t ht).1 j₀ hj₀_diff
      rw [preact_def, hv_const j₀ hj₀0 hj₀R t ht] at hlt
      have hu_lt : uPart p (θ t) 0 < B_u := by dsimp only [B_u]; linarith
      have hv_lt : vPart p (θ t) 0 < B_v := by
        have hC1 : (0 : ℝ) < (C.card : ℝ) + 1 := by positivity
        have hR1 : (0 : ℝ) < (R.card : ℝ) + 1 := by positivity
        have hr := hrel t ht
        dsimp only [B_v]
        rw [lt_div_iff₀ hC1]
        linarith only [mul_lt_mul_of_pos_left hu_lt hR1, hr]
      rw [preact_def]; linarith
    · obtain ⟨j₀, hj₀U, hj₀C⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (hC_lt.trans_eq hU0_card.symm)
      have hj₀0 : j₀ ≠ 0 := (Finset.mem_erase.mp hj₀U).1
      have hj₀_diff : j₀ ∈ U0 \ C := Finset.mem_sdiff.mpr ⟨hj₀U, hj₀C⟩
      let B_v : ℝ := -uPart p θ_in j₀
      let B_u : ℝ := (((C.card : ℝ) + 1) * B_v +
        (((R.card : ℝ) + 1) * uPart p θ_in 0 - ((C.card : ℝ) + 1) * vPart p θ_in 0)) /
        ((R.card : ℝ) + 1)
      refine ⟨B_u + B_v, fun t ht ↦ ?_⟩
      have hlt := (hno t ht).2 j₀ hj₀_diff
      rw [preact_def, hu_const j₀ hj₀0 hj₀C t ht] at hlt
      have hv_lt : vPart p (θ t) 0 < B_v := by dsimp only [B_v]; linarith
      have hu_lt : uPart p (θ t) 0 < B_u := by
        have hC1 : (0 : ℝ) < (C.card : ℝ) + 1 := by positivity
        have hR1 : (0 : ℝ) < (R.card : ℝ) + 1 := by positivity
        have hr := hrel t ht
        dsimp only [B_u]
        rw [lt_div_iff₀ hR1]
        linarith only [mul_lt_mul_of_pos_left hv_lt hC1, hr]
      rw [preact_def]; linarith
  obtain ⟨M_x, hMx⟩ := hMx
  have hMx_pos : 0 < M_x := (hX_pos.trans (hkeep_x 0 le_rfl)).trans_le (hMx 0 le_rfl)
  let c_RC : ℝ := 1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1)
  have hcRC : 0 < c_RC := by positivity
  let K_w : ℝ := M_x / ((p : ℝ) * γstar * c_RC)
  have hKw_nn : 0 ≤ K_w := by positivity
  have hdiff_all : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 →
      (p : ℝ) * γstar ≤ wPart p (θ t) 0 - wPart p (θ t) j := fun t ht j hj ↦
    w_zero_sub_ge_of_kinkSlope_ge (fun i hi ↦ ((hkeep_k t ht) i hi).le) hj
  have hw0_ant : AntitoneOn (fun τ ↦ wPart p (θ τ) 0 - K_w * preact p (θ τ) 0 0) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      ((((EuclideanSpace.proj 0).continuous.comp (wPart p).continuous).comp hθc).sub
        (continuous_const.mul ((continuous_preact 0 0).comp hθc))).continuousOn
      (fun t ht ↦ ((hw_d 0 t (interior_subset ht)).sub
        ((hx_d t (interior_subset ht)).const_mul K_w)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [ite_eq_left rfl]
    have h1q : 1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 =
        ∑ j ∈ U0, softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j := by
      have hs := sum_softmaxProb (p := p) (preact p (θ t) 0 0) (wPart p (θ t))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))] at hs
      change _ + ∑ j ∈ U0, _ = 1 at hs
      linarith only [hs]
    have hgap1 : (p : ℝ) * γstar *
        (1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0) ≤
        slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) := by
      rw [h1q, Finset.mul_sum, slideGap_eq_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hq_nn := (softmaxProb_pos (preact p (θ t) 0 0) (wPart p (θ t)) j).le
      have hd := hdiff_all t ht0 j (Finset.mem_erase.mp hj).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hd hq_nn
    have hx_nn := (hX_pos.trans (hkeep_x t ht0)).le
    have hx_le := hMx t ht0
    have h1q_nn : 0 ≤ 1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 := by
      linarith only [softmaxProb_le_one (preact p (θ t) 0 0) (wPart p (θ t)) 0]
    have hpγ : 0 < (p : ℝ) * γstar := mul_pos hp_pos hγ
    have hterm1 : -((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 - 1)) =
        ((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0)) := by ring
    have hbound1 : ((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          (1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0)) ≤
        ((p : ℝ) ^ 2)⁻¹ * (M_x *
          (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar))) := by
      have h1 : 1 - softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 0 ≤
          slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar) := by
        rw [le_div_iff₀ hpγ, mul_comm]; exact hgap1
      gcongr
    have hterm2 : ((p : ℝ) ^ 2)⁻¹ * (M_x *
          (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar))) =
        K_w * ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) * c_RC) := by
      dsimp only [K_w]
      field_simp [hp_pos.ne', hγ.ne', hcRC.ne']
    have hcRC_eq : 1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1) = c_RC := rfl
    rw [hcRC_eq, hterm1]
    exact sub_nonpos.mpr (hbound1.trans_eq hterm2)
  have hw1_mono : MonotoneOn
      (fun τ ↦ wPart p (θ τ) 1 + K_w * preact p (θ τ) 0 0) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((((EuclideanSpace.proj 1).continuous.comp (wPart p).continuous).comp hθc).add
        (continuous_const.mul ((continuous_preact 0 0).comp hθc))).continuousOn
      (fun t ht ↦ ((hw_d 1 t (interior_subset ht)).add
        ((hx_d t (interior_subset ht)).const_mul K_w)).hasDerivWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    rw [ite_eq_right h1ne0, sub_zero]
    have h1U : (1 : ZMod p) ∈ U0 := Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩
    have hgap1 : (p : ℝ) * γstar *
        softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 ≤
        slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) := by
      rw [slideGap_eq_sum]
      have hle_sum : softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 *
          (wPart p (θ t) 0 - wPart p (θ t) 1) ≤
          ∑ j ∈ U0, softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j *
            (wPart p (θ t) 0 - wPart p (θ t) j) :=
        Finset.single_le_sum
          (f := fun j ↦ softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j *
            (wPart p (θ t) 0 - wPart p (θ t) j))
          (fun j hj ↦ mul_nonneg (softmaxProb_pos _ _ _).le
            ((mul_pos hp_pos hγ).le.trans (hdiff_all t ht0 j (Finset.mem_erase.mp hj).1)))
          h1U
      have hq1 := (softmaxProb_pos (preact p (θ t) 0 0) (wPart p (θ t)) 1).le
      have hd := hdiff_all t ht0 1 h1ne0
      calc (p : ℝ) * γstar * softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1
          = softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 * ((p : ℝ) * γstar) := by ring
        _ ≤ softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 *
              (wPart p (θ t) 0 - wPart p (θ t) 1) := mul_le_mul_of_nonneg_left hd hq1
        _ ≤ _ := hle_sum
    have hx_nn := (hX_pos.trans (hkeep_x t ht0)).le
    have hx_le := hMx t ht0
    have hq1_nn := (softmaxProb_pos (preact p (θ t) 0 0) (wPart p (θ t)) 1).le
    have hpγ : 0 < (p : ℝ) * γstar := mul_pos hp_pos hγ
    have hbound1 : ((p : ℝ) ^ 2)⁻¹ * (preact p (θ t) 0 0 *
          softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1) ≤
        ((p : ℝ) ^ 2)⁻¹ * (M_x *
          (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar))) := by
      have h1 : softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 ≤
          slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar) := by
        rw [le_div_iff₀ hpγ, mul_comm]; exact hgap1
      gcongr
    have hterm2 : ((p : ℝ) ^ 2)⁻¹ * (M_x *
          (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / ((p : ℝ) * γstar))) =
        K_w * ((slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) * c_RC) := by
      dsimp only [K_w]
      field_simp [hp_pos.ne', hγ.ne', hcRC.ne']
    have hcRC_eq : 1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1) = c_RC := rfl
    rw [hcRC_eq, neg_mul, neg_add_eq_sub, sub_nonneg]
    exact hbound1.trans_eq hterm2
  let M_diff : ℝ := (wPart p θ_in 0 - wPart p θ_in 1) + 2 * K_w * (M_x - preact p θ_in 0 0)
  have hdiff_ub : ∀ t ≥ 0, wPart p (θ t) 0 - wPart p (θ t) 1 ≤ M_diff := fun t ht ↦ by
    have h0 := hw0_ant le_rfl ht ht
    have h1 := hw1_mono le_rfl ht ht
    dsimp only at h0 h1
    rw [hθ0] at h0 h1
    have hK := mul_le_mul_of_nonneg_left (hMx t ht) hKw_nn
    dsimp only [M_diff]
    linarith only [h0, h1, hK]
  have hwc_le : ∀ t ≥ 0, ∀ c : ZMod p, wPart p (θ t) c ≤ wPart p (θ t) 0 := fun t ht c ↦ by
    by_cases hc : c = 0
    · subst hc; rfl
    · linarith only [hdiff_all t ht c hc, mul_pos hp_pos hγ]
  have hgap_lb : ∀ t ≥ 0,
      γstar * Real.exp (-M_x * M_diff) ≤ slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) :=
    fun t ht ↦ by
      have hx_nn := (hX_pos.trans (hkeep_x t ht)).le
      have hx_le := hMx t ht
      have hd1 := hdiff_ub t ht
      have hZ_le : ∑ c : ZMod p, Real.exp (preact p (θ t) 0 0 * wPart p (θ t) c) ≤
          (p : ℝ) * Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) := by
        calc ∑ c : ZMod p, Real.exp (preact p (θ t) 0 0 * wPart p (θ t) c)
            ≤ ∑ _ : ZMod p, Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) :=
              Finset.sum_le_sum fun c _ ↦ Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left (hwc_le t ht c) hx_nn)
          _ = (p : ℝ) * Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) := by
              rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hq1_lb : (p : ℝ)⁻¹ * Real.exp (-M_x * M_diff) ≤
          softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 := by
        rw [softmaxProb_def]
        have hZ_pos := sum_exp_pos (p := p) (preact p (θ t) 0 0) (wPart p (θ t))
        have hnum : Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) *
              Real.exp (-M_x * M_diff) ≤
            Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 1) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h01 : 0 ≤ wPart p (θ t) 0 - wPart p (θ t) 1 :=
            (mul_pos hp_pos hγ).le.trans (hdiff_all t ht 1 h1ne0)
          have hmul : preact p (θ t) 0 0 * (wPart p (θ t) 0 - wPart p (θ t) 1) ≤ M_x * M_diff :=
            mul_le_mul hx_le hd1 h01 hMx_pos.le
          linarith only [hmul]
        calc (p : ℝ)⁻¹ * Real.exp (-M_x * M_diff)
            = (Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0) * Real.exp (-M_x * M_diff)) /
                ((p : ℝ) * Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 0)) := by
              field_simp [hp_pos.ne', (Real.exp_pos _).ne']
          _ ≤ Real.exp (preact p (θ t) 0 0 * wPart p (θ t) 1) /
                ∑ c : ZMod p, Real.exp (preact p (θ t) 0 0 * wPart p (θ t) c) :=
              div_le_div₀ (by positivity) hnum hZ_pos hZ_le
      have h1U : (1 : ZMod p) ∈ U0 := Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ 1⟩
      rw [slideGap_eq_sum]
      have hsum_ge : softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 *
            (wPart p (θ t) 0 - wPart p (θ t) 1) ≤
          ∑ j ∈ U0, softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j *
            (wPart p (θ t) 0 - wPart p (θ t) j) :=
        Finset.single_le_sum
          (f := fun j ↦ softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) j *
            (wPart p (θ t) 0 - wPart p (θ t) j))
          (fun j hj ↦ mul_nonneg (softmaxProb_pos _ _ _).le
            ((mul_pos hp_pos hγ).le.trans (hdiff_all t ht j (Finset.mem_erase.mp hj).1)))
          h1U
      calc γstar * Real.exp (-M_x * M_diff)
          = ((p : ℝ)⁻¹ * Real.exp (-M_x * M_diff)) * ((p : ℝ) * γstar) := by
            field_simp [hp_pos.ne']
        _ ≤ softmaxProb p (preact p (θ t) 0 0) (wPart p (θ t)) 1 *
              (wPart p (θ t) 0 - wPart p (θ t) 1) :=
            mul_le_mul hq1_lb (hdiff_all t ht 1 h1ne0) (by positivity)
              (softmaxProb_pos _ _ _).le
        _ ≤ _ := hsum_ge
  let c_x : ℝ := (γstar * Real.exp (-M_x * M_diff) / (p : ℝ) ^ 2) * c_RC
  have hcx_pos : 0 < c_x := by positivity
  have hx_lin : MonotoneOn (fun τ ↦ preact p (θ τ) 0 0 - c_x * τ) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (((continuous_preact 0 0).comp hθc).sub
        (continuous_const.mul continuous_id)).continuousOn
      (fun t ht ↦ ((hx_d t (interior_subset ht)).sub
        (((hasDerivAt_id t).const_mul c_x).congr_deriv (mul_one c_x))).hasDerivWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t := interior_subset ht
    have hg := hgap_lb t ht0
    dsimp only [c_x, c_RC]
    have hle : (γstar * Real.exp (-M_x * M_diff) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1)) ≤
        (slideGap p (preact p (θ t) 0 0) (wPart p (θ t)) / (p : ℝ) ^ 2) *
          (1 / ((R.card : ℝ) + 1) + 1 / ((C.card : ℝ) + 1)) := by gcongr
    exact sub_nonneg.mpr hle
  let t_bad : ℝ := max 0 ((M_x - preact p θ_in 0 0 + 1) / c_x)
  have htb0 : 0 ≤ t_bad := le_max_left _ _
  have hmono := hx_lin le_rfl htb0 htb0
  dsimp only at hmono
  rw [hθ0, mul_zero, sub_zero] at hmono
  have hgt : M_x + 1 ≤ preact p θ_in 0 0 + c_x * t_bad := by
    have h1 : (M_x - preact p θ_in 0 0 + 1) / c_x ≤ t_bad := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hcx_pos.le
    rw [mul_div_cancel₀ _ hcx_pos.ne'] at h2
    linarith only [h2]
  linarith only [hMx t_bad htb0, hmono, hgt]

/-- **Finite Capture Theorem (`lem:app-finite-capture`)**: from any `IsStratumState`, finitely many
stratum transitions capture all `2 * (p - 1)` cross gates in finite time `T_cap ≥ 0`, producing a
global `IsClarkeTrajectory` that evolves on `[T_cap, ∞)` under the full-face `stratumField` with
positive kink slopes at every zero gate for all `t ≥ 0`. -/
theorem lem_app_finite_capture (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) :
    ∀ (n : ℕ) (R C : Finset (ZMod p)) (θ_in : ParamSpace p),
      IsStratumState p γstar X R C θ_in →
      2 * (p - 1) - (R.card + C.card) ≤ n →
      ∃ θ : ℝ → ParamSpace p, ∃ T_cap : ℝ, 0 ≤ T_cap ∧ θ 0 = θ_in ∧
        IsClarkeTrajectory p θ ∧
        (∀ t ≥ 0, X < preact p (θ t) 0 0) ∧
        (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0) ∧
        (∀ t ≥ 0, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p (θ t) i j < 0) ∧
        (∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t))) ∧
        (∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
          preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0) ∧
        (∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
          (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0)
            (θ (T_cap + s))) s) ∧
        (∀ t ≥ 0, meanWeight p (wPart p (θ t)) = meanWeight p (wPart p θ_in)) ∧
        (∀ j : ZMod p, j ≠ 0 →
          MonotoneOn (fun t ↦ wPart p (θ t) 0 - wPart p (θ t) j) (Ici 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R C θ_in h_state hn
    have h_st := (isStratumState_iff _ _ _ _ _).mp h_state
    obtain ⟨hR0, hC0, hx0, hRz0, hRneg0, hCz0, hCneg0, hoff0, hkink0⟩ := h_st
    let U0 : Finset (ZMod p) := Finset.univ.erase 0
    have hR_sub : R ⊆ U0 := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hR0 (h ▸ hj), Finset.mem_univ _⟩
    have hC_sub : C ⊆ U0 := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hC0 (h ▸ hj), Finset.mem_univ _⟩
    have hU0_card : U0.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have hR_le : R.card ≤ p - 1 := (Finset.card_le_card hR_sub).trans_eq hU0_card
    have hC_le : C.card ≤ p - 1 := (Finset.card_le_card hC_sub).trans_eq hU0_card
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
    have hX_pos : 0 < X := lt_of_le_of_lt (by
      have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      exact div_nonneg (by linarith) (by positivity)) hX
    have h1ne0 : (1 : ZMod p) ≠ 0 := by
      have : Fact (1 < p) := ⟨by omega⟩
      intro h; have hv := congrArg ZMod.val h; rw [ZMod.val_zero, ZMod.val_one] at hv; omega
    by_cases hfull : R.card + C.card = 2 * (p - 1)
    · have hR_eq : R = U0 := Finset.eq_of_subset_of_card_le hR_sub (by omega)
      have hC_eq : C = U0 := Finset.eq_of_subset_of_card_le hC_sub (by omega)
      subst hR_eq; subst hC_eq
      obtain ⟨θ, hθ0, hθc, hθd, _, hkeep_x, hkeep_k, _, hmean_eq, _, _, _, hrow_z, _, hcol_z, _,
        _, _, hwd_mono, _⟩ := stratum_flow_props hp5 hγ hX h_state
      have hoff_t : ∀ t ≥ 0, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p (θ t) i j < 0 :=
        fun t ht i j hi hj ↦ by
          have hri := hrow_z j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) t ht
          have hci := hcol_z i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) t ht
          have hx := hX_pos.trans (hkeep_x t ht)
          simp only [preact_def] at hx hri hci ⊢; linarith
      have hnonpos : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0 :=
        fun t ht a b hab ↦ by
          by_cases ha : a = 0
          · subst ha
            have hb : b ≠ 0 := fun h ↦ hab (Prod.ext rfl h)
            exact (hrow_z b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩) t ht).le
          · by_cases hb : b = 0
            · subst hb
              exact (hcol_z a (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩) t ht).le
            · exact (hoff_t t ht a b ha hb).le
      have hclarke : IsClarkeTrajectory p θ := by
        rw [isClarkeTrajectory_iff, isDiffInclusionSol_iff]
        have hR' : (0 : ZMod p) ∉ U0 := Finset.notMem_erase 0 _
        exact ⟨hθc.continuousOn, fun M hM ↦ stratum_isDiffInclusionSolOn hp5 hγ hX hR' hR' hM.le
          hθc hθd hkeep_x hkeep_k hrow_z hcol_z
          (fun _ _ j hj hjU ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hjU)
          (fun _ _ j hj hjU ↦ absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) hjU)
          (fun t htm ↦ hoff_t t htm.1)⟩
      exact ⟨θ, 0, le_rfl, hθ0, hclarke, hkeep_x, hnonpos, hoff_t, hkeep_k,
        fun t ht j hj ↦ ⟨hrow_z j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) t ht,
          hcol_z j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) t ht⟩,
        fun s hs ↦ by simpa only [zero_add] using hθd s hs, hmean_eq, hwd_mono⟩
    · obtain ⟨θ, hθ0, hθc, hθd, _, hkeep_x, hkeep_k, hA_pos, hmean_eq, _, _, hx_d,
        hrow_z, hv_const, hcol_z, hu_const, hw_d, _, hwd_mono, hrel⟩ :=
        stratum_flow_props hp5 hγ hX h_state
      let S_hit : Set ℝ := {t : ℝ | 0 ≤ t ∧
        ((∃ j ∈ U0 \ R, 0 ≤ preact p (θ t) 0 j) ∨
         (∃ j ∈ U0 \ C, 0 ≤ preact p (θ t) j 0))}
      have hS_ne : S_hit.Nonempty :=
        stratum_hit_nonempty hp5 hγ hX hR_le hC_le hfull hθ0 hθc hkeep_x hkeep_k hx_d
          hv_const hu_const hw_d hrel
      have hS_bdd : BddBelow S_hit := ⟨0, fun _ h ↦ h.1⟩
      have hS_closed : IsClosed S_hit := by
        have heq : S_hit = Ici 0 ∩
            ((⋃ j ∈ U0 \ R, {t | 0 ≤ preact p (θ t) 0 j}) ∪
             (⋃ j ∈ U0 \ C, {t | 0 ≤ preact p (θ t) j 0})) := by
          ext t
          simp only [S_hit, mem_inter_iff, mem_Ici, mem_union, mem_iUnion, exists_prop,
            mem_ofPred_eq]
        rw [heq]
        exact isClosed_Ici.inter ((isClosed_biUnion_finset fun j _ ↦
          isClosed_Ici.preimage ((continuous_preact 0 j).comp hθc)).union
          (isClosed_biUnion_finset fun j _ ↦
            isClosed_Ici.preimage ((continuous_preact j 0).comp hθc)))
      let T_hit : ℝ := sInf S_hit
      have hT_hit_mem : T_hit ∈ S_hit := hS_closed.csInf_mem hS_ne hS_bdd
      have hT_hit_pos : 0 < T_hit := lt_of_le_of_ne hT_hit_mem.1 fun h ↦ by
        have hm := hT_hit_mem.2
        rw [← h, hθ0] at hm
        rcases hm with ⟨j, hj, hge⟩ | ⟨j, hj, hge⟩
        · have hji := Finset.mem_sdiff.mp hj
          linarith only [hge, hRneg0 j (Finset.mem_erase.mp hji.1).1 hji.2]
        · have hji := Finset.mem_sdiff.mp hj
          linarith only [hge, hCneg0 j (Finset.mem_erase.mp hji.1).1 hji.2]
      have h_un_row_lt : ∀ t ∈ Ico 0 T_hit, ∀ j ∈ U0 \ R, preact p (θ t) 0 j < 0 :=
        fun t ht j hj ↦ not_le.mp fun hle ↦
          not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, Or.inl ⟨j, hj, hle⟩⟩)
      have h_un_col_lt : ∀ t ∈ Ico 0 T_hit, ∀ j ∈ U0 \ C, preact p (θ t) j 0 < 0 :=
        fun t ht j hj ↦ not_le.mp fun hle ↦
          not_le_of_gt ht.2 (csInf_le hS_bdd ⟨ht.1, Or.inr ⟨j, hj, hle⟩⟩)
      have h_un_row_le : ∀ t ∈ Icc 0 T_hit, ∀ j ∈ U0 \ R, preact p (θ t) 0 j ≤ 0 :=
        fun t ht j hj ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hev : ∀ᶠ s in 𝓝[<] T_hit, preact p (θ s) 0 j ≤ 0 :=
              Filter.Eventually.mono (Ico_mem_nhdsLT hT_hit_pos) fun s hs ↦
                (h_un_row_lt s hs j hj).le
            exact le_of_tendsto (((continuous_preact 0 j).comp hθc).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) hev
          · exact (h_un_row_lt t ⟨ht.1, hlt⟩ j hj).le
      have h_un_col_le : ∀ t ∈ Icc 0 T_hit, ∀ j ∈ U0 \ C, preact p (θ t) j 0 ≤ 0 :=
        fun t ht j hj ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · have hev : ∀ᶠ s in 𝓝[<] T_hit, preact p (θ s) j 0 ≤ 0 :=
              Filter.Eventually.mono (Ico_mem_nhdsLT hT_hit_pos) fun s hs ↦
                (h_un_col_lt s hs j hj).le
            exact le_of_tendsto (((continuous_preact j 0).comp hθc).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds) hev
          · exact (h_un_col_lt t ⟨ht.1, hlt⟩ j hj).le
      have hoff_Icc : ∀ t ∈ Icc 0 T_hit, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 →
          preact p (θ t) i j < 0 := fun t ht i j hi hj ↦
        lem_app_no_offcross (hX_pos.trans (hkeep_x t ht.1))
          (fun k hk ↦ hrow_z k hk t ht.1) (fun k hk ↦ hcol_z k hk t ht.1)
          (fun k hk hkR ↦ h_un_row_le t ht k (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, hkR⟩))
          (fun k hk hkC ↦ h_un_col_le t ht k (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, hkC⟩))
          (fun k hk hkR ↦ hv_const k hk hkR t ht.1)
          (fun k hk hkC ↦ hu_const k hk hkC t ht.1) hoff0 i j hi hj
      let R' : Finset (ZMod p) := R ∪ (U0 \ R).filter (fun j ↦ preact p (θ T_hit) 0 j = 0)
      let C' : Finset (ZMod p) := C ∪ (U0 \ C).filter (fun j ↦ preact p (θ T_hit) j 0 = 0)
      have hR0' : (0 : ZMod p) ∉ R' := by
        simp only [R', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, U0,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_self, not_false_eq_true, hR0]
      have hC0' : (0 : ZMod p) ∉ C' := by
        simp only [C', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, U0,
          Finset.mem_erase, ne_eq, not_true_eq_false, false_and, or_self, not_false_eq_true, hC0]
      have hR'_sub : R' ⊆ U0 := fun j hj ↦ by
        rcases Finset.mem_union.mp hj with h | h
        · exact hR_sub h
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      have hC'_sub : C' ⊆ U0 := fun j hj ↦ by
        rcases Finset.mem_union.mp hj with h | h
        · exact hC_sub h
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      have hR'_le : R'.card ≤ p - 1 := (Finset.card_le_card hR'_sub).trans_eq hU0_card
      have hC'_le : C'.card ≤ p - 1 := (Finset.card_le_card hC'_sub).trans_eq hU0_card
      have h_grow_card : R.card + C.card < R'.card + C'.card := by
        have hRs : R.card ≤ R'.card := Finset.card_le_card Finset.subset_union_left
        have hCs : C.card ≤ C'.card := Finset.card_le_card Finset.subset_union_left
        rcases hT_hit_mem.2 with ⟨j, hj, hge⟩ | ⟨j, hj, hge⟩
        · have hj_le := h_un_row_le T_hit ⟨hT_hit_pos.le, le_rfl⟩ j hj
          have hj_eq : preact p (θ T_hit) 0 j = 0 := le_antisymm hj_le hge
          have hjR' : j ∈ R' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hj_eq⟩)
          have hjR : j ∉ R := (Finset.mem_sdiff.mp hj).2
          have hltR : R.card < R'.card := Finset.card_lt_card
            ⟨Finset.subset_union_left, Finset.not_subset.mpr ⟨j, hjR', hjR⟩⟩
          omega
        · have hj_le := h_un_col_le T_hit ⟨hT_hit_pos.le, le_rfl⟩ j hj
          have hj_eq : preact p (θ T_hit) j 0 = 0 := le_antisymm hj_le hge
          have hjC' : j ∈ C' := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, hj_eq⟩)
          have hjC : j ∉ C := (Finset.mem_sdiff.mp hj).2
          have hltC : C.card < C'.card := Finset.card_lt_card
            ⟨Finset.subset_union_left, Finset.not_subset.mpr ⟨j, hjC', hjC⟩⟩
          omega
      have h_state' : IsStratumState p γstar X R' C' (θ T_hit) := by
        refine (isStratumState_iff _ _ _ _ _).mpr ⟨hR0', hC0', hkeep_x T_hit hT_hit_pos.le,
          fun j hj ↦ ?_, fun j hj0 hjR' ↦ ?_, fun j hj ↦ ?_, fun j hj0 hjC' ↦ ?_,
          hoff_Icc T_hit ⟨hT_hit_pos.le, le_rfl⟩, hkeep_k T_hit hT_hit_pos.le⟩
        · rcases Finset.mem_union.mp hj with h | h
          · exact hrow_z j h T_hit hT_hit_pos.le
          · exact (Finset.mem_filter.mp h).2
        · have hjU : j ∈ U0 \ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩,
              fun hR ↦ hjR' (Finset.mem_union_left _ hR)⟩
          have hle := h_un_row_le T_hit ⟨hT_hit_pos.le, le_rfl⟩ j hjU
          have hne : preact p (θ T_hit) 0 j ≠ 0 := fun h0 ↦
            hjR' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjU, h0⟩))
          exact lt_of_le_of_ne hle hne
        · rcases Finset.mem_union.mp hj with h | h
          · exact hcol_z j h T_hit hT_hit_pos.le
          · exact (Finset.mem_filter.mp h).2
        · have hjU : j ∈ U0 \ C := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩,
              fun hC ↦ hjC' (Finset.mem_union_left _ hC)⟩
          have hle := h_un_col_le T_hit ⟨hT_hit_pos.le, le_rfl⟩ j hjU
          have hne : preact p (θ T_hit) j 0 ≠ 0 := fun h0 ↦
            hjC' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjU, h0⟩))
          exact lt_of_le_of_ne hle hne
      let m' : ℕ := 2 * (p - 1) - (R'.card + C'.card)
      obtain ⟨θ₂, T_cap₂, hT_cap₂, hθ₂0, hθ₂_cl, hθ₂_x, hθ₂_nonpos, hθ₂_off, hθ₂_k,
        hθ₂_full, hθ₂_deriv, hθ₂_mean, hθ₂_mono⟩ :=
        ih m' (by omega) R' C' (θ T_hit) h_state' le_rfl
      have hsol1 : IsDiffInclusionSolOn (clarkeGradSubdiff (lossFun p)) T_hit θ :=
        stratum_isDiffInclusionSolOn hp5 hγ hX hR0 hC0 hT_hit_pos.le hθc hθd hkeep_x hkeep_k
          hrow_z hcol_z
          (fun t ht j hj hjR ↦ h_un_row_le t ht j (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hjR⟩))
          (fun t ht j hj hjC ↦ h_un_col_le t ht j (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, hjC⟩))
          hoff_Icc
      let θ_all : ℝ → ParamSpace p := fun t ↦ if t ≤ T_hit then θ t else θ₂ (t - T_hit)
      let T_cap : ℝ := T_hit + T_cap₂ + 1
      have hcl_all : IsClarkeTrajectory p θ_all :=
        isClarkeTrajectory_concat hT_hit_pos.le hsol1 hθ₂_cl hθ₂0
      have hx_all : ∀ t ≥ 0, X < preact p (θ_all t) 0 0 := fun t ht ↦ by
        dsimp only [θ_all]
        split_ifs with h
        · exact hkeep_x t ht
        · exact hθ₂_x (t - T_hit) (sub_nonneg.mpr (le_of_not_ge h))
      have hnonpos_all : ∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) →
          preact p (θ_all t) a b ≤ 0 := fun t ht a b hab ↦ by
        dsimp only [θ_all]
        split_ifs with h
        · by_cases ha : a = 0
          · subst ha
            have hb : b ≠ 0 := fun h0 ↦ hab (Prod.ext rfl h0)
            by_cases hbR : b ∈ R
            · exact (hrow_z b hbR t ht).le
            · exact h_un_row_le t ⟨ht, h⟩ b (Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hb, Finset.mem_univ _⟩, hbR⟩)
          · by_cases hb : b = 0
            · subst hb
              by_cases haC : a ∈ C
              · exact (hcol_z a haC t ht).le
              · exact h_un_col_le t ⟨ht, h⟩ a (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, haC⟩)
            · exact (hoff_Icc t ⟨ht, h⟩ a b ha hb).le
        · exact hθ₂_nonpos (t - T_hit) (sub_nonneg.mpr (le_of_not_ge h)) a b hab
      have hoff_all : ∀ t ≥ 0, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 →
          preact p (θ_all t) i j < 0 := fun t ht i j hi hj ↦ by
        dsimp only [θ_all]
        split_ifs with h
        · exact hoff_Icc t ⟨ht, h⟩ i j hi hj
        · exact hθ₂_off (t - T_hit) (sub_nonneg.mpr (le_of_not_ge h)) i j hi hj
      have hk_all : ∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 →
          γstar < kinkSlope p j (wPart p (θ_all t)) := fun t ht j hj ↦ by
        dsimp only [θ_all]
        split_ifs with h
        · exact hkeep_k t ht j hj
        · exact hθ₂_k (t - T_hit) (sub_nonneg.mpr (le_of_not_ge h)) j hj
      have hfull_all : ∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
          preact p (θ_all t) 0 j = 0 ∧ preact p (θ_all t) j 0 = 0 := fun t ht j hj ↦ by
        have ht_gt : T_hit < t := by dsimp only [T_cap] at ht; linarith
        dsimp only [θ_all]
        rw [ite_eq_right (not_le_of_gt ht_gt)]
        exact hθ₂_full (t - T_hit) (by dsimp only [T_cap] at ht; linarith) j hj
      have hderiv_all : ∀ s ≥ 0, HasDerivAt (fun r ↦ θ_all (T_cap + r))
          (stratumField p γstar U0 U0 (θ_all (T_cap + s))) s := fun s hs ↦ by
        have hcomp : HasDerivAt (fun r ↦ θ₂ (T_cap₂ + (1 + r)))
            (stratumField p γstar U0 U0 (θ₂ (T_cap₂ + (1 + s)))) s := by
          have hd1 := hθ₂_deriv (1 + s) (by linarith)
          have hd2 : HasDerivAt (fun r : ℝ ↦ 1 + r) 1 s := (hasDerivAt_id s).const_add 1
          exact (hd1.scomp s hd2).congr_deriv (one_smul ℝ _)
        have heq : (fun r ↦ θ_all (T_cap + r)) =ᶠ[𝓝 s] fun r ↦ θ₂ (T_cap₂ + (1 + r)) := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioi (by linarith : (-1 : ℝ) < s)] with r hr
          have hgt : T_hit < T_cap + r := by
            dsimp only [T_cap]; linarith [Set.mem_Ioi.mp hr]
          dsimp only [θ_all]
          rw [ite_eq_right (not_le_of_gt hgt)]
          congr 1; dsimp only [T_cap]; ring
        have hval : θ_all (T_cap + s) = θ₂ (T_cap₂ + (1 + s)) := by
          have hgt : T_hit < T_cap + s := by dsimp only [T_cap]; linarith
          dsimp only [θ_all]
          rw [ite_eq_right (not_le_of_gt hgt)]
          congr 1; dsimp only [T_cap]; ring
        rw [hval]
        exact hcomp.congr_of_eventuallyEq heq
      have hmean_all : ∀ t ≥ 0, meanWeight p (wPart p (θ_all t)) = meanWeight p (wPart p θ_in) :=
        fun t ht ↦ by
          dsimp only [θ_all]
          split_ifs with h
          · exact hmean_eq t ht
          · calc meanWeight p (wPart p (θ₂ (t - T_hit)))
                = meanWeight p (wPart p (θ T_hit)) :=
                  hθ₂_mean (t - T_hit) (sub_nonneg.mpr (le_of_not_ge h))
              _ = meanWeight p (wPart p θ_in) := hmean_eq T_hit hT_hit_pos.le
      have hmono_all : ∀ j : ZMod p, j ≠ 0 →
          MonotoneOn (fun t ↦ wPart p (θ_all t) 0 - wPart p (θ_all t) j) (Ici 0) :=
        fun j hj t₁ ht₁ t₂ ht₂ h12 ↦ by
          have hT_eq : wPart p (θ_all T_hit) 0 - wPart p (θ_all T_hit) j =
              wPart p (θ₂ 0) 0 - wPart p (θ₂ 0) j := by
            dsimp only [θ_all]; rw [ite_eq_left le_rfl, hθ₂0]
          by_cases h1 : t₁ ≤ T_hit
          · by_cases h2 : t₂ ≤ T_hit
            · dsimp only [θ_all]
              rw [ite_eq_left h1, ite_eq_left h2]
              exact hwd_mono j hj ht₁ ht₂ h12
            · have h2' : T_hit < t₂ := lt_of_not_ge h2
              have s1 : wPart p (θ_all t₁) 0 - wPart p (θ_all t₁) j ≤
                  wPart p (θ_all T_hit) 0 - wPart p (θ_all T_hit) j := by
                dsimp only [θ_all]
                rw [ite_eq_left h1, ite_eq_left le_rfl]
                exact hwd_mono j hj ht₁ hT_hit_pos.le h1
              have s2 : wPart p (θ₂ 0) 0 - wPart p (θ₂ 0) j ≤
                  wPart p (θ_all t₂) 0 - wPart p (θ_all t₂) j := by
                dsimp only [θ_all]
                rw [ite_eq_right h2]
                exact hθ₂_mono j hj le_rfl (sub_nonneg.mpr h2'.le) (sub_nonneg.mpr h2'.le)
              linarith [hT_eq]
          · have h1' : T_hit < t₁ := lt_of_not_ge h1
            have h2 : ¬ t₂ ≤ T_hit := not_le_of_gt (h1'.trans_le h12)
            dsimp only [θ_all]
            rw [ite_eq_right h1, ite_eq_right h2]
            exact hθ₂_mono j hj (sub_nonneg.mpr h1'.le) (sub_nonneg.mpr (h1'.le.trans h12))
              (sub_le_sub_right h12 T_hit)
      exact ⟨θ_all, T_cap, by positivity,
        by dsimp only [θ_all]; rw [ite_eq_left hT_hit_pos.le, hθ0],
        hcl_all, hx_all, hnonpos_all, hoff_all, hk_all, hfull_all, hderiv_all, hmean_all, hmono_all⟩

/-- From any `θ₀ ∈ slideRegion p γstar X`, there exists a global Clarke trajectory capturing all
`2 * (p - 1)` cross gates in finite time `T_cap ≥ 0`. -/
theorem exists_persistentSlideTrajectory (hp5 : 5 ≤ p) {γstar X : ℝ} (hγ : 0 < γstar)
    (hX : ((p : ℝ) - 1) / (Real.exp 1 * γstar) < X) {θ₀ : ParamSpace p}
    (hθ₀ : θ₀ ∈ slideRegion p γstar X) :
    ∃ θ : ℝ → ParamSpace p, ∃ T_cap : ℝ, 0 ≤ T_cap ∧ θ 0 = θ₀ ∧
      IsClarkeTrajectory p θ ∧
      (∀ t ≥ 0, X < preact p (θ t) 0 0) ∧
      (∀ t ≥ 0, ∀ a b : ZMod p, (a, b) ≠ (0, 0) → preact p (θ t) a b ≤ 0) ∧
      (∀ t ≥ 0, ∀ i j : ZMod p, i ≠ 0 → j ≠ 0 → preact p (θ t) i j < 0) ∧
      (∀ t ≥ 0, ∀ j : ZMod p, j ≠ 0 → γstar < kinkSlope p j (wPart p (θ t))) ∧
      (∀ t ≥ T_cap, ∀ j : ZMod p, j ≠ 0 →
        preact p (θ t) 0 j = 0 ∧ preact p (θ t) j 0 = 0) ∧
      (∀ s ≥ 0, HasDerivAt (fun r ↦ θ (T_cap + r))
        (stratumField p γstar (Finset.univ.erase 0) (Finset.univ.erase 0)
          (θ (T_cap + s))) s) ∧
      (∀ t ≥ 0, meanWeight p (wPart p (θ t)) = meanWeight p (wPart p θ₀)) ∧
      (∀ j : ZMod p, j ≠ 0 →
        MonotoneOn (fun t ↦ wPart p (θ t) 0 - wPart p (θ t) j) (Ici 0)) :=
  lem_app_finite_capture hp5 hγ hX (2 * (p - 1)) ∅ ∅ θ₀
    (isStratumState_empty_of_mem_slideRegion hθ₀) (by simp)

end NoOffcrossAndFiniteCapture

end

end Papers.arxiv_2608_04451
