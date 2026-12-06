module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16191.GreensKernel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.GroupTheory.Perm.Sign
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within

/-!
# Leibniz Differentiation and Riesz-Subspace Regularity for Green's Kernels

Formalizes higher-order moving-boundary Leibniz differentiation, derivative norm bounds
((4)--(6)), and the $C^{2r+2}([0, 1])$ Riesz-subspace regularity
bootstrap for Fredholm integral operators with Green's kernels.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction Interval ENNReal

namespace Papers.arxiv_2602_16191

/-! ### Section 5: Moving-boundary Leibniz differentiation and derivative bounds -/

private theorem intervalIntegrable_lower {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    {s : ℝ} (hs : s ∈ unitIcc) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    IntervalIntegrable (fun t ↦ F (s, t)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦
    ⟨(uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2, hs.2⟩).intervalIntegrable

private theorem exists_bound_omegaLower {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G omegaLower) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ omegaLower, |G p| ≤ M :=
  ⟨max 0 (sSup ((fun p ↦ |G p|) '' omegaLower)), le_max_left 0 _, fun p hp ↦
    (le_csSup (isCompact_omegaLower.image_of_continuousOn hG.abs).bddAbove ⟨p, hp, rfl⟩).trans
      (le_max_right 0 _)⟩

private theorem mvt_lower {F F₁ : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    (hderiv : ∀ t, 0 ≤ t → ∀ u ∈ Ioo t 1, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {s s₀ t : ℝ} (hs : s ∈ Ioo 0 1) (hs₀ : s₀ ∈ Ioo 0 1) (ht : t ∈ Ioc 0 (min s s₀))
    (hne : s ≠ s₀) :
    ∃ u, (u, t) ∈ omegaLower ∧ |u - s₀| < |s - s₀| ∧
      F (s, t) - F (s₀, t) = F₁ (u, t) * (s - s₀) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (v, t)) (fun v ↦ F₁ (v, t))
      hlt (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hv.1), hv.2.trans hs₀.2.le⟩)
      (fun u hu ↦ hderiv t ht.1.le u
        ⟨ht.2.trans_lt ((min_le_left s s₀).trans_lt hu.1), hu.2.trans hs₀.2⟩)
    refine ⟨u, ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hu.1.le), hu.2.le.trans hs₀.2.le⟩,
      ?_, by rw [hu_eq]; field_simp; ring⟩
    rw [abs_sub_comm u s₀, abs_of_pos (sub_pos.mpr hu.2), abs_sub_comm s s₀,
      abs_of_pos (sub_pos.mpr hlt)]; linarith [hu.1]
  · obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (v, t)) (fun v ↦ F₁ (v, t))
      hlt (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        ⟨ht.1.le, ht.2.trans ((min_le_right s s₀).trans hv.1), hv.2.trans hs.2.le⟩)
      (fun u hu ↦ hderiv t ht.1.le u
        ⟨ht.2.trans_lt ((min_le_right s s₀).trans_lt hu.1), hu.2.trans hs.2⟩)
    refine ⟨u, ⟨ht.1.le, ht.2.trans ((min_le_right s s₀).trans hu.1.le), hu.2.le.trans hs.2.le⟩,
      ?_, by rw [hu_eq]; field_simp⟩
    rw [abs_of_pos (sub_pos.mpr hu.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hu.2]

private theorem tail_integral_sub_le {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    {s s₀ c η : ℝ} (hs : s ∈ unitIcc) (hs₀ : s₀ ∈ unitIcc)
    (hle : s ≤ s₀ → ∀ t ∈ Ioc s s₀, |F (s₀, t) - c| ≤ η)
    (hge : s₀ ≤ s → ∀ t ∈ Ioc s₀ s, |F (s, t) - c| ≤ η) :
    |(∫ t in min s s₀..s, F (s, t)) - (∫ t in min s s₀..s₀, F (s₀, t)) - (s - s₀) * c| ≤
      η * |s - s₀| := by
  rcases le_total s s₀ with hss₀ | hs₀s
  · rw [min_eq_left hss₀, intervalIntegral.integral_same, zero_sub,
      show -(∫ t in s..s₀, F (s₀, t)) - (s - s₀) * c = ∫ t in s..s₀, (c - F (s₀, t)) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegrable_lower hF hs₀ ⟨hs.1, hss₀⟩ ⟨hs₀.1, le_rfl⟩),
          intervalIntegral.integral_const, smul_eq_mul]; ring, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht ↦ ?_).trans
      (by rw [abs_sub_comm])
    rw [uIoc_of_le hss₀] at ht; rw [Real.norm_eq_abs, abs_sub_comm]; exact hle hss₀ t ht
  · rw [min_eq_right hs₀s, intervalIntegral.integral_same, sub_zero,
      show (∫ t in s₀..s, F (s, t)) - (s - s₀) * c = ∫ t in s₀..s, (F (s, t) - c) by
        rw [intervalIntegral.integral_sub
          (intervalIntegrable_lower hF hs ⟨hs₀.1, hs₀s⟩ ⟨hs.1, le_rfl⟩)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul],
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht ↦ ?_).trans
      le_rfl
    rw [uIoc_of_le hs₀s] at ht; rw [Real.norm_eq_abs]; exact hge hs₀s t ht

private theorem continuousOn_integral_lower {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower) :
    ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, F (s, t)) unitIcc := by
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  obtain ⟨M, hM, hF_bd⟩ := exists_bound_omegaLower hF
  let ε' : ℝ := ε / 3; have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaLower.uniformContinuousOn_of_continuous hF) ε' hε'
  refine ⟨min δ₁ (ε' / (M + 1)), lt_min hδ₁ (div_pos hε' (by positivity)), fun s hs hdist ↦ ?_⟩
  let m : ℝ := min s s₀; have hm0 : 0 ≤ m := le_min hs.1 hs₀.1
  have hs_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower hF hs ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
    (intervalIntegrable_lower hF hs ⟨hm0, min_le_left s s₀⟩ ⟨hs.1, le_rfl⟩)).symm
  have hs₀_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower hF hs₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)
    (intervalIntegrable_lower hF hs₀ ⟨hm0, min_le_right s s₀⟩ ⟨hs₀.1, le_rfl⟩)).symm
  have h1 : |∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t))| ≤ ε' := by
    have hbd : ∀ t ∈ uIoc 0 m, |F (s, t) - F (s₀, t)| ≤ ε' := fun t ht ↦ by
      rw [uIoc_of_le hm0] at ht
      have hd : dist (s, t) (s₀, t) < δ₁ := by
        rw [Prod.dist_eq, dist_self]; exact max_lt (hdist.trans_le (min_le_left _ _)) hδ₁
      exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨ht.1.le, ht.2.trans (min_le_left _ _), hs.2⟩
        (s₀, t) ⟨ht.1.le, ht.2.trans (min_le_right _ _), hs₀.2⟩ hd).le
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans <| by
      rw [sub_zero, abs_of_nonneg hm0]; nlinarith [(min_le_left s s₀).trans hs.2]
  have hM_le : M * |s - s₀| ≤ ε' := by
    have hle : |s - s₀| ≤ ε' / (M + 1) :=
      (Real.dist_eq s s₀ ▸ hdist).le.trans (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left hle hM).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have h2 : |(∫ t in m..s, F (s, t)) - (∫ t in m..s₀, F (s₀, t))| ≤ ε' := by
    have ht := tail_integral_sub_le hF (c := 0) (η := M) hs hs₀
      (fun _ t ht ↦ by simpa using hF_bd (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀.2⟩)
      (fun _ t ht ↦ by simpa using hF_bd (s, t) ⟨hs₀.1.trans ht.1.le, ht.2, hs.2⟩)
    simp only [mul_zero, sub_zero] at ht; exact ht.trans hM_le
  rw [Real.dist_eq, hs_sp, hs₀_sp, show (∫ t in (0 : ℝ)..m, F (s, t)) + (∫ t in m..s, F (s, t)) -
      ((∫ t in (0 : ℝ)..m, F (s₀, t)) + ∫ t in m..s₀, F (s₀, t)) =
      (∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t))) +
        ((∫ t in m..s, F (s, t)) - ∫ t in m..s₀, F (s₀, t)) by
      rw [intervalIntegral.integral_sub
        (intervalIntegrable_lower hF hs ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
        (intervalIntegrable_lower hF hs₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)]; ring]
  exact (abs_add_le _ _).trans_lt (by linarith [h1, h2, show ε' = ε / 3 from rfl])

private theorem continuousOn_integral_upper {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaUpper) :
    ContinuousOn (fun s ↦ ∫ t in s..1, F (s, t)) unitIcc := by
  let F' : ℝ × ℝ → ℝ := fun p ↦ F (1 - p.1, 1 - p.2)
  have hF' : ContinuousOn F' omegaLower :=
    hF.comp ((continuous_const.sub continuous_fst).prodMk
      (continuous_const.sub continuous_snd)).continuousOn fun p hp ↦
      ⟨sub_nonneg.mpr hp.2.2, sub_le_sub_left hp.2.1 1, sub_le_self 1 hp.1⟩
  refine ((continuousOn_integral_lower hF').comp (continuous_const.sub continuous_id).continuousOn
    fun _ (hs : _ ∈ unitIcc) ↦ ⟨sub_nonneg.mpr hs.2, sub_le_self 1 hs.1⟩).congr fun s _ ↦ ?_
  simpa [F', sub_sub_cancel] using
    intervalIntegral.integral_comp_sub_left (fun t ↦ F (s, 1 - t)) (1 : ℝ) (a := s) (b := 1)

private theorem hasDerivAt_integral_lower {F F₁ : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaLower) (hF₁ : ContinuousOn F₁ omegaLower)
    (hderiv : ∀ t, 0 ≤ t → ∀ u ∈ Ioo t 1, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, F (s, t))
      (F (s₀, s₀) + ∫ t in (0 : ℝ)..s₀, F₁ (s₀, t)) s₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨M, hM, hF₁_bd⟩ := exists_bound_omegaLower hF₁
  let ε' : ℝ := ε / 4; have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaLower.uniformContinuousOn_of_continuous hF) ε' hε'
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaLower.uniformContinuousOn_of_continuous hF₁) ε' hε'
  let δ : ℝ := min (min δ₁ δ₂) (min (min s₀ (1 - s₀)) (ε' / (M + 1)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂)
    (lt_min (lt_min hs₀.1 (sub_pos.mpr hs₀.2)) (div_pos hε' (by positivity)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {s} hs_dist ↦ ?_⟩
  have hs_oo : s ∈ Ioo 0 1 := by
    have h1 := abs_lt.mp <|
      (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨by linarith [min_le_left s₀ (1 - s₀)], by linarith [min_le_right s₀ (1 - s₀)]⟩
  have hs : s ∈ unitIcc := Ioo_subset_Icc_self hs_oo
  have hs₀_icc : s₀ ∈ unitIcc := Ioo_subset_Icc_self hs₀
  let m : ℝ := min s s₀; have hm0 : 0 < m := lt_min hs_oo.1 hs₀.1
  have hms : m ∈ Icc 0 s := ⟨hm0.le, min_le_left s s₀⟩
  have hms₀ : m ∈ Icc 0 s₀ := ⟨hm0.le, min_le_right s s₀⟩
  have hs_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower hF hs ⟨le_rfl, hs.1⟩ hms)
    (intervalIntegrable_lower hF hs hms ⟨hs.1, le_rfl⟩)).symm
  have hs₀_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀)
    (intervalIntegrable_lower hF hs₀_icc hms₀ ⟨hs₀_icc.1, le_rfl⟩)).symm
  have h1_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower hF₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀)
    (intervalIntegrable_lower hF₁ hs₀_icc hms₀ ⟨hs₀_icc.1, le_rfl⟩)).symm
  have hsub1 : (∫ t in (0 : ℝ)..m, F (s, t)) - (∫ t in (0 : ℝ)..m, F (s₀, t)) -
      (s - s₀) * ∫ t in (0 : ℝ)..m, F₁ (s₀, t) =
      ∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t)) := by
    rw [← intervalIntegral.integral_const_mul (s - s₀) _,
      ← intervalIntegral.integral_sub (intervalIntegrable_lower hF hs ⟨le_rfl, hs.1⟩ hms)
        (intervalIntegrable_lower hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀),
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_lower hF hs ⟨le_rfl, hs.1⟩ hms).sub
          (intervalIntegrable_lower hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀))
        ((intervalIntegrable_lower hF₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀).const_mul (s - s₀))]
  have hle1 : |s - s₀| < δ₁ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : |s - s₀| < δ₂ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hp1 : |∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t))| ≤
      ε' * ‖s - s₀‖ := by
    have hbd : ∀ t ∈ uIoc 0 m,
        |F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t)| ≤ ε' * ‖s - s₀‖ := fun t ht ↦ by
      rw [uIoc_of_le hm0.le] at ht; rcases eq_or_ne s s₀ with rfl | hne; · simp
      obtain ⟨u, hu_mem, hu_dist, hu_eq⟩ := mvt_lower hF hderiv hs_oo hs₀ ht hne
      have hd : dist (u, t) (s₀, t) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact hu_dist.trans hle2
      have hdiff_bd : |F₁ (u, t) - F₁ (s₀, t)| ≤ ε' :=
        (Real.dist_eq _ _ ▸ hδ₂_uc (u, t) hu_mem (s₀, t)
          ⟨ht.1.le, ht.2.trans hms₀.2, hs₀_icc.2⟩ hd).le
      rw [show F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t) =
          (F₁ (u, t) - F₁ (s₀, t)) * (s - s₀) by rw [hu_eq]; ring, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hdiff_bd (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans <| by
      rw [sub_zero, abs_of_nonneg hm0.le]
      exact (mul_le_mul_of_nonneg_left (hms.2.trans hs.2) (by positivity)).trans_eq (mul_one _)
  have hp2 : |(∫ t in m..s, F (s, t)) - (∫ t in m..s₀, F (s₀, t)) - (s - s₀) * F (s₀, s₀)| ≤
      ε' * ‖s - s₀‖ := by
    rw [Real.norm_eq_abs]
    refine tail_integral_sub_le hF hs hs₀_icc (fun _ t ht ↦ ?_) (fun _ t ht ↦ ?_)
    · have hd : dist (s₀, t) (s₀, s₀) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(abs_lt.mp hle1).1, ht.1], by linarith [ht.2, hδ₁]⟩
      exact (Real.dist_eq _ _ ▸ hδ₁_uc (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀_icc.2⟩
        (s₀, s₀) ⟨hs₀_icc.1, le_rfl, hs₀_icc.2⟩ hd).le
    · have hd : dist (s, t) (s₀, s₀) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt hle1
          (abs_lt.mpr ⟨by linarith [ht.1, hδ₁], by linarith [(abs_lt.mp hle1).2, ht.2]⟩)
      exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨hs₀_icc.1.trans ht.1.le, ht.2, hs.2⟩
        (s₀, s₀) ⟨hs₀_icc.1, le_rfl, hs₀_icc.2⟩ hd).le
  have hp3 : |(-((s - s₀) * ∫ t in m..s₀, F₁ (s₀, t)))| ≤ ε' * ‖s - s₀‖ := by
    rw [abs_neg, abs_mul, Real.norm_eq_abs, mul_comm ε']
    have hint_bd : |∫ t in m..s₀, F₁ (s₀, t)| ≤ M * |s₀ - m| := by
      rw [← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le (min_le_right s s₀)] at ht
        exact hF₁_bd (s₀, t) ⟨hm0.le.trans ht.1.le, ht.2, hs₀_icc.2⟩
    have hm_le : |s₀ - m| ≤ |s - s₀| := by
      rcases le_total s s₀ with hle | hle <;> simp [m, hle, abs_sub_comm]
    have hM_le : M * |s - s₀| ≤ ε' := by
      have h1 : |s - s₀| ≤ ε' / (M + 1) :=
        (Real.dist_eq s s₀ ▸ hs_dist).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left h1 hM).trans
        (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
    exact mul_le_mul_of_nonneg_left ((hint_bd.trans (mul_le_mul_of_nonneg_left hm_le hM)).trans
      hM_le) (abs_nonneg _)
  rw [Real.norm_eq_abs, hs_sp, hs₀_sp, h1_sp]; simp only [smul_eq_mul]
  rw [show (∫ t in (0 : ℝ)..m, F (s, t)) + (∫ t in m..s, F (s, t)) -
      ((∫ t in (0 : ℝ)..m, F (s₀, t)) + ∫ t in m..s₀, F (s₀, t)) -
      (s - s₀) * (F (s₀, s₀) + ((∫ t in (0 : ℝ)..m, F₁ (s₀, t)) + ∫ t in m..s₀, F₁ (s₀, t))) =
      ((∫ t in (0 : ℝ)..m, F (s, t)) - (∫ t in (0 : ℝ)..m, F (s₀, t)) -
        (s - s₀) * ∫ t in (0 : ℝ)..m, F₁ (s₀, t)) +
      ((∫ t in m..s, F (s, t)) - (∫ t in m..s₀, F (s₀, t)) - (s - s₀) * F (s₀, s₀)) +
      (-((s - s₀) * ∫ t in m..s₀, F₁ (s₀, t))) by ring, hsub1]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3)
  refine htri.trans ?_
  rw [show ε' = ε / 4 from rfl]
  nlinarith [norm_nonneg (s - s₀)]

private theorem hasDerivAt_integral_upper {F F₁ : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaUpper) (hF₁ : ContinuousOn F₁ omegaUpper)
    (hderiv : ∀ t, t ≤ 1 → ∀ u ∈ Ioo 0 t, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ ∫ t in s..1, F (s, t))
      (-F (s₀, s₀) + ∫ t in s₀..1, F₁ (s₀, t)) s₀ := by
  let F' : ℝ × ℝ → ℝ := fun p ↦ F (1 - p.1, 1 - p.2)
  let F₁' : ℝ × ℝ → ℝ := fun p ↦ -F₁ (1 - p.1, 1 - p.2)
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (1 - p.1, 1 - p.2)) omegaLower omegaUpper := fun p hp ↦
    ⟨sub_nonneg.mpr hp.2.2, sub_le_sub_left hp.2.1 1, sub_le_self 1 hp.1⟩
  have hsub_c : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1, 1 - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hderiv' : ∀ v, 0 ≤ v → ∀ σ ∈ Ioo v 1, HasDerivAt (fun w ↦ F' (w, v)) (F₁' (σ, v)) σ :=
    fun v hv σ hσ ↦ by
      have hd := hderiv (1 - v) (sub_le_self 1 hv) (1 - σ)
        ⟨sub_pos.mpr hσ.2, sub_lt_sub_left hσ.1 1⟩
      simpa [F', F₁', Function.comp_def, mul_neg_one] using
        hd.comp σ ((hasDerivAt_const σ (1 : ℝ)).sub (hasDerivAt_id σ))
  have hcomp := (hasDerivAt_integral_lower (hF.comp hsub_c.continuousOn hmap)
    (hF₁.comp hsub_c.continuousOn hmap).neg hderiv'
    ⟨sub_pos.mpr hs₀.2, sub_lt_self 1 hs₀.1⟩).comp s₀
    ((hasDerivAt_const s₀ (1 : ℝ)).sub (hasDerivAt_id s₀))
  have hfun : ((fun s ↦ ∫ v in (0 : ℝ)..s, F' (s, v)) ∘ fun s ↦ 1 - s) =
      fun s ↦ ∫ t in s..1, F (s, t) := funext fun s ↦ by
    simpa [F', sub_sub_cancel] using (intervalIntegral.integral_comp_sub_left
      (fun t ↦ F (s, 1 - t)) (1 : ℝ) (a := s) (b := 1)).symm
  have hval : (F' (1 - s₀, 1 - s₀) + ∫ v in (0 : ℝ)..(1 - s₀), F₁' (1 - s₀, v)) * (0 - 1) =
      -F (s₀, s₀) + ∫ t in s₀..1, F₁ (s₀, t) := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun t ↦ F₁ (s₀, t)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1 - s₀)
    simp only [F', F₁', sub_sub_cancel, sub_zero, intervalIntegral.integral_neg] at h1 ⊢
    rw [h1]; ring
  change HasDerivAt ((fun s ↦ ∫ v in (0 : ℝ)..s, F' (s, v)) ∘ fun s ↦ 1 - s)
    ((F' (1 - s₀, 1 - s₀) + ∫ v in (0 : ℝ)..(1 - s₀), F₁' (1 - s₀, v)) * (0 - 1)) s₀ at hcomp
  rwa [hfun, hval] at hcomp

private noncomputable def kernelTerm (κ₁ κ₂ : ℝ × ℝ → ℝ) (x : C(unitIcc, ℝ))
    (j : ℕ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, partialDerivWithin2D j 0 κ₁ omegaLower (s, t) *
      x (Set.projIcc 0 1 zero_le_one t)) +
    (∫ t in s..1, partialDerivWithin2D j 0 κ₂ omegaUpper (s, t) *
      x (Set.projIcc 0 1 zero_le_one t))

private noncomputable def kernelJump (κ₁ κ₂ : ℝ × ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  partialDerivWithin2D j 0 κ₁ omegaLower (s, s) - partialDerivWithin2D j 0 κ₂ omegaUpper (s, s)

private theorem continuousOn_kernelTerm {r j : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hj : j ≤ 2 * r + 2) (x : C(unitIcc, ℝ)) :
    ContinuousOn (kernelTerm κ₁ κ₂ x j) unitIcc := by
  have hc_x : Continuous (fun p : ℝ × ℝ ↦ x (Set.projIcc 0 1 zero_le_one p.2)) :=
    x.continuous.comp (continuous_projIcc.comp continuous_snd)
  exact (continuousOn_integral_lower ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower
      hκ.1 (by exact_mod_cast (by omega : j + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn)).add
    (continuousOn_integral_upper ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper
      hκ.2.1 (by exact_mod_cast (by omega : j + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn))

private theorem abs_kernelTerm_le {r j : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hj : j ≤ 2 * r + 2) (x : C(unitIcc, ℝ))
    {s : ℝ} (hs : s ∈ unitIcc) :
    |kernelTerm κ₁ κ₂ x j s| ≤ greensKernelConst r κ₁ κ₂ * ‖x‖ := by
  have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := j) (k := 0) (by omega)
  have hC := greensKernelConst_nonneg r κ₁ κ₂
  have h1 : |∫ t in (0 : ℝ)..s,
      partialDerivWithin2D j 0 κ₁ omegaLower (s, t) * x (Set.projIcc 0 1 zero_le_one t)| ≤
      (greensKernelConst r κ₁ κ₂ * ‖x‖) * s := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
      (by rw [sub_zero, abs_of_nonneg hs.1])
    rw [uIoc_of_le hs.1] at ht; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd.1 (s, t) ⟨ht.1.le, ht.2, hs.2⟩) (ContinuousMap.norm_coe_le_norm x _)
      (abs_nonneg _) hC
  have h2 : |∫ t in s..1,
      partialDerivWithin2D j 0 κ₂ omegaUpper (s, t) * x (Set.projIcc 0 1 zero_le_one t)| ≤
      (greensKernelConst r κ₁ κ₂ * ‖x‖) * (1 - s) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hs.2)])
    rw [uIoc_of_le hs.2] at ht; rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbd.2 (s, t) ⟨hs.1, ht.1.le, ht.2⟩) (ContinuousMap.norm_coe_le_norm x _)
      (abs_nonneg _) hC
  exact (abs_add_le _ _).trans (by linarith [h1, h2])

private theorem hasDerivAt_kernelTerm {r j : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hj : j + 1 ≤ 2 * r + 2) (x : C(unitIcc, ℝ))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (kernelTerm κ₁ κ₂ x j)
      (kernelJump κ₁ κ₂ j s₀ * x (Set.projIcc 0 1 zero_le_one s₀) +
        kernelTerm κ₁ κ₂ x (j + 1) s₀) s₀ := by
  have hc_x : Continuous (fun p : ℝ × ℝ ↦ x (Set.projIcc 0 1 zero_le_one p.2)) :=
    x.continuous.comp (continuous_projIcc.comp continuous_snd)
  have hL := hasDerivAt_integral_lower
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
      (by exact_mod_cast (by omega : j + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn)
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
      (by exact_mod_cast (by omega : (j + 1) + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn)
    (fun t ht u hu ↦ by
      simpa only [Pi.mul_apply] using
        (hasDerivAt_partialDerivWithin2D_lower hκ (j := j) (k := 0) (by omega) ht hu).mul_const
          (x (Set.projIcc 0 1 zero_le_one t))) hs₀
  have hU := hasDerivAt_integral_upper
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
      (by exact_mod_cast (by omega : j + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn)
    ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
      (by exact_mod_cast (by omega : (j + 1) + 0 ≤ 2 * r + 2))).mul hc_x.continuousOn)
    (fun t ht u hu ↦ by
      simpa only [Pi.mul_apply] using
        (hasDerivAt_partialDerivWithin2D_upper hκ (j := j) (k := 0) (by omega) ht hu).mul_const
          (x (Set.projIcc 0 1 zero_le_one t))) hs₀
  have hsum := hL.add hU
  simp only [Pi.mul_apply] at hsum
  rwa [show (_ + _) + (-_ + _) = kernelJump κ₁ κ₂ j s₀ * x (Set.projIcc 0 1 zero_le_one s₀) +
      kernelTerm κ₁ κ₂ x (j + 1) s₀ by simp only [kernelJump, kernelTerm]; ring] at hsum

private theorem kernelTerm_zero_eq {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) {s : ℝ} (hs : s ∈ unitIcc) :
    kernelTerm κ₁ κ₂ x 0 s = fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one s) := by
  have heq : fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one s) =
      ∫ t in (0 : ℝ)..1, greensPiecewiseKernel κ₁ κ₂ s t * x (Set.projIcc 0 1 zero_le_one t) := by
    rw [fredholmContOp_apply]; simp [Set.projIcc_of_mem zero_le_one hs]
  rw [heq]
  have hint : IntervalIntegrable
      (fun t ↦ greensPiecewiseKernel κ₁ κ₂ s t * x (Set.projIcc 0 1 zero_le_one t)) volume 0 1 :=
    ((continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht; exact ⟨hs, ht⟩).mul
      (x.continuous.comp continuous_projIcc).continuousOn |>.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hs))))
    (hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hs)) right_mem_uIcc)), kernelTerm]
  congr 1
  · exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht
      simp [partialDerivWithin2D_def, greensPiecewiseKernel_of_le κ₁ κ₂ ht.2]
  · exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.2] at ht
      rcases eq_or_lt_of_le ht.1 with hts | hts
      · subst hts; simp [partialDerivWithin2D_def, greensPiecewiseKernel_diag, (hκ.2.2 s hs).symm]
      · simp [partialDerivWithin2D_def, greensPiecewiseKernel_of_gt κ₁ κ₂ hts]

private theorem kernelJump_zero_eq_zero {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {s : ℝ} (hs : s ∈ unitIcc) : kernelJump κ₁ κ₂ 0 s = 0 := by
  simp [kernelJump, partialDerivWithin2D_def, hκ.2.2 s hs]

private theorem hasDerivAt_fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    HasDerivAt (fun v ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one v))
      (kernelTerm κ₁ κ₂ x 1 u) u := by
  have h0 := hasDerivAt_kernelTerm hκ (j := 0) (by omega) x hu
  rw [kernelJump_zero_eq_zero hκ (Ioo_subset_Icc_self hu), zero_mul, zero_add] at h0
  exact h0.congr_of_eventuallyEq <| by
    filter_upwards [Icc_mem_nhds hu.1 hu.2] with v hv; exact (kernelTerm_zero_eq hκ x hv).symm

private theorem contDiffOn_and_bound_kernelTerm {r m : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (_hm : m ≤ 2 * r) (x : C(unitIcc, ℝ)) {x_ext : ℝ → ℝ}
    (hx_ext : ContDiffOn ℝ m x_ext unitIcc) (hx_eq : ∀ t : unitIcc, x_ext t = x t)
    {M_x : ℝ} (hM_nonneg : 0 ≤ M_x)
    (hM : ∀ q ≤ m, ∀ t ∈ unitIcc, |iteratedDerivWithin q x_ext unitIcc t| ≤ M_x) :
    ∀ p j : ℕ, p ≤ m + 1 → j + p ≤ 2 * r + 2 → 1 ≤ j →
      ContDiffOn ℝ p (kernelTerm κ₁ κ₂ x j) unitIcc ∧
        ∀ s ∈ unitIcc,
          |iteratedDerivWithin p (kernelTerm κ₁ κ₂ x j) unitIcc s| ≤
            3 ^ p * greensKernelConst r κ₁ κ₂ * M_x := by
  have hx_norm_le : ‖x‖ ≤ M_x := (ContinuousMap.norm_le _ hM_nonneg).mpr fun t ↦ by
    have h0 := hM 0 (Nat.zero_le m) t.1 t.2
    rw [iteratedDerivWithin_zero, hx_eq t] at h0; simpa [Real.norm_eq_abs] using h0
  have hdiag1 := contDiffOn_and_bound_diag_partialDeriv (n := 2 * r + 2) uniqueDiffOn_omegaLower
    omegaLower_subset_closure_interior (fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩) hκ.1
    (fun j k hjk p hp ↦ (abs_partialDerivWithin2D_le_greensKernelConst hκ hjk).1 p hp)
  have hdiag2 := contDiffOn_and_bound_diag_partialDeriv (n := 2 * r + 2) uniqueDiffOn_omegaUpper
    omegaUpper_subset_closure_interior (fun s hs ↦ ⟨hs.1, le_rfl, hs.2⟩) hκ.2.1
    (fun j k hjk p hp ↦ (abs_partialDerivWithin2D_le_greensKernelConst hκ hjk).2 p hp)
  intro p
  induction p with
  | zero =>
    intro j _ hjr _
    refine ⟨contDiffOn_zero.mpr (continuousOn_kernelTerm hκ hjr x), fun s hs ↦ ?_⟩
    rw [iteratedDerivWithin_zero, pow_zero, one_mul]
    exact (abs_kernelTerm_le hκ hjr x hs).trans
      (mul_le_mul_of_nonneg_left hx_norm_le (greensKernelConst_nonneg r κ₁ κ₂))
  | succ p ih =>
    intro j hp hjr hj1
    obtain ⟨hc_next, hb_next⟩ := ih (j + 1) (by omega) (by omega) (by omega)
    let J := fun s ↦ kernelJump κ₁ κ₂ j s * x_ext s
    let G' := fun s ↦ J s + kernelTerm κ₁ κ₂ x (j + 1) s
    have hcd_jump : ContDiffOn ℝ p (kernelJump κ₁ κ₂ j) unitIcc :=
      (hdiag1 p j 0 (by omega)).1.sub (hdiag2 p j 0 (by omega)).1
    have hcd_J := hcd_jump.mul (hx_ext.of_le (by exact_mod_cast (by omega : p ≤ m)))
    have hdiff : ∀ s ∈ Ioo 0 1, HasDerivAt (kernelTerm κ₁ κ₂ x j) (G' s) s := fun s hs ↦ by
      have hs_icc := Ioo_subset_Icc_self hs
      have hx_s : x (Set.projIcc 0 1 zero_le_one s) = x_ext s := by
        rw [Set.projIcc_of_mem zero_le_one hs_icc, ← hx_eq ⟨s, hs_icc⟩]
      simpa [G', J, hx_s] using hasDerivAt_kernelTerm hκ (by omega) x hs
    have hderiv_within : ∀ s ∈ unitIcc,
        HasDerivWithinAt (kernelTerm κ₁ κ₂ x j) (G' s) unitIcc s := fun s hs ↦
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        (continuousOn_kernelTerm hκ (by omega) x) (hcd_J.add hc_next).continuousOn hdiff hs
    refine ⟨contDiffOn_unitIcc_succ (continuousOn_kernelTerm hκ (by omega) x)
        (hcd_J.add hc_next) hdiff, fun s hs ↦ ?_⟩
    have hstep : iteratedDerivWithin (p + 1) (kernelTerm κ₁ κ₂ x j) unitIcc s =
        iteratedDerivWithin p G' unitIcc s := by
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr
        (fun u hu ↦ (hderiv_within u hu).derivWithin (uniqueDiffOn_unitIcc u hu)) hs
    have hadd : iteratedDerivWithin p G' unitIcc s =
        iteratedDerivWithin p J unitIcc s +
          iteratedDerivWithin p (kernelTerm κ₁ κ₂ x (j + 1)) unitIcc s :=
      iteratedDerivWithin_add hs uniqueDiffOn_unitIcc (hcd_J s hs) (hc_next s hs)
    have hleib := iteratedDerivWithin_mul hs uniqueDiffOn_unitIcc
      ((hcd_jump s hs).of_le (by exact_mod_cast le_rfl))
      ((hx_ext s hs).of_le (by exact_mod_cast (by omega : p ≤ m)))
    have hC := greensKernelConst_nonneg r κ₁ κ₂
    have hJ_bd : |iteratedDerivWithin p J unitIcc s| ≤
        2 * 3 ^ p * greensKernelConst r κ₁ κ₂ * M_x := by
      change |iteratedDerivWithin p (kernelJump κ₁ κ₂ j * x_ext) unitIcc s| ≤ _
      rw [hleib]
      have hterm : ∀ q ∈ Finset.range (p + 1),
          |(p.choose q : ℝ) * iteratedDerivWithin q (kernelJump κ₁ κ₂ j) unitIcc s *
            iteratedDerivWithin (p - q) x_ext unitIcc s| ≤
          (p.choose q : ℝ) * 2 ^ q * (2 * greensKernelConst r κ₁ κ₂ * M_x) := fun q hq ↦ by
        rw [Finset.mem_range] at hq
        have hjq : |iteratedDerivWithin q (kernelJump κ₁ κ₂ j) unitIcc s| ≤
            2 ^ (q + 1) * greensKernelConst r κ₁ κ₂ := by
          change |iteratedDerivWithin q
            ((fun u ↦ partialDerivWithin2D j 0 κ₁ omegaLower (u, u)) -
              (fun u ↦ partialDerivWithin2D j 0 κ₂ omegaUpper (u, u))) unitIcc s| ≤ _
          rw [iteratedDerivWithin_sub hs uniqueDiffOn_unitIcc
            ((hdiag1 q j 0 (by omega)).1 s hs) ((hdiag2 q j 0 (by omega)).1 s hs)]
          have h2q : (2 : ℝ) ^ (q + 1) = 2 * 2 ^ q := pow_succ' 2 q
          have h1 := (hdiag1 q j 0 (by omega)).2 s hs
          have h2 := (hdiag2 q j 0 (by omega)).2 s hs
          exact (abs_sub _ _).trans (by nlinarith)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hjq (Nat.cast_nonneg (p.choose q)))
          (hM (p - q) (by omega) s hs) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg (p.choose q)) (mul_nonneg (by positivity) hC))
        exact hmul.trans_eq (by rw [pow_succ]; ring)
      have hbin : (∑ q ∈ Finset.range (p + 1), (p.choose q : ℝ) * 2 ^ q) = 3 ^ p := by
        simpa [mul_comm, show (2 : ℝ) + 1 = 3 by norm_num] using (add_pow (2 : ℝ) (1 : ℝ) p).symm
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul, hbin]; ring))
    rw [hstep, hadd, pow_succ']
    exact (abs_add_le _ _).trans (by linarith [hJ_bd, hb_next s hs])

/-- Explicit 1st derivative of `fredholmContOp hκ x` on `[0, 1]`. -/
theorem iteratedDerivWithin_one_fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) {s : ℝ} (hs : s ∈ unitIcc) :
    iteratedDerivWithin 1 (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u))
      unitIcc s =
      (∫ t in (0 : ℝ)..s,
          partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * x (Set.projIcc 0 1 zero_le_one t)) +
        (∫ t in s..1,
          partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * x (Set.projIcc 0 1 zero_le_one t)) := by
  have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    ((fredholmContOp hκ x).continuous.comp continuous_projIcc).continuousOn
    (continuousOn_kernelTerm hκ (j := 1) (by omega) x)
    (fun _ hu ↦ hasDerivAt_fredholmContOp hκ x hu) hs
  rw [iteratedDerivWithin_one]; exact hd.derivWithin (uniqueDiffOn_unitIcc s hs)

/-- Explicit 2nd derivative of `fredholmContOp hκ x` on `[0, 1]`. -/
theorem iteratedDerivWithin_two_fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) {s : ℝ} (hs : s ∈ unitIcc) :
    iteratedDerivWithin 2 (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u))
      unitIcc s =
      (partialDerivWithin2D 1 0 κ₁ omegaLower (s, s) -
          partialDerivWithin2D 1 0 κ₂ omegaUpper (s, s)) *
          x (Set.projIcc 0 1 zero_le_one s) +
        (∫ t in (0 : ℝ)..s,
          partialDerivWithin2D 2 0 κ₁ omegaLower (s, t) * x (Set.projIcc 0 1 zero_le_one t)) +
        (∫ t in s..1,
          partialDerivWithin2D 2 0 κ₂ omegaUpper (s, t) * x (Set.projIcc 0 1 zero_le_one t)) := by
  let g' := fun u ↦ kernelJump κ₁ κ₂ 1 u * x (Set.projIcc 0 1 zero_le_one u) +
    kernelTerm κ₁ κ₂ x 2 u
  have hc_g' : ContinuousOn g' unitIcc :=
    (((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
        (by exact_mod_cast (by omega : 1 + 0 ≤ 2 * r + 2))).comp
        (continuous_id.prodMk continuous_id).continuousOn
          fun u (hu : u ∈ unitIcc) ↦ ⟨hu.1, le_rfl, hu.2⟩).sub
      ((partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
        (by exact_mod_cast (by omega : 1 + 0 ≤ 2 * r + 2))).comp
        (continuous_id.prodMk continuous_id).continuousOn
          fun u (hu : u ∈ unitIcc) ↦ ⟨hu.1, le_rfl, hu.2⟩)).mul
      (x.continuous.comp continuous_projIcc).continuousOn |>.add
      (continuousOn_kernelTerm hκ (j := 2) (by omega) x)
  have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    (continuousOn_kernelTerm hκ (j := 1) (by omega) x) hc_g'
    (fun u hu ↦ hasDerivAt_kernelTerm hκ (j := 1) (by omega) x hu) hs
  have h1_eq : EqOn (iteratedDerivWithin 1
      (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc)
      (kernelTerm κ₁ κ₂ x 1) unitIcc := fun u hu ↦ iteratedDerivWithin_one_fredholmContOp hκ x hu
  rw [iteratedDerivWithin_succ, derivWithin_congr h1_eq (h1_eq hs),
    hd.derivWithin (uniqueDiffOn_unitIcc s hs)]
  simp only [g', kernelJump, kernelTerm, add_assoc]

/-- Higher-order smoothness bootstrap: if `x` agrees on `[0, 1]` with a `C^m` function (`m ≤ 2r`),
then `K x` is `C^{m+2}` on `[0, 1]`. -/
theorem contDiffOn_fredholmContOp_of_contDiffOn {r m : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hm : m ≤ 2 * r) (x : C(unitIcc, ℝ)) {x_ext : ℝ → ℝ}
    (hx_ext : ContDiffOn ℝ m x_ext unitIcc) (hx_eq : ∀ t : unitIcc, x_ext t = x t) :
    ContDiffOn ℝ (m + 2 : ℕ) (fun s ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one s))
      unitIcc := by
  let F : Fin (m + 1) → ℝ := fun q ↦
    sSup ((fun t ↦ |iteratedDerivWithin q.1 x_ext unitIcc t|) '' unitIcc)
  let M_x : ℝ := max 0 ((Finset.univ : Finset (Fin (m + 1))).sup' ⟨0, by simp⟩ F)
  have hM : ∀ q ≤ m, ∀ t ∈ unitIcc, |iteratedDerivWithin q x_ext unitIcc t| ≤ M_x :=
    fun q hq t ht ↦ by
      have hbdd := (isCompact_unitIcc.image_of_continuousOn
        ((hx_ext.continuousOn_iteratedDerivWithin (by exact_mod_cast hq)
          uniqueDiffOn_unitIcc).abs)).bddAbove
      exact (le_csSup hbdd ⟨t, ht, rfl⟩).trans
        ((Finset.le_sup' F (Finset.mem_univ ⟨q, Nat.lt_succ_of_le hq⟩)).trans (le_max_right _ _))
  exact contDiffOn_unitIcc_succ
    ((fredholmContOp hκ x).continuous.comp continuous_projIcc).continuousOn
    (contDiffOn_and_bound_kernelTerm hκ hm x hx_ext hx_eq (le_max_left _ _) hM (m + 1) 1
      le_rfl (by omega) le_rfl).1
    fun _ hu ↦ hasDerivAt_fredholmContOp hκ x hu

/-- For any `x ∈ C([0, 1], ℝ)`, `K x` is `C²` on `[0, 1]`. -/
theorem contDiffOn_two_fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) :
    ContDiffOn ℝ 2 (fun s ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one s)) unitIcc :=
  contDiffOn_fredholmContOp_of_contDiffOn hκ (Nat.zero_le _) x
    (x_ext := fun t ↦ x (Set.projIcc 0 1 zero_le_one t))
    (contDiffOn_zero.mpr (x.continuous.comp continuous_projIcc).continuousOn)
    (fun t ↦ by simp [Set.projIcc_of_mem zero_le_one t.2])

/-- Explicit derivative bounds for `fredholmContOp hκ x` up to order `m + 2`. -/
theorem abs_iteratedDerivWithin_fredholmContOp_le {r m : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (hm : m ≤ 2 * r) (x : C(unitIcc, ℝ)) {x_ext : ℝ → ℝ}
    (hx_ext : ContDiffOn ℝ m x_ext unitIcc) (hx_eq : ∀ t : unitIcc, x_ext t = x t)
    {M_x : ℝ} (hM_nonneg : 0 ≤ M_x)
    (hM : ∀ q ≤ m, ∀ t ∈ unitIcc, |iteratedDerivWithin q x_ext unitIcc t| ≤ M_x) :
    ∀ k ≤ m + 2, ∀ s ∈ unitIcc,
      |iteratedDerivWithin k
          (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s| ≤
        2 ^ (2 * k) * greensKernelConst r κ₁ κ₂ * M_x := by
  have hx_norm_le : ‖x‖ ≤ M_x := (ContinuousMap.norm_le _ hM_nonneg).mpr fun t ↦ by
    have h0 := hM 0 (Nat.zero_le m) t.1 t.2
    rw [iteratedDerivWithin_zero, hx_eq t] at h0; simpa [Real.norm_eq_abs] using h0
  have hkt := contDiffOn_and_bound_kernelTerm hκ hm x hx_ext hx_eq hM_nonneg hM
  intro k hk s hs
  rcases k with _ | k
  · rw [iteratedDerivWithin_zero, pow_zero, one_mul, ← kernelTerm_zero_eq hκ x hs]
    exact (abs_kernelTerm_le hκ (by omega) x hs).trans
      (mul_le_mul_of_nonneg_left hx_norm_le (greensKernelConst_nonneg r κ₁ κ₂))
  · have hsucc : iteratedDerivWithin (k + 1)
        (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s =
        iteratedDerivWithin k (kernelTerm κ₁ κ₂ x 1) unitIcc s := by
      rw [iteratedDerivWithin_succ']
      exact iteratedDerivWithin_congr (fun u hu ↦ by
        rw [← iteratedDerivWithin_one]; exact iteratedDerivWithin_one_fredholmContOp hκ x hu) hs
    have hpow : (3 : ℝ) ^ k ≤ 2 ^ (2 * (k + 1)) :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 4) k).trans
        ((by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul] :
          (4 : ℝ) ^ k = 2 ^ (2 * k)) ▸ pow_le_pow_right₀ (by norm_num) (by omega))
    rw [hsucc]
    exact ((hkt k 1 (by omega) (by omega) le_rfl).2 s hs).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (greensKernelConst_nonneg r κ₁ κ₂)) hM_nonneg)

/-- Sharp bound `3 * greensKernelConst r κ₁ κ₂ * ‖x‖` for derivatives of order `k ≤ 2`. -/
theorem abs_iteratedDerivWithin_fredholmContOp_le_three {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (x : C(unitIcc, ℝ)) {k : ℕ} (hk : k ≤ 2)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |iteratedDerivWithin k
        (fun u ↦ fredholmContOp hκ x (Set.projIcc 0 1 zero_le_one u)) unitIcc s| ≤
      3 * greensKernelConst r κ₁ κ₂ * ‖x‖ := by
  have hC := greensKernelConst_nonneg r κ₁ κ₂; have hx := norm_nonneg x
  rcases k with _ | _ | _ | k
  · rw [iteratedDerivWithin_zero, ← kernelTerm_zero_eq hκ x hs]
    exact (abs_kernelTerm_le hκ (by omega) x hs).trans (by nlinarith [mul_nonneg hC hx])
  · rw [iteratedDerivWithin_one_fredholmContOp hκ x hs]
    exact (abs_kernelTerm_le hκ (by omega) x hs).trans (by nlinarith [mul_nonneg hC hx])
  · rw [iteratedDerivWithin_two_fredholmContOp hκ x hs, add_assoc]
    have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) (by omega)
    have hjmp : |kernelJump κ₁ κ₂ 1 s * x (Set.projIcc 0 1 zero_le_one s)| ≤
        2 * greensKernelConst r κ₁ κ₂ * ‖x‖ := by
      rw [abs_mul]
      exact mul_le_mul ((abs_sub _ _).trans
          (by linarith [hbd.1 (s, s) ⟨hs.1, le_rfl, hs.2⟩, hbd.2 (s, s) ⟨hs.1, le_rfl, hs.2⟩]))
        (ContinuousMap.norm_coe_le_norm x _) (abs_nonneg _) (by positivity)
    change |kernelJump κ₁ κ₂ 1 s * x (Set.projIcc 0 1 zero_le_one s) + kernelTerm κ₁ κ₂ x 2 s| ≤ _
    exact (abs_add_le _ _).trans (by linarith [hjmp, abs_kernelTerm_le hκ (j := 2) (by omega) x hs])
  · omega

/-! ### Section 6: Riesz-subspace regularity bootstrap -/

private noncomputable def iterBoundFactor (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 2 ^ (2 * (2 * (k + 1))) * greensKernelConst r κ₁ κ₂ * iterBoundFactor r κ₁ κ₂ k

private theorem iterBoundFactor_nonneg (r : ℕ) (κ₁ κ₂ : ℝ × ℝ → ℝ) :
    ∀ k : ℕ, 0 ≤ iterBoundFactor r κ₁ κ₂ k
  | 0 => zero_le_one
  | k + 1 => mul_nonneg (mul_nonneg (by positivity) (greensKernelConst_nonneg r κ₁ κ₂))
      (iterBoundFactor_nonneg r κ₁ κ₂ k)

private theorem contDiffOn_iter_fredholmContOp_uniform {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (ψ₀ : C(unitIcc, ℝ)) :
    ∀ k ≤ r + 1,
      ContDiffOn ℝ (2 * k : ℕ)
        (fun s ↦ ((fredholmContOp hκ ^ k) ψ₀) (Set.projIcc 0 1 zero_le_one s)) unitIcc ∧
      ∀ q ≤ 2 * k, ∀ s ∈ unitIcc,
        |iteratedDerivWithin q
          (fun u ↦ ((fredholmContOp hκ ^ k) ψ₀) (Set.projIcc 0 1 zero_le_one u)) unitIcc s| ≤
          iterBoundFactor r κ₁ κ₂ k * ‖ψ₀‖
  | 0, _ => ⟨contDiffOn_zero.mpr (ψ₀.continuous.comp continuous_projIcc).continuousOn,
      fun q hq s _ ↦ by
        obtain rfl : q = 0 := by omega
        simpa [iteratedDerivWithin_zero, iterBoundFactor] using ContinuousMap.norm_coe_le_norm ψ₀ _⟩
  | k + 1, hk => by
    obtain ⟨hcd_k, hbd_k⟩ := contDiffOn_iter_fredholmContOp_uniform hκ ψ₀ k (by omega)
    let f_k := (fredholmContOp hκ ^ k) ψ₀
    have hpow : (fredholmContOp hκ ^ (k + 1)) ψ₀ = fredholmContOp hκ f_k := by rw [pow_succ']; rfl
    have heq_f : ∀ t : unitIcc, f_k (Set.projIcc 0 1 zero_le_one t) = f_k t := fun t ↦ by
      simp [f_k, Set.projIcc_of_mem zero_le_one t.2]
    have hcd := contDiffOn_fredholmContOp_of_contDiffOn hκ (by omega) f_k hcd_k heq_f
    have hbd := abs_iteratedDerivWithin_fredholmContOp_le hκ (by omega) f_k hcd_k heq_f
      (mul_nonneg (iterBoundFactor_nonneg r κ₁ κ₂ k) (norm_nonneg ψ₀)) hbd_k
    refine ⟨by simpa only [hpow, Nat.mul_add, mul_one] using hcd, fun q hq s hs ↦ ?_⟩
    have h1 := hbd q (by omega) s hs
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega) :
        (2 : ℝ) ^ (2 * q) ≤ 2 ^ (2 * (2 * (k + 1)))) (greensKernelConst_nonneg r κ₁ κ₂))
      (mul_nonneg (iterBoundFactor_nonneg r κ₁ κ₂ k) (norm_nonneg ψ₀))
    rw [← hpow] at h1
    exact (h1.trans hmul).trans_eq (by rw [iterBoundFactor]; ring)

private theorem unitContToLInf_pow_fredholmContOp {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (k : ℕ) (ψ : C(unitIcc, ℝ)) :
    unitContToLInf ((fredholmContOp hκ ^ k) ψ) = (fredholmLInfOp hκ ^ k) (unitContToLInf ψ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ← fredholmLInfOp_unitContToLInf hκ, ih]

/-- Riesz-subspace regularity bootstrap: every element `z` in the range of the Riesz projection
associated with an isolated nonzero eigenvalue `μ₀ ≠ 0` of `K_ℂ` has `C^{2r+2}([0, 1])` real and
imaginary parts bounded up to order `2r+2` by `M_E * ‖z‖`. -/
theorem exists_contDiffOn_of_mem_range_rieszProjection {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) {C : TauCeti.Contour.Cycle} {μ₀ : ℂ} (hμ₀ : μ₀ ≠ 0)
    (hC : ((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).IsSpectralCycle {μ₀} C) :
    ∃ M_E : ℝ, 0 < M_E ∧
      ∀ z ∈ LinearMap.range
          (((fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤).rieszProjection C).toLinearMap,
        ∃ φ_re φ_im : C(unitIcc, ℝ),
          z.re = unitContToLInf φ_re ∧
          z.im = unitContToLInf φ_im ∧
          ContDiffOn ℝ (2 * r + 2 : ℕ)
            (fun t ↦ φ_re (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
          ContDiffOn ℝ (2 * r + 2 : ℕ)
            (fun t ↦ φ_im (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
          (∀ j ≤ 2 * r + 2, ∀ t ∈ unitIcc,
            |iteratedDerivWithin j (fun u ↦ φ_re (Set.projIcc 0 1 zero_le_one u)) unitIcc t| ≤
              M_E * ‖z‖) ∧
          (∀ j ≤ 2 * r + 2, ∀ t ∈ unitIcc,
            |iteratedDerivWithin j (fun u ↦ φ_im (Set.projIcc 0 1 zero_le_one u)) unitIcc t| ≤
              M_E * ‖z‖) := by
  let A := (fredholmLInfOp hκ).complexify.toLinearMap.toPMap ⊤
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  let A_M : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC
  have h0 : (0 : ℂ) ∈ _root_.resolventSet ℂ A_M := by
    by_contra hnot
    exact hμ₀ (Set.mem_singleton_iff.mp ((LinearPMap.spectrum_spectralPartOnRange hC).symm ▸
      (hnot : (0 : ℂ) ∈ _root_.spectrum ℂ A_M))).symm
  let S_E : M →L[ℂ] M := -((h0.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
  have hA_SE : ∀ y : M, A_M (S_E y) = y := fun y ↦ by
    have hmul : (-A_M) * ((h0.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) = 1 := by
      have heq : -A_M = algebraMap ℂ (M →L[ℂ] M) 0 - A_M := by simp
      rw [heq]; exact Units.mul_inv h0.unit
    have happ := congrArg (fun T : M →L[ℂ] M ↦ T y) hmul
    rw [mul_apply_eq_comp] at happ
    change (-A_M) (((h0.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y) = y at happ
    change A_M (-(((h0.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M) y)) = y
    rw [map_neg]
    simpa only [neg_apply] using happ
  have hpow_AM : ∀ (k : ℕ) (y : M),
      ((A_M ^ k) y : TauCeti.Complexification UnitLInf) =
        ((fredholmLInfOp hκ).complexify ^ k) (y : TauCeti.Complexification UnitLInf) := by
    intro k y; induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      change (A_M ((A_M ^ k) y) : TauCeti.Complexification UnitLInf) = _
      rw [LinearPMap.coe_spectralPartOnRange_apply hC ((A_M ^ k) y)]
      change (fredholmLInfOp hκ).complexify ((A_M ^ k) y : TauCeti.Complexification UnitLInf) = _
      rw [ih]
  have hinv_pow : ∀ (k : ℕ) (y : M), (A_M ^ k) ((S_E ^ k) y) = y := fun k y ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hA_SE, ih]
  let n : ℕ := 2 * r + 2
  let M_E : ℝ := max 1 (iterBoundFactor r κ₁ κ₂ (r + 1) *
    ‖fredholmLInfToCont hκ‖ * ‖fredholmLInfOp hκ‖ ^ r * ‖S_E‖ ^ n)
  refine ⟨M_E, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  let y : M := ⟨z, hz⟩; let w : TauCeti.Complexification UnitLInf := (S_E ^ n) y
  have hz_eq : z = ((fredholmLInfOp hκ ^ n).complexify) w := by
    have h1 := congrArg Subtype.val (hinv_pow n y)
    rw [hpow_AM, ← ContinuousLinearMap.complexify_pow] at h1; exact h1.symm
  have hw_norm : ‖w‖ ≤ ‖S_E‖ ^ n * ‖z‖ :=
    ((S_E ^ n).le_opNorm y).trans (mul_le_mul_of_nonneg_right (norm_pow_le' S_E (by omega))
      (norm_nonneg z))
  have bootstrap : ∀ u : UnitLInf, ‖u‖ ≤ ‖S_E‖ ^ n * ‖z‖ →
      ∃ φ : C(unitIcc, ℝ),
        (fredholmLInfOp hκ ^ n) u = unitContToLInf φ ∧
        ContDiffOn ℝ (2 * r + 2 : ℕ) (fun t ↦ φ (Set.projIcc 0 1 zero_le_one t)) unitIcc ∧
        ∀ j ≤ 2 * r + 2, ∀ t ∈ unitIcc,
          |iteratedDerivWithin j (fun s ↦ φ (Set.projIcc 0 1 zero_le_one s)) unitIcc t| ≤
            M_E * ‖z‖ := fun u hu ↦ by
    let ψ₀ : C(unitIcc, ℝ) := fredholmLInfToCont hκ ((fredholmLInfOp hκ ^ r) u)
    let φ : C(unitIcc, ℝ) := (fredholmContOp hκ ^ (r + 1)) ψ₀
    have hφ_eq : (fredholmLInfOp hκ ^ n) u = unitContToLInf φ := by
      rw [show n = (r + 1) + 1 + r by omega, pow_add, pow_add, mul_apply_eq_comp,
        mul_apply_eq_comp]
      change (fredholmLInfOp hκ ^ (r + 1)) (unitContToLInf ψ₀) = _
      rw [← unitContToLInf_pow_fredholmContOp hκ (r + 1) ψ₀]
    obtain ⟨hcd, hbd⟩ := contDiffOn_iter_fredholmContOp_uniform hκ ψ₀ (r + 1) le_rfl
    have hpow_op : ‖fredholmLInfOp hκ ^ r‖ ≤ ‖fredholmLInfOp hκ‖ ^ r := by
      rcases r with _ | r'
      · change ‖ContinuousLinearMap.id ℝ UnitLInf‖ ≤ 1; exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' _ (Nat.succ_pos _)
    have hψ₀_norm : ‖ψ₀‖ ≤ ‖fredholmLInfToCont hκ‖ * ‖fredholmLInfOp hκ‖ ^ r *
        (‖S_E‖ ^ n * ‖z‖) :=
      ((fredholmLInfToCont hκ).le_opNorm _).trans <| (mul_le_mul_of_nonneg_left
        (((fredholmLInfOp hκ ^ r).le_opNorm u).trans (mul_le_mul hpow_op hu (norm_nonneg u)
          (by positivity))) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    refine ⟨φ, hφ_eq, by simpa only [show 2 * (r + 1) = 2 * r + 2 by ring] using hcd,
      fun j hj t ht ↦ (hbd j (by omega) t ht).trans ?_⟩
    exact ((mul_le_mul_of_nonneg_left hψ₀_norm (iterBoundFactor_nonneg r κ₁ κ₂ (r + 1))).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z))
  obtain ⟨φ_re, hre_eq, hcd_re, hbd_re⟩ :=
    bootstrap w.re ((TauCeti.Complexification.norm_re_le w).trans hw_norm)
  obtain ⟨φ_im, him_eq, hcd_im, hbd_im⟩ :=
    bootstrap w.im ((TauCeti.Complexification.norm_im_le w).trans hw_norm)
  exact ⟨φ_re, φ_im, by rw [hz_eq, ContinuousLinearMap.complexify_apply_re, hre_eq],
    by rw [hz_eq, ContinuousLinearMap.complexify_apply_im, him_eq], hcd_re, hcd_im, hbd_re, hbd_im⟩

end Papers.arxiv_2602_16191
