/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang, Neil S. Trudinger, Qiao-Qiao
   Xu, "On a class of Cauchy problems with applications in nonlinear partial differential
   equations", arXiv:2601.05550, https://arxiv.org/abs/2601.05550, DOI:
   https://doi.org/10.1016/j.jde.2026.114525. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05550.Defs
public import Papers.arxiv_2601_05550.LocalExistence
public import Papers.arxiv_2601_05550.LocalRegularity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Keller–Osserman Integral Criteria and Shift Invariance (`arXiv:2601.05550`)

Establishes equivalence characterizations, tail asymptotics, and shift-invariance properties for
the Keller–Osserman integral condition (1.2) and equation (3.9). All results are proved under
standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2601_05550

private lemma integral_pos_of_continuous_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) {a b : ℝ} (hab : a < b) :
    0 < ∫ s in a..b, g s := by
  obtain ⟨s₀, _, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hg_cont.continuousOn
  have hlow : ∫ _ in a..b, g s₀ ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hg_cont.intervalIntegrable a b) (fun s hs ↦ hmin hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
  have hpos : 0 < (b - a) * g s₀ := mul_pos (sub_pos.mpr hab) (hg_pos s₀)
  linarith

private lemma integral_strictMonoOn_of_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) (a : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ ∫ s in a..t, g s) (Ici a) := by
  intro t₁ _ t₂ _ hlt
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable a t₁) (hg_cont.intervalIntegrable t₁ t₂) (μ := volume)
  have hpos := integral_pos_of_continuous_pos hg_cont hg_pos hlt
  linarith

private lemma koIntegrand_pos {θ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) {t : ℝ} (ht : 0 < t) :
    0 < koIntegrand θ g t := by
  rw [koIntegrand_def]
  exact Real.rpow_pos_of_pos (integral_pos_of_continuous_pos hg_cont hg_pos ht) _

private lemma continuousOn_shifted_ko {θ a : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) :
    ContinuousOn (fun t : ℝ ↦ (∫ s in a..t, g s) ^ (-(1 / (θ + 1)))) (Ioi a) := by
  have hint_cont : Continuous (fun t : ℝ ↦ ∫ s in a..t, g s) :=
    intervalIntegral.continuous_primitive (fun b c ↦ hg_cont.intervalIntegrable b c) a
  intro t ht
  have hpos : 0 < ∫ s in a..t, g s := integral_pos_of_continuous_pos hg_cont hg_pos ht
  exact (hint_cont.continuousAt.rpow_const (Or.inl hpos.ne')).continuousWithinAt

private lemma continuousOn_koIntegrand {θ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) :
    ContinuousOn (koIntegrand θ g) (Ioi 0) := by
  refine (continuousOn_shifted_ko (θ := θ) (a := 0) hg_cont hg_pos).congr ?_
  intro t _
  exact koIntegrand_def θ g t

private lemma intervalIntegrable_koIntegrand {θ t₁ t₂ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    IntervalIntegrable (koIntegrand θ g) volume t₁ t₂ := by
  refine ((continuousOn_koIntegrand hg_cont hg_pos).mono ?_).intervalIntegrable
  intro x hx
  have hmin : 0 < min t₁ t₂ := lt_min ht₁ ht₂
  exact lt_of_lt_of_le hmin hx.1

private lemma koIntegrand_antitoneOn {θ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) (hθ : 0 < θ) :
    AntitoneOn (koIntegrand θ g) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [koIntegrand_def, koIntegrand_def]
  have hpos₁ : 0 < ∫ s in (0 : ℝ)..t₁, g s := integral_pos_of_continuous_pos hg_cont hg_pos ht₁
  have hmono : ∫ s in (0 : ℝ)..t₁, g s ≤ ∫ s in (0 : ℝ)..t₂, g s := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (integral_strictMonoOn_of_pos hg_cont hg_pos 0 ht₁.le ht₂.le hlt).le
  have hexp : -(1 / (θ + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
  exact Real.rpow_le_rpow_of_nonpos hpos₁ hmono hexp

private lemma monotoneOn_ko_integral {θ t₀ : ℝ} {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_pos : ∀ t, 0 < g t) (ht₀ : 0 < t₀) :
    MonotoneOn (fun T : ℝ ↦ ∫ t in t₀..T, koIntegrand θ g t) (Ici t₀) := by
  intro T₁ hT₁ T₂ hT₂ hle
  dsimp only
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_koIntegrand (θ := θ) hg_cont hg_pos ht₀ (lt_of_lt_of_le ht₀ hT₁))
    (intervalIntegrable_koIntegrand (θ := θ) hg_cont hg_pos
      (lt_of_lt_of_le ht₀ hT₁) (lt_of_lt_of_le ht₀ hT₂))
  have hnn : 0 ≤ ∫ t in T₁..T₂, koIntegrand θ g t :=
    intervalIntegral.integral_nonneg hle fun t ht ↦
      (koIntegrand_pos hg_cont hg_pos (lt_of_lt_of_le (lt_of_lt_of_le ht₀ hT₁) ht.1)).le
  linarith

/-- The Keller–Osserman divergence condition (1.2) holds for all `t₀ > 0` if and only if it holds
for some `t₀ > 0`. -/
theorem satisfiesKO_iff_exists {θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) :
    SatisfiesKO θ g ↔
      ∃ t₀ > 0, Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, koIntegrand θ g t) atTop atTop := by
  rw [satisfiesKO_def]
  constructor
  · intro h
    exact ⟨1, one_pos, h 1 one_pos⟩
  · rintro ⟨t₀, ht₀, hdiv⟩ t₁ ht₁
    have hshift : Tendsto
        (fun T : ℝ ↦ (∫ t in t₁..t₀, koIntegrand θ g t) + ∫ t in t₀..T, koIntegrand θ g t)
        atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop _ hdiv
    refine hshift.congr' ?_
    filter_upwards [eventually_gt_atTop (max t₀ t₁)] with T hT
    have hT_pos : 0 < T := lt_trans (lt_max_of_lt_left ht₀) hT
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_koIntegrand hg_cont hg_pos ht₁ ht₀)
      (intervalIntegrable_koIntegrand hg_cont hg_pos ht₀ hT_pos)

/-- Failure of the Keller–Osserman condition (1.2) is equivalent to uniform boundedness of
`T ↦ ∫ t in t₀..T, koIntegrand θ g t` for `T ≥ t₀`. -/
theorem not_satisfiesKO_iff_bddAbove {θ t₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (ht₀ : 0 < t₀) :
    ¬ SatisfiesKO θ g ↔
      ∃ M : ℝ, ∀ T ≥ t₀, ∫ t in t₀..T, koIntegrand θ g t ≤ M := by
  rw [satisfiesKO_iff_exists hg_cont hg_pos]
  constructor
  · intro hnot
    by_contra hnbdd
    push Not at hnbdd
    refine hnot ⟨t₀, ht₀, ?_⟩
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨T₀, hT₀, hgt⟩ := hnbdd b
    refine ⟨T₀, fun T hT ↦ ?_⟩
    have hmono := monotoneOn_ko_integral (θ := θ) hg_cont hg_pos ht₀ hT₀ (le_trans hT₀ hT) hT
    linarith
  · rintro ⟨M, hM⟩ ⟨t₁, ht₁, hdiv⟩
    have hdiv₀ : Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, koIntegrand θ g t) atTop atTop :=
      ((satisfiesKO_iff_exists hg_cont hg_pos).mpr ⟨t₁, ht₁, hdiv⟩) |> fun h ↦ by
        rw [satisfiesKO_def] at h; exact h t₀ ht₀
    rw [tendsto_atTop_atTop] at hdiv₀
    obtain ⟨T₀, hT₀⟩ := hdiv₀ (M + 1)
    have hT := max_le_iff.mp (le_rfl : max T₀ t₀ ≤ max T₀ t₀)
    have h1 := hT₀ (max T₀ t₀) hT.1
    have h2 := hM (max T₀ t₀) hT.2
    linarith

/-- When the Keller–Osserman condition fails, the dyadic tail integral
`∫ s in (t / 2)..t, koIntegrand θ g s` converges to `0` as `t → +∞`. -/
theorem tendsto_koIntegrand_tail_zero {θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t)
    (hnotKO : ¬ SatisfiesKO θ g) :
    Tendsto (fun t : ℝ ↦ ∫ s in (t / 2)..t, koIntegrand θ g s) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := (not_satisfiesKO_iff_bddAbove hg_cont hg_pos one_pos).mp hnotKO
  let F : ℝ → ℝ := fun T ↦ ∫ t in (1 : ℝ)..T, koIntegrand θ g t
  have hmono : MonotoneOn F (Ici 1) := monotoneOn_ko_integral hg_cont hg_pos one_pos
  set L : ℝ := sSup (F '' Ici 1)
  have hbdd : BddAbove (F '' Ici 1) := ⟨M, by rintro _ ⟨T, hT, rfl⟩; exact hM T hT⟩
  have hne : (F '' Ici 1).Nonempty := ⟨F 1, 1, le_rfl, rfl⟩
  have hF_lim : Tendsto F atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨y, ⟨T₀, hT₀, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
    filter_upwards [eventually_ge_atTop T₀] with T hT
    have hT1 : 1 ≤ T := le_trans hT₀ hT
    have hleL : F T ≤ L := le_csSup hbdd ⟨T, hT1, rfl⟩
    have hgeT₀ : F T₀ ≤ F T := hmono hT₀ hT1 hT
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hhalf : Tendsto (fun t : ℝ ↦ F (t / 2)) atTop (𝓝 L) :=
    hF_lim.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  have hsub : Tendsto (fun t : ℝ ↦ F t - F (t / 2)) atTop (𝓝 0) := by
    simpa [sub_self] using hF_lim.sub hhalf
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht2 : 0 < t / 2 := by linarith
  have ht_pos : 0 < t := by linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_koIntegrand (θ := θ) hg_cont hg_pos one_pos ht2)
    (intervalIntegrable_koIntegrand (θ := θ) hg_cont hg_pos ht2 ht_pos)
  dsimp only [F]
  linarith

/-- When the Keller–Osserman condition fails, `t * koIntegrand θ g t → 0` as `t → +∞`. -/
theorem tendsto_mul_koIntegrand_zero {θ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hθ : 0 < θ)
    (hnotKO : ¬ SatisfiesKO θ g) :
    Tendsto (fun t : ℝ ↦ t * koIntegrand θ g t) atTop (𝓝 0) := by
  have htail : Tendsto (fun t : ℝ ↦ 2 * ∫ s in (t / 2)..t, koIntegrand θ g s) atTop (𝓝 0) := by
    simpa using (tendsto_koIntegrand_tail_zero hg_cont hg_pos hnotKO).const_mul 2
  refine squeeze_zero' ?_ ?_ htail
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg ht.le (koIntegrand_pos hg_cont hg_pos ht).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hanti := koIntegrand_antitoneOn hg_cont hg_pos hθ
    have hlow : ∫ _ in (t / 2)..t, koIntegrand θ g t ≤ ∫ s in (t / 2)..t, koIntegrand θ g s := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const (μ := volume))
        (intervalIntegrable_koIntegrand hg_cont hg_pos (by linarith) ht) fun s hs ↦ ?_
      exact hanti (lt_of_lt_of_le (by linarith) hs.1) ht hs.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    linarith

/-- Shift invariance of Keller–Osserman divergence: for any lower limit `a : ℝ` (including `a < 0`)
and any `t₀ > a`, `SatisfiesKO θ g` implies divergence of
`∫ t in t₀..T, (∫ s in a..t, g s) ^ (-(1 / (θ + 1)))` to `+∞` as `T → +∞`. -/
theorem satisfiesKO_shifted_diverge {θ a t₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_pos : ∀ t, 0 < g t) (hθ : 0 < θ)
    (hKO : SatisfiesKO θ g) (ht₀ : a < t₀) :
    Tendsto (fun T : ℝ ↦ ∫ t in t₀..T, (∫ s in a..t, g s) ^ (-(1 / (θ + 1)))) atTop atTop := by
  set t₁ : ℝ := max t₀ (max a 0 + 1)
  have ht₁_ge_t₀ : t₀ ≤ t₁ := le_max_left _ _
  have ht₁_gt_a : a < t₁ := by
    have : a + 1 ≤ max a 0 + 1 := by linarith [le_max_left a 0]
    linarith [le_max_right t₀ (max a 0 + 1)]
  have ht₁_ge_one : 1 ≤ t₁ := by
    have : 1 ≤ max a 0 + 1 := by linarith [le_max_right a 0]
    exact le_trans this (le_max_right _ _)
  have ht₁_pos : 0 < t₁ := by linarith
  have hcomp : ∃ c > 0, ∀ t ≥ t₁,
      c * koIntegrand θ g t ≤ (∫ s in a..t, g s) ^ (-(1 / (θ + 1))) := by
    by_cases ha : 0 ≤ a
    · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
      rw [one_mul, koIntegrand_def]
      have hpos : 0 < ∫ s in a..t, g s :=
        integral_pos_of_continuous_pos hg_cont hg_pos (lt_of_lt_of_le ht₁_gt_a ht)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 a) (hg_cont.intervalIntegrable a t) (μ := volume)
      have hnn : 0 ≤ ∫ s in (0 : ℝ)..a, g s :=
        intervalIntegral.integral_nonneg ha (fun s _ ↦ (hg_pos s).le)
      have hle : ∫ s in a..t, g s ≤ ∫ s in (0 : ℝ)..t, g s := by linarith
      exact Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr (by positivity))
    · push Not at ha
      have hI1 : 0 < ∫ s in (0 : ℝ)..1, g s :=
        integral_pos_of_continuous_pos hg_cont hg_pos one_pos
      have hIa : 0 ≤ ∫ s in a..0, g s :=
        intervalIntegral.integral_nonneg ha.le (fun s _ ↦ (hg_pos s).le)
      set K : ℝ := (∫ s in a..0, g s) / (∫ s in (0 : ℝ)..1, g s)
      have hK_nn : 0 ≤ K := div_nonneg hIa hI1.le
      have h1K : 0 < 1 + K := by linarith
      refine ⟨(1 + K) ^ (-(1 / (θ + 1))), Real.rpow_pos_of_pos h1K _, fun t ht ↦ ?_⟩
      rw [koIntegrand_def]
      have ht_pos : 0 < t := lt_of_lt_of_le ht₁_pos ht
      have hIt_pos : 0 < ∫ s in (0 : ℝ)..t, g s :=
        integral_pos_of_continuous_pos hg_cont hg_pos ht_pos
      have hIt_ge : ∫ s in (0 : ℝ)..1, g s ≤ ∫ s in (0 : ℝ)..t, g s := by
        rcases eq_or_lt_of_le (le_trans ht₁_ge_one ht) with rfl | hlt
        · exact le_rfl
        · exact (integral_strictMonoOn_of_pos hg_cont hg_pos 0 zero_le_one ht_pos.le hlt).le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable a 0) (hg_cont.intervalIntegrable 0 t) (μ := volume)
      have hIa_le : ∫ s in a..0, g s ≤ K * ∫ s in (0 : ℝ)..t, g s := by
        have h1 : K * ∫ s in (0 : ℝ)..1, g s = ∫ s in a..0, g s := div_mul_cancel₀ _ hI1.ne'
        nlinarith
      have hle : ∫ s in a..t, g s ≤ (1 + K) * ∫ s in (0 : ℝ)..t, g s := by linarith
      have hpos : 0 < ∫ s in a..t, g s :=
        integral_pos_of_continuous_pos hg_cont hg_pos (lt_of_lt_of_le ht₁_gt_a ht)
      calc (1 + K) ^ (-(1 / (θ + 1))) * (∫ s in (0 : ℝ)..t, g s) ^ (-(1 / (θ + 1)))
          = ((1 + K) * ∫ s in (0 : ℝ)..t, g s) ^ (-(1 / (θ + 1))) :=
            (Real.mul_rpow h1K.le hIt_pos.le).symm
        _ ≤ (∫ s in a..t, g s) ^ (-(1 / (θ + 1))) :=
            Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.mpr (by positivity))
  obtain ⟨c, hc_pos, hc_le⟩ := hcomp
  have hKO₁ : Tendsto (fun T : ℝ ↦ ∫ t in t₁..T, koIntegrand θ g t) atTop atTop := by
    rw [satisfiesKO_def] at hKO; exact hKO t₁ ht₁_pos
  have hlow_div : Tendsto
      (fun T : ℝ ↦ (∫ t in t₀..t₁, (∫ s in a..t, g s) ^ (-(1 / (θ + 1)))) +
        c * ∫ t in t₁..T, koIntegrand θ g t) atTop atTop :=
    Filter.tendsto_atTop_add_const_left atTop _ (Filter.Tendsto.const_mul_atTop hc_pos hKO₁)
  refine Filter.tendsto_atTop_mono' atTop ?_ hlow_div
  filter_upwards [eventually_ge_atTop t₁] with T hT
  have hint_cont := continuousOn_shifted_ko (θ := θ) (a := a) hg_cont hg_pos
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ (∫ s in a..t, g s) ^ (-(1 / (θ + 1))))
      volume t₀ t₁ :=
    (hint_cont.mono fun x hx ↦ by
      rw [uIcc_of_le ht₁_ge_t₀] at hx; exact lt_of_lt_of_le ht₀ hx.1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (∫ s in a..t, g s) ^ (-(1 / (θ + 1))))
      volume t₁ T :=
    (hint_cont.mono fun x hx ↦ by
      rw [uIcc_of_le hT] at hx; exact lt_of_lt_of_le ht₁_gt_a hx.1).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hmono : ∫ t in t₁..T, c * koIntegrand θ g t ≤
      ∫ t in t₁..T, (∫ s in a..t, g s) ^ (-(1 / (θ + 1))) :=
    intervalIntegral.integral_mono_on hT
      ((intervalIntegrable_koIntegrand hg_cont hg_pos ht₁_pos
        (lt_of_lt_of_le ht₁_pos hT)).const_mul c)
      hi2 (fun t ht ↦ hc_le t ht.1)
  rw [intervalIntegral.integral_const_mul] at hmono
  linarith

private lemma intervalIntegrable_shifted_ko_from_base {θ c b : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hθ : 0 < θ) (hcb : c ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (∫ s in c..t, g s) ^ (-(1 / (θ + 1)))) volume c b := by
  have hdom : IntervalIntegrable
      (fun t : ℝ ↦ (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / (θ + 1)))) volume 0 (b - c) := by
      refine intervalIntegral.intervalIntegrable_rpow' ?_
      have : 1 / (θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have h2 : IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
      simpa [sub_self] using h1.comp_sub_right c
    exact h2.const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (∫ s in c..t, g s) ^ (-(1 / (θ + 1))))
      (volume.restrict (uIoc c b)) := by
    have hcont := continuousOn_shifted_ko (θ := θ) (a := c) hg_cont hg_pos
    have hsub : Ioc c b ⊆ Ioi c := fun t ht ↦ ht.1
    rw [uIoc_of_le hcb]
    exact (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioc
  refine hdom.mono_fun hmeas ?_
  rw [uIoc_of_le hcb]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have htc : 0 < t - c := sub_pos.mpr ht.1
  have hgc : 0 < g c := hg_pos c
  have hlow : g c * (t - c) ≤ ∫ s in c..t, g s := by
    have h := intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_const (μ := volume))
      (hg_cont.intervalIntegrable c t) (fun s hs ↦ hg_mono hs.1) (μ := volume)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hpos : 0 < ∫ s in c..t, g s := lt_of_lt_of_le (mul_pos hgc htc) hlow
  have hbound : (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤
      (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1))) := by
    rw [← Real.mul_rpow hgc.le htc.le]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hgc htc) hlow (neg_nonpos.mpr (by positivity))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hgc.le _) (Real.rpow_nonneg htc.le _))]
  exact hbound

/-- Converse shift invariance (equation (3.9)): when `¬ SatisfiesKO θ g`, for any `c > 0` the
shifted Keller–Osserman integral `∫ t in c..T, (∫ s in c..t, g s) ^ (-(1 / (θ + 1)))` is uniformly
bounded above for all `T ≥ c`. -/
theorem not_satisfiesKO_shifted_bddAbove {θ c : ℝ} {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_mono : Monotone g) (hg_pos : ∀ t, 0 < g t)
    (hθ : 0 < θ) (hnotKO : ¬ SatisfiesKO θ g) (hc : 0 < c) :
    ∃ M : ℝ, ∀ T ≥ c, ∫ t in c..T, (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤ M := by
  obtain ⟨M₀, hM₀⟩ := (not_satisfiesKO_iff_bddAbove hg_cont hg_pos hc).mp hnotKO
  set B₁ : ℝ := ((θ + 1) / θ) * c ^ (θ / (θ + 1)) * (g c) ^ (-(1 / (θ + 1)))
  have hpart1 : ∀ b, c ≤ b → b ≤ 2 * c →
      ∫ t in c..b, (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤ B₁ := by
    intro b hcb hb2c
    have hhi := intervalIntegrable_shifted_ko_from_base (θ := θ) hg_cont hg_mono hg_pos hθ hcb
    have hdom_int : IntervalIntegrable
        (fun t : ℝ ↦ (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / (θ + 1)))) volume 0 (b - c) := by
        refine intervalIntegral.intervalIntegrable_rpow' ?_
        have : 1 / (θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have h2 : IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ (-(1 / (θ + 1)))) volume c b := by
        simpa [sub_self] using h1.comp_sub_right c
      exact h2.const_mul _
    have hmono_int : ∫ t in c..b, (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤
        ∫ t in c..b, (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1))) := by
      refine intervalIntegral.integral_mono_on hcb hhi hdom_int fun t ht ↦ ?_
      have htc : 0 ≤ t - c := sub_nonneg.mpr ht.1
      have hgc : 0 < g c := hg_pos c
      have hlow : g c * (t - c) ≤ ∫ s in c..t, g s := by
        have h := intervalIntegral.integral_mono_on ht.1
          (intervalIntegrable_const (μ := volume))
          (hg_cont.intervalIntegrable c t) (fun s hs ↦ hg_mono hs.1) (μ := volume)
        rw [intervalIntegral.integral_const, smul_eq_mul] at h
        linarith
      rcases eq_or_lt_of_le htc with htc0 | htc_pos
      · have htc_eq : t = c := by linarith
        rw [htc_eq, sub_self, intervalIntegral.integral_same]
        have hexp_neg : -(1 / (θ + 1)) < 0 := neg_lt_zero.mpr (by positivity)
        rw [Real.zero_rpow hexp_neg.ne, mul_zero]
      · rw [← Real.mul_rpow hgc.le htc]
        have hexp_np : -(1 / (θ + 1)) ≤ 0 := neg_nonpos.mpr (by positivity)
        exact Real.rpow_le_rpow_of_nonpos (mul_pos hgc htc_pos) hlow hexp_np
    have hcalc : ∫ t in c..b, (g c) ^ (-(1 / (θ + 1))) * (t - c) ^ (-(1 / (θ + 1))) =
        ((θ + 1) / θ) * (b - c) ^ (θ / (θ + 1)) * (g c) ^ (-(1 / (θ + 1))) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-(1 / (θ + 1)))) c,
        sub_self]
      have hexp_gt : -1 < -(1 / (θ + 1)) := by
        have : 1 / (θ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [integral_rpow (Or.inl hexp_gt)]
      have hexp_eq : -(1 / (θ + 1)) + 1 = θ / (θ + 1) := by
        field_simp [show θ + 1 ≠ 0 by linarith]; ring
      rw [hexp_eq, Real.zero_rpow (by positivity), sub_zero]
      field_simp [hθ.ne', show θ + 1 ≠ 0 by linarith]
    have hbc_le : (b - c) ^ (θ / (θ + 1)) ≤ c ^ (θ / (θ + 1)) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hcb) (by linarith) (by positivity)
    have hgc_nn : 0 ≤ (g c) ^ (-(1 / (θ + 1))) := Real.rpow_nonneg (hg_pos c).le _
    have h1 : ((θ + 1) / θ) * (b - c) ^ (θ / (θ + 1)) * (g c) ^ (-(1 / (θ + 1))) ≤ B₁ := by
      dsimp only [B₁]
      gcongr
    linarith [hmono_int, hcalc, h1]
  refine ⟨B₁ + 2 * max M₀ 0, fun T hT ↦ ?_⟩
  by_cases hT2 : T ≤ 2 * c
  · have h1 := hpart1 T hT hT2
    have h2 : 0 ≤ max M₀ 0 := le_max_right _ _
    linarith
  · push Not at hT2
    have hsub_ioi : uIcc (2 * c) T ⊆ Ioi c := by
      rw [uIcc_of_le hT2.le]
      exact fun x hx ↦ lt_of_lt_of_le (by linarith) hx.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_shifted_ko_from_base (θ := θ) hg_cont hg_mono hg_pos hθ (by linarith))
      ((continuousOn_shifted_ko (θ := θ) (a := c) hg_cont hg_pos).mono hsub_ioi).intervalIntegrable
    rw [← hsplit]
    have h1 := hpart1 (2 * c) (by linarith) le_rfl
    have h2_le : ∫ t in (2 * c)..T, (∫ s in c..t, g s) ^ (-(1 / (θ + 1))) ≤
        ∫ t in (2 * c)..T, koIntegrand θ g (t / 2) := by
      have hcont_rhs : ContinuousOn (fun t : ℝ ↦ koIntegrand θ g (t / 2)) (uIcc (2 * c) T) := by
        refine (continuousOn_koIntegrand hg_cont hg_pos).comp
          (continuous_id.div_const 2).continuousOn fun t ht ↦ ?_
        rw [uIcc_of_le hT2.le] at ht
        change 0 < t / 2; linarith [ht.1]
      refine intervalIntegral.integral_mono_on hT2.le
        ((continuousOn_shifted_ko (θ := θ) (a := c) hg_cont hg_pos).mono
          hsub_ioi).intervalIntegrable
        hcont_rhs.intervalIntegrable fun t ht ↦ ?_
      rw [koIntegrand_def]
      have ht2_ge_c : c ≤ t / 2 := by linarith [ht.1]
      have hpos_half : 0 < ∫ s in (0 : ℝ)..(t / 2), g s :=
        integral_pos_of_continuous_pos hg_cont hg_pos (by linarith)
      have hshift_ge : ∫ s in (0 : ℝ)..(t / 2), g s ≤ ∫ s in (t / 2)..t, g s := by
        have hsub_eq : ∫ s in (t / 2)..t, g s = ∫ u in (0 : ℝ)..(t / 2), g (u + t / 2) := by
          have h := intervalIntegral.integral_comp_add_right g (t / 2) (a := 0) (b := t / 2)
          rw [zero_add, add_halves] at h
          exact h.symm
        rw [hsub_eq]
        exact intervalIntegral.integral_mono_on (by linarith)
          (hg_cont.intervalIntegrable 0 (t / 2))
          ((hg_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 (t / 2))
          fun u _ ↦ hg_mono (by linarith)
      have hsplit_t := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable c (t / 2)) (hg_cont.intervalIntegrable (t / 2) t)
        (μ := volume)
      have hnn_ct : 0 ≤ ∫ s in c..(t / 2), g s :=
        intervalIntegral.integral_nonneg ht2_ge_c (fun s _ ↦ (hg_pos s).le)
      have hle_ct : ∫ s in (0 : ℝ)..(t / 2), g s ≤ ∫ s in c..t, g s := by linarith
      exact Real.rpow_le_rpow_of_nonpos hpos_half hle_ct (neg_nonpos.mpr (by positivity))
    have hchange : ∫ t in (2 * c)..T, koIntegrand θ g (t / 2) =
        2 * ∫ u in c..(T / 2), koIntegrand θ g u := by
      have h := intervalIntegral.integral_comp_div (f := koIntegrand θ g) (a := 2 * c) (b := T)
        (show (2 : ℝ) ≠ 0 by norm_num)
      have h2c : 2 * c / 2 = c := by ring
      rw [h2c, smul_eq_mul] at h
      exact h
    have hM_bd : ∫ u in c..(T / 2), koIntegrand θ g u ≤ max M₀ 0 :=
      le_trans (hM₀ (T / 2) (by linarith)) (le_max_left _ _)
    linarith

end Papers.arxiv_2601_05550
