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

public import Papers.arxiv_2602_16191.CollocationBounds
public import Papers.arxiv_2602_16191.GreensRegularity

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# First-Derivative Calculus for `r = 0` Modified Collocation

Provides moving-boundary Leibniz differentiation for `fredholmLInfToCont hκ u` with
`u ∈ L^\infty([0, 1])`, `C^1` regularity, and the unconditional `O(h^3)` bound on
`K (I - Q_n) K (I - Q_n) x` at `r = 0` used in `ModifiedCollocationR0.lean` and
`CollocationRates.lean`.

* `kernelDerivTerm0`: formal first derivative `(K u)'(s)` for `u ∈ L^\infty([0, 1])`.
* `hasDerivAt_fredholmLInfToCont_unitIcc`: interior derivative of `fredholmLInfToCont hκ u`.
* `contDiffOn_one_fredholmLInfToCont`: `C^1([0, 1])` regularity of `fredholmLInfToCont hκ u`.
* `abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le`: `O(h^2)` bound on
  `(K (I - Q_n) x)'` at `r = 0`.
* `norm_fredholmLInfOp_sub_interpProj_sq_r0_le_three`: unconditional `O(h^3)` estimate for
  `‖K (I - Q_n) K (I - Q_n) x‖`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff BoundedContinuousFunction Interval ENNReal Real Polynomial

namespace Papers.arxiv_2602_16191

/-! ## 1. Moving-Boundary Integrals and `kernelDerivTerm0` -/

/-- Formal first derivative `(K u)'(s)` for `u ∈ L^\infty([0, 1])`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kernelDerivTerm0 (κ₁ κ₂ : ℝ × ℝ → ℝ) (u : UnitLInf) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) +
    (∫ t in s..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t)

/-- Unfolding lemma for `kernelDerivTerm0`. -/
theorem kernelDerivTerm0_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (u : UnitLInf) (s : ℝ) :
    kernelDerivTerm0 κ₁ κ₂ u s =
      (∫ t in (0 : ℝ)..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) +
        (∫ t in s..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t) := rfl

/-- Compact-domain supremum bound for continuous functions on `ℝ × ℝ`. -/
theorem exists_bound_compact_rates {S : Set (ℝ × ℝ)} (hS : IsCompact S) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F S) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ S, |F p| ≤ M :=
  ⟨max 0 (sSup ((fun p ↦ |F p|) '' S)), le_max_left 0 _, fun p hp ↦
    (le_csSup (hS.image_of_continuousOn hF.abs).bddAbove ⟨p, hp, rfl⟩).trans (le_max_right 0 _)⟩

/-- `partialDerivWithin2D` preserves `ContDiffOn` up to subtracted total order. -/
theorem partialDerivWithin2D_contDiffOn {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    {F : ℝ × ℝ → ℝ} {m j k : ℕ} (hF : ContDiffOn ℝ m F S) (hjk : j + k ≤ m) :
    ContDiffOn ℝ (m - (j + k) : ℕ) (partialDerivWithin2D j k F S) S := by
  have hcd : ContDiffOn ℝ (m - (j + k) : ℕ) (iteratedFDerivWithin ℝ (j + k) F S) S :=
    fun p hp ↦ (hF p hp).iteratedFDerivWithin_right hs
      (by exact_mod_cast (by omega : (m - (j + k)) + (j + k) ≤ m)) hp
  let v : Fin (j + k) → ℝ × ℝ :=
    Fin.append (fun _ : Fin j ↦ ((1 : ℝ), (0 : ℝ))) (fun _ : Fin k ↦ ((0 : ℝ), (1 : ℝ)))
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + k) ↦ ℝ × ℝ) ℝ v).contDiff
    |>.comp_contDiffOn hcd)

/-- Every `u ∈ UnitLInf` is interval integrable on `[0, 1]`. -/
theorem intervalIntegrable_unitLInf_rates (u : UnitLInf) :
    IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
  exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn

private lemma intervalIntegrable_lower_rates {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    {s : ℝ} (hs : s ∈ unitIcc) {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :
    IntervalIntegrable (fun t ↦ F (s, t)) volume a b :=
  (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦
    ⟨(uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2, hs.2⟩).intervalIntegrable

/-- Interval integrability of `F (v, t) * u t` on lower-triangle subintervals. -/
theorem intervalIntegrable_lower_mul {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    (u : UnitLInf) {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc 0 v) (hb : b ∈ Icc 0 v) :
    IntervalIntegrable (fun t ↦ F (v, t) * u t) volume a b :=
  ((intervalIntegrable_unitLInf_rates u).mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨ha.1, ha.2.trans hv.2⟩))
      (mem_uIcc.mpr (Or.inl ⟨hb.1, hb.2.trans hv.2⟩)))).continuousOn_mul
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨(uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2, hv.2⟩)

/-- Interval integrability of `F (v, t) * u t` on upper-triangle subintervals. -/
theorem intervalIntegrable_upper_mul {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaUpper)
    (u : UnitLInf) {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc v 1) (hb : b ∈ Icc v 1) :
    IntervalIntegrable (fun t ↦ F (v, t) * u t) volume a b :=
  ((intervalIntegrable_unitLInf_rates u).mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hv.1.trans ha.1, ha.2⟩))
      (mem_uIcc.mpr (Or.inl ⟨hv.1.trans hb.1, hb.2⟩)))).continuousOn_mul
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hv.1, (uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2⟩)

/-- Bound `|∫_a^b g(t) u(t) dt| ≤ M ‖u‖ (b - a)`. -/
theorem norm_integral_mul_unitLInf_colloc_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hM : 0 ≤ M) (u : UnitLInf)
    (hg : ∀ t ∈ Ioc a b, |g t| ≤ M) :
    |∫ t in a..b, g t * u t| ≤ M * ‖u‖ * (b - a) := by
  rw [← Real.norm_eq_abs, intervalIntegral.integral_of_le hab]
  have hae : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖g t * u t‖ ≤ M * ‖u‖ := by
    have hae_u : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), |u t| ≤ ‖u‖ :=
      ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) (Lp.ae_norm_le_norm_top u)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl) hae_u] with t ht htu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hg t ht) htu (abs_nonneg _) hM
  exact (norm_integral_le_of_norm_le
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans_eq <| by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]; ring

/-- Split `∫_0^1 greensPiecewiseKernel F₁ F₂ s t * u t dt` at `s`. -/
theorem integral_unitIcc_greensPiecewiseKernel_mul {F₁ F₂ : ℝ × ℝ → ℝ}
    (hF₁ : ContinuousOn F₁ omegaLower) (hF₂ : ContinuousOn F₂ omegaUpper)
    (u : UnitLInf) {s : ℝ} (hs : s ∈ unitIcc) :
    (∫ t in (0 : ℝ)..1, greensPiecewiseKernel F₁ F₂ s t * u t) =
      (∫ t in (0 : ℝ)..s, F₁ (s, t) * u t) + (∫ t in s..1, F₂ (s, t) * u t) := by
  have hint1 : IntervalIntegrable (fun t ↦ greensPiecewiseKernel F₁ F₂ s t * u t) volume 0 s :=
    (intervalIntegrable_lower_mul hF₁ u hs ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩).congr fun t ht ↦ by
      rw [uIoc_of_le hs.1] at ht; rw [greensPiecewiseKernel_of_le F₁ F₂ ht.2]
  have hint2 : IntervalIntegrable (fun t ↦ greensPiecewiseKernel F₁ F₂ s t * u t) volume s 1 :=
    (intervalIntegrable_upper_mul hF₂ u hs ⟨le_rfl, hs.2⟩ ⟨hs.2, le_rfl⟩).congr fun t ht ↦ by
      rw [uIoc_of_le hs.2] at ht; rw [greensPiecewiseKernel_of_gt F₁ F₂ ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  congr 1
  · exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hs.1] at ht; rw [greensPiecewiseKernel_of_le F₁ F₂ ht.2]
  · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hs.2] at ht; rw [greensPiecewiseKernel_of_gt F₁ F₂ ht.1]

/-- Continuity on `[0, 1]` of `s ↦ ∫_0^s F(s, t) u(t) dt` for `F ∈ C(Ω_1)`. -/
theorem continuousOn_integral_lower_mul_unitLInf {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaLower) (u : UnitLInf) :
    ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, F (s, t) * u t) unitIcc := by
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  obtain ⟨M, hM, hF_bd⟩ := exists_bound_compact_rates isCompact_omegaLower hF
  let ε' : ℝ := ε / (3 * (‖u‖ + 1))
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaLower.uniformContinuousOn_of_continuous hF) ε' (div_pos hε (by positivity))
  refine ⟨min δ₁ (ε / (3 * (M * ‖u‖ + 1))),
    lt_min hδ₁ (div_pos hε (by positivity)), fun s hs hdist ↦ ?_⟩
  let m : ℝ := min s s₀; have hm0 : 0 ≤ m := le_min hs.1 hs₀.1
  have h1 : |∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t)) * u t| ≤ ε / 3 := by
    have hle := norm_integral_mul_unitLInf_colloc_le (M := ε') hm0 le_rfl
      ((min_le_left s s₀).trans hs.2) (by positivity) u fun t ht ↦ by
        have hd : dist (s, t) (s₀, t) < δ₁ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt (hdist.trans_le (min_le_left _ _)) hδ₁
        exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨ht.1.le, ht.2.trans (min_le_left _ _), hs.2⟩
          (s₀, t) ⟨ht.1.le, ht.2.trans (min_le_right _ _), hs₀.2⟩ hd).le
    refine hle.trans ?_; rw [sub_zero]
    have hm1 : m ≤ 1 := (min_le_left s s₀).trans hs.2
    have hε'_u : ε' * ‖u‖ ≤ ε / 3 := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
    nlinarith [norm_nonneg u, div_pos hε (by positivity : (0 : ℝ) < 3 * (‖u‖ + 1))]
  have h2 : |(∫ t in m..s, F (s, t) * u t) - (∫ t in m..s₀, F (s₀, t) * u t)| ≤ ε / 3 := by
    have hdist_le : |s - s₀| ≤ ε / (3 * (M * ‖u‖ + 1)) :=
      (Real.dist_eq s s₀ ▸ hdist).le.trans (min_le_right _ _)
    have hMu : M * ‖u‖ * |s - s₀| ≤ ε / 3 := by
      refine (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
    rcases le_total s s₀ with hss₀ | hs₀s
    · dsimp only [m]; rw [min_eq_left hss₀, intervalIntegral.integral_same, zero_sub, abs_neg]
      refine (norm_integral_mul_unitLInf_colloc_le hss₀ hs.1 hs₀.2 hM u fun t ht ↦
        hF_bd (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀.2⟩).trans ?_
      rwa [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub] at hMu
    · dsimp only [m]; rw [min_eq_right hs₀s, intervalIntegral.integral_same, sub_zero]
      refine (norm_integral_mul_unitLInf_colloc_le hs₀s hs₀.1 hs.2 hM u fun t ht ↦
        hF_bd (s, t) ⟨hs₀.1.trans ht.1.le, ht.2, hs.2⟩).trans ?_
      rwa [abs_of_nonneg (sub_nonneg.mpr hs₀s)] at hMu
  have hint_s {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :=
    intervalIntegrable_lower_mul hF u hs ha hb
  have hint_s₀ {a b : ℝ} (ha : a ∈ Icc 0 s₀) (hb : b ∈ Icc 0 s₀) :=
    intervalIntegrable_lower_mul hF u hs₀ ha hb
  rw [Real.dist_eq,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_s ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
      (hint_s ⟨hm0, min_le_left s s₀⟩ ⟨hs.1, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_s₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)
      (hint_s₀ ⟨hm0, min_le_right s s₀⟩ ⟨hs₀.1, le_rfl⟩),
    add_sub_add_comm,
    show (∫ t in (0 : ℝ)..m, F (s, t) * u t) - (∫ t in (0 : ℝ)..m, F (s₀, t) * u t) =
      ∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t)) * u t by
      rw [← intervalIntegral.integral_sub (hint_s ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
        (hint_s₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Continuity on `[0, 1]` of `s ↦ ∫_s^1 F(s, t) u(t) dt` for `F ∈ C(Ω_2)`. -/
theorem continuousOn_integral_upper_mul_unitLInf {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaUpper) (u : UnitLInf) :
    ContinuousOn (fun s ↦ ∫ t in s..1, F (s, t) * u t) unitIcc := by
  rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
  obtain ⟨M, hM, hF_bd⟩ := exists_bound_compact_rates isCompact_omegaUpper hF
  let ε' : ℝ := ε / (3 * (‖u‖ + 1))
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaUpper.uniformContinuousOn_of_continuous hF) ε' (div_pos hε (by positivity))
  refine ⟨min δ₁ (ε / (3 * (M * ‖u‖ + 1))),
    lt_min hδ₁ (div_pos hε (by positivity)), fun s hs hdist ↦ ?_⟩
  let M' : ℝ := max s s₀; have hM'1 : M' ≤ 1 := max_le hs.2 hs₀.2
  have h1 : |∫ t in M'..1, (F (s, t) - F (s₀, t)) * u t| ≤ ε / 3 := by
    have hle := norm_integral_mul_unitLInf_colloc_le (M := ε') hM'1
      (hs.1.trans (le_max_left s s₀)) le_rfl (by positivity) u fun t ht ↦ by
        have hd : dist (s, t) (s₀, t) < δ₁ := by
          rw [Prod.dist_eq, dist_self]; exact max_lt (hdist.trans_le (min_le_left _ _)) hδ₁
        exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨hs.1, (le_max_left s s₀).trans ht.1.le, ht.2⟩
          (s₀, t) ⟨hs₀.1, (le_max_right s s₀).trans ht.1.le, ht.2⟩ hd).le
    refine hle.trans ?_
    have hM'0 : 0 ≤ M' := hs.1.trans (le_max_left s s₀)
    have hε'_u : ε' * ‖u‖ ≤ ε / 3 := by
      dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
    nlinarith [norm_nonneg u, div_pos hε (by positivity : (0 : ℝ) < 3 * (‖u‖ + 1))]
  have h2 : |(∫ t in s..M', F (s, t) * u t) - (∫ t in s₀..M', F (s₀, t) * u t)| ≤ ε / 3 := by
    have hdist_le : |s - s₀| ≤ ε / (3 * (M * ‖u‖ + 1)) :=
      (Real.dist_eq s s₀ ▸ hdist).le.trans (min_le_right _ _)
    have hMu : M * ‖u‖ * |s - s₀| ≤ ε / 3 := by
      refine (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
    rcases le_total s s₀ with hss₀ | hs₀s
    · dsimp only [M']; rw [max_eq_right hss₀, intervalIntegral.integral_same, sub_zero]
      refine (norm_integral_mul_unitLInf_colloc_le hss₀ hs.1 hs₀.2 hM u fun t ht ↦
        hF_bd (s, t) ⟨hs.1, ht.1.le, ht.2.trans hs₀.2⟩).trans ?_
      rwa [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub] at hMu
    · dsimp only [M']; rw [max_eq_left hs₀s, intervalIntegral.integral_same, zero_sub, abs_neg]
      refine (norm_integral_mul_unitLInf_colloc_le hs₀s hs₀.1 hs.2 hM u fun t ht ↦
        hF_bd (s₀, t) ⟨hs₀.1, ht.1.le, ht.2.trans hs.2⟩).trans ?_
      rwa [abs_of_nonneg (sub_nonneg.mpr hs₀s)] at hMu
  have hint_s {a b : ℝ} (ha : a ∈ Icc s 1) (hb : b ∈ Icc s 1) :=
    intervalIntegrable_upper_mul hF u hs ha hb
  have hint_s₀ {a b : ℝ} (ha : a ∈ Icc s₀ 1) (hb : b ∈ Icc s₀ 1) :=
    intervalIntegrable_upper_mul hF u hs₀ ha hb
  rw [Real.dist_eq,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_s ⟨le_rfl, hs.2⟩ ⟨le_max_left s s₀, hM'1⟩)
      (hint_s ⟨le_max_left s s₀, hM'1⟩ ⟨hs.2, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_s₀ ⟨le_rfl, hs₀.2⟩ ⟨le_max_right s s₀, hM'1⟩)
      (hint_s₀ ⟨le_max_right s s₀, hM'1⟩ ⟨hs₀.2, le_rfl⟩),
    add_sub_add_comm, add_comm (_ - _),
    show (∫ t in M'..1, F (s, t) * u t) - (∫ t in M'..1, F (s₀, t) * u t) =
      ∫ t in M'..1, (F (s, t) - F (s₀, t)) * u t by
      rw [← intervalIntegral.integral_sub (hint_s ⟨le_max_left s s₀, hM'1⟩ ⟨hs.2, le_rfl⟩)
        (hint_s₀ ⟨le_max_right s s₀, hM'1⟩ ⟨hs₀.2, le_rfl⟩)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma continuousOn_kernelDerivTerm0 {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    ContinuousOn (kernelDerivTerm0 κ₁ κ₂ u) unitIcc := by
  have h1le : 1 + 0 ≤ 2 * r + 2 := by omega
  exact (continuousOn_integral_lower_mul_unitLInf
      (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
        (by exact_mod_cast h1le)) u).add
    (continuousOn_integral_upper_mul_unitLInf
      (partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1 (by exact_mod_cast h1le)) u)

private lemma tail_integral_sub_le_rates {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    {s s₀ c η : ℝ} (hs : s ∈ unitIcc) (hs₀ : s₀ ∈ unitIcc)
    (hle : s ≤ s₀ → ∀ t ∈ Ioc s s₀, |F (s₀, t) - c| ≤ η)
    (hge : s₀ ≤ s → ∀ t ∈ Ioc s₀ s, |F (s, t) - c| ≤ η) :
    |(∫ t in min s s₀..s, F (s, t)) - (∫ t in min s s₀..s₀, F (s₀, t)) - (s - s₀) * c| ≤
      η * |s - s₀| := by
  rcases le_total s s₀ with hss₀ | hs₀s
  · rw [min_eq_left hss₀, intervalIntegral.integral_same, zero_sub,
      show -(∫ t in s..s₀, F (s₀, t)) - (s - s₀) * c = ∫ t in s..s₀, (c - F (s₀, t)) by
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          (intervalIntegrable_lower_rates hF hs₀ ⟨hs.1, hss₀⟩ ⟨hs₀.1, le_rfl⟩),
          intervalIntegral.integral_const, smul_eq_mul]; ring, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht ↦ ?_).trans
      (by rw [abs_sub_comm])
    rw [uIoc_of_le hss₀] at ht; rw [Real.norm_eq_abs, abs_sub_comm]; exact hle hss₀ t ht
  · rw [min_eq_right hs₀s, intervalIntegral.integral_same, sub_zero,
      show (∫ t in s₀..s, F (s, t)) - (s - s₀) * c = ∫ t in s₀..s, (F (s, t) - c) by
        rw [intervalIntegral.integral_sub
          (intervalIntegrable_lower_rates hF hs ⟨hs₀.1, hs₀s⟩ ⟨hs.1, le_rfl⟩)
          intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul],
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun t ht ↦ ?_).trans
      le_rfl
    rw [uIoc_of_le hs₀s] at ht; rw [Real.norm_eq_abs]; exact hge hs₀s t ht

private lemma mvt_lower_rates {F F₁ : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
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

private lemma mvt_upper_rates {F F₁ : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaUpper)
    (hderiv : ∀ t, t ≤ 1 → ∀ u ∈ Ioo 0 t, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {s s₀ t : ℝ} (hs : s ∈ Ioo 0 1) (hs₀ : s₀ ∈ Ioo 0 1) (ht : t ∈ Ioc (max s s₀) 1)
    (hne : s ≠ s₀) :
    ∃ u, (u, t) ∈ omegaUpper ∧ |u - s₀| < |s - s₀| ∧
      F (s, t) - F (s₀, t) = F₁ (u, t) * (s - s₀) := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (v, t)) (fun v ↦ F₁ (v, t))
      hlt (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        ⟨hs.1.le.trans hv.1, hv.2.trans ((le_max_right s s₀).trans ht.1.le), ht.2⟩)
      (fun u hu ↦ hderiv t ht.2 u
        ⟨hs.1.trans hu.1, hu.2.trans_le ((le_max_right s s₀).trans ht.1.le)⟩)
    refine ⟨u, ⟨hs.1.le.trans hu.1.le, hu.2.le.trans ((le_max_right s s₀).trans ht.1.le), ht.2⟩,
      ?_, by rw [hu_eq]; field_simp; ring⟩
    rw [abs_sub_comm u s₀, abs_of_pos (sub_pos.mpr hu.2), abs_sub_comm s s₀,
      abs_of_pos (sub_pos.mpr hlt)]; linarith [hu.1]
  · obtain ⟨u, hu, hu_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ F (v, t)) (fun v ↦ F₁ (v, t))
      hlt (hF.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv ↦
        ⟨hs₀.1.le.trans hv.1, hv.2.trans ((le_max_left s s₀).trans ht.1.le), ht.2⟩)
      (fun u hu ↦ hderiv t ht.2 u
        ⟨hs₀.1.trans hu.1, hu.2.trans_le ((le_max_left s s₀).trans ht.1.le)⟩)
    refine ⟨u, ⟨hs₀.1.le.trans hu.1.le, hu.2.le.trans ((le_max_left s s₀).trans ht.1.le), ht.2⟩,
      ?_, by rw [hu_eq]; field_simp⟩
    rw [abs_of_pos (sub_pos.mpr hu.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hu.2]

private lemma hasDerivAt_integral_lower_unit {F F₁ : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaLower) (hF₁ : ContinuousOn F₁ omegaLower)
    (hderiv : ∀ t, 0 ≤ t → ∀ u ∈ Ioo t 1, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..s, F (s, t))
      (F (s₀, s₀) + ∫ t in (0 : ℝ)..s₀, F₁ (s₀, t)) s₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨M, hM, hF₁_bd⟩ := exists_bound_compact_rates isCompact_omegaLower hF₁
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
    (intervalIntegrable_lower_rates hF hs ⟨le_rfl, hs.1⟩ hms)
    (intervalIntegrable_lower_rates hF hs hms ⟨hs.1, le_rfl⟩)).symm
  have hs₀_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower_rates hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀)
    (intervalIntegrable_lower_rates hF hs₀_icc hms₀ ⟨hs₀_icc.1, le_rfl⟩)).symm
  have h1_sp := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_lower_rates hF₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀)
    (intervalIntegrable_lower_rates hF₁ hs₀_icc hms₀ ⟨hs₀_icc.1, le_rfl⟩)).symm
  have hsub1 : (∫ t in (0 : ℝ)..m, F (s, t)) - (∫ t in (0 : ℝ)..m, F (s₀, t)) -
      (s - s₀) * ∫ t in (0 : ℝ)..m, F₁ (s₀, t) =
      ∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t)) := by
    rw [← intervalIntegral.integral_const_mul (s - s₀) _,
      ← intervalIntegral.integral_sub (intervalIntegrable_lower_rates hF hs ⟨le_rfl, hs.1⟩ hms)
        (intervalIntegrable_lower_rates hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀),
      ← intervalIntegral.integral_sub
        ((intervalIntegrable_lower_rates hF hs ⟨le_rfl, hs.1⟩ hms).sub
          (intervalIntegrable_lower_rates hF hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀))
        ((intervalIntegrable_lower_rates hF₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ hms₀).const_mul (s - s₀))]
  have hle1 : |s - s₀| < δ₁ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : |s - s₀| < δ₂ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hp1 : |∫ t in (0 : ℝ)..m, (F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t))| ≤
      ε' * ‖s - s₀‖ := by
    have hbd : ∀ t ∈ uIoc 0 m,
        |F (s, t) - F (s₀, t) - (s - s₀) * F₁ (s₀, t)| ≤ ε' * ‖s - s₀‖ := fun t ht ↦ by
      rw [uIoc_of_le hm0.le] at ht; rcases eq_or_ne s s₀ with rfl | hne; · simp
      obtain ⟨u, hu_mem, hu_dist, hu_eq⟩ := mvt_lower_rates hF hderiv hs_oo hs₀ ht hne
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
    refine tail_integral_sub_le_rates hF hs hs₀_icc (fun _ t ht ↦ ?_) (fun _ t ht ↦ ?_)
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
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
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
    exact (hint_bd.trans (mul_le_mul_of_nonneg_left hm_le hM)).trans hM_le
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

private lemma hasDerivAt_integral_upper_unit {F F₁ : ℝ × ℝ → ℝ}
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
  have hcomp := (hasDerivAt_integral_lower_unit (hF.comp hsub_c.continuousOn hmap)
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

/-- Moving-boundary Leibniz derivative on `(a, b) ⊆ [0, 1]` for lower-triangle integrals. -/
theorem hasDerivAt_integral_lower_on_cell {F F₁ : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaLower) (hF₁ : ContinuousOn F₁ omegaLower)
    (hderiv : ∀ t, 0 ≤ t → ∀ u ∈ Ioo t 1, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {a b w : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hw : w ∈ Ioo a b) :
    HasDerivAt (fun v ↦ ∫ t in a..v, F (v, t)) (F (w, w) + ∫ t in a..w, F₁ (w, t)) w := by
  have hab : 0 < b - a := sub_pos.mpr (hw.1.trans hw.2)
  let φ : ℝ → ℝ := fun σ ↦ a + σ * (b - a)
  let G : ℝ × ℝ → ℝ := fun p ↦ F (φ p.1, φ p.2)
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ (b - a) * F₁ (φ p.1, φ p.2)
  have hφ_maps : ∀ p ∈ omegaLower, (φ p.1, φ p.2) ∈ omegaLower := fun p hp ↦ by
    have h1 : a ≤ φ p.1 := by dsimp [φ]; nlinarith [hp.1.trans hp.2.1]
    have h2 : a ≤ φ p.2 := by dsimp [φ]; nlinarith [hp.1]
    have h3 : φ p.2 ≤ φ p.1 := by dsimp [φ]; nlinarith [hp.2.1]
    have h4 : φ p.1 ≤ b := by dsimp [φ]; nlinarith [hp.2.2]
    exact ⟨ha0.trans h2, h3, h4.trans hb1⟩
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ (φ p.1, φ p.2)) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk
      (continuous_const.add (continuous_snd.mul continuous_const))
  have hderivG : ∀ τ, 0 ≤ τ → ∀ σ ∈ Ioo τ 1, HasDerivAt (fun s ↦ G (s, τ)) (G₁ (σ, τ)) σ := by
    intro τ hτ σ hσ
    have hd := hderiv (φ τ) (ha0.trans (by dsimp [φ]; nlinarith)) (φ σ)
      ⟨by dsimp [φ]; nlinarith [hσ.1], (by dsimp [φ]; nlinarith [hσ.2] : φ σ < b).trans_le hb1⟩
    have hφ_d : HasDerivAt φ (b - a) σ := by
      simpa [φ] using ((hasDerivAt_id σ).mul_const (b - a)).const_add a
    simpa [G, G₁, Function.comp_def, mul_comm] using hd.comp σ hφ_d
  let σ₀ : ℝ := (w - a) / (b - a)
  have hσ₀_oo : σ₀ ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hw.1) hab,
    (div_lt_one hab).mpr (sub_lt_sub_right hw.2 a)⟩
  have hφ_σ₀ : φ σ₀ = w := by dsimp [φ, σ₀]; field_simp [hab.ne']; ring
  have hσ_d : HasDerivAt (fun v ↦ (v - a) / (b - a)) (b - a)⁻¹ w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id w).sub_const a).mul_const (b - a)⁻¹
  have hcomp := ((hasDerivAt_integral_lower_unit (hF.comp hφ_cont.continuousOn hφ_maps)
    (continuousOn_const.mul (hF₁.comp hφ_cont.continuousOn hφ_maps)) hderivG hσ₀_oo).const_mul
    (b - a)).comp w hσ_d
  have hfun : ((fun σ ↦ (b - a) * ∫ τ in (0 : ℝ)..σ, G (σ, τ)) ∘
      fun v ↦ (v - a) / (b - a)) = fun v ↦ ∫ t in a..v, F (v, t) := by
    funext v; dsimp [Function.comp_apply, G, φ]
    have hsc := intervalIntegral.integral_comp_mul_add
      (fun t ↦ F (a + (v - a) / (b - a) * (b - a), t))
      hab.ne' a (a := 0) (b := (v - a) / (b - a))
    rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel, mul_zero, zero_add,
      mul_div_cancel₀ _ hab.ne', sub_add_cancel, smul_eq_mul] at hsc
    rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel]
    have hcongr : (∫ τ in (0 : ℝ)..(v - a) / (b - a), F (v, a + τ * (b - a))) =
        ∫ x in (0 : ℝ)..(v - a) / (b - a), F (v, (b - a) * x + a) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [hcongr, hsc]; field_simp [hab.ne']
  have hval : ((b - a) * (G (σ₀, σ₀) + ∫ τ in (0 : ℝ)..σ₀, G₁ (σ₀, τ))) * (b - a)⁻¹ =
      F (w, w) + ∫ t in a..w, F₁ (w, t) := by
    have hsc := intervalIntegral.integral_comp_mul_add (fun t ↦ F₁ (w, t)) hab.ne' a
      (a := 0) (b := σ₀)
    rw [show (b - a) * σ₀ + a = φ σ₀ by dsimp [φ]; ring, hφ_σ₀, mul_zero, zero_add,
      smul_eq_mul] at hsc
    dsimp [G, G₁]; rw [hφ_σ₀, intervalIntegral.integral_const_mul]
    have hcongr : (∫ τ in (0 : ℝ)..σ₀, F₁ (w, a + τ * (b - a))) =
        ∫ x in (0 : ℝ)..σ₀, F₁ (w, (b - a) * x + a) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [hcongr, hsc]; field_simp [hab.ne']
  change HasDerivAt ((fun σ ↦ (b - a) * ∫ τ in (0 : ℝ)..σ, G (σ, τ)) ∘
      fun v ↦ (v - a) / (b - a))
    (((b - a) * (G (σ₀, σ₀) + ∫ τ in (0 : ℝ)..σ₀, G₁ (σ₀, τ))) * (b - a)⁻¹) w at hcomp
  rwa [hfun, hval] at hcomp

/-- Moving-boundary Leibniz derivative on `(a, b) ⊆ [0, 1]` for upper-triangle integrals. -/
theorem hasDerivAt_integral_upper_on_cell {F F₁ : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F omegaUpper) (hF₁ : ContinuousOn F₁ omegaUpper)
    (hderiv : ∀ t, t ≤ 1 → ∀ u ∈ Ioo 0 t, HasDerivAt (fun s ↦ F (s, t)) (F₁ (u, t)) u)
    {a b w : ℝ} (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hw : w ∈ Ioo a b) :
    HasDerivAt (fun v ↦ ∫ t in v..b, F (v, t)) (-F (w, w) + ∫ t in w..b, F₁ (w, t)) w := by
  have hab : 0 < b - a := sub_pos.mpr (hw.1.trans hw.2)
  let φ : ℝ → ℝ := fun σ ↦ a + σ * (b - a)
  let G : ℝ × ℝ → ℝ := fun p ↦ F (φ p.1, φ p.2)
  let G₁ : ℝ × ℝ → ℝ := fun p ↦ (b - a) * F₁ (φ p.1, φ p.2)
  have hφ_maps : ∀ p ∈ omegaUpper, (φ p.1, φ p.2) ∈ omegaUpper := fun p hp ↦ by
    have h1 : a ≤ φ p.1 := by dsimp [φ]; nlinarith [hp.1]
    have h2 : φ p.1 ≤ φ p.2 := by dsimp [φ]; nlinarith [hp.2.1]
    have h3 : φ p.2 ≤ b := by dsimp [φ]; nlinarith [hp.2.2]
    exact ⟨ha0.trans h1, h2, h3.trans hb1⟩
  have hφ_cont : Continuous (fun p : ℝ × ℝ ↦ (φ p.1, φ p.2)) :=
    (continuous_const.add (continuous_fst.mul continuous_const)).prodMk
      (continuous_const.add (continuous_snd.mul continuous_const))
  have hderivG : ∀ τ, τ ≤ 1 → ∀ σ ∈ Ioo 0 τ, HasDerivAt (fun s ↦ G (s, τ)) (G₁ (σ, τ)) σ := by
    intro τ hτ σ hσ
    have hd := hderiv (φ τ) ((by dsimp [φ]; nlinarith : φ τ ≤ b).trans hb1) (φ σ)
      ⟨ha0.trans_lt (by dsimp [φ]; nlinarith [hσ.1]), by dsimp [φ]; nlinarith [hσ.2]⟩
    have hφ_d : HasDerivAt φ (b - a) σ := by
      simpa [φ] using ((hasDerivAt_id σ).mul_const (b - a)).const_add a
    simpa [G, G₁, Function.comp_def, mul_comm] using hd.comp σ hφ_d
  let σ₀ : ℝ := (w - a) / (b - a)
  have hσ₀_oo : σ₀ ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hw.1) hab,
    (div_lt_one hab).mpr (sub_lt_sub_right hw.2 a)⟩
  have hφ_σ₀ : φ σ₀ = w := by dsimp [φ, σ₀]; field_simp [hab.ne']; ring
  have hσ_d : HasDerivAt (fun v ↦ (v - a) / (b - a)) (b - a)⁻¹ w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id w).sub_const a).mul_const (b - a)⁻¹
  have hcomp := ((hasDerivAt_integral_upper_unit (hF.comp hφ_cont.continuousOn hφ_maps)
    (continuousOn_const.mul (hF₁.comp hφ_cont.continuousOn hφ_maps)) hderivG hσ₀_oo).const_mul
    (b - a)).comp w hσ_d
  have hfun : ((fun σ ↦ (b - a) * ∫ τ in σ..1, G (σ, τ)) ∘
      fun v ↦ (v - a) / (b - a)) = fun v ↦ ∫ t in v..b, F (v, t) := by
    funext v; dsimp [Function.comp_apply, G, φ]
    have hsc := intervalIntegral.integral_comp_mul_add
      (fun t ↦ F (a + (v - a) / (b - a) * (b - a), t))
      hab.ne' a (a := (v - a) / (b - a)) (b := 1)
    rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel, mul_div_cancel₀ _ hab.ne', sub_add_cancel,
      mul_one, sub_add_cancel, smul_eq_mul] at hsc
    rw [div_mul_cancel₀ _ hab.ne', add_sub_cancel]
    have hcongr : (∫ τ in (v - a) / (b - a)..1, F (v, a + τ * (b - a))) =
        ∫ x in (v - a) / (b - a)..1, F (v, (b - a) * x + a) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [hcongr, hsc]; field_simp [hab.ne']
  have hval : ((b - a) * (-G (σ₀, σ₀) + ∫ τ in σ₀..1, G₁ (σ₀, τ))) * (b - a)⁻¹ =
      -F (w, w) + ∫ t in w..b, F₁ (w, t) := by
    have hsc := intervalIntegral.integral_comp_mul_add (fun t ↦ F₁ (w, t)) hab.ne' a
      (a := σ₀) (b := 1)
    rw [show (b - a) * σ₀ + a = φ σ₀ by dsimp [φ]; ring, hφ_σ₀, mul_one, sub_add_cancel,
      smul_eq_mul] at hsc
    dsimp [G, G₁]; rw [hφ_σ₀, intervalIntegral.integral_const_mul]
    have hcongr : (∫ τ in σ₀..1, F₁ (w, a + τ * (b - a))) =
        ∫ x in σ₀..1, F₁ (w, (b - a) * x + a) :=
      intervalIntegral.integral_congr fun τ _ ↦ by ring_nf
    rw [hcongr, hsc]; field_simp [hab.ne']
  change HasDerivAt ((fun σ ↦ (b - a) * ∫ τ in σ..1, G (σ, τ)) ∘
      fun v ↦ (v - a) / (b - a))
    (((b - a) * (-G (σ₀, σ₀) + ∫ τ in σ₀..1, G₁ (σ₀, τ))) * (b - a)⁻¹) w at hcomp
  rwa [hfun, hval] at hcomp

/-- Interior derivative of `fredholmLInfToCont hκ u` equals `kernelDerivTerm0 κ₁ κ₂ u`. -/
theorem hasDerivAt_fredholmLInfToCont_unitIcc {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one s))
      (kernelDerivTerm0 κ₁ κ₂ u s₀) s₀ := by
  have h1le : 1 + 0 ≤ 2 * r + 2 := by omega
  have hF₁ :=
    partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1 (by exact_mod_cast h1le)
  have hF₂ :=
    partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1 (by exact_mod_cast h1le)
  have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) h1le
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
  let ε' : ℝ := ε / (4 * (‖u‖ + 1))
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaLower.uniformContinuousOn_of_continuous hF₁) ε' (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hδ₂_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_omegaUpper.uniformContinuousOn_of_continuous hF₂) ε' (div_pos hε (by positivity))
  let δ : ℝ := min (min δ₁ δ₂) (min (min s₀ (1 - s₀)) (ε / (4 * (C₁ * ‖u‖ + 1))))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂)
    (lt_min (lt_min hs₀.1 (sub_pos.mpr hs₀.2)) (div_pos hε (by positivity)))
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {s} hs_dist ↦ ?_⟩
  have hs_oo : s ∈ Ioo 0 1 := by
    have h1 := abs_lt.mp <|
      (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨by linarith [min_le_left s₀ (1 - s₀)], by linarith [min_le_right s₀ (1 - s₀)]⟩
  have hs : s ∈ unitIcc := Ioo_subset_Icc_self hs_oo
  have hs₀_icc : s₀ ∈ unitIcc := Ioo_subset_Icc_self hs₀
  have hle1 : |s - s₀| < δ₁ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : |s - s₀| < δ₂ :=
    (Real.dist_eq s s₀ ▸ hs_dist).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hCu_le : C₁ * ‖u‖ * |s - s₀| ≤ ε / 4 := by
    have h1 : |s - s₀| ≤ ε / (4 * (C₁ * ‖u‖ + 1)) :=
      (Real.dist_eq s s₀ ▸ hs_dist).le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
  let m : ℝ := min s s₀; let M : ℝ := max s s₀
  have hm0 : 0 < m := lt_min hs_oo.1 hs₀.1
  have hM1 : M < 1 := max_lt hs_oo.2 hs₀.2
  have hmM : m ≤ M := min_le_max
  have hval (v : ℝ) (hv : v ∈ unitIcc) :
      fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one v) =
        (∫ t in (0 : ℝ)..v, κ₁ (v, t) * u t) + (∫ t in v..1, κ₂ (v, t) * u t) := by
    rw [fredholmLInfToCont_apply]; simp only [Set.projIcc_of_mem zero_le_one hv]
    exact integral_unitIcc_greensPiecewiseKernel_mul hκ.1.continuousOn hκ.2.1.continuousOn u hv
  have hint_κ₁ {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc 0 v) (hb : b ∈ Icc 0 v) :=
    intervalIntegrable_lower_mul hκ.1.continuousOn u hv ha hb
  have hint_κ₂ {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc v 1) (hb : b ∈ Icc v 1) :=
    intervalIntegrable_upper_mul hκ.2.1.continuousOn u hv ha hb
  have hint_d₁ {a b : ℝ} (ha : a ∈ Icc 0 s₀) (hb : b ∈ Icc 0 s₀) :=
    intervalIntegrable_lower_mul hF₁ u hs₀_icc ha hb
  have hint_d₂ {a b : ℝ} (ha : a ∈ Icc s₀ 1) (hb : b ∈ Icc s₀ 1) :=
    intervalIntegrable_upper_mul hF₂ u hs₀_icc ha hb
  have hd₁ (t : ℝ) (ht : 0 ≤ t) (v : ℝ) (hv : v ∈ Ioo t 1) :
      HasDerivAt (fun w ↦ κ₁ (w, t)) (partialDerivWithin2D 1 0 κ₁ omegaLower (v, t)) v := by
    simpa [partialDerivWithin2D_zero_zero] using
      hasDerivAt_partialDerivWithin2D_lower hκ (j := 0) (k := 0) (by omega) ht hv
  have hd₂ (t : ℝ) (ht : t ≤ 1) (v : ℝ) (hv : v ∈ Ioo 0 t) :
      HasDerivAt (fun w ↦ κ₂ (w, t)) (partialDerivWithin2D 1 0 κ₂ omegaUpper (v, t)) v := by
    simpa [partialDerivWithin2D_zero_zero] using
      hasDerivAt_partialDerivWithin2D_upper hκ (j := 0) (k := 0) (by omega) ht hv
  have hp1 : |∫ t in (0 : ℝ)..m,
      (κ₁ (s, t) - κ₁ (s₀, t) - (s - s₀) * partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * u t| ≤
      (ε / 4) * ‖s - s₀‖ := by
    refine (norm_integral_mul_unitLInf_colloc_le (M := ε' * ‖s - s₀‖) hm0.le le_rfl
      (hmM.trans hM1.le) (by positivity) u fun t ht ↦ ?_).trans ?_
    · rcases eq_or_ne s s₀ with rfl | hne; · simp
      have hmv : ∃ ξ, (ξ, t) ∈ omegaLower ∧ |ξ - s₀| < |s - s₀| ∧
          κ₁ (s, t) - κ₁ (s₀, t) = partialDerivWithin2D 1 0 κ₁ omegaLower (ξ, t) * (s - s₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₁ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (v, t)) hlt
            (hκ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hv.1),
                hv.2.trans hs₀_icc.2⟩)
            (fun v hv ↦ hd₁ t ht.1.le v
              ⟨ht.2.trans_lt ((min_le_left s s₀).trans_lt hv.1), hv.2.trans hs₀.2⟩)
          refine ⟨ξ, ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hξ.1.le),
            hξ.2.le.trans hs₀_icc.2⟩, ?_, by rw [hξ_eq]; field_simp; ring⟩
          rw [abs_sub_comm ξ s₀, abs_of_pos (sub_pos.mpr hξ.2), abs_sub_comm s s₀,
            abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.1]
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₁ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (v, t)) hlt
            (hκ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨ht.1.le, ht.2.trans ((min_le_right s s₀).trans hv.1), hv.2.trans hs.2⟩)
            (fun v hv ↦ hd₁ t ht.1.le v
              ⟨ht.2.trans_lt ((min_le_right s s₀).trans_lt hv.1), hv.2.trans hs_oo.2⟩)
          refine ⟨ξ, ⟨ht.1.le, ht.2.trans ((min_le_right s s₀).trans hξ.1.le),
            hξ.2.le.trans hs.2⟩, ?_, by rw [hξ_eq]; field_simp⟩
          rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2]
      obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ := hmv
      have hd : dist (ξ, t) (s₀, t) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact hξ_dist.trans hle1
      have hdiff : |partialDerivWithin2D 1 0 κ₁ omegaLower (ξ, t) -
          partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)| ≤ ε' :=
        (Real.dist_eq _ _ ▸ hδ₁_uc (ξ, t) hξ_mem (s₀, t)
          ⟨ht.1.le, ht.2.trans (min_le_right _ _), hs₀_icc.2⟩ hd).le
      rw [show κ₁ (s, t) - κ₁ (s₀, t) -
            (s - s₀) * partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t) =
          (partialDerivWithin2D 1 0 κ₁ omegaLower (ξ, t) -
            partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * (s - s₀) by rw [hξ_eq]; ring,
        abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    · rw [sub_zero, Real.norm_eq_abs]
      have hε'_u : ε' * ‖u‖ ≤ ε / 4 := by
        dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      have hm1 : m ≤ 1 := hmM.trans hM1.le
      calc ε' * |s - s₀| * ‖u‖ * m
          = (ε' * ‖u‖) * m * |s - s₀| := by ring
        _ ≤ (ε / 4) * 1 * |s - s₀| := by gcongr
        _ = ε / 4 * |s - s₀| := by ring
  have hp2 : |∫ t in M..1,
      (κ₂ (s, t) - κ₂ (s₀, t) - (s - s₀) * partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * u t| ≤
      (ε / 4) * ‖s - s₀‖ := by
    refine (norm_integral_mul_unitLInf_colloc_le
      (g := fun t ↦ κ₂ (s, t) - κ₂ (s₀, t) -
        (s - s₀) * partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t))
      (M := ε' * ‖s - s₀‖) hM1.le (hm0.le.trans hmM) le_rfl (by positivity) u
        fun t ht ↦ ?_).trans ?_
    · rcases eq_or_ne s s₀ with rfl | hne; · simp
      obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ :=
        mvt_upper_rates hκ.2.1.continuousOn hd₂ hs_oo hs₀ ht hne
      have hd : dist (ξ, t) (s₀, t) < δ₂ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact hξ_dist.trans hle2
      have hdiff : |partialDerivWithin2D 1 0 κ₂ omegaUpper (ξ, t) -
          partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)| ≤ ε' :=
        (Real.dist_eq _ _ ▸ hδ₂_uc (ξ, t) hξ_mem (s₀, t)
          ⟨hs₀_icc.1, (le_max_right _ _).trans ht.1.le, ht.2⟩ hd).le
      rw [show κ₂ (s, t) - κ₂ (s₀, t) -
            (s - s₀) * partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t) =
          (partialDerivWithin2D 1 0 κ₂ omegaUpper (ξ, t) -
            partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * (s - s₀) by rw [hξ_eq]; ring,
        abs_mul]
      exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
    · rw [Real.norm_eq_abs]
      have hε'_u : ε' * ‖u‖ ≤ ε / 4 := by
        dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      have h1M : 1 - M ≤ 1 := by linarith [hm0.le.trans hmM]
      have h1 : (ε' * ‖u‖) * (1 - M) ≤ ε / 4 :=
        (mul_le_of_le_one_right (by positivity) h1M).trans hε'_u
      exact ((mul_le_mul_of_nonneg_right h1 (abs_nonneg (s - s₀))).trans_eq' (by ring))
  have hp3 : |(∫ t in m..s, κ₁ (s, t) * u t) + (∫ t in s..M, κ₂ (s, t) * u t) -
      ((∫ t in m..s₀, κ₁ (s₀, t) * u t) + ∫ t in s₀..M, κ₂ (s₀, t) * u t)| ≤
      (ε / 4) * ‖s - s₀‖ := by
    rw [Real.norm_eq_abs]
    rcases le_total s s₀ with hss₀ | hs₀s
    · dsimp only [m, M]
      rw [min_eq_left hss₀, max_eq_right hss₀, intervalIntegral.integral_same, zero_add,
        intervalIntegral.integral_same, add_zero,
        ← intervalIntegral.integral_sub (hint_κ₂ hs ⟨le_rfl, hs.2⟩ ⟨hss₀, hs₀_icc.2⟩)
          (hint_κ₁ hs₀_icc ⟨hs.1, hss₀⟩ ⟨hs₀_icc.1, le_rfl⟩)]
      have hle := norm_integral_mul_unitLInf_colloc_le
        (g := fun t ↦ κ₂ (s, t) - κ₁ (s₀, t)) (M := C₁ * |s - s₀|)
        hss₀ hs.1 hs₀_icc.2 (by positivity) u fun t ht ↦ by
          have hkeq : greensPiecewiseKernel κ₁ κ₂ s t - greensPiecewiseKernel κ₁ κ₂ s₀ t =
              κ₂ (s, t) - κ₁ (s₀, t) := by
            rw [greensPiecewiseKernel_of_gt κ₁ κ₂ ht.1, greensPiecewiseKernel_of_le κ₁ κ₂ ht.2]
          rw [← hkeq]
          exact abs_greensKernel_fst_sub_le hκ hs hs₀_icc ⟨hs.1.trans ht.1.le, ht.2.trans hs₀_icc.2⟩
      simp_rw [sub_mul] at hle
      refine hle.trans ?_
      rw [show s₀ - s = |s - s₀| from (by rw [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub])]
      exact ((mul_le_mul_of_nonneg_right hCu_le (abs_nonneg _)).trans_eq' (by ring))
    · dsimp only [m, M]
      rw [min_eq_right hs₀s, max_eq_left hs₀s, intervalIntegral.integral_same, add_zero,
        intervalIntegral.integral_same, zero_add,
        ← intervalIntegral.integral_sub (hint_κ₁ hs ⟨hs₀_icc.1, hs₀s⟩ ⟨hs.1, le_rfl⟩)
          (hint_κ₂ hs₀_icc ⟨le_rfl, hs₀_icc.2⟩ ⟨hs₀s, hs.2⟩)]
      have hle := norm_integral_mul_unitLInf_colloc_le
        (g := fun t ↦ κ₁ (s, t) - κ₂ (s₀, t)) (M := C₁ * |s - s₀|)
        hs₀s hs₀_icc.1 hs.2 (by positivity) u fun t ht ↦ by
          have hkeq : greensPiecewiseKernel κ₁ κ₂ s t - greensPiecewiseKernel κ₁ κ₂ s₀ t =
              κ₁ (s, t) - κ₂ (s₀, t) := by
            rw [greensPiecewiseKernel_of_le κ₁ κ₂ ht.2, greensPiecewiseKernel_of_gt κ₁ κ₂ ht.1]
          rw [← hkeq]
          exact abs_greensKernel_fst_sub_le hκ hs hs₀_icc ⟨hs₀_icc.1.trans ht.1.le, ht.2.trans hs.2⟩
      simp_rw [sub_mul] at hle
      refine hle.trans ?_
      rw [show s - s₀ = |s - s₀| from (abs_of_nonneg (sub_nonneg.mpr hs₀s)).symm]
      exact ((mul_le_mul_of_nonneg_right hCu_le (abs_nonneg _)).trans_eq' (by ring))
  have hp4 : |(-((s - s₀) * ((∫ t in m..s₀, partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t) * u t) +
      ∫ t in s₀..M, partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t) * u t)))| ≤
      (ε / 4) * ‖s - s₀‖ := by
    rw [abs_neg, abs_mul, Real.norm_eq_abs, mul_comm (ε / 4)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_total s s₀ with hss₀ | hs₀s
    · dsimp only [m, M]
      rw [min_eq_left hss₀, max_eq_right hss₀, intervalIntegral.integral_same, add_zero]
      refine (norm_integral_mul_unitLInf_colloc_le hss₀ hs.1 hs₀_icc.2 hC₁ u fun t ht ↦
        hbd.1 (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀_icc.2⟩).trans ?_
      rwa [show s₀ - s = |s - s₀| from (by rw [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub])]
    · dsimp only [m, M]
      rw [min_eq_right hs₀s, max_eq_left hs₀s, intervalIntegral.integral_same, zero_add]
      refine (norm_integral_mul_unitLInf_colloc_le hs₀s hs₀_icc.1 hs.2 hC₁ u fun t ht ↦
        hbd.2 (s₀, t) ⟨hs₀_icc.1, ht.1.le, ht.2.trans hs.2⟩).trans ?_
      rwa [show s - s₀ = |s - s₀| from (abs_of_nonneg (sub_nonneg.mpr hs₀s)).symm]
  rw [hval s hs, hval s₀ hs₀_icc, kernelDerivTerm0, Real.norm_eq_abs,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_κ₁ hs ⟨le_rfl, hs.1⟩ ⟨hm0.le, min_le_left s s₀⟩)
      (hint_κ₁ hs ⟨hm0.le, min_le_left s s₀⟩ ⟨hs.1, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_κ₂ hs ⟨le_rfl, hs.2⟩ ⟨le_max_left s s₀, hM1.le⟩)
      (hint_κ₂ hs ⟨le_max_left s s₀, hM1.le⟩ ⟨hs.2, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_κ₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ ⟨hm0.le, min_le_right s s₀⟩)
      (hint_κ₁ hs₀_icc ⟨hm0.le, min_le_right s s₀⟩ ⟨hs₀_icc.1, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_κ₂ hs₀_icc ⟨le_rfl, hs₀_icc.2⟩ ⟨le_max_right s s₀, hM1.le⟩)
      (hint_κ₂ hs₀_icc ⟨le_max_right s s₀, hM1.le⟩ ⟨hs₀_icc.2, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_d₁ ⟨le_rfl, hs₀_icc.1⟩ ⟨hm0.le, min_le_right s s₀⟩)
      (hint_d₁ ⟨hm0.le, min_le_right s s₀⟩ ⟨hs₀_icc.1, le_rfl⟩),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hint_d₂ ⟨le_rfl, hs₀_icc.2⟩ ⟨le_max_right s s₀, hM1.le⟩)
      (hint_d₂ ⟨le_max_right s s₀, hM1.le⟩ ⟨hs₀_icc.2, le_rfl⟩)]
  have hsub1 : (∫ t in (0 : ℝ)..m, κ₁ (s, t) * u t) - (∫ t in (0 : ℝ)..m, κ₁ (s₀, t) * u t) -
      (s - s₀) * (∫ t in (0 : ℝ)..m, partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t) * u t) =
      ∫ t in (0 : ℝ)..m, (κ₁ (s, t) - κ₁ (s₀, t) -
        (s - s₀) * partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * u t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_κ₁ hs ⟨le_rfl, hs.1⟩ ⟨hm0.le, min_le_left s s₀⟩)
        (hint_κ₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ ⟨hm0.le, min_le_right s s₀⟩),
      ← intervalIntegral.integral_sub
        ((hint_κ₁ hs ⟨le_rfl, hs.1⟩ ⟨hm0.le, min_le_left s s₀⟩).sub
          (hint_κ₁ hs₀_icc ⟨le_rfl, hs₀_icc.1⟩ ⟨hm0.le, min_le_right s s₀⟩))
        ((hint_d₁ ⟨le_rfl, hs₀_icc.1⟩ ⟨hm0.le, min_le_right s s₀⟩).const_mul (s - s₀))]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hsub2 : (∫ t in M..1, κ₂ (s, t) * u t) - (∫ t in M..1, κ₂ (s₀, t) * u t) -
      (s - s₀) * (∫ t in M..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t) * u t) =
      ∫ t in M..1, (κ₂ (s, t) - κ₂ (s₀, t) -
        (s - s₀) * partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * u t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_κ₂ hs ⟨le_max_left s s₀, hM1.le⟩ ⟨hs.2, le_rfl⟩)
        (hint_κ₂ hs₀_icc ⟨le_max_right s s₀, hM1.le⟩ ⟨hs₀_icc.2, le_rfl⟩),
      ← intervalIntegral.integral_sub
        ((hint_κ₂ hs ⟨le_max_left s s₀, hM1.le⟩ ⟨hs.2, le_rfl⟩).sub
          (hint_κ₂ hs₀_icc ⟨le_max_right s s₀, hM1.le⟩ ⟨hs₀_icc.2, le_rfl⟩))
        ((hint_d₂ ⟨le_max_right s s₀, hM1.le⟩ ⟨hs₀_icc.2, le_rfl⟩).const_mul (s - s₀))]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have h_rearr : ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d : ℝ,
      (a1 + a2) + (a3 + a4) - ((b1 + b2) + (b3 + b4)) - d * ((c1 + c2) + (c3 + c4)) =
        ((a1 - b1 - d * c1) + (a4 - b4 - d * c4)) + ((a2 + a3) - (b2 + b3)) +
          (-(d * (c2 + c3))) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  rw [smul_eq_mul, h_rearr, hsub1, hsub2]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)
  refine htri.trans ?_
  rw [Real.norm_eq_abs] at hp1 hp2 hp3 hp4 ⊢; linarith

/-- `C^1([0, 1])` regularity of `fredholmLInfToCont hκ u` for any `u ∈ L^\infty([0, 1])`. -/
theorem contDiffOn_one_fredholmLInfToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    ContDiffOn ℝ 1 (fun s ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one s)) unitIcc :=
  TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun q ↦ if q = 0 then fun s ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one s)
      else kernelDerivTerm0 κ₁ κ₂ u)
    (fun _ _ ↦ rfl)
    (fun q hq ↦ by
      rcases q with _ | q
      · exact ((fredholmLInfToCont hκ u).continuous.comp continuous_projIcc).continuousOn
      · obtain rfl : q = 0 := by omega
        exact continuousOn_kernelDerivTerm0 hκ u)
    (fun q hq s hs ↦ by
      obtain rfl : q = 0 := by omega
      exact hasDerivAt_fredholmLInfToCont_unitIcc hκ u hs)

/-- `iteratedDerivWithin 1` of `fredholmLInfToCont hκ u` on `[0, 1]` equals `kernelDerivTerm0`. -/
theorem iteratedDerivWithin_one_fredholmLInfToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) {s : ℝ} (hs : s ∈ unitIcc) :
    iteratedDerivWithin 1 (fun w ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one w))
      unitIcc s = kernelDerivTerm0 κ₁ κ₂ u s := by
  have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    ((fredholmLInfToCont hκ u).continuous.comp continuous_projIcc).continuousOn
    (continuousOn_kernelDerivTerm0 hκ u)
    (fun _ hw ↦ hasDerivAt_fredholmLInfToCont_unitIcc hκ u hw) hs
  rw [iteratedDerivWithin_one]; exact hd.derivWithin (uniqueDiffOn_unitIcc s hs)

private lemma partialDerivWithin2D_zero_one_one_zero {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S)
    (hclosed : S ⊆ closure (interior S)) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f S)
    {p : ℝ × ℝ} (hp : p ∈ S) :
    partialDerivWithin2D 0 1 (partialDerivWithin2D 1 0 f S) S p =
      partialDerivWithin2D 1 1 f S p := by
  let v₁₀ : Fin (1 + 0) → ℝ × ℝ :=
    Fin.append (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) (fun _ : Fin 0 ↦ ((0 : ℝ), (1 : ℝ)))
  have heq10 : partialDerivWithin2D 1 0 f S =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) ↦ ℝ × ℝ) ℝ v₁₀) ∘
        iteratedFDerivWithin ℝ (1 + 0) f S :=
    funext fun q ↦ partialDerivWithin2D_def 1 0 f S q
  have hsymm : IsSymmSndFDerivWithinAt ℝ f S p :=
    (hf p hp).isSymmSndFDerivWithinAt minSmoothness_of_isRCLikeNormedField.le hs (hclosed hp) hp
  rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply (hs p hp)]
  let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) ↦ ℝ × ℝ) ℝ v₁₀
  change fderivWithin ℝ (eval ∘ iteratedFDerivWithin ℝ (1 + 0) f S) S p ((0 : ℝ), (1 : ℝ)) = _
  have hdiff : DifferentiableWithinAt ℝ (iteratedFDerivWithin ℝ (1 + 0) f S) S p :=
    hf.differentiableOn_iteratedFDerivWithin (by norm_num : ((1 + 0 : ℕ) : ℕ∞ω) < 2) hs p hp
  rw [(eval.hasFDerivAt.comp_hasFDerivWithinAt p hdiff.hasFDerivWithinAt).fderivWithin (hs p hp)]
  change eval (fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ))) = _
  have hv₁₀ : v₁₀ = fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)) :=
    funext fun i ↦ Fin.cases rfl (fun j ↦ j.elim0) i
  have h1 : fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ))
      (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) =
      fderivWithin ℝ (fderivWithin ℝ f S) S p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    have h_eq : EqOn (iteratedFDerivWithin ℝ 1 f S)
        ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm ∘ fderivWithin ℝ f S) S :=
      fun q hq ↦ ContinuousMultilinearMap.ext fun m ↦ iteratedFDerivWithin_one_apply (hs q hq) m
    rw [fderivWithin_congr h_eq (h_eq hp), LinearIsometryEquiv.comp_fderivWithin _ (hs p hp)]
    simp
  have h2 : partialDerivWithin2D 1 1 f S p =
      fderivWithin ℝ (fderivWithin ℝ f S) S p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    rw [partialDerivWithin2D_def, iteratedFDerivWithin_two_apply f hs hp]; rfl
  change fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ)) v₁₀ = _
  rw [hv₁₀, h1, h2, hsymm ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))]

/-- `O(h^2)` bound on the first derivative `(K (I - Q_n) x)'` at `r = 0`. -/
theorem abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel 0 κ₁ κ₂) {n : ℕ} (hn : 1 ≤ n) (x : C(unitIcc, ℝ))
    (hx : ContDiffOn ℝ 2 (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc)
    {s : ℝ} (hs : s ∈ unitIcc) :
    |iteratedDerivWithin 1 (fun w ↦
        fredholmLInfToCont hκ ((1 - interpProjLInf n 0 hn) (unitContToLInf x))
          (Set.projIcc 0 1 zero_le_one w)) unitIcc s| ≤
      2 * greensKernelConst 0 κ₁ κ₂ * normC2r2 0 x * (meshStep n) ^ 2 := by
  let u : UnitLInf := (1 - interpProjUnitLInf n 0 hn) (unitContToLInf x)
  let f : ℝ → ℝ := fun t ↦ x (Set.projIcc 0 1 zero_le_one t)
  let ell₁ := partialDerivWithin2D 1 0 κ₁ omegaLower
  let ell₂ := partialDerivWithin2D 1 0 κ₂ omegaUpper
  have hF₁ := partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1
    (by omega : 1 + 0 ≤ 2 * 0 + 2)
  have hF₂ := partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1
    (by omega : 1 + 0 ≤ 2 * 0 + 2)
  have h_eq : (∫ t in (0 : ℝ)..1, greensPiecewiseKernel ell₁ ell₂ s t * u t) =
      ∫ t in (0 : ℝ)..1,
        greensPiecewiseKernel ell₁ ell₂ s t * (f t - interpProjFun n 0 hn f t) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
        (unitContToLInf_sub_interpProj_ae_eq (r := 0) hn x))] with t ht ht_ioc
    rw [ht ht_ioc]
  rw [show ((1 - interpProjLInf n 0 hn) (unitContToLInf x)) = u from rfl,
    iteratedDerivWithin_one_fredholmLInfToCont hκ u hs, kernelDerivTerm0,
    ← integral_unitIcc_greensPiecewiseKernel_mul hF₁ hF₂ u hs, h_eq]
  have hbd10 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) (by omega)
  have hbd11 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 1) (by omega)
  exact abs_integral_greensPiecewiseKernel_sub_interpProj_le (r := 0)
    (by
      simpa using partialDerivWithin2D_contDiffOn (m := 2) (j := 1) (k := 0)
        uniqueDiffOn_omegaLower hκ.1 (by omega))
    (by
      simpa using partialDerivWithin2D_contDiffOn (m := 2) (j := 1) (k := 0)
        uniqueDiffOn_omegaUpper hκ.2.1 (by omega))
    (greensKernelConst_nonneg 0 κ₁ κ₂) hbd10.1 hbd10.2
    (fun p hp ↦ by
      rw [partialDerivWithin2D_zero_one_one_zero uniqueDiffOn_omegaLower
        omegaLower_subset_closure_interior hκ.1 hp]
      exact hbd11.1 p hp)
    (fun p hp ↦ by
      rw [partialDerivWithin2D_zero_one_one_zero uniqueDiffOn_omegaUpper
        omegaUpper_subset_closure_interior hκ.2.1 hp]
      exact hbd11.2 p hp)
    hn x hx hs

/-- Unconditional `O(h^3)` bound on `‖K (I - Q_n) K (I - Q_n) x‖` at `r = 0`. -/
theorem norm_fredholmLInfOp_sub_interpProj_sq_r0_le_three
    {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel 0 κ₁ κ₂) :
    ∃ C > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : C(unitIcc, ℝ)),
      ContDiffOn ℝ 2 (fun t ↦ x (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      ‖fredholmLInfOp hκ ((1 - interpProjLInf n 0 hn)
          (unitContToLInf (fredholmLInfToCont hκ
            ((1 - interpProjLInf n 0 hn) (unitContToLInf x)))))‖ ≤
        C * normC2r2 0 x * (meshStep n) ^ 3 := by
  obtain ⟨C₄, hC₄_pos, hC₄⟩ := exists_interpProjLInf_error_const 0 1 le_rfl (by omega)
  let C₁ : ℝ := greensKernelConst 0 κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg 0 κ₁ κ₂
  refine ⟨2 * C₄ * C₁ ^ 2 + 1, by positivity, fun n hn x hx ↦ ?_⟩
  let z : C(unitIcc, ℝ) :=
    fredholmLInfToCont hκ ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf x))
  have hq_le := norm_sub_interpProj_unitContToLInf_le hn le_rfl (by omega) hC₄_pos hC₄ z
    (contDiffOn_one_fredholmLInfToCont hκ _)
    (fun s hs ↦ abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le hκ hn x hx hs)
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hNx : 0 ≤ normC2r2 0 x := normC2r2_nonneg 0 x
  calc ‖fredholmLInfOp hκ ((1 - interpProjUnitLInf n 0 hn) (unitContToLInf z))‖
      ≤ ‖fredholmLInfOp hκ‖ * ‖(1 - interpProjUnitLInf n 0 hn) (unitContToLInf z)‖ :=
        (fredholmLInfOp hκ).le_opNorm _
    _ ≤ C₁ * (C₄ * (2 * C₁ * normC2r2 0 x * (meshStep n) ^ 2) * (meshStep n) ^ 1) :=
        mul_le_mul (norm_fredholmLInfOp_le_const hκ) hq_le (norm_nonneg _) hC₁
    _ = 2 * C₄ * C₁ ^ 2 * normC2r2 0 x * (meshStep n) ^ 3 := by
        rw [pow_one, show (3 : ℕ) = 2 + 1 by omega, pow_succ]; ring
    _ ≤ (2 * C₄ * C₁ ^ 2 + 1) * normC2r2 0 x * (meshStep n) ^ 3 := by
        have : 0 ≤ normC2r2 0 x * (meshStep n) ^ 3 := by positivity
        nlinarith

end Papers.arxiv_2602_16191

end
