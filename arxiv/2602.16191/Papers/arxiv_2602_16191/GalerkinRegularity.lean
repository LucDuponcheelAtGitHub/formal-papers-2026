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

public import Papers.arxiv_2602_16191.GalerkinBounds
public import Papers.arxiv_2602_16191.GreensRegularity
import Papers.arxiv_2602_16191.PiecewisePolyProjections

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Derivative and $C^1$ Bounds for Galerkin Remainders of Green's Kernels

Helper regularity and superconvergence bounds for $\mathcal{K}(I - P_n)\psi$ used in
`GalerkinRates.lean`:

* `kernelDerivTerm`: formal derivative of $\mathcal{K} u$ on $L^\infty([0, 1])$.
* `contDiffOn_and_iteratedDerivWithin_fredholmLInfToCont`: $C^1([0, 1])$ regularity of
  $\mathcal{K} u$ for $u \in L^\infty([0, 1])$.
* `iteratedDerivWithin_one_fredholmLInfToCont_sub_orthoProj_le`: $O(h^2)$ bound on
  $(\mathcal{K}(I - P_n)\psi)'$ for $\psi \in C^1([0, 1])$.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Interval Polynomial Real

namespace Papers.arxiv_2602_16191

/-! ### 1. Derivative of $\mathcal{K} u$ on $L^\infty$ and $C^1$ Bound for
$\mathcal{K}(I - P_n)\psi$ -/

/-- Formal first derivative $(\mathcal{K}u)'(s)$ for $u \in L^\infty([0, 1])$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def kernelDerivTerm (κ₁ κ₂ : ℝ × ℝ → ℝ) (u : UnitLInf) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) +
    (∫ t in s..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t)

/-- Unfolding lemma for `kernelDerivTerm`. -/
theorem kernelDerivTerm_def (κ₁ κ₂ : ℝ × ℝ → ℝ) (u : UnitLInf) (s : ℝ) :
    kernelDerivTerm κ₁ κ₂ u s =
      (∫ t in (0 : ℝ)..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) +
        (∫ t in s..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t) := rfl

private lemma intervalIntegrable_unitLInf_here (u : UnitLInf) :
    IntervalIntegrable (u : ℝ → ℝ) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
    ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
  exact ((Lp.memLp u).integrable (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn

private lemma intervalIntegrable_lower_mul {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaLower)
    (u : UnitLInf) {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc 0 v) (hb : b ∈ Icc 0 v) :
    IntervalIntegrable (fun t ↦ F (v, t) * u t) volume a b :=
  ((intervalIntegrable_unitLInf_here u).mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨ha.1, ha.2.trans hv.2⟩))
      (mem_uIcc.mpr (Or.inl ⟨hb.1, hb.2.trans hv.2⟩)))).continuousOn_mul
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨(uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2, hv.2⟩)

private lemma intervalIntegrable_upper_mul {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F omegaUpper)
    (u : UnitLInf) {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc v 1) (hb : b ∈ Icc v 1) :
    IntervalIntegrable (fun t ↦ F (v, t) * u t) volume a b :=
  ((intervalIntegrable_unitLInf_here u).mono_set
    (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨hv.1.trans ha.1, ha.2⟩))
      (mem_uIcc.mpr (Or.inl ⟨hv.1.trans hb.1, hb.2⟩)))).continuousOn_mul
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hv.1, (uIcc_subset_Icc ha hb ht).1, (uIcc_subset_Icc ha hb ht).2⟩)

/-- Integral bound `|∫_a^b g(t) u(t) dt| ≤ M ‖u‖_{L^∞} (b - a)` for bounded `g`. -/
theorem norm_integral_mul_unitLInf_le {g : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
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

private lemma continuousOn_kernelDerivTerm {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    ContinuousOn (kernelDerivTerm κ₁ κ₂ u) unitIcc := by
  have h1le : 1 + 0 ≤ 2 * r + 2 := by omega
  have hF₁ :=
    partialDerivWithin2D_continuousOn uniqueDiffOn_omegaLower hκ.1 (by exact_mod_cast h1le)
  have hF₂ :=
    partialDerivWithin2D_continuousOn uniqueDiffOn_omegaUpper hκ.2.1 (by exact_mod_cast h1le)
  have hbd := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) h1le
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have hc1 : ContinuousOn (fun s ↦
      ∫ t in (0 : ℝ)..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) unitIcc := by
    rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
    let ε' : ℝ := ε / (3 * (‖u‖ + 1))
    obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_omegaLower.uniformContinuousOn_of_continuous hF₁) ε' (div_pos hε (by positivity))
    refine ⟨min δ₁ (ε / (3 * (C₁ * ‖u‖ + 1))),
      lt_min hδ₁ (div_pos hε (by positivity)), fun s hs hdist ↦ ?_⟩
    let m : ℝ := min s s₀; have hm0 : 0 ≤ m := le_min hs.1 hs₀.1
    have h1 : |∫ t in (0 : ℝ)..m, (partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) -
        partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * u t| ≤ ε / 3 := by
      have hle := norm_integral_mul_unitLInf_le (M := ε') hm0 le_rfl ((min_le_left s s₀).trans hs.2)
        (by positivity) u fun t ht ↦ by
          have hd : dist (s, t) (s₀, t) < δ₁ := by
            rw [Prod.dist_eq, dist_self]; exact max_lt (hdist.trans_le (min_le_left _ _)) hδ₁
          exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨ht.1.le, ht.2.trans (min_le_left _ _), hs.2⟩
            (s₀, t) ⟨ht.1.le, ht.2.trans (min_le_right _ _), hs₀.2⟩ hd).le
      refine hle.trans ?_
      rw [sub_zero]
      have hm1 : m ≤ 1 := (min_le_left s s₀).trans hs.2
      have hε'_u : ε' * ‖u‖ ≤ ε / 3 := by
        dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      nlinarith [norm_nonneg u, div_pos hε (by positivity : (0 : ℝ) < 3 * (‖u‖ + 1))]
    have h2 : |(∫ t in m..s, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) -
        (∫ t in m..s₀, partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t) * u t)| ≤ ε / 3 := by
      have hdist_le : |s - s₀| ≤ ε / (3 * (C₁ * ‖u‖ + 1)) :=
        (Real.dist_eq s s₀ ▸ hdist).le.trans (min_le_right _ _)
      have hCu : C₁ * ‖u‖ * |s - s₀| ≤ ε / 3 := by
        refine (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      rcases le_total s s₀ with hss₀ | hs₀s
      · dsimp only [m]; rw [min_eq_left hss₀, intervalIntegral.integral_same, zero_sub, abs_neg]
        refine (norm_integral_mul_unitLInf_le hss₀ hs.1 hs₀.2 hC₁ u fun t ht ↦
          hbd.1 (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀.2⟩).trans ?_
        rwa [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub] at hCu
      · dsimp only [m]; rw [min_eq_right hs₀s, intervalIntegral.integral_same, sub_zero]
        refine (norm_integral_mul_unitLInf_le hs₀s hs₀.1 hs.2 hC₁ u fun t ht ↦
          hbd.1 (s, t) ⟨hs₀.1.trans ht.1.le, ht.2, hs.2⟩).trans ?_
        rwa [abs_of_nonneg (sub_nonneg.mpr hs₀s)] at hCu
    have hint_s {a b : ℝ} (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) :=
      intervalIntegrable_lower_mul hF₁ u hs ha hb
    have hint_s₀ {a b : ℝ} (ha : a ∈ Icc 0 s₀) (hb : b ∈ Icc 0 s₀) :=
      intervalIntegrable_lower_mul hF₁ u hs₀ ha hb
    have h1_eq : (∫ t in (0 : ℝ)..m, partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) * u t) -
        (∫ t in (0 : ℝ)..m, partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t) * u t) =
        ∫ t in (0 : ℝ)..m, (partialDerivWithin2D 1 0 κ₁ omegaLower (s, t) -
          partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * u t := by
      rw [← intervalIntegral.integral_sub (hint_s ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
        (hint_s₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [Real.dist_eq,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_s ⟨le_rfl, hs.1⟩ ⟨hm0, min_le_left s s₀⟩)
        (hint_s ⟨hm0, min_le_left s s₀⟩ ⟨hs.1, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_s₀ ⟨le_rfl, hs₀.1⟩ ⟨hm0, min_le_right s s₀⟩)
        (hint_s₀ ⟨hm0, min_le_right s s₀⟩ ⟨hs₀.1, le_rfl⟩),
      add_sub_add_comm _ _ _ _, h1_eq]
    exact (abs_add_le _ _).trans_lt (by linarith)
  have hc2 : ContinuousOn (fun s ↦
      ∫ t in s..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t) unitIcc := by
    rw [Metric.continuousOn_iff]; intro s₀ hs₀ ε hε
    let ε' : ℝ := ε / (3 * (‖u‖ + 1))
    obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_omegaUpper.uniformContinuousOn_of_continuous hF₂) ε' (div_pos hε (by positivity))
    refine ⟨min δ₁ (ε / (3 * (C₁ * ‖u‖ + 1))),
      lt_min hδ₁ (div_pos hε (by positivity)), fun s hs hdist ↦ ?_⟩
    let M : ℝ := max s s₀; have hM1 : M ≤ 1 := max_le hs.2 hs₀.2
    have h1 : |∫ t in M..1, (partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) -
        partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * u t| ≤ ε / 3 := by
      have hle := norm_integral_mul_unitLInf_le (M := ε') hM1 (hs.1.trans (le_max_left s s₀)) le_rfl
        (by positivity) u fun t ht ↦ by
          have hd : dist (s, t) (s₀, t) < δ₁ := by
            rw [Prod.dist_eq, dist_self]; exact max_lt (hdist.trans_le (min_le_left _ _)) hδ₁
          exact (Real.dist_eq _ _ ▸ hδ₁_uc (s, t) ⟨hs.1, (le_max_left s s₀).trans ht.1.le, ht.2⟩
            (s₀, t) ⟨hs₀.1, (le_max_right s s₀).trans ht.1.le, ht.2⟩ hd).le
      refine hle.trans ?_
      have hM0 : 0 ≤ M := hs.1.trans (le_max_left s s₀)
      have hε'_u : ε' * ‖u‖ ≤ ε / 3 := by
        dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      nlinarith [norm_nonneg u, div_pos hε (by positivity : (0 : ℝ) < 3 * (‖u‖ + 1))]
    have h2 : |(∫ t in s..M, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t) -
        (∫ t in s₀..M, partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t) * u t)| ≤ ε / 3 := by
      have hdist_le : |s - s₀| ≤ ε / (3 * (C₁ * ‖u‖ + 1)) :=
        (Real.dist_eq s s₀ ▸ hdist).le.trans (min_le_right _ _)
      have hCu : C₁ * ‖u‖ * |s - s₀| ≤ ε / 3 := by
        refine (mul_le_mul_of_nonneg_left hdist_le (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
      rcases le_total s s₀ with hss₀ | hs₀s
      · dsimp only [M]; rw [max_eq_right hss₀, intervalIntegral.integral_same, sub_zero]
        refine (norm_integral_mul_unitLInf_le hss₀ hs.1 hs₀.2 hC₁ u fun t ht ↦
          hbd.2 (s, t) ⟨hs.1, ht.1.le, ht.2.trans hs₀.2⟩).trans ?_
        rwa [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub] at hCu
      · dsimp only [M]; rw [max_eq_left hs₀s, intervalIntegral.integral_same, zero_sub, abs_neg]
        refine (norm_integral_mul_unitLInf_le hs₀s hs₀.1 hs.2 hC₁ u fun t ht ↦
          hbd.2 (s₀, t) ⟨hs₀.1, ht.1.le, ht.2.trans hs.2⟩).trans ?_
        rwa [abs_of_nonneg (sub_nonneg.mpr hs₀s)] at hCu
    have hint_s {a b : ℝ} (ha : a ∈ Icc s 1) (hb : b ∈ Icc s 1) :=
      intervalIntegrable_upper_mul hF₂ u hs ha hb
    have hint_s₀ {a b : ℝ} (ha : a ∈ Icc s₀ 1) (hb : b ∈ Icc s₀ 1) :=
      intervalIntegrable_upper_mul hF₂ u hs₀ ha hb
    have h1_eq : (∫ t in M..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) * u t) -
        (∫ t in M..1, partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t) * u t) =
        ∫ t in M..1, (partialDerivWithin2D 1 0 κ₂ omegaUpper (s, t) -
          partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * u t := by
      rw [← intervalIntegral.integral_sub (hint_s ⟨le_max_left s s₀, hM1⟩ ⟨hs.2, le_rfl⟩)
        (hint_s₀ ⟨le_max_right s s₀, hM1⟩ ⟨hs₀.2, le_rfl⟩)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [Real.dist_eq,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_s ⟨le_rfl, hs.2⟩ ⟨le_max_left s s₀, hM1⟩)
        (hint_s ⟨le_max_left s s₀, hM1⟩ ⟨hs.2, le_rfl⟩),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_s₀ ⟨le_rfl, hs₀.2⟩ ⟨le_max_right s s₀, hM1⟩)
        (hint_s₀ ⟨le_max_right s s₀, hM1⟩ ⟨hs₀.2, le_rfl⟩),
      add_sub_add_comm _ _ _ _, add_comm (_ - _), h1_eq]
    exact (abs_add_le _ _).trans_lt (by linarith)
  exact hc1.add hc2

private lemma hasDerivAt_fredholmLInfToCont {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ}
    (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    HasDerivAt (fun s ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one s))
      (kernelDerivTerm κ₁ κ₂ u s₀) s₀ := by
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
    have hint : IntervalIntegrable (fun t ↦ greensPiecewiseKernel κ₁ κ₂ v t * u t) volume 0 1 :=
      (intervalIntegrable_unitLInf_here u).continuousOn_mul (by
        rw [uIcc_of_le zero_le_one]
        exact (continuousOn_greensPiecewiseKernel_of_isGreensKernel hκ).comp
          (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦ ⟨hv, ht⟩)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl hv))))
      (hint.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hv)) right_mem_uIcc))]
    congr 1
    · exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hv.1] at ht; rw [greensPiecewiseKernel_of_le κ₁ κ₂ ht.2]
    · exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hv.2] at ht
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · rw [greensPiecewiseKernel_diag, hκ.2.2 _ hv]
        · rw [greensPiecewiseKernel_of_gt κ₁ κ₂ hlt]
  have hint_κ₁ {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc 0 v) (hb : b ∈ Icc 0 v) :=
    intervalIntegrable_lower_mul hκ.1.continuousOn u hv ha hb
  have hint_κ₂ {v a b : ℝ} (hv : v ∈ unitIcc) (ha : a ∈ Icc v 1) (hb : b ∈ Icc v 1) :=
    intervalIntegrable_upper_mul hκ.2.1.continuousOn u hv ha hb
  have hint_d₁ {a b : ℝ} (ha : a ∈ Icc 0 s₀) (hb : b ∈ Icc 0 s₀) :=
    intervalIntegrable_lower_mul hF₁ u hs₀_icc ha hb
  have hint_d₂ {a b : ℝ} (ha : a ∈ Icc s₀ 1) (hb : b ∈ Icc s₀ 1) :=
    intervalIntegrable_upper_mul hF₂ u hs₀_icc ha hb
  have hε'_u : ε' * ‖u‖ ≤ ε / 4 := by
    dsimp [ε']; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg u]
  have hp1 : |∫ t in (0 : ℝ)..m,
      (κ₁ (s, t) - κ₁ (s₀, t) - (s - s₀) * partialDerivWithin2D 1 0 κ₁ omegaLower (s₀, t)) * u t| ≤
      (ε / 4) * ‖s - s₀‖ := by
    refine (norm_integral_mul_unitLInf_le (M := ε' * ‖s - s₀‖) hm0.le le_rfl (hmM.trans hM1.le)
      (by positivity) u fun t ht ↦ ?_).trans ?_
    · rcases eq_or_ne s s₀ with rfl | hne; · simp
      have hmv : ∃ ξ, (ξ, t) ∈ omegaLower ∧ |ξ - s₀| < |s - s₀| ∧
          κ₁ (s, t) - κ₁ (s₀, t) = partialDerivWithin2D 1 0 κ₁ omegaLower (ξ, t) * (s - s₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₁ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (v, t)) hlt
            (hκ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hv.1),
                hv.2.trans hs₀_icc.2⟩)
            (fun v hv ↦ hasDerivAt_partialDerivWithin2D_lower hκ (j := 0) (k := 0) h1le ht.1.le
              ⟨ht.2.trans_lt ((min_le_left s s₀).trans_lt hv.1), hv.2.trans hs₀.2⟩)
          refine ⟨ξ, ⟨ht.1.le, ht.2.trans ((min_le_left s s₀).trans hξ.1.le),
            hξ.2.le.trans hs₀_icc.2⟩, ?_, by rw [hξ_eq]; field_simp; ring⟩
          rw [abs_sub_comm ξ s₀, abs_of_pos (sub_pos.mpr hξ.2), abs_sub_comm s s₀,
            abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.1]
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₁ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₁ omegaLower (v, t)) hlt
            (hκ.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨ht.1.le, ht.2.trans ((min_le_right s s₀).trans hv.1), hv.2.trans hs.2⟩)
            (fun v hv ↦ hasDerivAt_partialDerivWithin2D_lower hκ (j := 0) (k := 0) h1le ht.1.le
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
    · rw [sub_zero, Real.norm_eq_abs]; have hm1 : m ≤ 1 := hmM.trans hM1.le
      calc ε' * |s - s₀| * ‖u‖ * m
          = (ε' * ‖u‖) * m * |s - s₀| := by ring
        _ ≤ (ε / 4) * 1 * |s - s₀| := by gcongr
        _ = ε / 4 * |s - s₀| := by ring
  have hp2 : |∫ t in M..1,
      (κ₂ (s, t) - κ₂ (s₀, t) - (s - s₀) * partialDerivWithin2D 1 0 κ₂ omegaUpper (s₀, t)) * u t| ≤
      (ε / 4) * ‖s - s₀‖ := by
    refine (norm_integral_mul_unitLInf_le (M := ε' * ‖s - s₀‖) hM1.le (hm0.le.trans hmM) le_rfl
      (by positivity) u fun t ht ↦ ?_).trans ?_
    · rcases eq_or_ne s s₀ with rfl | hne; · simp
      have hmv : ∃ ξ, (ξ, t) ∈ omegaUpper ∧ |ξ - s₀| < |s - s₀| ∧
          κ₂ (s, t) - κ₂ (s₀, t) = partialDerivWithin2D 1 0 κ₂ omegaUpper (ξ, t) * (s - s₀) := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₂ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (v, t)) hlt
            (hκ.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨hs.1.trans hv.1, hv.2.trans ((le_max_right s s₀).trans ht.1.le), ht.2⟩)
            (fun v hv ↦ hasDerivAt_partialDerivWithin2D_upper hκ (j := 0) (k := 0) h1le ht.2
              ⟨lt_trans hs_oo.1 hv.1,
                lt_of_lt_of_le hv.2 ((le_max_right s s₀).trans ht.1.le)⟩)
          refine ⟨ξ, ⟨hs.1.trans hξ.1.le, hξ.2.le.trans ((le_max_right s s₀).trans ht.1.le),
            ht.2⟩, ?_, by rw [hξ_eq]; field_simp; ring⟩
          rw [abs_sub_comm ξ s₀, abs_of_pos (sub_pos.mpr hξ.2), abs_sub_comm s s₀,
            abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.1]
        · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun v ↦ κ₂ (v, t))
            (fun v ↦ partialDerivWithin2D 1 0 κ₂ omegaUpper (v, t)) hlt
            (hκ.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun v hv ↦ ⟨hs₀_icc.1.trans hv.1, hv.2.trans ((le_max_left s s₀).trans ht.1.le),
                ht.2⟩)
            (fun v hv ↦ hasDerivAt_partialDerivWithin2D_upper hκ (j := 0) (k := 0) h1le ht.2
              ⟨lt_trans hs₀.1 hv.1,
                lt_of_lt_of_le hv.2 ((le_max_left s s₀).trans ht.1.le)⟩)
          refine ⟨ξ, ⟨hs₀_icc.1.trans hξ.1.le, hξ.2.le.trans ((le_max_left s s₀).trans ht.1.le),
            ht.2⟩, ?_, by rw [hξ_eq]; field_simp⟩
          rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr hlt)]; linarith [hξ.2]
      obtain ⟨ξ, hξ_mem, hξ_dist, hξ_eq⟩ := hmv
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
    · rw [Real.norm_eq_abs]; have h1M : 1 - M ≤ 1 := by linarith [hm0.le.trans hmM]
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
      have hle := norm_integral_mul_unitLInf_le (g := fun t ↦ κ₂ (s, t) - κ₁ (s₀, t))
        (M := C₁ * |s - s₀|) hss₀ hs.1 hs₀_icc.2 (by positivity) u fun t ht ↦ by
          rw [← greensPiecewiseKernel_of_gt κ₁ κ₂ ht.1, ← greensPiecewiseKernel_of_le κ₁ κ₂ ht.2]
          exact abs_greensKernel_fst_sub_le hκ hs hs₀_icc ⟨hs.1.trans ht.1.le, ht.2.trans hs₀_icc.2⟩
      simp_rw [sub_mul] at hle
      refine hle.trans ?_
      rw [show s₀ - s = |s - s₀| by rw [abs_of_nonpos (sub_nonpos.mpr hss₀)]; ring]
      exact ((mul_le_mul_of_nonneg_right hCu_le (abs_nonneg _)).trans_eq' (by ring))
    · dsimp only [m, M]
      rw [min_eq_right hs₀s, max_eq_left hs₀s, intervalIntegral.integral_same, add_zero,
        intervalIntegral.integral_same, zero_add,
        ← intervalIntegral.integral_sub (hint_κ₁ hs ⟨hs₀_icc.1, hs₀s⟩ ⟨hs.1, le_rfl⟩)
          (hint_κ₂ hs₀_icc ⟨le_rfl, hs₀_icc.2⟩ ⟨hs₀s, hs.2⟩)]
      have hle := norm_integral_mul_unitLInf_le (g := fun t ↦ κ₁ (s, t) - κ₂ (s₀, t))
        (M := C₁ * |s - s₀|) hs₀s hs₀_icc.1 hs.2 (by positivity) u fun t ht ↦ by
          rw [← greensPiecewiseKernel_of_le κ₁ κ₂ ht.2, ← greensPiecewiseKernel_of_gt κ₁ κ₂ ht.1]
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
      refine (norm_integral_mul_unitLInf_le hss₀ hs.1 hs₀_icc.2 hC₁ u fun t ht ↦
        hbd.1 (s₀, t) ⟨hs.1.trans ht.1.le, ht.2, hs₀_icc.2⟩).trans ?_
      rwa [show s₀ - s = |s - s₀| from (by rw [abs_of_nonpos (sub_nonpos.mpr hss₀), neg_sub])]
    · dsimp only [m, M]
      rw [min_eq_right hs₀s, max_eq_left hs₀s, intervalIntegral.integral_same, zero_add]
      refine (norm_integral_mul_unitLInf_le hs₀s hs₀_icc.1 hs.2 hC₁ u fun t ht ↦
        hbd.2 (s₀, t) ⟨hs₀_icc.1, ht.1.le, ht.2.trans hs.2⟩).trans ?_
      rwa [show s - s₀ = |s - s₀| from (abs_of_nonneg (sub_nonneg.mpr hs₀s)).symm]
  rw [hval s hs, hval s₀ hs₀_icc, kernelDerivTerm, Real.norm_eq_abs,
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
  rw [Real.norm_eq_abs]; linarith

/-- $C^1([0, 1])$ regularity and derivative identity for $\mathcal{K} u$ with
$u \in L^\infty([0, 1])$. -/
theorem contDiffOn_and_iteratedDerivWithin_fredholmLInfToCont
    {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂) (u : UnitLInf) :
    ContDiffOn ℝ 1
      (fun s ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one s)) unitIcc ∧
    ∀ s ∈ unitIcc,
      iteratedDerivWithin 1
        (fun w ↦ fredholmLInfToCont hκ u (Set.projIcc 0 1 zero_le_one w)) unitIcc s =
        kernelDerivTerm κ₁ κ₂ u s := by
  let v := fredholmLInfToCont hκ u
  refine ⟨TauCeti.contDiffOn_Icc_of_continuous_jet
    (J := fun q ↦ if q = 0 then fun s ↦ v (Set.projIcc 0 1 zero_le_one s)
      else kernelDerivTerm κ₁ κ₂ u)
    (fun _ _ ↦ rfl)
    (fun q hq ↦ by
      rcases q with _ | q
      · exact (v.continuous.comp continuous_projIcc).continuousOn
      · obtain rfl : q = 0 := by omega
        exact continuousOn_kernelDerivTerm hκ u)
    (fun q hq s hs ↦ by
      obtain rfl : q = 0 := by omega
      exact hasDerivAt_fredholmLInfToCont hκ u hs), fun s hs ↦ ?_⟩
  have hd := TauCeti.hasDerivWithinAt_Icc_of_continuousOn
    (v.continuous.comp continuous_projIcc).continuousOn (continuousOn_kernelDerivTerm hκ u)
    (fun _ hw ↦ hasDerivAt_fredholmLInfToCont hκ u hw) hs
  rw [iteratedDerivWithin_one]; exact hd.derivWithin (uniqueDiffOn_unitIcc s hs)

private lemma contDiffOn_and_partialDeriv01_partialDeriv10 {r : ℕ} {f : ℝ × ℝ → ℝ}
    {S : Set (ℝ × ℝ)} (hs : UniqueDiffOn ℝ S) (hclosed : S ⊆ closure (interior S))
    (hf : ContDiffOn ℝ (2 * r + 2) f S) :
    ContDiffOn ℝ 1 (partialDerivWithin2D 1 0 f S) S ∧
      ∀ p ∈ S, partialDerivWithin2D 0 1 (partialDerivWithin2D 1 0 f S) S p =
        partialDerivWithin2D 1 1 f S p := by
  let v₁₀ : Fin (1 + 0) → ℝ × ℝ :=
    Fin.append (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) (fun _ : Fin 0 ↦ ((0 : ℝ), (1 : ℝ)))
  have heq : partialDerivWithin2D 1 0 f S =
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) ↦ ℝ × ℝ) ℝ v₁₀) ∘
        iteratedFDerivWithin ℝ (1 + 0) f S :=
    funext fun p ↦ partialDerivWithin2D_def 1 0 f S p
  refine ⟨?_, fun p hp ↦ ?_⟩
  · rw [heq]
    have hc_cd : ContDiffOn ℝ 1 (iteratedFDerivWithin ℝ (1 + 0) f S) S :=
      fun p hp ↦ (hf p hp).iteratedFDerivWithin_right hs
        (by exact_mod_cast (by omega : 1 + (1 + 0) ≤ 2 * r + 2)) hp
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) ↦ ℝ × ℝ) ℝ v₁₀
    exact eval.contDiff.comp_contDiffOn hc_cd
  · have hcd2 : ContDiffWithinAt ℝ (2 : ℕ∞ω) f S p :=
      (hf p hp).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * r + 2))
    have hsymm : IsSymmSndFDerivWithinAt ℝ f S p :=
      hcd2.isSymmSndFDerivWithinAt minSmoothness_of_isRCLikeNormedField.le hs (hclosed hp) hp
    rw [partialDerivWithin2D_def, iteratedFDerivWithin_one_apply (hs p hp)]
    let eval := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (1 + 0) ↦ ℝ × ℝ) ℝ v₁₀
    change fderivWithin ℝ (eval ∘ iteratedFDerivWithin ℝ (1 + 0) f S) S p ((0 : ℝ), (1 : ℝ)) = _
    rw [(eval.hasFDerivAt.comp_hasFDerivWithinAt p
      (hf.differentiableOn_iteratedFDerivWithin
        (by exact_mod_cast (by omega : 1 + (1 + 0) ≤ 2 * r + 2))
        hs p hp).hasFDerivWithinAt).fderivWithin (hs p hp)]
    change eval (fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ))) = _
    have hv₁₀ : v₁₀ = fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ)) :=
      funext fun i ↦ Fin.cases rfl (fun j ↦ j.elim0) i
    have h1 : fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ))
        (fun _ : Fin 1 ↦ ((1 : ℝ), (0 : ℝ))) =
        fderivWithin ℝ (fderivWithin ℝ f S) S p ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
      have h_eq : EqOn (iteratedFDerivWithin ℝ 1 f S)
          ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).symm ∘ fderivWithin ℝ f S) S :=
        fun q hq ↦ ContinuousMultilinearMap.ext fun m ↦
          iteratedFDerivWithin_one_apply (hs q hq) m
      rw [fderivWithin_congr h_eq (h_eq hp),
        LinearIsometryEquiv.comp_fderivWithin _ (hs p hp)]
      simp
    have h2 : partialDerivWithin2D 1 1 f S p =
        fderivWithin ℝ (fderivWithin ℝ f S) S p ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
      rw [partialDerivWithin2D_def, iteratedFDerivWithin_two_apply f hs hp]
      rfl
    change fderivWithin ℝ (iteratedFDerivWithin ℝ 1 f S) S p ((0 : ℝ), (1 : ℝ)) v₁₀ = _
    rw [hv₁₀, h1, h2, hsymm ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))]

/-- Superconvergent $O(h^2)$ bound on `|((K (I - P_n) ψ))'(s)|` for `ψ ∈ C^1([0, 1])`. -/
theorem iteratedDerivWithin_one_fredholmLInfToCont_sub_orthoProj_le
    {r : ℕ} {κ₁ κ₂ : ℝ × ℝ → ℝ} (hκ : IsGreensKernel r κ₁ κ₂) :
    ∃ C_d > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (ψ : C(unitIcc, ℝ)),
      ContDiffOn ℝ 1 (fun t ↦ ψ (Set.projIcc 0 1 zero_le_one t)) unitIcc →
      let v := fredholmLInfToCont hκ ((1 - orthoProjLInf n r hn) (unitContToLInf ψ))
      ContDiffOn ℝ 1 (fun s ↦ v (Set.projIcc 0 1 zero_le_one s)) unitIcc ∧
      ∀ s ∈ unitIcc,
        |iteratedDerivWithin 1 (fun w ↦ v (Set.projIcc 0 1 zero_le_one w)) unitIcc s| ≤
          C_d * sSup ((fun t ↦ |iteratedDerivWithin 1
            (fun w ↦ ψ (Set.projIcc 0 1 zero_le_one w)) unitIcc t|) '' unitIcc) *
            (meshStep n) ^ 2 := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_subOrthoProj_error_const r 1 le_rfl (by omega)
  obtain ⟨C₃', hC₃'_pos, hC₃'⟩ :=
    exists_subOrthoProj_error_const_on_subInterval r 1 le_rfl (by omega)
  let C₁ : ℝ := greensKernelConst r κ₁ κ₂
  have hC₁ : 0 ≤ C₁ := greensKernelConst_nonneg r κ₁ κ₂
  have h1le : 1 + 0 ≤ 2 * r + 2 := by omega
  have h2le : 1 + 1 ≤ 2 * r + 2 := by omega
  obtain ⟨hF₁_cd, hF₁_eq⟩ := contDiffOn_and_partialDeriv01_partialDeriv10
    uniqueDiffOn_omegaLower omegaLower_subset_closure_interior hκ.1
  obtain ⟨hF₂_cd, hF₂_eq⟩ := contDiffOn_and_partialDeriv01_partialDeriv10
    uniqueDiffOn_omegaUpper omegaUpper_subset_closure_interior hκ.2.1
  have hbd10 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 0) h1le
  have hbd11 := abs_partialDerivWithin2D_le_greensKernelConst hκ (j := 1) (k := 1) h2le
  refine ⟨C₁ * C₃ + C₃' * C₁ * C₃ + 1, by positivity, fun n hn ψ hψ ↦ ?_⟩
  intro v
  let u : UnitLInf := (1 - orthoProjLInf n r hn) (unitContToLInf ψ)
  obtain ⟨hcd, hderiv⟩ := contDiffOn_and_iteratedDerivWithin_fredholmLInfToCont hκ u
  refine ⟨hcd, fun s hs ↦ ?_⟩
  have hderiv_eq : iteratedDerivWithin 1 (fun w ↦ v (Set.projIcc 0 1 zero_le_one w)) unitIcc s =
      kernelDerivTerm κ₁ κ₂ u s := hderiv s hs
  let ell₁ := partialDerivWithin2D 1 0 κ₁ omegaLower
  let ell₂ := partialDerivWithin2D 1 0 κ₂ omegaUpper
  let ell_s : ℝ → ℝ := greensPiecewiseKernel ell₁ ell₂ s
  obtain ⟨i, hi, -⟩ := exists_unique_mem_subIntervalPart hn hs
  have hell_left : ContinuousOn ell_s (Icc 0 s) := by
    refine (hF₁_cd.continuousOn.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := Icc 0 s))
      fun _ ht ↦ ⟨ht.1, ht.2, hs.2⟩).congr fun _ ht ↦ ?_
    exact greensPiecewiseKernel_of_le ell₁ ell₂ ht.2
  have hell_right : ContinuousOn (fun t ↦ ell₂ (s, t)) (Icc s 1) :=
    hF₂_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ ht ↦ ⟨hs.1, ht.1, ht.2⟩
  have hell_right_int : IntervalIntegrable ell_s volume s 1 := by
    have h1 : IntervalIntegrable (fun t ↦ ell₂ (s, t)) volume s 1 :=
      (hell_right.mono (by rw [uIcc_of_le hs.2])).intervalIntegrable
    refine h1.congr_ae ?_
    rw [uIoc_of_le hs.2]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (greensPiecewiseKernel_of_gt ell₁ ell₂ ht.1).symm
  let ψ_ext : ℝ → ℝ := fun t ↦ ψ (Set.projIcc 0 1 zero_le_one t)
  let S_ψ : ℝ := sSup ((fun t ↦ |iteratedDerivWithin 1 ψ_ext unitIcc t|) '' unitIcc)
  have hSψ : 0 ≤ S_ψ := sSup_iteratedDerivWithin_nonneg hψ
  have hSψ_sub (j : Fin n) :
      sSup ((fun a ↦ |iteratedDerivWithin 1 ψ_ext (Icc 0 1) a|) '' subInterval n j) ≤ S_ψ := by
    refine csSup_le (Set.Nonempty.image _ ⟨gridPt n j.1, le_rfl, (gridPt_lt_succ hn j.1).le⟩) ?_
    rintro _ ⟨v, hv, rfl⟩
    exact le_csSup (isCompact_unitIcc.image_of_continuousOn
      ((hψ.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_unitIcc).abs)).bddAbove
      ⟨v, subInterval_subset j hv, rfl⟩
  have hh : 0 ≤ meshStep n := meshStep_nonneg n
  have hψ_int (j : Fin n) : IntervalIntegrable ψ_ext volume (gridPt n j.1) (gridPt n (j.1 + 1)) :=
    (hψ.continuousOn.mono (subInterval_subset j)).intervalIntegrable_of_Icc
      (gridPt_lt_succ hn j.1).le
  have hker_eq : kernelDerivTerm κ₁ κ₂ u s =
      ∑ j : Fin n, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        ell_s t * (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t) := by
    dsimp only [kernelDerivTerm]
    have hu_int := intervalIntegrable_unitLInf_here u
    have hsplit : (∫ t in (0 : ℝ)..s, ell₁ (s, t) * u t) + (∫ t in s..1, ell₂ (s, t) * u t) =
        ∫ t in (0 : ℝ)..1, ell_s t * u t := by
      have hi1 : IntervalIntegrable (fun t ↦ ell₁ (s, t) * u t) volume 0 s :=
        (hu_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.mpr (Or.inl hs)))).continuousOn_mul
          (by rw [uIcc_of_le hs.1]
              exact hF₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                fun _ ht ↦ ⟨ht.1, ht.2, hs.2⟩)
      have hi2 : IntervalIntegrable (fun t ↦ ell₂ (s, t) * u t) volume s 1 :=
        (hu_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hs))
          right_mem_uIcc)).continuousOn_mul (by rw [uIcc_of_le hs.2]; exact hell_right)
      have hi1' : IntervalIntegrable (fun t ↦ ell_s t * u t) volume 0 s :=
        hi1.congr_ae (by
          rw [uIoc_of_le hs.1]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            dsimp [ell_s]; rw [greensPiecewiseKernel_of_le ell₁ ell₂ ht.2]))
      have hi2' : IntervalIntegrable (fun t ↦ ell_s t * u t) volume s 1 :=
        hi2.congr_ae (by
          rw [uIoc_of_le hs.2]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            dsimp [ell_s]; rw [greensPiecewiseKernel_of_gt ell₁ ell₂ ht.1]))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1' hi2']
      congr 1
      · exact intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hs.1] at ht; dsimp [ell_s]; rw [greensPiecewiseKernel_of_le ell₁ ell₂ ht.2]
      · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
        rw [uIoc_of_le hs.2] at ht; dsimp [ell_s]; rw [greensPiecewiseKernel_of_gt ell₁ ell₂ ht.1]
    have hortho_eq (x : ℝ → ℝ) (t : ℝ) :
        orthoProjFun n r hn x t =
          ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
            (∫ s in gridPt n j.1..gridPt n (j.1 + 1), x s * piecewiseLegendreBasis n r hn j η s) *
              piecewiseLegendreBasis n r hn j η t := rfl
    have hae_P : (orthoProjLInf n r hn (unitContToLInf ψ) : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
        orthoProjFun n r hn ψ_ext := by
      have hae0 : (orthoProjLInf n r hn (unitContToLInf ψ) : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
          orthoProjFun n r hn (unitContToLInf ψ) :=
        orthoProjLInf_ae_eq_orthoProjFun n r hn (unitContToLInf ψ)
      have haeψ : (unitContToLInf ψ : ℝ → ℝ) =ᵐ[volume.restrict unitIcc] ψ_ext :=
        unitContToLInf_ae_eq ψ
      filter_upwards [hae0] with t ht
      rw [ht, hortho_eq, hortho_eq]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
      congr 1; refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (gridPt_lt_succ hn j.1).le]
      filter_upwards [ae_mono (Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl) haeψ] with w hw; rw [hw]
    have hae_u_ψ : (u : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
        fun t ↦ ψ_ext t - orthoProjFun n r hn ψ_ext t := by
      dsimp only [u]
      have haeψ : (unitContToLInf ψ : ℝ → ℝ) =ᵐ[volume.restrict unitIcc]
          fun t ↦ ψ (Set.projIcc 0 1 zero_le_one t) := unitContToLInf_ae_eq ψ
      let pψ : UnitLInf := orthoProjLInf n r hn (unitContToLInf ψ)
      filter_upwards [Lp.coeFn_sub (unitContToLInf ψ) pψ, haeψ, hae_P] with t h1 h2 h3
      have hsub_coe : (((1 - orthoProjLInf n r hn) (unitContToLInf ψ) : UnitLInf) : ℝ → ℝ) t =
          ((unitContToLInf ψ - pψ : UnitLInf) : ℝ → ℝ) t :=
        rfl
      exact hsub_coe.trans (h1.trans (by rw [Pi.sub_apply, h2]; exact congrArg (ψ_ext t - ·) h3))
    have hR_int : IntervalIntegrable (fun t ↦ ell_s t * (ψ_ext t - orthoProjFun n r hn ψ_ext t))
        volume 0 1 := by
      have hP_int : IntervalIntegrable (orthoProjFun n r hn ψ_ext) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn,
          ← inter_eq_left.mpr Ioc_subset_Icc_self, ← Measure.restrict_restrict measurableSet_Ioc]
        exact (((Lp.memLp (orthoProjLInf n r hn (unitContToLInf ψ))).ae_eq hae_P).integrable
          (le_top : (1 : ℝ≥0∞) ≤ ⊤)).integrableOn
      have hdiff_int : IntervalIntegrable (fun t ↦ ψ_ext t - orthoProjFun n r hn ψ_ext t)
          volume 0 1 :=
        (hψ.continuousOn.intervalIntegrable_of_Icc zero_le_one).sub hP_int
      have hi1 : IntervalIntegrable
          (fun t ↦ ell₁ (s, t) * (ψ_ext t - orthoProjFun n r hn ψ_ext t)) volume 0 s :=
        (hdiff_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (mem_uIcc.mpr (Or.inl hs)))).continuousOn_mul
          (by rw [uIcc_of_le hs.1]
              exact hF₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                fun _ ht ↦ ⟨ht.1, ht.2, hs.2⟩)
      have hi2 : IntervalIntegrable
          (fun t ↦ ell₂ (s, t) * (ψ_ext t - orthoProjFun n r hn ψ_ext t)) volume s 1 :=
        (hdiff_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl hs))
          right_mem_uIcc)).continuousOn_mul (by rw [uIcc_of_le hs.2]; exact hell_right)
      have hi1' : IntervalIntegrable
          (fun t ↦ ell_s t * (ψ_ext t - orthoProjFun n r hn ψ_ext t)) volume 0 s :=
        hi1.congr_ae (by
          rw [uIoc_of_le hs.1]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            dsimp [ell_s]; rw [greensPiecewiseKernel_of_le ell₁ ell₂ ht.2]))
      have hi2' : IntervalIntegrable
          (fun t ↦ ell_s t * (ψ_ext t - orthoProjFun n r hn ψ_ext t)) volume s 1 :=
        hi2.congr_ae (by
          rw [uIoc_of_le hs.2]
          exact (ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht ↦ by
            dsimp [ell_s]; rw [greensPiecewiseKernel_of_gt ell₁ ell₂ ht.1]))
      exact hi1'.trans hi2'
    rw [hsplit, intervalIntegral.integral_congr_ae (by
        rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_u_ψ] with
          t ht; rw [ht]),
      integral_unit_eq_sum_subInterval hn hR_int]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [orthoProjFun_eq_subOrthoProjFun ψ_ext (Ioc_subset_subIntervalPart hn j ht)]
  rw [hderiv_eq, hker_eq]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag_term : |∫ t in gridPt n i.1..gridPt n (i.1 + 1),
      ell_s t * (ψ_ext t - subOrthoProjFun n r hn i ψ_ext t)| ≤
      C₁ * C₃ * S_ψ * (meshStep n) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₁ * (C₃ * S_ψ * meshStep n)) fun t ht ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le (gridPt_lt_succ hn i.1).le] at ht
      have ht_sub : t ∈ subInterval n i := Ioc_subset_Icc_self ht
      have ht_icc : t ∈ unitIcc := subInterval_subset i ht_sub
      have hell_bd : |ell_s t| ≤ C₁ := by
        dsimp [ell_s, ell₁, ell₂]
        rcases le_total t s with hts | hst
        · rw [greensPiecewiseKernel_of_le _ _ hts]; exact hbd10.1 (s, t) ⟨ht_icc.1, hts, hs.2⟩
        · rcases eq_or_lt_of_le hst with rfl | hlt
          · rw [greensPiecewiseKernel_diag]; exact hbd10.1 (s, s) ⟨hs.1, le_rfl, hs.2⟩
          · rw [greensPiecewiseKernel_of_gt _ _ hlt]; exact hbd10.2 (s, t) ⟨hs.1, hlt.le, ht_icc.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul hell_bd ?_ (abs_nonneg _) hC₁
      have hsub_le := hC₃ n hn ψ_ext hψ i t ht_sub
      rw [pow_one] at hsub_le
      exact hsub_le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSψ_sub i) hC₃_pos.le) hh)
    · rw [gridPt_succ, add_sub_cancel_left, abs_of_nonneg hh, sq]; ring
  have hbd_ell₁ : ∀ p ∈ omegaLower, |partialDerivWithin2D 0 1 ell₁ omegaLower p| ≤ C₁ := by
    intro p hp; dsimp only [ell₁]; rw [hF₁_eq p hp]; exact hbd11.1 p hp
  have hbd_ell₂ : ∀ p ∈ omegaUpper, |partialDerivWithin2D 0 1 ell₂ omegaUpper p| ≤ C₁ := by
    intro p hp; dsimp only [ell₂]; rw [hF₂_eq p hp]; exact hbd11.2 p hp
  have hoff_term (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
      |∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        ell_s t * (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t)| ≤
      (C₃' * C₁ * C₃ * S_ψ * (meshStep n) ^ 2) * meshStep n := by
    have hs_not : s ∉ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) := fun h ↦
      Set.disjoint_left.mp (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ i)
        (Set.mem_univ j) (Finset.ne_of_mem_erase hj).symm) hi (Ioo_subset_subIntervalPart hn j h)
    simp only [mem_Ioo, not_and_or, not_lt] at hs_not
    have hslice_cell : ∃ κ_s : ℝ → ℝ,
        ContinuousOn κ_s (subInterval n j) ∧
        (∀ t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)), ell_s t = κ_s t) ∧
        (∀ t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)),
          |κ_s t - subOrthoProjFun n r hn j κ_s t| ≤ C₃' * C₁ * meshStep n) := by
      rcases hs_not with hs_le | hs_ge
      · refine ⟨fun t ↦ ell₂ (s, t),
          hF₂_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht ↦ ⟨hs.1, hs_le.trans ht.1, (subInterval_subset j ht).2⟩),
          fun t ht ↦ greensPiecewiseKernel_of_gt ell₁ ell₂ (hs_le.trans_lt ht.1), fun t ht ↦ ?_⟩
        have h1 := slice_subOrthoProj_le_of_contDiff (r := r) (β := 1) le_rfl (by omega)
          hF₁_cd hF₂_cd le_rfl hC₁ hbd_ell₁ hbd_ell₂ hC₃'_pos hC₃' hn
          (Finset.ne_of_mem_erase hj) hi ht
        have heq_sub : subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel ell₁ ell₂ s u) t =
            subOrthoProjFun n r hn j (fun u ↦ ell₂ (s, u)) t := by
          rw [subOrthoProjFun_def, subOrthoProjFun_def]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          congr 1; refine intervalIntegral.integral_congr_ae ?_
          rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (gridPt_lt_succ hn j.1).le]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          rw [greensPiecewiseKernel_of_gt ell₁ ell₂ (hs_le.trans_lt hw.1)]
        rw [greensPiecewiseKernel_of_gt ell₁ ell₂ (hs_le.trans_lt ht.1), heq_sub, pow_one] at h1
        exact h1
      · refine ⟨fun t ↦ ell₁ (s, t),
          hF₁_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun t ht ↦ ⟨(subInterval_subset j ht).1, ht.2.trans hs_ge, hs.2⟩),
          fun t ht ↦ greensPiecewiseKernel_of_le ell₁ ell₂ (ht.2.le.trans hs_ge), fun t ht ↦ ?_⟩
        have h1 := slice_subOrthoProj_le_of_contDiff (r := r) (β := 1) le_rfl (by omega)
          hF₁_cd hF₂_cd le_rfl hC₁ hbd_ell₁ hbd_ell₂ hC₃'_pos hC₃' hn
          (Finset.ne_of_mem_erase hj) hi ht
        have heq_sub : subOrthoProjFun n r hn j (fun u ↦ greensPiecewiseKernel ell₁ ell₂ s u) t =
            subOrthoProjFun n r hn j (fun u ↦ ell₁ (s, u)) t := by
          rw [subOrthoProjFun_def, subOrthoProjFun_def]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          congr 1; refine intervalIntegral.integral_congr_ae ?_
          rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (gridPt_lt_succ hn j.1).le]
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
          rw [greensPiecewiseKernel_of_le ell₁ ell₂ (hw.2.trans hs_ge)]
        rw [greensPiecewiseKernel_of_le ell₁ ell₂ (ht.2.le.trans hs_ge), heq_sub, pow_one] at h1
        exact h1
    obtain ⟨κ_s, hκs_cont, hκs_eq, hκs_bd⟩ := hslice_cell
    have hcongr_j : ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        ell_s t * (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t) =
        ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
          κ_s t * (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le (gridPt_lt_succ hn j.1).le]
      have hne_end : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
          t ≠ gridPt n (j.1 + 1) := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hvol : volume ({gridPt n (j.1 + 1)} : Set ℝ) = 0 := measure_singleton _
        exact measure_mono_null (fun _ h ↦ not_ne_iff.mp (Classical.not_imp.mp h).2) hvol
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_end] with t ht hne
      rw [hκs_eq t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩]
    rw [hcongr_j, integral_mul_sub_subOrthoProjFun_eq_sub n r hn j hκs_cont (hψ_int j),
      ← Real.norm_eq_abs]
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
        ‖(κ_s t - subOrthoProjFun n r hn j κ_s t) *
          (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t)‖ ≤
          (C₃' * C₁ * meshStep n) * (C₃ * S_ψ * meshStep n) := by
      have hne_end : ∀ᵐ t ∂volume.restrict (Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
          t ≠ gridPt n (j.1 + 1) := by
        rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
        have hvol : volume ({gridPt n (j.1 + 1)} : Set ℝ) = 0 := measure_singleton _
        exact measure_mono_null (fun _ h ↦ not_ne_iff.mp (Classical.not_imp.mp h).2) hvol
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_end] with t ht hne
      have ht_oo : t ∈ Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) :=
        ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
      have ht_sub : t ∈ subInterval n j := Ioc_subset_Icc_self ht
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hκs_bd t ht_oo) ?_ (abs_nonneg _) (by positivity)
      have hsub_le := hC₃ n hn ψ_ext hψ j t ht_sub
      rw [pow_one] at hsub_le
      exact hsub_le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSψ_sub j) hC₃_pos.le) hh)
    refine (norm_integral_le_of_norm_le
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans_eq ?_
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul, sq]
    ring
  have hoff_sum : |∑ j ∈ Finset.univ.erase i, ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      ell_s t * (ψ_ext t - subOrthoProjFun n r hn j ψ_ext t)| ≤
      C₃' * C₁ * C₃ * S_ψ * (meshStep n) ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hoff_term).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (card_erase_mul_meshStep_le n hn i)
  exact (abs_add_le _ _).trans ((add_le_add hdiag_term hoff_sum).trans (by
    have hnonneg : 0 ≤ S_ψ * (meshStep n) ^ 2 := by positivity
    nlinarith))

end Papers.arxiv_2602_16191
end
end
