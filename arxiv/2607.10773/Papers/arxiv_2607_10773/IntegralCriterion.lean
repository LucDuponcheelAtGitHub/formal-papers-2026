module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqin Tang, Qing-Long Zhou, "Weak
   Inhomogeneous Poissonian Pair Correlation and Equidistribution", arXiv:2607.10773,
   https://arxiv.org/abs/2607.10773. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10773.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Autocorrelation Integral Criterion for Weak Inhomogeneous Pair Correlation

This module formalizes the autocorrelation integral characterization of weak inhomogeneous
$\gamma$-Poissonian pair correlation on the torus $\mathbb{T} = \mathrm{UnitAddCircle}$
(Section 2, Lemma 2.1 of Tang and Zhou, `arXiv:2607.10773v2`), proved under standard Lean axioms:

- **Circle closed-ball overlap measure**: computes the normalized Haar measure
  `volume.real (Metric.closedBall x r ∩ Metric.closedBall y r) = max 0 (2 * r - ‖x - y‖)`
  for $r < 1 / 4$.
- **Exact finite-$N$ autocorrelation expansion**: expands $I_N(\gamma, s, \delta)$ as a double sum
  of triangular kernels $\max(0, s / N^\delta - \|x_m - x_n - \gamma\|)$ whenever
  $s / (2 N^\delta) < 1 / 4$.
- **Layer-cake integral identity**: proves that for $\gamma \ne 0$, $s > 0$, and $\delta > 0$,
  $I_N(\gamma, s, \delta) = \int_0^s R_N(\gamma, u, \delta)\,du$ for all sufficiently large $N$.
- **Integral characterization of weak $\gamma$-PPC**: establishes both the directional convergence
  $R_N(\gamma, u, \delta) \to 2u$ on $(0, s] \implies I_N(\gamma, s, \delta) \to s^2$ and the
  equivalence across all $s > 0$ between weak $\gamma$-PPC and $I_N(\gamma, s, \delta) \to s^2$.

## Main declarations

- `Papers.«arxiv-2607.10773».circleWeakPairCorrFn_mono_right`
- `Papers.«arxiv-2607.10773».measurable_circleWeakPairCorrFn`
- `Papers.«arxiv-2607.10773».circleWeakPairCorrFn_intervalIntegrable`
- `Papers.«arxiv-2607.10773».volume_real_closedBall_inter_closedBall_unitAddCircle`
- `Papers.«arxiv-2607.10773».localCountIntegral_eq_sum`
- `Papers.«arxiv-2607.10773».localCountIntegral_eq_integral_circleWeakPairCorrFn`
- `Papers.«arxiv-2607.10773».tendsto_localCountIntegral_of_forall_Ioc`
- `Papers.«arxiv-2607.10773».tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral`

## Source correspondence

- Section 2, Lemma 2.1 (`\label{integral}`): `localCountIntegral_eq_sum`,
  `localCountIntegral_eq_integral_circleWeakPairCorrFn`,
  `tendsto_localCountIntegral_of_forall_Ioc`,
  `tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral`.
-/

@[expose] public section

open Filter Finset MeasureTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2607_10773

/-! ### Monotonicity and Integrability of `circleWeakPairCorrFn` -/

/-- `circleWeakPairCorrFn` is monotone nondecreasing in the window parameter $s$. -/
theorem circleWeakPairCorrFn_mono_right (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (δ : ℝ) (N : ℕ) :
    circleWeakPairCorrFn x γ s₁ δ N ≤ circleWeakPairCorrFn x γ s₂ δ N := by
  simp only [circleWeakPairCorrFn_def]
  refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hdiv : s₁ / (N : ℝ) ^ δ ≤ s₂ / (N : ℝ) ^ δ :=
    div_le_div_of_nonneg_right hs (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    simp only [mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans hdiv⟩

/-- For fixed $x, \gamma, \delta, N$, the function $u \mapsto R_N(\gamma, u, \delta)$ is Borel
measurable on $\mathbb{R}$. -/
theorem measurable_circleWeakPairCorrFn (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (δ : ℝ) (N : ℕ) :
    Measurable fun u : ℝ ↦ circleWeakPairCorrFn x γ u δ N := by
  classical
  have heq : (fun u : ℝ ↦ circleWeakPairCorrFn x γ u δ N) =
      fun u ↦ ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
        ∑ p ∈ (Finset.Icc 1 N).offDiag,
          ({v : ℝ | ‖x p.1 - x p.2 - γ‖ ≤ v / (N : ℝ) ^ δ}).indicator (fun _ ↦ (1 : ℝ)) u := by
    funext u
    rw [circleWeakPairCorrFn_def, div_eq_inv_mul]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [Set.indicator_apply]
  rw [heq]
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun p _ ↦ ?_
  refine measurable_const.indicator ?_
  exact measurableSet_le measurable_const (measurable_id.div_const _)

/-- For fixed $x, \gamma, \delta, N$, the function $u \mapsto R_N(\gamma, u, \delta)$ is
interval integrable on any $[a, b] \subseteq \mathbb{R}$. -/
theorem circleWeakPairCorrFn_intervalIntegrable (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    (δ : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ circleWeakPairCorrFn x γ u δ N) volume a b := by
  have hbound : ∀ u : ℝ, ‖circleWeakPairCorrFn x γ u δ N‖ ≤
      ((Finset.Icc 1 N).offDiag.card : ℝ) / (N : ℝ) ^ ((2 : ℝ) - δ) := by
    intro u
    rw [Real.norm_of_nonneg (circleWeakPairCorrFn_nonneg x γ u δ N), circleWeakPairCorrFn_def]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact_mod_cast card_filter_le _ _
  exact (intervalIntegrable_const (c := ((Finset.Icc 1 N).offDiag.card : ℝ) /
    (N : ℝ) ^ ((2 : ℝ) - δ))).mono_fun'
    (measurable_circleWeakPairCorrFn x γ δ N).aestronglyMeasurable
    (ae_of_all _ hbound)

/-! ### Closed-Ball Intersection Measure on `UnitAddCircle` -/

private lemma min_sub_max_abs_eq (u r : ℝ) :
    min (u + r) r - max (u - r) (-r) = 2 * r - |u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu, min_eq_right (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_neg hu, min_eq_left (by linarith), max_eq_right (by linarith)]
    ring

/-- The normalized Haar measure of the intersection of two closed balls of radius $r < 1/4$
on `UnitAddCircle` equals $\max(0, 2r - \|x - y\|)$. -/
theorem volume_real_closedBall_inter_closedBall_unitAddCircle
    (x y : UnitAddCircle) {r : ℝ} (hr : r < 1 / 4) :
    volume.real (Metric.closedBall x r ∩ Metric.closedBall y r) =
      max 0 (2 * r - ‖x - y‖) := by
  set z : UnitAddCircle := x - y
  have htrans : Metric.closedBall x r ∩ Metric.closedBall y r =
      (fun t : UnitAddCircle ↦ t - y) ⁻¹' (Metric.closedBall z r ∩ Metric.closedBall 0 r) := by
    ext t
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_preimage, dist_eq_norm,
      sub_zero, z]
    have hsub : t - y - (x - y) = t - x := by abel
    rw [hsub]
  have hmeas_z : MeasurableSet (Metric.closedBall z r ∩ Metric.closedBall (0 : UnitAddCircle) r) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  have hvol_trans : volume (Metric.closedBall x r ∩ Metric.closedBall y r) =
      volume (Metric.closedBall z r ∩ Metric.closedBall 0 r) := by
    rw [htrans]
    exact (measurePreserving_sub_right volume y).measure_preimage hmeas_z.nullMeasurableSet
  set u : ℝ := (AddCircle.equivIoc (1 : ℝ) (-1 / 2) z : ℝ)
  have hu_mem : u ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    simpa [u, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
      (AddCircle.equivIoc (1 : ℝ) (-1 / 2) z).2
  have hu_coe : (u : UnitAddCircle) = z := AddCircle.coe_equivIoc
  have hu_norm : ‖z‖ = |u| := by
    rw [← hu_coe, AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero]
    rw [abs_of_pos zero_lt_one, abs_le]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  have hpre :
      ((↑) : ℝ → UnitAddCircle) ⁻¹'
        (Metric.closedBall (u : UnitAddCircle) r ∩ Metric.closedBall (0 : UnitAddCircle) r) ∩
        Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) =
      Set.Icc (max (u - r) (-r)) (min (u + r) r) := by
    have hIoc : Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) = Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by norm_num
    rw [hIoc]
    have hzero : ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (0 : UnitAddCircle) r ∩
        Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Icc (-r) r := by
      have h0coe : (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := rfl
      rw [h0coe, AddCircle.coe_real_preimage_closedBall_inter_eq 1 (Set.Ioc (-1 / 2 : ℝ) (1 / 2))
        (fun w hw ↦ by
          rw [Real.closedBall_eq_Icc, abs_of_pos zero_lt_one, zero_sub, zero_add]
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩)]
      have hr_half : r < |(1 : ℝ)| / 2 := by rw [abs_of_pos zero_lt_one]; linarith
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr_half hnot, Real.closedBall_eq_Icc, zero_sub,
        zero_add, Set.inter_eq_left]
      intro w hw
      exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hwu, hw0⟩, hwI⟩
      have hw_Icc0 : w ∈ Set.Icc (-r) r := by
        rw [← hzero]
        exact ⟨hw0, hwI⟩
      change w ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (u : UnitAddCircle) r at hwu
      rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion, Set.mem_iUnion] at hwu
      obtain ⟨k, hwk⟩ := hwu
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, zsmul_eq_mul, mul_one,
        abs_le] at hwk
      have hk0 : k = 0 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hkneg | hkpos
        · have hkle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
          linarith [hw_Icc0.1, hu_mem.2, hwk.2]
        · have hkge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkpos
          linarith [hw_Icc0.2, hu_mem.1, hwk.1]
      subst hk0
      simp only [Int.cast_zero, add_zero] at hwk
      rw [Set.mem_Icc, max_le_iff, le_min_iff]
      exact ⟨⟨by linarith [hwk.1], hw_Icc0.1⟩, ⟨by linarith [hwk.2], hw_Icc0.2⟩⟩
    · intro hw
      rw [Set.mem_Icc, max_le_iff, le_min_iff] at hw
      have hw_Icc0 : w ∈ Set.Icc (-r) r := ⟨hw.1.2, hw.2.2⟩
      have hw0I : w ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (0 : UnitAddCircle) r ∩
          Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
        rw [hzero]; exact hw_Icc0
      refine ⟨⟨?_, hw0I.1⟩, hw0I.2⟩
      change w ∈ ((↑) : ℝ → UnitAddCircle) ⁻¹' Metric.closedBall (u : UnitAddCircle) r
      rw [AddCircle.coe_real_preimage_closedBall_eq_iUnion, Set.mem_iUnion]
      refine ⟨0, ?_⟩
      rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, zsmul_eq_mul, mul_one,
        Int.cast_zero, add_zero, abs_le]
      exact ⟨by linarith [hw.1.1], by linarith [hw.2.1]⟩
  have hvol_u : volume (Metric.closedBall x r ∩ Metric.closedBall y r) =
      volume (Metric.closedBall (u : UnitAddCircle) r ∩ Metric.closedBall 0 r) := by
    rwa [← hu_coe] at hvol_trans
  have hmeas_u : MeasurableSet
      (Metric.closedBall (u : UnitAddCircle) r ∩ Metric.closedBall (0 : UnitAddCircle) r) :=
    measurableSet_closedBall.inter measurableSet_closedBall
  rw [Measure.real, hvol_u,
    AddCircle.add_projection_respects_measure (1 : ℝ) (-1 / 2) hmeas_u, hpre,
    Real.volume_Icc, min_sub_max_abs_eq u r, hu_norm, ENNReal.toReal_ofReal', max_comm]

/-! ### Exact Finite-$N$ Expansion and Layer-Cake Identity -/

/-- Exact double-sum expansion of the autocorrelation integral $I_N(\gamma, s, \delta)$ whenever
$s / (2 N^\delta) < 1 / 4$. -/
theorem localCountIntegral_eq_sum (x : ℕ → UnitAddCircle) (γ : UnitAddCircle)
    {s δ : ℝ} {N : ℕ} (hr : s / (2 * (N : ℝ) ^ δ) < 1 / 4) :
    localCountIntegral x γ s δ N =
      ((N : ℝ) ^ ((2 : ℝ) - 2 * δ))⁻¹ *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          max 0 (s / (N : ℝ) ^ δ - ‖x m - x n - γ‖) := by
  classical
  rcases eq_or_ne N 0 with rfl | hN
  · simp [localCountIntegral_def, localCountFn_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  set r : ℝ := s / (2 * (N : ℝ) ^ δ)
  have h2r : 2 * r = s / (N : ℝ) ^ δ := by
    simp only [r]
    field_simp
  have hpow : ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ * ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ =
      ((N : ℝ) ^ ((2 : ℝ) - 2 * δ))⁻¹ := by
    rw [← mul_inv, ← Real.rpow_add hNpos]
    congr 2
    ring
  have hpt : ∀ t : UnitAddCircle,
      localCountFn x t s δ N * localCountFn x (t - γ) s δ N =
        ((N : ℝ) ^ ((2 : ℝ) - 2 * δ))⁻¹ *
          ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (Metric.closedBall (x m) r ∩ Metric.closedBall (x n + γ) r).indicator
              (fun _ ↦ (1 : ℝ)) t := by
    intro t
    rw [localCountFn_eq_sum_indicator, localCountFn_eq_sum_indicator]
    have hshift : ∀ n : ℕ,
        (Metric.closedBall (x n) r).indicator (fun _ ↦ (1 : ℝ)) (t - γ) =
          (Metric.closedBall (x n + γ) r).indicator (fun _ ↦ (1 : ℝ)) t := by
      intro n
      simp only [Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm]
      have hsub : t - γ - x n = t - (x n + γ) := by abel
      rw [hsub]
    change ((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ *
        (∑ n ∈ Finset.Icc 1 N, (Metric.closedBall (x n) r).indicator (fun _ ↦ (1 : ℝ)) t) *
      (((N : ℝ) ^ ((1 : ℝ) - δ))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (Metric.closedBall (x n) r).indicator (fun _ ↦ (1 : ℝ)) (t - γ)) = _
    simp_rw [hshift]
    rw [mul_mul_mul_comm, hpow, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hm : t ∈ Metric.closedBall (x m) r <;>
      by_cases hn : t ∈ Metric.closedBall (x n + γ) r <;>
      simp [hm, hn]
  have hint_ind : ∀ m n : ℕ,
      Integrable
        ((Metric.closedBall (x m) r ∩ Metric.closedBall (x n + γ) r).indicator (fun _ ↦ (1 : ℝ)))
        volume := fun m n ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_closedBall.inter measurableSet_closedBall)
  rw [localCountIntegral_def]
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
    integrable_finsetSum _ fun n _ ↦ hint_ind m n]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ hint_ind m n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [MeasureTheory.integral_indicator_const (1 : ℝ)
    (measurableSet_closedBall.inter measurableSet_closedBall), smul_eq_mul, mul_one,
    volume_real_closedBall_inter_closedBall_unitAddCircle (x m) (x n + γ) hr, h2r]
  have hsub : x m - (x n + γ) = x m - x n - γ := by abel
  rw [hsub]

private lemma intervalIntegral_indicator_div_le {a c s : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hs : 0 < s) :
    (∫ u in (0 : ℝ)..s,
      ({v : ℝ | a ≤ v / c}).indicator (fun _ ↦ (1 : ℝ)) u) =
      c * max 0 (s / c - a) := by
  have hset : {v : ℝ | a ≤ v / c} = Set.Ici (a * c) := by
    ext v; simp [le_div_iff₀ hc]
  rw [hset]
  rcases le_or_gt (s / c) a with hle | hgt
  · have hsac : s ≤ a * c := (div_le_iff₀ hc).mp hle
    rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) s →
        (Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ)) u = 0 := by
      have hne : ∀ᵐ u : ℝ, u ≠ a * c := ae_iff.mpr (by simp)
      filter_upwards [hne] with u hune hu
      rw [Set.uIoc_of_le hs.le] at hu
      have hlt : u < a * c := lt_of_le_of_ne (hu.2.trans hsac) hune
      exact Set.indicator_of_notMem (not_le.mpr hlt) _
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  · have hacs : a * c < s := (lt_div_iff₀ hc).mp hgt
    have hac0 : 0 ≤ a * c := mul_nonneg ha hc.le
    rw [max_eq_right (sub_pos.mpr hgt).le]
    have hint1 : IntervalIntegrable
        ((Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ))) volume 0 (a * c) :=
      ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici,
       (intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Ici⟩
    have hint2 : IntervalIntegrable
        ((Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ))) volume (a * c) s :=
      ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator measurableSet_Ici,
       (intervalIntegrable_const (c := (1 : ℝ))).2.indicator measurableSet_Ici⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hzero : (∫ u in (0 : ℝ)..(a * c),
        (Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ)) u) = 0 := by
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) (a * c) →
          (Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ)) u = 0 := by
        have hne : ∀ᵐ u : ℝ, u ≠ a * c := ae_iff.mpr (by simp)
        filter_upwards [hne] with u hune hu
        rw [Set.uIoc_of_le hac0] at hu
        exact Set.indicator_of_notMem (not_le.mpr (lt_of_le_of_ne hu.2 hune)) _
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
    have hone : (∫ u in (a * c)..s,
        (Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ)) u) = s - a * c := by
      have hae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (a * c) s →
          (Set.Ici (a * c)).indicator (fun _ ↦ (1 : ℝ)) u = 1 := by
        refine ae_of_all _ fun u hu ↦ ?_
        rw [Set.uIoc_of_le hacs.le] at hu
        exact Set.indicator_of_mem hu.1.le _
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
    rw [hzero, hone, zero_add]
    have hcne : c ≠ 0 := hc.ne'
    field_simp

/-- Layer-cake integral representation: for $\gamma \ne 0$, $s > 0$, and $\delta > 0$,
$I_N(\gamma, s, \delta) = \int_0^s R_N(\gamma, u, \delta)\,du$ for all sufficiently large $N$. -/
theorem localCountIntegral_eq_integral_circleWeakPairCorrFn
    (x : ℕ → UnitAddCircle) {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      localCountIntegral x γ s δ N =
        ∫ u in (0 : ℝ)..s, circleWeakPairCorrFn x γ u δ N := by
  have hγ_norm : 0 < ‖-γ‖ := norm_pos_iff.mpr (neg_ne_zero.mpr hγ)
  have hthresh : 0 < min (1 / 2 : ℝ) ‖-γ‖ := lt_min (by norm_num) hγ_norm
  have htend_pow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop
  have htend_div : Tendsto (fun N : ℕ ↦ s / (N : ℝ) ^ δ) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop htend_pow
  have hev_small : ∀ᶠ N : ℕ in atTop, s / (N : ℝ) ^ δ < min (1 / 2 : ℝ) ‖-γ‖ :=
    htend_div.eventually_lt_const hthresh
  filter_upwards [eventually_ge_atTop 1, hev_small] with N hN1 hsmall
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcpos : (0 : ℝ) < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hNpos δ
  have hhalf : s / (N : ℝ) ^ δ < 1 / 2 := lt_of_lt_of_le hsmall (min_le_left _ _)
  have hnorm_lt : s / (N : ℝ) ^ δ < ‖-γ‖ := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hr : s / (2 * (N : ℝ) ^ δ) < 1 / 4 := by
    have : s / (2 * (N : ℝ) ^ δ) = (s / (N : ℝ) ^ δ) / 2 := by ring
    linarith
  rw [localCountIntegral_eq_sum x γ hr]
  have hdiag_zero : ∀ p ∈ (Finset.Icc 1 N).diag,
      max 0 (s / (N : ℝ) ^ δ - ‖x p.1 - x p.2 - γ‖) = 0 := by
    intro p hp
    have hp12 : p.1 = p.2 := (Finset.mem_diag.mp hp).2
    have hxm : x p.1 - x p.2 - γ = -γ := by rw [hp12]; abel
    rw [hxm]
    exact max_eq_left (by linarith)
  have hoffDiag :
      (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        max 0 (s / (N : ℝ) ^ δ - ‖x m - x n - γ‖)) =
      ∑ p ∈ (Finset.Icc 1 N).offDiag,
        max 0 (s / (N : ℝ) ^ δ - ‖x p.1 - x p.2 - γ‖) := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _),
      Finset.sum_eq_zero hdiag_zero, zero_add]
  rw [hoffDiag]
  have hint_rhs :
      (∫ u in (0 : ℝ)..s, circleWeakPairCorrFn x γ u δ N) =
        ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
          ∑ p ∈ (Finset.Icc 1 N).offDiag,
            ((N : ℝ) ^ δ * max 0 (s / (N : ℝ) ^ δ - ‖x p.1 - x p.2 - γ‖)) := by
    classical
    have hexp : ∀ u : ℝ,
        circleWeakPairCorrFn x γ u δ N =
          ((N : ℝ) ^ ((2 : ℝ) - δ))⁻¹ *
            ∑ p ∈ (Finset.Icc 1 N).offDiag,
              ({v : ℝ | ‖x p.1 - x p.2 - γ‖ ≤ v / (N : ℝ) ^ δ}).indicator
                (fun _ ↦ (1 : ℝ)) u := by
      intro u
      rw [circleWeakPairCorrFn_def, div_eq_inv_mul]
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [Set.indicator_apply]
    simp_rw [hexp]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      exact intervalIntegral_indicator_div_le (norm_nonneg _) hcpos hs
    · intro p _
      have hm : MeasurableSet {v : ℝ | ‖x p.1 - x p.2 - γ‖ ≤ v / (N : ℝ) ^ δ} :=
        measurableSet_le measurable_const (measurable_id.div_const _)
      exact ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.indicator hm,
        (intervalIntegrable_const (c := (1 : ℝ))).2.indicator hm⟩
  rw [hint_rhs, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hpow : (N : ℝ) ^ ((2 : ℝ) - δ) = (N : ℝ) ^ ((2 : ℝ) - 2 * δ) * (N : ℝ) ^ δ := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  rw [hpow, mul_inv, mul_assoc, inv_mul_cancel₀ hcpos.ne', mul_one]

/-! ### Integral Criterion for Weak Inhomogeneous PPC -/

/-- Directional integral convergence: for $\gamma \ne 0$, $s > 0$, and $\delta > 0$, if
$R_N(\gamma, u, \delta) \to 2u$ for every $u \in (0, s]$, then $I_N(\gamma, s, \delta) \to s^2$. -/
theorem tendsto_localCountIntegral_of_forall_Ioc
    (x : ℕ → UnitAddCircle) {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 < δ)
    (h : ∀ u ∈ Set.Ioc (0 : ℝ) s,
      Tendsto (circleWeakPairCorrFn x γ u δ) atTop (nhds (2 * u))) :
    Tendsto (localCountIntegral x γ s δ) atTop (nhds (s ^ 2)) := by
  have hev := localCountIntegral_eq_integral_circleWeakPairCorrFn x hγ hs hδ0
  refine Tendsto.congr' (hev.mono fun _ hN ↦ hN.symm) ?_
  have hs_mem : s ∈ Set.Ioc (0 : ℝ) s := ⟨hs, le_rfl⟩
  have hev_top : ∀ᶠ N : ℕ in atTop, circleWeakPairCorrFn x γ s δ N ≤ 2 * s + 1 :=
    ((h s hs_mem).eventually_lt_const (by linarith)).mono fun _ hlt ↦ hlt.le
  have hF_meas : ∀ᶠ N : ℕ in atTop,
      AEStronglyMeasurable (fun u : ℝ ↦ circleWeakPairCorrFn x γ u δ N)
        (volume.restrict (Set.uIoc 0 s)) :=
    Filter.Eventually.of_forall fun N ↦
      (measurable_circleWeakPairCorrFn x γ δ N).aestronglyMeasurable
  have h_bound : ∀ᶠ N : ℕ in atTop,
      ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 s → ‖circleWeakPairCorrFn x γ u δ N‖ ≤ 2 * s + 1 := by
    filter_upwards [hev_top] with N hN
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le hs.le] at hu
    rw [Real.norm_of_nonneg (circleWeakPairCorrFn_nonneg x γ u δ N)]
    exact (circleWeakPairCorrFn_mono_right x γ hu.2 δ N).trans hN
  have h_lim : ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 s →
      Tendsto (fun N : ℕ ↦ circleWeakPairCorrFn x γ u δ N) atTop (nhds (2 * u)) := by
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le hs.le] at hu
    exact h u hu
  have hdom := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ 2 * s + 1) hF_meas h_bound intervalIntegrable_const h_lim
  have hint_2u : (∫ u in (0 : ℝ)..s, 2 * u) = s ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rwa [hint_2u] at hdom

/-- Integral characterization of weak inhomogeneous $\gamma$-PPC (repaired Lemma 2.1):
for $\gamma \ne 0$ and $\delta > 0$, a sequence $(x_n)_{n \in \mathbb{N}} \subseteq \mathbb{T}$
has weak $\gamma$-PPC if and only if $I_N(\gamma, s, \delta) \to s^2$ for every $s > 0$. -/
theorem tendsto_circleWeakPairCorrFn_iff_tendsto_localCountIntegral
    (x : ℕ → UnitAddCircle) {γ : UnitAddCircle} (hγ : γ ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) :
    CircleHasWeakInhomPPC x γ δ ↔
      ∀ s : ℝ, 0 < s → Tendsto (localCountIntegral x γ s δ) atTop (nhds (s ^ 2)) := by
  constructor
  · intro hx s hs
    exact tendsto_localCountIntegral_of_forall_Ioc x hγ hs hδ0 fun u hu ↦ hx u hu.1
  · intro hI s hs
    rw [Metric.tendsto_atTop]
    intro ε hε
    set h : ℝ := min (s / 2) (ε / 2)
    have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
    have hh_s : h ≤ s / 2 := min_le_left _ _
    have hh_ε : h ≤ ε / 2 := min_le_right _ _
    have hsmh_pos : 0 < s - h := by linarith
    have hsph_pos : 0 < s + h := by linarith
    have hev_smh := localCountIntegral_eq_integral_circleWeakPairCorrFn x hγ hsmh_pos hδ0
    have hev_s := localCountIntegral_eq_integral_circleWeakPairCorrFn x hγ hs hδ0
    have hev_sph := localCountIntegral_eq_integral_circleWeakPairCorrFn x hγ hsph_pos hδ0
    have htend_lo :
        Tendsto
          (fun N : ℕ ↦ (localCountIntegral x γ s δ N - localCountIntegral x γ (s - h) δ N) / h)
          atTop (nhds (2 * s - h)) := by
      have hlim : (s ^ 2 - (s - h) ^ 2) / h = 2 * s - h := by
        have hhne : h ≠ 0 := hh_pos.ne'
        field_simp
        ring
      rw [← hlim]
      exact ((hI s hs).sub (hI (s - h) hsmh_pos)).div_const h
    have htend_hi :
        Tendsto
          (fun N : ℕ ↦ (localCountIntegral x γ (s + h) δ N - localCountIntegral x γ s δ N) / h)
          atTop (nhds (2 * s + h)) := by
      have hlim : ((s + h) ^ 2 - s ^ 2) / h = 2 * s + h := by
        have hhne : h ≠ 0 := hh_pos.ne'
        field_simp
        ring
      rw [← hlim]
      exact ((hI (s + h) hsph_pos).sub (hI s hs)).div_const h
    have hev_lo := htend_lo.eventually_const_lt (by linarith : 2 * s - ε < 2 * s - h)
    have hev_hi := htend_hi.eventually_lt_const (by linarith : 2 * s + h < 2 * s + ε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hev_smh.and (hev_s.and (hev_sph.and (hev_lo.and hev_hi))))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    obtain ⟨h1, h2, h3, hlo_lt, hhi_lt⟩ := hN₀ N hN
    have hadj_lo :
        localCountIntegral x γ s δ N - localCountIntegral x γ (s - h) δ N =
          ∫ u in (s - h)..s, circleWeakPairCorrFn x γ u δ N := by
      rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N 0 (s - h))
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N (s - h) s), add_sub_cancel_left]
    have hadj_hi :
        localCountIntegral x γ (s + h) δ N - localCountIntegral x γ s δ N =
          ∫ u in s..(s + h), circleWeakPairCorrFn x γ u δ N := by
      rw [h2, h3, ← intervalIntegral.integral_add_adjacent_intervals
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N 0 s)
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N s (s + h)), add_sub_cancel_left]
    have hle_R :
        (localCountIntegral x γ s δ N - localCountIntegral x γ (s - h) δ N) / h ≤
          circleWeakPairCorrFn x γ s δ N := by
      rw [hadj_lo, div_le_iff₀ hh_pos]
      have hmono := intervalIntegral.integral_mono_on (by linarith : s - h ≤ s)
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N (s - h) s)
        intervalIntegrable_const fun u hu ↦ circleWeakPairCorrFn_mono_right x γ hu.2 δ N
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_comm] at hmono
      exact hmono
    have hR_le :
        circleWeakPairCorrFn x γ s δ N ≤
          (localCountIntegral x γ (s + h) δ N - localCountIntegral x γ s δ N) / h := by
      rw [hadj_hi, le_div_iff₀ hh_pos]
      have hmono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + h)
        intervalIntegrable_const
        (circleWeakPairCorrFn_intervalIntegrable x γ δ N s (s + h))
        fun u hu ↦ circleWeakPairCorrFn_mono_right x γ hu.1 δ N
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm] at hmono
      exact hmono
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2607_10773
