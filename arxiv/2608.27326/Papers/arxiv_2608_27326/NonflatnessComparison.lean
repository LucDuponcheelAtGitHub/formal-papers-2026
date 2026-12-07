module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2608_27326.C1VanDerCorput

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Section 4.2 Comparisons: Nonflatness, Flat-Exponential Example, and Graph Dimension

Formalization of Section 4.2 (`CCrystals.tex:972-997`) of
Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under
standard Lean axioms.

## Main declarations

- `frostman_of_isDeltaNonflat`: `δ`-nonflatness implies the Frostman condition for all `γ < δ`.
- `c1_vanDerCorput_flatExpPhase`, `volume_sublevel_flatExpDeriv`, `not_frostman_flatExpDeriv`:
  Section 4.2 Example (ii) (`flatExpDeriv`, `flatExpPhase`).
- `dimH_graph_eq_one_of_isDeltaNonflat`, `counterexample_dimH_graph_without_continuous`:
  Section 4.2 Example (iii) (`dimH (graph f) = 1` for continuous `δ`-nonflat `f`, and an explicit
  bounded `(1/5)`-nonflat counterexample with graph Hausdorff dimension `> 1` showing that
  continuity cannot simply be omitted when `δ < 1`).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

namespace Papers.arxiv_2608_27326

/-! ### Section 4.2: Nonflatness, flat-exponential example, and graph dimension -/

/-- **Section 4.2 (`CCrystals.tex:986`)**: every `δ`-nonflat function on `[0, 1]` satisfies the
Frostman sublevel estimate of Theorem 4.3 for every exponent `0 < γ < δ`. -/
theorem frostman_of_isDeltaNonflat {δ γ : ℝ} (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγδ : γ < δ) {f : ℝ → ℝ} (hflat : IsDeltaNonflat δ f (Set.Icc 0 1)) :
    ∃ C > 0, ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u v) ≤ C * (v - u) ^ γ := by
  obtain ⟨n₀, hn₀⟩ := (isDeltaNonflat_iff _ _ _).mp hflat (δ - γ) (sub_pos.mpr hγδ)
  let C : ℝ := max ((2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1))) 4
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun u v huv ↦ ?_⟩
  have hpos_case : ∀ a b : ℝ, a < b →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b) ≤ C * (b - a) ^ γ := by
    intro a b hab
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases hbig : (2 : ℝ) ^ (-((n₀ + 1 : ℕ) : ℤ)) ≤ b - a
    · have hle1 : volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b) ≤ 1 :=
        (measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne).trans_eq
          (by simp [Real.volume_real_Icc])
      have h1 : 1 ≤ (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (b - a) ^ γ := by
        have hba' : (2 : ℝ) ^ (-((n₀ : ℝ) + 1)) ≤ b - a := by
          rw [zpow_neg, zpow_natCast] at hbig
          rw [Real.rpow_neg zero_le_two, ← Nat.cast_add_one, Real.rpow_natCast]
          exact hbig
        have hpow := Real.rpow_le_rpow (by positivity) hba' hγ0.le
        rw [← Real.rpow_mul zero_le_two] at hpow
        calc (1 : ℝ) = (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (2 : ℝ) ^ (-((n₀ : ℝ) + 1) * γ) := by
              rw [← Real.rpow_add two_pos]; ring_nf; simp
          _ ≤ (2 : ℝ) ^ (γ * ((n₀ : ℝ) + 1)) * (b - a) ^ γ :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      exact hle1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hba.le γ)))
    · push Not at hbig
      have hinv_gt : (2 : ℝ) ^ (n₀ + 1) < (b - a)⁻¹ := by
        rw [zpow_neg, zpow_natCast] at hbig
        exact (lt_inv_comm₀ hba (by positivity)).mp hbig
      have hlog_gt : ((n₀ + 1 : ℕ) : ℝ) < Real.logb 2 (b - a)⁻¹ := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (inv_pos.mpr hba), Real.rpow_natCast]
        exact hinv_gt
      have hlog_nn : 0 ≤ Real.logb 2 (b - a)⁻¹ :=
        le_trans (Nat.cast_nonneg _) hlog_gt.le
      let m : ℕ := Nat.floor (Real.logb 2 (b - a)⁻¹)
      have hm_ge : n₀ + 1 ≤ m := Nat.le_floor hlog_gt.le
      let n : ℕ := m - 1
      have hn_ge : n₀ ≤ n := by omega
      have hmn : m = n + 1 := by omega
      have hba_lt : b - a < (2 : ℝ) ^ (-(n : ℤ)) := by
        have h1 : (2 : ℝ) ^ m ≤ (b - a)⁻¹ := by
          calc (2 : ℝ) ^ m = (2 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 2 m).symm
            _ ≤ (2 : ℝ) ^ Real.logb 2 (b - a)⁻¹ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (Nat.floor_le hlog_nn)
            _ = (b - a)⁻¹ := Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hba)
        have h2 : (2 : ℝ) ^ n < (2 : ℝ) ^ m := by
          rw [hmn, pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n]
        rw [zpow_neg, zpow_natCast]
        exact (lt_inv_comm₀ hba (by positivity)).mpr (h2.trans_le h1)
      have hba_gt : (2 : ℝ) ^ (-((n : ℝ) + 2)) < b - a := by
        have h1 : (b - a)⁻¹ < (2 : ℝ) ^ ((m : ℝ) + 1) := by
          calc (b - a)⁻¹ = (2 : ℝ) ^ Real.logb 2 (b - a)⁻¹ :=
                (Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hba)).symm
            _ < (2 : ℝ) ^ ((m : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
                (Nat.lt_floor_add_one _)
        rw [Real.rpow_neg zero_le_two]
        have hm2 : ((n : ℝ) + 2) = (m : ℝ) + 1 := by
          rw [hmn, Nat.cast_add, Nat.cast_one]; ring
        rw [hm2]
        rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
        have h1' := (inv_lt_iff_one_lt_mul₀ hba).mp h1
        linarith
      let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc a b
      have hdiam : Metric.diam (f '' A) < (2 : ℝ) ^ (-(n : ℤ)) := by
        have hsub : f '' A ⊆ Set.Icc a b := by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        calc Metric.diam (f '' A) ≤ Metric.diam (Set.Icc a b) :=
              Metric.diam_mono hsub (Metric.isBounded_Icc a b)
          _ = b - a := Real.diam_Icc hab.le
          _ < (2 : ℝ) ^ (-(n : ℤ)) := hba_lt
      obtain ⟨I, hI_card, hI_cov⟩ := hn₀ n hn_ge A Set.inter_subset_left
        ((Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_left) hdiam
      have hvol_le : volume.real A ≤ (I.card : ℝ) * (2 : ℝ) ^ (-δ * (n : ℝ)) := by
        have hU_fin : volume (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) ≠ ⊤ :=
          ((measure_biUnion_finset_le _ _).trans_lt
            (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)).ne
        have h1 : volume.real A ≤
            volume.real (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) :=
          measureReal_mono hI_cov hU_fin
        have h2 : volume.real (⋃ x ∈ I, Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) ≤
            ∑ x ∈ I, volume.real (Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) :=
          measureReal_biUnion_finset_le I _
        refine h1.trans (h2.trans_eq ?_)
        have hlen (x : ℝ) : volume.real (Set.Icc x (x + (2 : ℝ) ^ (-δ * (n : ℝ)))) =
            (2 : ℝ) ^ (-δ * (n : ℝ)) := by
          have hpos := Real.rpow_pos_of_pos two_pos (-δ * (n : ℝ))
          rw [Real.volume_real_Icc_of_le (by linarith)]
          ring
        rw [Finset.sum_congr rfl fun x _ ↦ hlen x, Finset.sum_const, nsmul_eq_mul]
      have hpow_bd : (2 : ℝ) ^ (-γ * (n : ℝ)) ≤ 4 * (b - a) ^ γ := by
        have h2γ : (2 : ℝ) ^ (2 * γ) ≤ 4 := by
          have hle : (2 : ℝ) ^ (2 * γ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          norm_num at hle; exact hle
        have hba_γ := Real.rpow_le_rpow (by positivity) hba_gt.le hγ0.le
        rw [← Real.rpow_mul zero_le_two] at hba_γ
        calc (2 : ℝ) ^ (-γ * (n : ℝ))
            = (2 : ℝ) ^ (2 * γ) * (2 : ℝ) ^ (-((n : ℝ) + 2) * γ) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
          _ ≤ 4 * (b - a) ^ γ := mul_le_mul h2γ hba_γ (by positivity) (by norm_num)
      calc volume.real A ≤ (I.card : ℝ) * (2 : ℝ) ^ (-δ * (n : ℝ)) := hvol_le
        _ ≤ (2 : ℝ) ^ ((δ - γ) * (n : ℝ)) * (2 : ℝ) ^ (-δ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hI_card.le (by positivity)
        _ = (2 : ℝ) ^ (-γ * (n : ℝ)) := by rw [← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ 4 * (b - a) ^ γ := hpow_bd
        _ ≤ C * (b - a) ^ γ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hba.le γ)
  rcases eq_or_lt_of_le huv with rfl | hlt
  · rw [sub_self, Real.zero_rpow hγ0.ne', mul_zero]
    have h0 : volume.real (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u u) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds
        (show Tendsto (fun k : ℕ ↦ C * ((u + ((k : ℝ) + 1)⁻¹) - u) ^ γ) atTop (𝓝 0) by
          simp_rw [add_sub_cancel_left]
          simpa [Real.zero_rpow hγ0.ne'] using
            ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              ).rpow_const (Or.inr hγ0.le)).const_mul C) fun k ↦ ?_
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := inv_pos.mpr (Nat.cast_add_one_pos k)
      have hfin_k :
          volume (Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Set.Icc u (u + ((k : ℝ) + 1)⁻¹)) ≠ ⊤ :=
        ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
      refine (measureReal_mono (Set.inter_subset_inter_right _ (Set.preimage_mono
        (Set.Icc_subset_Icc le_rfl (by linarith)))) hfin_k).trans
        (hpos_case u (u + ((k : ℝ) + 1)⁻¹) (by linarith))
    exact h0
  · exact hpos_case u v hlt

private lemma flatExpDeriv_continuous : Continuous flatExpDeriv := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact (flatExpDeriv_of_nonpos hy.le).symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    rw [flatExpDeriv_of_nonpos le_rfl]
    refine ⟨min 1 (Real.sqrt ε), lt_min zero_lt_one (Real.sqrt_pos.mpr hε), fun y hy ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hy ⊢
    by_cases hy0 : y ≤ 0
    · rw [flatExpDeriv_of_nonpos hy0, abs_zero]; exact hε
    · push Not at hy0
      rw [flatExpDeriv_of_pos hy0, abs_of_pos (Real.exp_pos _)]
      have hy_lt : y < Real.sqrt ε := (abs_of_pos hy0 ▸ hy).trans_le (min_le_right _ _)
      have hsq : y ^ 2 < ε := by
        calc y ^ 2 < (Real.sqrt ε) ^ 2 := sq_lt_sq' (by linarith) hy_lt
          _ = ε := Real.sq_sqrt hε.le
      calc Real.exp (-(y ^ 2)⁻¹) = (Real.exp ((y ^ 2)⁻¹))⁻¹ := Real.exp_neg _
        _ ≤ ((y ^ 2)⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (y ^ 2)⁻¹])
        _ = y ^ 2 := inv_inv _
        _ < ε := hsq
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx.ne'
    have hc : ContinuousAt (fun y : ℝ ↦ Real.exp (-(y ^ 2)⁻¹)) x := by
      fun_prop (disch := assumption)
    refine ContinuousAt.congr hc ?_
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact (flatExpDeriv_of_pos hy).symm

private lemma flatExpDeriv_strictMonoOn : StrictMonoOn flatExpDeriv (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [flatExpDeriv_of_nonpos le_rfl, flatExpDeriv_of_pos hxy]; exact Real.exp_pos _
  · rw [flatExpDeriv_of_pos hx0, flatExpDeriv_of_pos (hx0.trans hxy)]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (inv_strictAnti₀ (sq_pos_of_pos hx0)
      (sq_lt_sq' (by linarith) hxy)))

/-- **Section 4.2 Example (ii), part 1 (`CCrystals.tex:993`)**: `flatExpPhase` satisfies Theorem 4.1
(`c1_vanDerCorput`). -/
theorem c1_vanDerCorput_flatExpPhase {χ : ℝ → ℂ} (hχ : ContinuousOn χ (Set.Icc 0 1)) :
    Tendsto (fun ξ : ℝ ↦ ⨆ m : ℝ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * ((ξ * flatExpPhase θ - m * θ : ℝ) : ℂ)) * χ θ‖)
      (cocompact ℝ) (𝓝 0) := by
  refine c1_vanDerCorput (h := flatExpPhase) (h' := flatExpDeriv)
    (fun θ _ ↦ by
      rw [flatExpPhase_def]
      exact (intervalIntegral.integral_hasDerivAt_right
        (flatExpDeriv_continuous.intervalIntegrable 0 θ)
        (flatExpDeriv_continuous.stronglyMeasurableAtFilter _ _)
        flatExpDeriv_continuous.continuousAt).hasDerivWithinAt)
    flatExpDeriv_continuous.continuousOn hχ fun y ↦ ?_
  have hsub : (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | flatExpDeriv θ = y}).Subsingleton := fun a ha b hb ↦
    flatExpDeriv_strictMonoOn.injOn ha.1.1 hb.1.1 (ha.2.trans hb.2.symm)
  exact hsub.measure_zero volume

/-- **Section 4.2 Example (ii), sublevel measure identity (`CCrystals.tex:993`)**:
for `0 < r ≤ e^{-1}`, `|{θ ∈ [0,1] : flatExpDeriv θ ∈ [0, r]}| = 1 / √(log(1/r))`. -/
theorem volume_sublevel_flatExpDeriv {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ Real.exp (-1)) :
    volume.real (Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc 0 r) =
      (Real.sqrt (Real.log (1 / r)))⁻¹ := by
  have hlog_ge1 : 1 ≤ Real.log (1 / r) := by
    rw [one_div, Real.log_inv]
    have := Real.log_le_log hr0 hr1
    rw [Real.log_exp] at this; linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (Real.log (1 / r)) := by
    simpa using Real.sqrt_le_sqrt hlog_ge1
  have hset : Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc 0 r =
      Set.Icc 0 (Real.sqrt (Real.log (1 / r)))⁻¹ := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
    constructor
    · rintro ⟨⟨hθ0, _⟩, _, hle⟩
      refine ⟨hθ0, ?_⟩
      rcases eq_or_lt_of_le hθ0 with rfl | hpos
      · positivity
      · rw [flatExpDeriv_of_pos hpos] at hle
        have h1 : -(θ ^ 2)⁻¹ ≤ Real.log r := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
        have h2 : Real.log (1 / r) ≤ (θ ^ 2)⁻¹ := by
          rw [one_div, Real.log_inv]; linarith
        have h3 : θ ^ 2 ≤ (Real.log (1 / r))⁻¹ := by
          simpa using inv_anti₀ (by linarith) h2
        calc θ = Real.sqrt (θ ^ 2) := (Real.sqrt_sq hpos.le).symm
          _ ≤ Real.sqrt ((Real.log (1 / r))⁻¹) := Real.sqrt_le_sqrt h3
          _ = (Real.sqrt (Real.log (1 / r)))⁻¹ := Real.sqrt_inv _
    · rintro ⟨hθ0, hθu⟩
      refine ⟨⟨hθ0, hθu.trans (inv_le_one_of_one_le₀ hsqrt_ge1)⟩, ?_, ?_⟩
      · rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simp
        · rw [flatExpDeriv_of_pos hpos]; exact (Real.exp_pos _).le
      · rcases eq_or_lt_of_le hθ0 with rfl | hpos
        · simp [hr0.le]
        · rw [flatExpDeriv_of_pos hpos]
          have hsq : θ ^ 2 ≤ (Real.log (1 / r))⁻¹ := by
            calc θ ^ 2 ≤ ((Real.sqrt (Real.log (1 / r)))⁻¹) ^ 2 :=
                  pow_le_pow_left₀ hpos.le hθu 2
              _ = (Real.log (1 / r))⁻¹ := by rw [inv_pow, Real.sq_sqrt (by linarith)]
          have h1 : Real.log (1 / r) ≤ (θ ^ 2)⁻¹ := by
            simpa using inv_anti₀ (sq_pos_of_pos hpos) hsq
          have h2 : -(θ ^ 2)⁻¹ ≤ Real.log r := by rw [one_div, Real.log_inv] at h1; linarith
          simpa [Real.exp_log hr0] using Real.exp_le_exp.mpr h2
  rw [hset, Real.volume_real_Icc_of_le (by positivity), sub_zero]

/-- **Section 4.2 Example (ii), part 2 (`CCrystals.tex:993`)**: `flatExpDeriv` does not satisfy
any polynomial Frostman sublevel bound, so neither Theorem 4.3 nor `δ`-nonflatness applies. -/
theorem not_frostman_flatExpDeriv :
    ¬ ∃ (C : ℝ), 0 < C ∧ ∃ (γ : ℝ), 0 < γ ∧ ∀ u v : ℝ, u ≤ v →
      volume.real (Set.Icc (0 : ℝ) 1 ∩ flatExpDeriv ⁻¹' Set.Icc u v) ≤ C * (v - u) ^ γ := by
  rintro ⟨C, hC0, γ, hγ0, hbd⟩
  let M : ℝ := max 2 (2 * (C + 1) / γ)
  have hM1 : 1 ≤ M := by linarith [le_max_left (2 : ℝ) (2 * (C + 1) / γ)]
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  let r : ℝ := Real.exp (-(M ^ 2))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by nlinarith)
  have hvol := volume_sublevel_flatExpDeriv hr0 hr1
  have hlog : Real.log (1 / r) = M ^ 2 := by
    dsimp only [r]; rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  rw [hlog, Real.sqrt_sq hM_pos.le] at hvol
  have hspec := hbd 0 r hr0.le
  rw [hvol, sub_zero] at hspec
  have hexp_le : r ^ γ ≤ (γ * M ^ 2)⁻¹ := by
    dsimp only [r]
    rw [← Real.exp_mul, show -(M ^ 2) * γ = -(γ * M ^ 2) by ring, Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (γ * M ^ 2)])
  have hM_ge : 2 * (C + 1) / γ ≤ M := le_max_right _ _
  have h1 : C * (γ * M ^ 2)⁻¹ < M⁻¹ := by
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have h2 : 2 * (C + 1) ≤ γ * M := by
      have := (div_le_iff₀ hγ0).mp hM_ge; linarith
    calc C < 2 * (C + 1) := by linarith
      _ ≤ γ * M := h2
      _ = M⁻¹ * (γ * M ^ 2) := by field_simp [hM_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hexp_le hC0.le]

/-- **Section 4.2 Example (iii) (`CCrystals.tex:994-996`)**: if `f : ℝ → ℝ` is continuous and
`δ`-nonflat on `[0, 1]` (`0 < δ ≤ 1`), then its graph `{(x, f x) | x ∈ [0, 1]}` has Hausdorff
dimension `1`. See `counterexample_dimH_graph_without_continuous` and
`README.md ## Formalization Notes` regarding the necessity of `ContinuousOn f (Set.Icc 0 1)`. -/
theorem dimH_graph_eq_one_of_isDeltaNonflat {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hflat : IsDeltaNonflat δ f (Set.Icc 0 1)) :
    dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1} = 1 := by
  classical
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1}
  refine le_antisymm ?_ ?_
  · refine dimH_le fun d' hd' ↦ ?_
    by_contra hlt
    push Not at hlt
    have hs1 : (1 : ℝ) < (d' : ℝ) := by exact_mod_cast hlt
    have hs0 : (0 : ℝ) < (d' : ℝ) := zero_lt_one.trans hs1
    let ε : ℝ := δ * ((d' : ℝ) - 1) / 2
    have hε0 : 0 < ε := by dsimp only [ε]; positivity
    obtain ⟨n₀, hn₀⟩ := (isDeltaNonflat_iff _ _ _).mp hflat ε hε0
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
    let M : ℝ := max M₀ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hf_bd (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : f x ∈ Set.Icc (-M) M := by
      have h := (hM₀ x hx).trans (le_max_left M₀ 1)
      rw [Real.norm_eq_abs, abs_le] at h; exact h
    have hmu_le : μH[(d' : ℝ)] G ≤ 0 := by
      let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-δ * (n : ℝ))
      let Nx : ℕ → ℕ := fun n ↦ Nat.ceil ((r n)⁻¹)
      let Ny : ℕ → ℕ := fun n ↦ Nat.ceil (2 * M * (r n)⁻¹)
      have hcover (n : ℕ) (hn : n₀ ≤ n) :
          ∃ (S : Finset (ℕ × ℕ)),
            (S.card : ℝ) ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) ∧
            G ⊆ ⋃ p ∈ S,
              Set.Icc ((p.1 : ℝ) * r n) (((p.1 : ℝ) + 1) * r n) ×ˢ
              Set.Icc (-M + (p.2 : ℝ) * r n) (-M + ((p.2 : ℝ) + 1) * r n) := by
        have hr_pos : 0 < r n := by dsimp only [r]; positivity
        let hstep : ℝ := (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
        have hhstep_pos : 0 < hstep := by dsimp only [hstep]; positivity
        let K : ℕ := Nat.ceil (2 * M / hstep)
        let J : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) * r n) (((k : ℝ) + 1) * r n)
        let Iy : ℕ → Set ℝ := fun i ↦ Set.Icc (-M + (i : ℝ) * hstep) (-M + ((i : ℝ) + 1) * hstep)
        let hits : ℕ → Finset ℕ := fun k ↦
          (Finset.range K).filter fun i ↦ (Set.Icc (0 : ℝ) 1 ∩ J k ∩ f ⁻¹' Iy i).Nonempty
        have hcol_hit (i : ℕ) (_hi : i ∈ Finset.range K) :
            (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) ≤
              3 * (2 : ℝ) ^ (ε * (n : ℝ)) := by
          let Ai : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ f ⁻¹' Iy i
          have hdiam : Metric.diam (f '' Ai) < (2 : ℝ) ^ (-(n : ℤ)) := by
            have hsub : f '' Ai ⊆ Iy i := by rintro _ ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
            calc Metric.diam (f '' Ai) ≤ Metric.diam (Iy i) :=
                  Metric.diam_mono hsub (Metric.isBounded_Icc _ _)
              _ = hstep := by
                  dsimp only [Iy]
                  rw [Real.diam_Icc (by linarith)]; ring
              _ < (2 : ℝ) ^ (-(n : ℤ)) := by
                  dsimp only [hstep]; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
                  exact inv_strictAnti₀ (by positivity)
                    (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) n])
          obtain ⟨Cset, hC_card, hC_cov⟩ := hn₀ n hn Ai Set.inter_subset_left
            ((Metric.isBounded_Icc (0 : ℝ) 1).subset Set.inter_subset_left) hdiam
          have hsub_fin : ((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k) ⊆
              Cset.biUnion fun c ↦ (Finset.range (Nx n)).filter fun k ↦
                (J k ∩ Set.Icc c (c + r n)).Nonempty := by
            intro k hk
            obtain ⟨hk_r, hki⟩ := Finset.mem_filter.mp hk
            have hne := (Finset.mem_filter.mp (by simpa only [hits] using hki)).2
            obtain ⟨x, ⟨hx01, hxk⟩, hxf⟩ := hne
            have hxc := hC_cov ⟨hx01, hxf⟩
            simp only [Set.mem_iUnion, exists_prop] at hxc
            obtain ⟨c, hcC, hxc⟩ := hxc
            exact Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hk_r, ⟨x, hxk, hxc⟩⟩⟩
          have hcard_each (c : ℝ) :
              ((Finset.range (Nx n)).filter fun k ↦ (J k ∩ Set.Icc c (c + r n)).Nonempty).card ≤
                3 := by
            let F : Finset ℕ :=
              (Finset.range (Nx n)).filter fun k ↦ (J k ∩ Set.Icc c (c + r n)).Nonempty
            by_cases hne : F.Nonempty
            · let k₀ := F.min' hne
              have hk₀ : k₀ ∈ F := F.min'_mem hne
              have hF_sub : F ⊆ Finset.Icc k₀ (k₀ + 2) := by
                intro k hk
                refine Finset.mem_Icc.mpr ⟨F.min'_le k hk, ?_⟩
                obtain ⟨x₀, ⟨_, hx₀r⟩, hx₀c1, _⟩ := (Finset.mem_filter.mp hk₀).2
                obtain ⟨x, ⟨hxl, _⟩, _, hxc2⟩ := (Finset.mem_filter.mp hk).2
                have hle : (k : ℝ) ≤ (k₀ : ℝ) + 2 := by
                  have hmul : ((k : ℝ) - ((k₀ : ℝ) + 1)) * r n ≤ 1 * r n := by linarith
                  have := (mul_le_mul_iff_left₀ hr_pos).mp hmul
                  linarith
                exact_mod_cast hle
              exact (Finset.card_le_card hF_sub).trans (by simp [Nat.card_Icc]; omega)
            · change F.card ≤ 3; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
          have h1 : (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) ≤
              (Cset.card : ℝ) * 3 := by
            have hle := (Finset.card_le_card hsub_fin).trans
              (Finset.card_biUnion_le.trans
                (Finset.sum_le_card_nsmul Cset _ 3 fun c _ ↦ hcard_each c))
            simpa [nsmul_eq_mul] using (Nat.cast_le (α := ℝ)).mpr hle
          nlinarith [hC_card]
        have hsum_hits : (∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ)) ≤
            3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ)) := by
          have hswap : (∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ)) =
              ∑ i ∈ Finset.range K,
                (((Finset.range (Nx n)).filter fun k ↦ i ∈ hits k).card : ℝ) := by
            norm_cast
            have hcard_k (k : ℕ) : (hits k).card =
                ∑ i ∈ Finset.range K, if i ∈ hits k then 1 else 0 := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext i; simp only [Finset.mem_filter]
              exact ⟨fun hi ↦ ⟨(Finset.mem_filter.mp hi).1, hi⟩, fun h ↦ h.2⟩
            simp_rw [hcard_k]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [hswap]
          exact (Finset.sum_le_sum fun i hi ↦ hcol_hit i hi).trans_eq (by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
        let boxCols : ℕ → Finset (ℕ × ℕ) := fun k ↦
          ((Finset.range (Ny n)).filter fun (j : ℕ) ↦
            (Set.Icc (0 : ℝ) 1 ∩ J k ∩
              f ⁻¹' Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n)).Nonempty).map
            ⟨fun j ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
        let S : Finset (ℕ × ℕ) := (Finset.range (Nx n)).biUnion boxCols
        have hbox_card (k : ℕ) : ((boxCols k).card : ℝ) ≤
            2 + (hstep / r n) * ((hits k).card : ℝ) := by
          let B : Finset ℕ := (Finset.range (Ny n)).filter fun (j : ℕ) ↦
            (Set.Icc (0 : ℝ) 1 ∩ J k ∩
              f ⁻¹' Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n)).Nonempty
          have hcard_eq : (boxCols k).card = B.card := Finset.card_map _
          rw [hcard_eq]
          by_cases hB : B.Nonempty
          · let j₀ : ℕ := B.min' hB
            let j₁ : ℕ := B.max' hB
            have hj₀ : j₀ ∈ B := B.min'_mem hB
            have hj₁ : j₁ ∈ B := B.max'_mem hB
            have hj01 : j₀ ≤ j₁ := B.min'_le j₁ hj₁
            have hB_le : B.card ≤ j₁ - j₀ + 1 := by
              have hsub : B ⊆ Finset.Icc j₀ j₁ := fun j hj ↦
                Finset.mem_Icc.mpr ⟨B.min'_le j hj, B.le_max' j hj⟩
              exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc]; omega)
            obtain ⟨x₀, ⟨hx₀01, hx₀J⟩, _, hx₀f2⟩ := (Finset.mem_filter.mp hj₀).2
            obtain ⟨x₁, ⟨hx₁01, hx₁J⟩, hx₁f1, _⟩ := (Finset.mem_filter.mp hj₁).2
            by_cases hgap : j₁ ≤ j₀ + 1
            · have : (B.card : ℝ) ≤ 2 := by exact_mod_cast hB_le.trans (by omega)
              linarith [mul_nonneg (div_nonneg hhstep_pos.le hr_pos.le)
                (Nat.cast_nonneg (α := ℝ) (hits k).card)]
            · push Not at hgap
              have hlow : f x₀ ≤ f x₁ := by
                have hle : ((j₀ : ℝ) + 1) ≤ (j₁ : ℝ) := by exact_mod_cast (by omega : j₀ + 1 ≤ j₁)
                nlinarith [hx₀f2, hx₁f1]
              have hint_sub : Set.Icc (f x₀) (f x₁) ⊆ f '' (Set.Icc (0 : ℝ) 1 ∩ J k) := by
                have hconn : IsPreconnected (Set.Icc (0 : ℝ) 1 ∩ J k) :=
                  ((convex_Icc (0 : ℝ) 1).inter (convex_Icc _ _)).isPreconnected
                exact (hconn.image f (hf_cont.mono Set.inter_subset_left)).Icc_subset
                  ⟨x₀, ⟨hx₀01, hx₀J⟩, rfl⟩ ⟨x₁, ⟨hx₁01, hx₁J⟩, rfl⟩
              have hcov_Icc : Set.Icc (f x₀) (f x₁) ⊆ ⋃ i ∈ hits k, Iy i := by
                intro y hy
                have hyM : y ∈ Set.Icc (-M) M :=
                  ⟨(hf_bd x₀ hx₀01).1.trans hy.1, hy.2.trans (hf_bd x₁ hx₁01).2⟩
                let i : ℕ := min (K - 1) (Nat.floor ((y + M) / hstep))
                have hK_pos : 0 < K := Nat.ceil_pos.mpr (by positivity)
                have hi_lt : i < K :=
                  lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos zero_lt_one)
                have hy_mem : y ∈ Iy i := by
                  dsimp only [Iy]
                  by_cases hfl : Nat.floor ((y + M) / hstep) ≤ K - 1
                  · have hi_eq : i = Nat.floor ((y + M) / hstep) := min_eq_right hfl
                    rw [hi_eq]
                    have h1 := Nat.floor_le (div_nonneg (show 0 ≤ y + M by linarith [hyM.1])
                      hhstep_pos.le)
                    have h2 := Nat.lt_floor_add_one ((y + M) / hstep)
                    constructor
                    · have := (le_div_iff₀ hhstep_pos).mp h1; linarith
                    · have := (div_lt_iff₀ hhstep_pos).mp h2; linarith
                  · push Not at hfl
                    have hi_eq : i = K - 1 := min_eq_left hfl.le
                    rw [hi_eq]
                    have h1 : ((K - 1 : ℕ) : ℝ) ≤ (y + M) / hstep :=
                      (Nat.cast_le.mpr hfl.le).trans
                        (Nat.floor_le (div_nonneg (show 0 ≤ y + M by linarith [hyM.1])
                          hhstep_pos.le))
                    have h2 : 2 * M / hstep ≤ (K : ℝ) := Nat.le_ceil _
                    have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
                      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]; ring
                    constructor
                    · have := (le_div_iff₀ hhstep_pos).mp h1; linarith
                    · rw [hK1]; have := (div_le_iff₀ hhstep_pos).mp h2; linarith [hyM.2]
                obtain ⟨x, hx_mem, hfx⟩ := hint_sub hy
                refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hi_lt,
                    ⟨x, hx_mem, by simpa [Set.mem_preimage, hfx] using hy_mem⟩⟩, hy_mem⟩
              have hvol_le : f x₁ - f x₀ ≤ ((hits k).card : ℝ) * hstep := by
                have hU_fin : volume (⋃ i ∈ hits k, Iy i) ≠ ⊤ :=
                  ((measure_biUnion_finset_le _ _).trans_lt
                    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Icc_lt_top)).ne
                have h1 : volume.real (Set.Icc (f x₀) (f x₁)) ≤
                    volume.real (⋃ i ∈ hits k, Iy i) := measureReal_mono hcov_Icc hU_fin
                have h2 : volume.real (⋃ i ∈ hits k, Iy i) ≤
                    ∑ i ∈ hits k, volume.real (Iy i) := measureReal_biUnion_finset_le _ _
                have hlen (i : ℕ) : volume.real (Iy i) = hstep := by
                  dsimp only [Iy]; rw [Real.volume_real_Icc_of_le (by linarith)]; ring
                rw [Real.volume_real_Icc_of_le hlow] at h1
                refine (h1.trans h2).trans_eq ?_
                rw [Finset.sum_congr rfl fun i _ ↦ hlen i, Finset.sum_const, nsmul_eq_mul]
              have hdiff_j : ((j₁ : ℝ) - (j₀ : ℝ) - 1) * r n ≤ f x₁ - f x₀ := by linarith
              have hdiv_le : (j₁ : ℝ) - (j₀ : ℝ) - 1 ≤ (hstep / r n) * ((hits k).card : ℝ) := by
                rw [show (hstep / r n) * ((hits k).card : ℝ) =
                  (((hits k).card : ℝ) * hstep) / r n by ring]
                exact (le_div_iff₀ hr_pos).mpr (hdiff_j.trans hvol_le)
              have hB_real : (B.card : ℝ) ≤ (j₁ : ℝ) - (j₀ : ℝ) + 1 := by
                have := (Nat.cast_le (α := ℝ)).mpr hB_le
                rw [Nat.cast_add, Nat.cast_sub hj01, Nat.cast_one] at this
                exact this
              linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.card_empty, Nat.cast_zero]
            positivity
        refine ⟨S, ?_, ?_⟩
        · have hS_le : (S.card : ℝ) ≤ ∑ k ∈ Finset.range (Nx n), ((boxCols k).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
          have hNx_le : (Nx n : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) + 1 := by
            have hinv : (r n)⁻¹ = (2 : ℝ) ^ (δ * (n : ℝ)) := by
              dsimp only [r]; rw [← Real.rpow_neg zero_le_two, neg_mul, neg_neg]
            rw [← hinv]
            exact (Nat.ceil_lt_add_one (inv_nonneg.mpr hr_pos.le)).le
          have hK_le : (K : ℝ) ≤ 2 * M / hstep + 1 :=
            (Nat.ceil_lt_add_one (by positivity)).le
          have hhstep_le1 : hstep ≤ 1 := by
            dsimp only [hstep]; rw [zpow_neg, zpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have h1_le_powε : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ)) :=
            Real.one_le_rpow (by norm_num) (by positivity)
          have hinv_r : (r n)⁻¹ = (2 : ℝ) ^ (δ * (n : ℝ)) := by
            dsimp only [r]; rw [← Real.rpow_neg zero_le_two, neg_mul, neg_neg]
          calc (S.card : ℝ)
              ≤ ∑ k ∈ Finset.range (Nx n), (2 + (hstep / r n) * ((hits k).card : ℝ)) :=
                hS_le.trans (Finset.sum_le_sum fun k _ ↦ hbox_card k)
            _ = 2 * (Nx n : ℝ) +
                (hstep / r n) * ∑ k ∈ Finset.range (Nx n), ((hits k).card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← Finset.mul_sum]; ring
            _ ≤ 2 * ((2 : ℝ) ^ (δ * (n : ℝ)) + 1) +
                (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ))) := by
                gcongr
            _ ≤ 4 * (2 : ℝ) ^ (δ * (n : ℝ)) +
                3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by
                have hKh : (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ))) ≤
                    3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by
                  have hK' : hstep * (K : ℝ) ≤ 2 * M + hstep := by
                    calc hstep * (K : ℝ) ≤ hstep * (2 * M / hstep + 1) :=
                          mul_le_mul_of_nonneg_left hK_le hhstep_pos.le
                      _ = 2 * M + hstep := by field_simp [hhstep_pos.ne']
                  calc (hstep / r n) * (3 * (K : ℝ) * (2 : ℝ) ^ (ε * (n : ℝ)))
                      = 3 * (hstep * (K : ℝ)) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by ring
                    _ ≤ 3 * (2 * M + hstep) * (r n)⁻¹ * (2 : ℝ) ^ (ε * (n : ℝ)) := by gcongr
                linarith
            _ ≤ 4 * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) +
                3 * (3 * M) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) := by
                rw [hinv_r, show (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) =
                  (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) by
                    rw [← Real.rpow_add two_pos]; congr 1; ring]
                have h2M : 2 * M + hstep ≤ 3 * M := by linarith
                have h4 : 4 * (2 : ℝ) ^ (δ * (n : ℝ)) ≤
                    4 * ((2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) :=
                  mul_le_mul_of_nonneg_left
                    (le_mul_of_one_le_right (by positivity) h1_le_powε) (by norm_num)
                have h9 : 3 * (2 * M + hstep) * (2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ)) ≤
                    3 * (3 * M) * ((2 : ℝ) ^ (δ * (n : ℝ)) * (2 : ℝ) ^ (ε * (n : ℝ))) := by
                  rw [mul_assoc (3 * (2 * M + hstep))]
                  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                linarith
            _ ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) := by
                nlinarith [Real.rpow_pos_of_pos two_pos ((δ + ε) * (n : ℝ))]
        · rintro ⟨x, y⟩ ⟨hx01, hy⟩
          dsimp only at hx01 hy; subst hy
          let k : ℕ := min (Nx n - 1) (Nat.floor (x / r n))
          have hNx_pos : 0 < Nx n := Nat.ceil_pos.mpr (inv_pos.mpr hr_pos)
          have hk_lt : k < Nx n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNx_pos zero_lt_one)
          have hxk : x ∈ J k := by
            dsimp only [J]
            by_cases hfl : Nat.floor (x / r n) ≤ Nx n - 1
            · have hk_eq : k = Nat.floor (x / r n) := min_eq_right hfl
              rw [hk_eq]
              have h1 := Nat.floor_le (div_nonneg hx01.1 hr_pos.le)
              have h2 := Nat.lt_floor_add_one (x / r n)
              exact ⟨(le_div_iff₀ hr_pos).mp h1, ((div_lt_iff₀ hr_pos).mp h2).le⟩
            · push Not at hfl
              have hk_eq : k = Nx n - 1 := min_eq_left hfl.le
              rw [hk_eq]
              have h1 : ((Nx n - 1 : ℕ) : ℝ) ≤ x / r n :=
                (Nat.cast_le.mpr hfl.le).trans (Nat.floor_le (div_nonneg hx01.1 hr_pos.le))
              have h2 : (r n)⁻¹ ≤ (Nx n : ℝ) := Nat.le_ceil _
              have hN1 : ((Nx n - 1 : ℕ) : ℝ) + 1 = (Nx n : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ Nx n), Nat.cast_one]; ring
              refine ⟨(le_div_iff₀ hr_pos).mp h1, ?_⟩
              rw [hN1]
              exact hx01.2.trans (by
                have := mul_le_mul_of_nonneg_right h2 hr_pos.le
                rwa [inv_mul_cancel₀ hr_pos.ne'] at this)
          have hfxM := hf_bd x hx01
          let j : ℕ := min (Ny n - 1) (Nat.floor ((f x + M) / r n))
          have hNy_pos : 0 < Ny n := Nat.ceil_pos.mpr (by positivity)
          have hj_lt : j < Ny n := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hNy_pos zero_lt_one)
          have hfxj : f x ∈ Set.Icc (-M + (j : ℝ) * r n) (-M + ((j : ℝ) + 1) * r n) := by
            by_cases hfl : Nat.floor ((f x + M) / r n) ≤ Ny n - 1
            · have hj_eq : j = Nat.floor ((f x + M) / r n) := min_eq_right hfl
              rw [hj_eq]
              have h1 := Nat.floor_le (div_nonneg (show 0 ≤ f x + M by linarith [hfxM.1])
                hr_pos.le)
              have h2 := Nat.lt_floor_add_one ((f x + M) / r n)
              exact ⟨by linarith [(le_div_iff₀ hr_pos).mp h1],
                by linarith [(div_lt_iff₀ hr_pos).mp h2]⟩
            · push Not at hfl
              have hj_eq : j = Ny n - 1 := min_eq_left hfl.le
              rw [hj_eq]
              have h1 : ((Ny n - 1 : ℕ) : ℝ) ≤ (f x + M) / r n :=
                (Nat.cast_le.mpr hfl.le).trans
                  (Nat.floor_le (div_nonneg (show 0 ≤ f x + M by linarith [hfxM.1]) hr_pos.le))
              have h2 : 2 * M * (r n)⁻¹ ≤ (Ny n : ℝ) := Nat.le_ceil _
              have hN1 : ((Ny n - 1 : ℕ) : ℝ) + 1 = (Ny n : ℝ) := by
                rw [Nat.cast_sub (by omega : 1 ≤ Ny n), Nat.cast_one]; ring
              refine ⟨by linarith [(le_div_iff₀ hr_pos).mp h1], ?_⟩
              rw [hN1]
              have hmul := mul_le_mul_of_nonneg_right h2 hr_pos.le
              rw [mul_assoc, inv_mul_cancel₀ hr_pos.ne', mul_one] at hmul
              linarith [hfxM.2]
          refine Set.mem_iUnion₂.mpr ⟨(k, j), Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_map.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ⟨x, ⟨hx01, hxk⟩, hfxj⟩⟩,
                rfl⟩⟩, hxk, hfxj⟩
      let Sfun : ℕ → Finset (ℕ × ℕ) := fun n ↦
        if h : n₀ ≤ n then (hcover n h).choose else ∅
      have hS_spec (n : ℕ) (hn : n₀ ≤ n) :
          ((Sfun n).card : ℝ) ≤ (20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ)) ∧
          G ⊆ ⋃ p ∈ Sfun n,
            Set.Icc ((p.1 : ℝ) * r n) (((p.1 : ℝ) + 1) * r n) ×ˢ
            Set.Icc (-M + (p.2 : ℝ) * r n) (-M + ((p.2 : ℝ) + 1) * r n) := by
        simpa [Sfun, hn] using (hcover n hn).choose_spec
      let t : ∀ n : ℕ, Sfun n → Set (ℝ × ℝ) := fun n p ↦
        Set.Icc ((p.1.1 : ℝ) * r n) (((p.1.1 : ℝ) + 1) * r n) ×ˢ
        Set.Icc (-M + (p.1.2 : ℝ) * r n) (-M + ((p.1.2 : ℝ) + 1) * r n)
      have hr_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (r n)) atTop (𝓝 0) := by
        have h0 : Tendsto r atTop (𝓝 0) := by
          have hmul : Tendsto (fun n : ℕ ↦ -δ * (n : ℝ)) atTop atBot :=
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ0) tendsto_natCast_atTop_atTop)
          have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * (-δ * (n : ℝ)))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) hmul)
          exact h1.congr fun n ↦ by
            dsimp only [r]; rw [Real.rpow_def_of_pos two_pos]
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp h0
      have hdiam_le (n : ℕ) (p : Sfun n) : ediam (t n p) ≤ ENNReal.ofReal (r n) := by
        refine ediam_le_of_forall_dist_le fun a ha b hb ↦ ?_
        rw [Prod.dist_eq, max_le_iff]
        constructor
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2]
        · rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
      have hcov_ev : ∀ᶠ n in atTop, G ⊆ ⋃ p : Sfun n, t n p := by
        filter_upwards [eventually_ge_atTop n₀] with n hn
        intro x hx
        have hmem := (hS_spec n hn).2 hx
        simp only [Set.mem_iUnion, exists_prop] at hmem ⊢
        obtain ⟨p, hp, hxp⟩ := hmem
        exact ⟨⟨p, hp⟩, hxp⟩
      have hlim := Measure.hausdorffMeasure_le_liminf_sum (d' : ℝ) G
        (fun n ↦ ENNReal.ofReal (r n)) hr_tend t
        (Eventually.of_forall hdiam_le) hcov_ev
      refine hlim.trans ?_
      have hsum_tend :
          Tendsto (fun n : ℕ ↦ ∑ p : Sfun n, ediam (t n p) ^ (d' : ℝ)) atTop (𝓝 0) := by
        have hdom_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((20 * M + 4) *
            (2 : ℝ) ^ (-(ε * (n : ℝ))))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n : ℕ ↦ (20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ))))
              atTop (𝓝 0) := by
            have hmul : Tendsto (fun n : ℕ ↦ -(ε * (n : ℝ))) atTop atBot := by
              simpa [neg_mul] using
                Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hε0) tendsto_natCast_atTop_atTop
            have h1 : Tendsto (fun n : ℕ ↦ Real.exp (Real.log 2 * -(ε * (n : ℝ)))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) hmul)
            have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(ε * (n : ℝ)))) atTop (𝓝 0) :=
              h1.congr fun n ↦ (Real.rpow_def_of_pos two_pos _).symm
            simpa using h2.const_mul (20 * M + 4)
          simpa only [Function.comp_def, ENNReal.ofReal_zero] using
            (ENNReal.continuous_ofReal.tendsto 0).comp h0
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_tend
          (Eventually.of_forall fun _ ↦ bot_le) ?_
        filter_upwards [eventually_ge_atTop n₀] with n hn
        calc ∑ p : Sfun n, ediam (t n p) ^ (d' : ℝ)
            ≤ ∑ _p : Sfun n, (ENNReal.ofReal (r n)) ^ (d' : ℝ) :=
              Finset.sum_le_sum fun p _ ↦ ENNReal.rpow_le_rpow (hdiam_le n p) hs0.le
          _ = ((Sfun n).card : ℝ≥0∞) * ENNReal.ofReal ((r n) ^ (d' : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
                ENNReal.ofReal_rpow_of_pos (by dsimp only [r]; positivity)]
          _ = ENNReal.ofReal (((Sfun n).card : ℝ) * (r n) ^ (d' : ℝ)) := by
              rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal ((20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ)))) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hr_pow : (r n) ^ (d' : ℝ) = (2 : ℝ) ^ (-δ * (d' : ℝ) * (n : ℝ)) := by
                dsimp only [r]; rw [← Real.rpow_mul zero_le_two]; congr 1; ring
              calc ((Sfun n).card : ℝ) * (r n) ^ (d' : ℝ)
                  ≤ ((20 * M + 4) * (2 : ℝ) ^ ((δ + ε) * (n : ℝ))) *
                      (2 : ℝ) ^ (-δ * (d' : ℝ) * (n : ℝ)) := by
                    rw [hr_pow]
                    exact mul_le_mul_of_nonneg_right (hS_spec n hn).1 (by positivity)
                _ = (20 * M + 4) * (2 : ℝ) ^ (-(ε * (n : ℝ))) := by
                    rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; dsimp only [ε]; ring
      exact hsum_tend.liminf_eq.le
    exact (ne_of_lt (hmu_le.trans_lt (by simp))) hd'
  · have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝 ((1 / 2 : ℝ)) := Icc_mem_nhds (by norm_num) (by norm_num)
    have hdim_Icc : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
      rw [Real.dimH_of_mem_nhds hmem, Module.finrank_self, Nat.cast_one]
    have himg : Prod.fst '' G = Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [Set.mem_image, G, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, ⟨hx, _⟩, h1⟩ ↦ h1 ▸ hx, fun hx ↦ ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩⟩
    calc (1 : ℝ≥0∞) = dimH (Set.Icc (0 : ℝ) 1) := hdim_Icc.symm
      _ = dimH (Prod.fst '' G) := by rw [himg]
      _ ≤ dimH G := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).dimH_image_le G

/-- Non-degenerate witness: the identity function `fun x : ℝ ↦ x` is `1`-nonflat on
`[0, 1]`, hence satisfies both `frostman_of_isDeltaNonflat` and
`dimH_graph_eq_one_of_isDeltaNonflat`. -/
theorem witness_isDeltaNonflat_id :
    IsDeltaNonflat 1 (fun x : ℝ ↦ x) (Set.Icc 0 1) ∧
      dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = p.1} = 1 := by
  have hflat : IsDeltaNonflat 1 (fun x : ℝ ↦ x) (Set.Icc 0 1) := by
    rw [isDeltaNonflat_iff]
    intro ε hε
    refine ⟨1, fun n hn A _ hAbdd hdiam ↦ ?_⟩
    by_cases hne : A.Nonempty
    · let a : ℝ := sInf A
      refine ⟨{a}, ?_, fun x hxA ↦ ?_⟩
      · have h0 : 0 < ε * (n : ℝ) := mul_pos hε (by exact_mod_cast hn)
        have hlt : (1 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) :=
          Real.one_lt_rpow (by norm_num) h0
        simpa using hlt
      · refine Set.mem_iUnion₂.mpr ⟨a, Finset.mem_singleton_self a, ?_⟩
        have hax : a ≤ x := csInf_le hAbdd.bddBelow hxA
        have hxa : x - a ≤ Metric.diam A :=
          sub_le_iff_le_add'.mpr (by
            have hle : ∀ y ∈ A, x - Metric.diam A ≤ y := fun y hy ↦ by
              have hd : dist x y ≤ Metric.diam A := Metric.dist_le_diam_of_mem hAbdd hxA hy
              rw [Real.dist_eq] at hd
              linarith [(abs_le.mp hd).2]
            have hinf : x - Metric.diam A ≤ a := le_csInf hne hle
            linarith)
        have hdiam_le : Metric.diam A ≤ (2 : ℝ) ^ (-1 * (n : ℝ)) := by
          simpa [Set.image_id, Real.rpow_neg zero_le_two, zpow_neg, zpow_natCast] using hdiam.le
        exact ⟨hax, by linarith⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨∅, by simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity, by simp⟩
  exact ⟨hflat, dimH_graph_eq_one_of_isDeltaNonflat zero_lt_one le_rfl continuousOn_id hflat⟩

private def ceBit (k : ℕ) (x : ℝ) : ℕ :=
  Nat.floor (x * (2 : ℝ) ^ (k + 1)) % 2

private lemma ceBit_lt_two (k : ℕ) (x : ℝ) : ceBit k x < 2 :=
  Nat.mod_lt _ (by norm_num)

private lemma floor_mul_two_pow_succ_div_two {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Nat.floor (x * (2 : ℝ) ^ (k + 1)) / 2 = Nat.floor (x * (2 : ℝ) ^ k) := by
  let q : ℕ := Nat.floor (x * (2 : ℝ) ^ k)
  have hq1 : (q : ℝ) ≤ x * (2 : ℝ) ^ k := Nat.floor_le (by positivity)
  have hq2 : x * (2 : ℝ) ^ k < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : ((2 * q : ℕ) : ℝ) ≤ x * (2 : ℝ) ^ (k + 1) := by
    push_cast; rw [pow_succ]; linarith
  have h2 : x * (2 : ℝ) ^ (k + 1) < ((2 * q + 2 : ℕ) : ℝ) := by
    push_cast; rw [pow_succ]; linarith
  have hlo : 2 * q ≤ Nat.floor (x * (2 : ℝ) ^ (k + 1)) := Nat.le_floor h1
  have hhi : Nat.floor (x * (2 : ℝ) ^ (k + 1)) < 2 * q + 2 :=
    (Nat.floor_lt' (by omega)).mpr h2
  omega

private lemma floor_mul_two_pow_add_div {x : ℝ} (hx : 0 ≤ x) (k d : ℕ) :
    Nat.floor (x * (2 : ℝ) ^ (k + d)) / 2 ^ d = Nat.floor (x * (2 : ℝ) ^ k) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [show (2 ^ (d + 1) : ℕ) = 2 * 2 ^ d by ring, ← Nat.div_div_eq_div_mul,
        show k + (d + 1) = (k + d) + 1 by omega, floor_mul_two_pow_succ_div_two hx (k + d), ih]

private lemma floor_eq_of_ceBit_eq {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y)
    (hy1 : y < 1) (m : ℕ) (hbit : ∀ k < m, ceBit k x = ceBit k y) :
    Nat.floor (x * (2 : ℝ) ^ m) = Nat.floor (y * (2 : ℝ) ^ m) := by
  induction m with
  | zero =>
      simp only [pow_zero, mul_one]
      rw [Nat.floor_eq_zero.mpr hx1, Nat.floor_eq_zero.mpr hy1]
  | succ m ih =>
      have hdiv : Nat.floor (x * (2 : ℝ) ^ (m + 1)) / 2 =
          Nat.floor (y * (2 : ℝ) ^ (m + 1)) / 2 := by
        rw [floor_mul_two_pow_succ_div_two hx0 m, floor_mul_two_pow_succ_div_two hy0 m]
        exact ih fun k hk ↦ hbit k (by omega)
      have hmod : Nat.floor (x * (2 : ℝ) ^ (m + 1)) % 2 =
          Nat.floor (y * (2 : ℝ) ^ (m + 1)) % 2 := hbit m (by omega)
      rw [← Nat.div_add_mod (Nat.floor (x * (2 : ℝ) ^ (m + 1))) 2,
        ← Nat.div_add_mod (Nat.floor (y * (2 : ℝ) ^ (m + 1))) 2, hdiv, hmod]

private lemma ceBit_eq_testBit {x : ℝ} (hx0 : 0 ≤ x) {k R : ℕ} (hkR : k < R) :
    decide (ceBit k x = 1) = (Nat.floor (x * (2 : ℝ) ^ R)).testBit (R - 1 - k) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hR : (k + 1) + (R - 1 - k) = R := by omega
  have hdiv := floor_mul_two_pow_add_div hx0 (k + 1) (R - 1 - k)
  rw [hR] at hdiv
  rw [hdiv]; rfl

private def ceSeq (k : ℕ) (x : ℝ) : ℕ :=
  if k % 2 = 0 then ceBit (k / 2) x else ceBit (10 * (k / 2)) x

private lemma ceSeq_lt_two (k : ℕ) (x : ℝ) : ceSeq k x < 2 := by
  dsimp only [ceSeq]; split_ifs <;> exact ceBit_lt_two _ x

private def ceFun (x : ℝ) : ℝ :=
  if x = 1 then 1 else ∑' k : ℕ, (1 + (ceSeq k x : ℝ)) * (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))

private lemma four_zpow_neg (m : ℕ) : (4 : ℝ) ^ (-(m : ℤ)) = ((4 : ℝ)⁻¹) ^ m := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma ceFun_summable (x : ℝ) :
    Summable fun k : ℕ ↦ (1 + (ceSeq k x : ℝ)) * (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
  have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) * 4⁻¹ * ((4 : ℝ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((2 : ℝ) * 4⁻¹)
  refine hgeom.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hk2 : (1 + (ceSeq k x : ℝ)) ≤ 2 := by
    have : (ceSeq k x : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ceSeq_lt_two k x)
    linarith
  rw [four_zpow_neg (k + 1), pow_succ']
  calc (1 + (ceSeq k x : ℝ)) * ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k)
      ≤ 2 * ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k) := mul_le_mul_of_nonneg_right hk2 (by positivity)
    _ = 2 * 4⁻¹ * ((4 : ℝ)⁻¹) ^ k := by ring

private lemma ceFun_mem_Icc {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ceFun x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h1 : x = 1
  · simp [ceFun, h1]
  · simp only [ceFun, h1, ↓reduceIte]
    constructor
    · exact tsum_nonneg fun k ↦ by positivity
    · have hgeom : Summable fun k : ℕ ↦ (2 : ℝ) * 4⁻¹ * ((4 : ℝ)⁻¹) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left ((2 : ℝ) * 4⁻¹)
      have hle : (∑' k : ℕ, (1 + (ceSeq k x : ℝ)) * (4 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ≤
          ∑' k : ℕ, (2 : ℝ) * 4⁻¹ * ((4 : ℝ)⁻¹) ^ k := by
        refine (ceFun_summable x).tsum_le_tsum (fun k ↦ ?_) hgeom
        have hk2 : (1 + (ceSeq k x : ℝ)) ≤ 2 := by
          have : (ceSeq k x : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (ceSeq_lt_two k x)
          linarith
        rw [four_zpow_neg (k + 1), pow_succ']
        calc (1 + (ceSeq k x : ℝ)) * ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k)
            ≤ 2 * ((4 : ℝ)⁻¹ * ((4 : ℝ)⁻¹) ^ k) := mul_le_mul_of_nonneg_right hk2 (by positivity)
          _ = 2 * 4⁻¹ * ((4 : ℝ)⁻¹) ^ k := by ring
      refine hle.trans ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private lemma ceSeq_eq_of_dist_lt {x y : ℝ} (hx1 : x ≠ 1) (hy1 : y ≠ 1) {M : ℕ}
    (hdist : |ceFun x - ceFun y| < (2 / 3 : ℝ) * (4 : ℝ) ^ (-(M : ℤ))) :
    ∀ j < M, ceSeq j x = ceSeq j y := by
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ j : ℕ, ceSeq j x ≠ ceSeq j y := ⟨hne.choose, hne.choose_spec.2⟩
  let j₀ : ℕ := Nat.find hex
  have hj₀_ne : ceSeq j₀ x ≠ ceSeq j₀ y := Nat.find_spec hex
  have hj₀_lt : j₀ < M := by
    by_contra hge
    exact Nat.find_min hex (lt_of_lt_of_le hne.choose_spec.1 (not_lt.mp hge)) hne.choose_spec.2
  have hj₀_min : ∀ k < j₀, ceSeq k x = ceSeq k y := fun k hk ↦ by
    by_contra h
    exact Nat.find_min hex hk h
  let d : ℕ → ℝ := fun k ↦
    ((ceSeq k x : ℝ) - (ceSeq k y : ℝ)) * ((4 : ℝ)⁻¹) ^ (k + 1)
  have hd_sum : Summable d := by
    refine ((ceFun_summable x).sub (ceFun_summable y)).congr fun k ↦ ?_
    dsimp only [d]; rw [four_zpow_neg (k + 1)]; ring
  have hdiff_eq : ceFun x - ceFun y = ∑' k : ℕ, d k := by
    simp only [ceFun, hx1, hy1, ↓reduceIte, ← (ceFun_summable x).tsum_sub (ceFun_summable y)]
    refine tsum_congr fun k ↦ ?_
    dsimp only [d]; rw [four_zpow_neg (k + 1)]; ring
  have hsplit := hd_sum.sum_add_tsum_nat_add (j₀ + 1)
  have hhead : ∑ k ∈ Finset.range (j₀ + 1), d k = d j₀ := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro k hk
    rw [Finset.mem_range] at hk
    simp [d, hj₀_min k hk]
  have htail_bd : |∑' k : ℕ, d (k + (j₀ + 1))| ≤
      (1 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ (j₀ + 1) := by
    let c : ℝ := ((4 : ℝ)⁻¹) ^ (j₀ + 2)
    have hgeom : Summable fun k : ℕ ↦ c * ((4 : ℝ)⁻¹) ^ k :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
    have hbd_k (k : ℕ) : |d (k + (j₀ + 1))| ≤ c * ((4 : ℝ)⁻¹) ^ k := by
      dsimp only [d, c]
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) _)]
      have hdiff1 : |(ceSeq (k + (j₀ + 1)) x : ℝ) - (ceSeq (k + (j₀ + 1)) y : ℝ)| ≤ 1 := by
        have hx1' : (ceSeq (k + (j₀ + 1)) x : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (ceSeq_lt_two (k + (j₀ + 1)) x)
        have hy1' : (ceSeq (k + (j₀ + 1)) y : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_lt_succ (ceSeq_lt_two (k + (j₀ + 1)) y)
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (ceSeq (k + (j₀ + 1)) x),
          Nat.cast_nonneg (α := ℝ) (ceSeq (k + (j₀ + 1)) y)]
      have hpow : ((4 : ℝ)⁻¹) ^ (k + (j₀ + 1) + 1) = ((4 : ℝ)⁻¹) ^ (j₀ + 2) * ((4 : ℝ)⁻¹) ^ k := by
        rw [show k + (j₀ + 1) + 1 = (j₀ + 2) + k by omega, pow_add]
      rw [hpow]
      exact mul_le_of_le_one_left
        (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) (j₀ + 2))
          (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹) k)) hdiff1
    have htail_sum : Summable fun k : ℕ ↦ d (k + (j₀ + 1)) :=
      hd_sum.comp_injective (add_left_injective (j₀ + 1))
    have hsum_abs : Summable fun k : ℕ ↦ |d (k + (j₀ + 1))| := htail_sum.abs
    have hsum_norm : Summable fun k : ℕ ↦ ‖d (k + (j₀ + 1))‖ := htail_sum.norm
    have hgeom_eq : c * (1 - (4 : ℝ)⁻¹)⁻¹ = (1 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ (j₀ + 1) := by
      dsimp only [c]; rw [pow_succ]; ring
    calc |∑' k : ℕ, d (k + (j₀ + 1))|
        = ‖∑' k : ℕ, d (k + (j₀ + 1))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖d (k + (j₀ + 1))‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' k : ℕ, |d (k + (j₀ + 1))| := tsum_congr fun k ↦ Real.norm_eq_abs _
      _ ≤ ∑' k : ℕ, c * ((4 : ℝ)⁻¹) ^ k := hsum_abs.tsum_le_tsum hbd_k hgeom
      _ = c * (1 - (4 : ℝ)⁻¹)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (1 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ (j₀ + 1) := hgeom_eq
  have hd0 : |d j₀| = ((4 : ℝ)⁻¹) ^ (j₀ + 1) := by
    dsimp only [d]
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < (4 : ℝ)⁻¹) _)]
    have hx2 := ceSeq_lt_two j₀ x
    have hy2 := ceSeq_lt_two j₀ y
    have hx_cases : ceSeq j₀ x = 0 ∨ ceSeq j₀ x = 1 := by omega
    have hy_cases : ceSeq j₀ y = 0 ∨ ceSeq j₀ y = 1 := by omega
    have hdiff1 : |(ceSeq j₀ x : ℝ) - (ceSeq j₀ y : ℝ)| = 1 := by
      rcases hx_cases with hx0 | hx1 <;>
        rcases hy_cases with hy0 | hy1 <;>
        simp_all
    rw [hdiff1, one_mul]
  have hlo : (2 / 3 : ℝ) * ((4 : ℝ)⁻¹) ^ (j₀ + 1) ≤ |ceFun x - ceFun y| := by
    rw [hdiff_eq, ← hsplit, hhead]
    have htri := abs_sub_abs_le_abs_sub (d j₀) (-(∑' k : ℕ, d (k + (j₀ + 1))))
    rw [sub_neg_eq_add, abs_neg] at htri
    linarith
  have hpow_le : (4 : ℝ) ^ (-(M : ℤ)) ≤ ((4 : ℝ)⁻¹) ^ (j₀ + 1) := by
    rw [four_zpow_neg M]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  linarith

private lemma ceFun_isDeltaNonflat : IsDeltaNonflat (1 / 5) ceFun (Set.Icc 0 1) := by
  rw [isDeltaNonflat_iff]
  intro ε hε
  let n₀ : ℕ := max 40 (Nat.ceil (2 / ε) + 1)
  refine ⟨n₀, fun n hn A hA _ hdiam ↦ ?_⟩
  have hn40 : 40 ≤ n := le_trans (le_max_left _ _) hn
  have hpow2 : (2 : ℝ) < (2 : ℝ) ^ (ε * (n : ℝ)) := by
    have h2ε : 2 / ε < (n : ℝ) := by
      have : (Nat.ceil (2 / ε) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
      have : (Nat.ceil (2 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
      linarith [Nat.le_ceil (2 / ε)]
    have h1lt : 1 < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp h2ε
      linarith
    simpa only [Real.rpow_one] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1lt
  let A₀ : Set ℝ := A ∩ Set.Ico 0 1
  by_cases hne : A₀.Nonempty
  · obtain ⟨x₀, hx₀A, hx₀_ico⟩ := hne
    let M : ℕ := (n - 2) / 2
    let r : ℕ := M / 2
    have hr_ge : (n : ℝ) / 5 ≤ (r : ℝ) := by
      have hrN : n ≤ 5 * r := by dsimp only [r, M]; omega
      have : (n : ℝ) ≤ 5 * (r : ℝ) := by exact_mod_cast hrN
      linarith
    have hM_bound : (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 / 3 : ℝ) * (4 : ℝ) ^ (-(M : ℤ)) := by
      have h2M : 2 * M ≤ n - 2 := by omega
      have h4M : (4 : ℝ) ^ (-(M : ℤ)) = (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num,
          ← pow_mul]
      rw [h4M]
      have hpow : (2 : ℝ) ^ (-((n - 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2n : (2 : ℝ) ^ (-(n : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((n - 2 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
          show n = (n - 2) + 2 by omega, pow_add, mul_inv]
        norm_num; ring
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((n - 2 : ℕ) : ℤ)) := by positivity
      linarith
    have hx_bits : ∀ x ∈ A₀, ∀ k < r, ceBit k x = ceBit k x₀ := fun x ⟨hxA, hx_ico⟩ k hk ↦ by
      have hdx : |ceFun x - ceFun x₀| ≤ Metric.diam (ceFun '' A) := by
        have hbdd : Bornology.IsBounded (ceFun '' A) := by
          refine (Metric.isBounded_Icc (0 : ℝ) 1).subset ?_
          rintro _ ⟨z, hz, rfl⟩
          exact ceFun_mem_Icc (hA hz)
        exact Real.dist_eq (ceFun x) (ceFun x₀) ▸
          Metric.dist_le_diam_of_mem hbdd ⟨x, hxA, rfl⟩ ⟨x₀, hx₀A, rfl⟩
      have hkM : 2 * k < M := by dsimp only [r] at hk; omega
      have hseq := ceSeq_eq_of_dist_lt hx_ico.2.ne hx₀_ico.2.ne
        (lt_of_le_of_lt hdx (lt_of_lt_of_le hdiam hM_bound)) (2 * k) hkM
      simpa [ceSeq] using hseq
    let a₀ : ℝ := (Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) * (2 : ℝ) ^ (-(r : ℤ))
    refine ⟨{a₀, 1}, ?_, fun x hxA ↦ ?_⟩
    · have hcard : (({a₀, 1} : Finset ℝ).card : ℝ) ≤ 2 := by
        exact_mod_cast Finset.card_le_two
      exact hcard.trans_lt hpow2
    · by_cases hx1 : x = 1
      · refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_insert_of_mem (Finset.mem_singleton_self 1), ?_⟩
        rw [hx1]
        exact ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_pos_of_pos two_pos _).le⟩
      · have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨(hA hxA).1, lt_of_le_of_ne (hA hxA).2 hx1⟩
        refine Set.mem_iUnion₂.mpr ⟨a₀, Finset.mem_insert_self a₀ {1}, ?_⟩
        have hfl := floor_eq_of_ceBit_eq hx_ico.1 hx_ico.2 hx₀_ico.1 hx₀_ico.2 r
          (hx_bits x ⟨hxA, hx_ico⟩)
        have hfl_le : (Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) ≤ x * (2 : ℝ) ^ r := by
          rw [← hfl]; exact Nat.floor_le (mul_nonneg hx_ico.1 (by positivity))
        have hlt_fl : x * (2 : ℝ) ^ r < (Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) + 1 := by
          rw [← hfl]; exact Nat.lt_floor_add_one _
        have hr_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
        have hpow_le : (2 : ℝ) ^ (-(r : ℤ)) ≤ (2 : ℝ) ^ (-(1 / 5 : ℝ) * (n : ℝ)) := by
          rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        constructor
        · dsimp only [a₀]; rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
          exact (div_le_iff₀ hr_pos).mpr hfl_le
        · dsimp only [a₀]
          have h1 : x < ((Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) + 1) / (2 : ℝ) ^ r :=
            (lt_div_iff₀ hr_pos).mpr hlt_fl
          have h2 : ((Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) + 1) / (2 : ℝ) ^ r =
              (Nat.floor (x₀ * (2 : ℝ) ^ r) : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) +
                (2 : ℝ) ^ (-(r : ℤ)) := by
            rw [zpow_neg, zpow_natCast]; ring
          linarith
  · refine ⟨{1}, ?_, fun x hxA ↦ ?_⟩
    · have hcard : (({1} : Finset ℝ).card : ℝ) = 1 := by simp
      linarith
    · have hx1 : x = 1 := by
        by_contra hne1
        exact hne ⟨x, hxA, (hA hxA).1, lt_of_le_of_ne (hA hxA).2 hne1⟩
      refine Set.mem_iUnion₂.mpr ⟨1, Finset.mem_singleton_self 1, ?_⟩
      rw [hx1]
      exact ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_pos_of_pos two_pos _).le⟩

private lemma ceFun_fiber_measure_le {S : Set (ℝ × ℝ)}
    (hS_diam : Metric.ediam S ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(200 : ℤ)))) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | (x, ceFun x) ∈ S} ≤
      48 * ⨆ (_ : S.Nonempty), Metric.ediam S ^ (11 / 10 : ℝ) := by
  classical
  let A : Set ℝ := {x ∈ Set.Ico (0 : ℝ) 1 | (x, ceFun x) ∈ S}
  by_cases hA_ne : A.Nonempty
  · obtain ⟨x₀, hx₀_ico, hx₀S⟩ := hA_ne
    have hS_ne : S.Nonempty := ⟨(x₀, ceFun x₀), hx₀S⟩
    rw [ciSup_pos hS_ne]
    by_cases hd0 : Metric.ediam S = 0
    · have hsub : A ⊆ {x₀} := fun x ⟨_, hxS⟩ ↦ by
        have hed := Metric.edist_le_ediam_of_mem hxS hx₀S
        rw [hd0, nonpos_iff_eq_zero, edist_eq_zero] at hed
        exact congrArg Prod.fst hed
      exact (measure_mono hsub).trans_eq (by simp) |>.trans bot_le
    · have hd_top : Metric.ediam S ≠ ⊤ :=
        (hS_diam.trans_lt ENNReal.ofReal_lt_top).ne
      let r : ℝ := (Metric.ediam S).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hd0 hd_top
      have hr_le : r ≤ (2 : ℝ) ^ (-(200 : ℤ)) :=
        (ENNReal.toReal_le_of_le_ofReal (by positivity) hS_diam)
      have hed_eq : Metric.ediam S = ENNReal.ofReal r := (ENNReal.ofReal_toReal hd_top).symm
      let N : ℕ := Nat.floor (-Real.logb 2 r)
      have hlog_ge : (200 : ℝ) ≤ -Real.logb 2 r := by
        rw [le_neg, Real.logb_le_iff_le_rpow (by norm_num) hr_pos,
          show (2 : ℝ) ^ (-200 : ℝ) = (2 : ℝ) ^ (-(200 : ℤ)) by
            rw [← Real.rpow_intCast]; norm_cast]
        exact hr_le
      have hN200 : 200 ≤ N := Nat.le_floor hlog_ge
      have hr_lt_pow : r ≤ (2 : ℝ) ^ (-(N : ℤ)) := by
        have h1 := Nat.floor_le (by linarith : 0 ≤ -Real.logb 2 r)
        have h2 : Real.logb 2 r ≤ -(N : ℝ) := by linarith
        calc r = (2 : ℝ) ^ Real.logb 2 r := (Real.rpow_logb (by norm_num) (by norm_num) hr_pos).symm
          _ ≤ (2 : ℝ) ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
          _ = (2 : ℝ) ^ (-(N : ℤ)) := by rw [← Real.rpow_intCast]; norm_cast
      have hpow_lt_r : (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) < r := by
        have h1 := Nat.lt_floor_add_one (-Real.logb 2 r)
        have h2 : -((N + 1 : ℕ) : ℝ) < Real.logb 2 r := by push_cast; linarith
        calc (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ))
            = (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_intCast]; norm_cast
          _ < (2 : ℝ) ^ Real.logb 2 r := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h2
          _ = r := Real.rpow_logb (by norm_num) (by norm_num) hr_pos
      let M : ℕ := (N - 2) / 2
      let R : ℕ := 5 * N
      let L : ℕ := R - (N - 1)
      have hR_eq : (N - 1) + L = R := by dsimp only [L, R]; omega
      let q₀ : ℕ := Nat.floor (x₀ * (2 : ℝ) ^ (N - 1))
      let B : Finset ℕ := {q₀ - 1, q₀, q₀ + 1}
      let K_m : Finset ℕ := Finset.Ico (N / 10 + 1) ((M - 1) / 2)
      let K : Finset ℕ := K_m.image fun m ↦ R - 1 - 10 * m
      have hK_sub : K ⊆ Finset.range L := by
        intro i hi
        rw [Finset.mem_image] at hi
        obtain ⟨m, hm, rfl⟩ := hi
        rw [Finset.mem_Ico] at hm
        rw [Finset.mem_range]
        dsimp only [L, R, M] at *
        omega
      let T : Finset ℕ := (Finset.range (2 ^ R)).filter fun q ↦
        q / 2 ^ L ∈ B ∧ ∀ i ∈ K, q.testBit i =
          decide (Nat.floor (x₀ * (2 : ℝ) ^ (R - i)) % 2 = 1)
      have hA_sub_T : A ⊆ ⋃ q ∈ T,
          Set.Ico ((q : ℝ) * (2 : ℝ) ^ (-(R : ℤ))) (((q : ℝ) + 1) * (2 : ℝ) ^ (-(R : ℤ))) := by
        intro x ⟨hx_ico, hxS⟩
        let q : ℕ := Nat.floor (x * (2 : ℝ) ^ R)
        have hq_lt : q < 2 ^ R := (Nat.floor_lt' (by positivity)).mpr (by
          rw [show ((2 ^ R : ℕ) : ℝ) = (2 : ℝ) ^ R by push_cast; rfl]
          exact mul_lt_of_lt_one_left (by positivity) hx_ico.2)
        have hd_real : dist (x, ceFun x) (x₀, ceFun x₀) ≤ r := by
          have := Metric.edist_le_ediam_of_mem hxS hx₀S
          rw [hed_eq, edist_dist] at this
          exact ENNReal.ofReal_le_ofReal_iff hr_pos.le |>.mp this
        have hdx : |x - x₀| ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
          (Real.dist_eq x x₀ ▸ (le_trans (le_max_left _ _) hd_real)).trans hr_lt_pow
        have hdy : |ceFun x - ceFun x₀| ≤ (2 : ℝ) ^ (-(N : ℤ)) :=
          (Real.dist_eq (ceFun x) (ceFun x₀) ▸ (le_trans (le_max_right _ _) hd_real)).trans
            hr_lt_pow
        have hq_div : q / 2 ^ L ∈ B := by
          have hdiv_eq : q / 2 ^ L = Nat.floor (x * (2 : ℝ) ^ (N - 1)) := by
            have := floor_mul_two_pow_add_div hx_ico.1 (N - 1) L
            rwa [hR_eq] at this
          rw [hdiv_eq]
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (N - 1) := by positivity
          have hmul : |x * (2 : ℝ) ^ (N - 1) - x₀ * (2 : ℝ) ^ (N - 1)| ≤ 1 / 2 := by
            rw [← sub_mul, abs_mul, abs_of_pos hpos2]
            calc |x - x₀| * (2 : ℝ) ^ (N - 1)
                ≤ (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ (N - 1) :=
                  mul_le_mul_of_nonneg_right hdx hpos2.le
              _ = 1 / 2 := by
                  rw [zpow_neg, zpow_natCast,
                    show (2 : ℝ) ^ N = (2 : ℝ) ^ (N - 1) * 2 by
                      rw [← pow_succ, show N - 1 + 1 = N by omega]]
                  field_simp [hpos2.ne']
          have h1 := Nat.floor_le (mul_nonneg hx_ico.1 hpos2.le)
          have h2 := Nat.lt_floor_add_one (x * (2 : ℝ) ^ (N - 1))
          have h3 := Nat.floor_le (mul_nonneg hx₀_ico.1 hpos2.le)
          have h4 := Nat.lt_floor_add_one (x₀ * (2 : ℝ) ^ (N - 1))
          have hmul1 : x * (2 : ℝ) ^ (N - 1) - x₀ * (2 : ℝ) ^ (N - 1) ≤ 1 / 2 :=
            (abs_le.mp hmul).2
          have hmul2 : -(1 / 2 : ℝ) ≤ x * (2 : ℝ) ^ (N - 1) - x₀ * (2 : ℝ) ^ (N - 1) :=
            (abs_le.mp hmul).1
          have hdif1 : (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℝ) - (q₀ : ℝ) < 3 / 2 := by
            dsimp only [q₀]; linarith
          have hdif2 : -(3 / 2 : ℝ) < (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℝ) - (q₀ : ℝ) := by
            dsimp only [q₀]; linarith
          have hloZ : (-1 : ℤ) ≤ (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - q₀ := by
            by_contra hlt
            have hle : (((Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - (q₀ : ℤ) : ℤ) : ℝ) ≤ -2 := by
              exact_mod_cast (by omega : (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - q₀ ≤ -2)
            push_cast at hle; linarith
          have hhiZ : (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - q₀ ≤ 1 := by
            by_contra hgt
            have hle : (2 : ℝ) ≤
                (((Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - (q₀ : ℤ) : ℤ) : ℝ) := by
              exact_mod_cast (by omega : 2 ≤ (Nat.floor (x * (2 : ℝ) ^ (N - 1)) : ℤ) - q₀)
            push_cast at hle; linarith
          have hcases : Nat.floor (x * (2 : ℝ) ^ (N - 1)) = q₀ - 1 ∨
              Nat.floor (x * (2 : ℝ) ^ (N - 1)) = q₀ ∨
              Nat.floor (x * (2 : ℝ) ^ (N - 1)) = q₀ + 1 := by omega
          rcases hcases with h | h | h <;> simp [B, h]
        have hM_lt : (2 : ℝ) ^ (-(N : ℤ)) < (2 / 3 : ℝ) * (4 : ℝ) ^ (-(M : ℤ)) := by
          have h2M' : 2 * M ≤ N - 2 := by omega
          have h4M : (4 : ℝ) ^ (-(M : ℤ)) = (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, show (4 : ℝ) = 2 ^ 2 by norm_num,
              ← pow_mul]
          rw [h4M]
          have hpow : (2 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((2 * M : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) (by omega)
          have h2N : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
              show N = (N - 2) + 2 by omega, pow_add, mul_inv]
            norm_num; ring
          have hp : (0 : ℝ) < (2 : ℝ) ^ (-((N - 2 : ℕ) : ℤ)) := by positivity
          linarith
        have hseq := ceSeq_eq_of_dist_lt hx_ico.2.ne hx₀_ico.2.ne (lt_of_le_of_lt hdy hM_lt)
        have hq_bits : ∀ i ∈ K, q.testBit i =
            decide (Nat.floor (x₀ * (2 : ℝ) ^ (R - i)) % 2 = 1) := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨m, hm, rfl⟩ := hi
          rw [Finset.mem_Ico] at hm
          have h2m1 : 2 * m + 1 < M := by omega
          have hbit_eq : ceBit (10 * m) x = ceBit (10 * m) x₀ := by
            simpa [ceSeq, show (2 * m + 1) % 2 = 1 by omega,
              show (2 * m + 1) / 2 = m by omega] using hseq (2 * m + 1) h2m1
          have hkR : 10 * m < R := by dsimp only [R, M] at *; omega
          have hR_sub : R - (R - 1 - 10 * m) = 10 * m + 1 := by omega
          rw [hR_sub, ← ceBit_eq_testBit hx_ico.1 hkR, hbit_eq]; rfl
        refine Set.mem_iUnion₂.mpr ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hq_lt, hq_div, hq_bits⟩, ?_⟩
        have hR_pos : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
        have h1 := Nat.floor_le (mul_nonneg hx_ico.1 hR_pos.le)
        have h2 := Nat.lt_floor_add_one (x * (2 : ℝ) ^ R)
        simp only [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
        exact ⟨(div_le_iff₀ hR_pos).mpr h1, (lt_div_iff₀ hR_pos).mpr h2⟩
      have hT_card : T.card ≤ 3 * 2 ^ (L - K.card) := by
        let φ : T → B × (↑(Finset.range L \ K) → Bool) := fun q ↦
          (⟨q.1 / 2 ^ L, (Finset.mem_filter.mp q.2).2.1⟩, fun i ↦ q.1.testBit i.1)
        have hφ_inj : Function.Injective φ := by
          rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
          have hdiv : q₁ / 2 ^ L = q₂ / 2 ^ L := congrArg (fun p ↦ p.1.1) heq
          have hrem : q₁ % 2 ^ L = q₂ % 2 ^ L := by
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
            by_cases hiL : i < L
            · simp only [hiL, decide_true, Bool.true_and]
              by_cases hiK : i ∈ K
              · rw [(Finset.mem_filter.mp hq₁).2.2 i hiK,
                  (Finset.mem_filter.mp hq₂).2.2 i hiK]
              · have hi_mem : i ∈ Finset.range L \ K :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hiL, hiK⟩
                exact congrFun (congrArg Prod.snd heq) ⟨i, hi_mem⟩
            · simp [hiL]
          apply Subtype.ext
          dsimp only
          exact (Nat.div_add_mod q₁ (2 ^ L)).symm.trans (by rw [hdiv, hrem, Nat.div_add_mod])
        have hle := Fintype.card_le_of_injective φ hφ_inj
        rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_bool, Finset.card_sdiff_of_subset hK_sub,
          Finset.card_range] at hle
        have hB3 : B.card ≤ 3 := Finset.card_le_three
        exact hle.trans (Nat.mul_le_mul_right _ hB3)
      have hK_card : K.card = K_m.card := by
        rw [Finset.card_image_of_injOn]
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_coe, Finset.mem_Ico] at hm₁ hm₂
        dsimp only [R, M] at *
        omega
      have hKm_card : (M - 1) / 2 - (N / 10 + 1) ≤ K.card := by
        rw [hK_card, Nat.card_Ico]
      have hvol_T : volume A ≤
          ENNReal.ofReal ((T.card : ℝ) * (2 : ℝ) ^ (-(R : ℤ))) := by
        calc volume A ≤ volume (⋃ q ∈ T, Set.Ico ((q : ℝ) * (2 : ℝ) ^ (-(R : ℤ)))
              (((q : ℝ) + 1) * (2 : ℝ) ^ (-(R : ℤ)))) := measure_mono hA_sub_T
          _ ≤ ∑ q ∈ T, volume (Set.Ico ((q : ℝ) * (2 : ℝ) ^ (-(R : ℤ)))
              (((q : ℝ) + 1) * (2 : ℝ) ^ (-(R : ℤ)))) := measure_biUnion_finset_le _ _
          _ = ∑ _q ∈ T, ENNReal.ofReal ((2 : ℝ) ^ (-(R : ℤ))) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Real.volume_Ico]; congr 1; ring
          _ = ENNReal.ofReal ((T.card : ℝ) * (2 : ℝ) ^ (-(R : ℤ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
      have hexp_le : (11 / 10 : ℝ) * ((N + 1 : ℕ) : ℝ) ≤ (N - 1 : ℕ) + (K.card : ℝ) := by
        have h1 : N + 11 ≤ 10 * (N - 1) + 10 * ((M - 1) / 2 - (N / 10 + 1)) := by
          dsimp only [M] at *; omega
        have h2 : 11 * (N + 1) ≤ 10 * ((N - 1) + ((M - 1) / 2 - (N / 10 + 1))) := by omega
        have h3 : (11 : ℝ) * ((N + 1 : ℕ) : ℝ) ≤
            10 * (((N - 1 : ℕ) : ℝ) + ((M - 1) / 2 - (N / 10 + 1) : ℕ)) := by
          exact_mod_cast h2
        have h4 : (((M - 1) / 2 - (N / 10 + 1) : ℕ) : ℝ) ≤ (K.card : ℝ) := by
          exact_mod_cast hKm_card
        linarith
      have hreal_bd : (T.card : ℝ) * (2 : ℝ) ^ (-(R : ℤ)) ≤ 48 * r ^ (11 / 10 : ℝ) := by
        have hT_real : (T.card : ℝ) ≤ 3 * (2 : ℝ) ^ (L - K.card) := by
          exact_mod_cast hT_card
        have hKL : K.card ≤ L := (Finset.card_le_card hK_sub).trans (by simp)
        have hpow_comb : (2 : ℝ) ^ (L - K.card) * (2 : ℝ) ^ (-(R : ℤ)) =
            (2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) + (K.card : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_add two_pos]
          congr 1
          have hKL' : (K.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hKL
          have hL' : ((L : ℕ) : ℝ) = (R : ℝ) - ((N - 1 : ℕ) : ℝ) := by
            have : N - 1 ≤ R := by dsimp only [R]; omega
            exact_mod_cast (by omega : L = R - (N - 1))
          rw [Nat.cast_sub hKL, hL']; push_cast; ring
        have hpow_r : (2 : ℝ) ^ (-((11 / 10 : ℝ) * ((N + 1 : ℕ) : ℝ))) ≤ r ^ (11 / 10 : ℝ) := by
          rw [show -((11 / 10 : ℝ) * ((N + 1 : ℕ) : ℝ)) =
            (-((N + 1 : ℕ) : ℝ)) * (11 / 10 : ℝ) by ring, Real.rpow_mul two_pos.le]
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← zpow_natCast, ← zpow_neg]
          exact hpow_lt_r.le
        calc (T.card : ℝ) * (2 : ℝ) ^ (-(R : ℤ))
            ≤ (3 * (2 : ℝ) ^ (L - K.card)) * (2 : ℝ) ^ (-(R : ℤ)) :=
              mul_le_mul_of_nonneg_right hT_real (by positivity)
          _ = 3 * (2 : ℝ) ^ (-(((N - 1 : ℕ) : ℝ) + (K.card : ℝ))) := by
              rw [mul_assoc, hpow_comb]
          _ ≤ 3 * (2 : ℝ) ^ (-((11 / 10 : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
              gcongr; norm_num
          _ ≤ 3 * r ^ (11 / 10 : ℝ) := mul_le_mul_of_nonneg_left hpow_r (by norm_num)
          _ ≤ 48 * r ^ (11 / 10 : ℝ) := by
              gcongr; norm_num
      refine hvol_T.trans ((ENNReal.ofReal_le_ofReal hreal_bd).trans_eq ?_)
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_rpow_of_pos hr_pos, ← hed_eq]
  · have hA_empty : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA_ne
    rw [show {x | x ∈ Set.Ico (0 : ℝ) 1 ∧ (x, ceFun x) ∈ S} = A from rfl,
      hA_empty, measure_empty]
    exact bot_le

/-- **Counterexample to omitting continuity in Section 4.2 Example (iii)
(`CCrystals.tex:994-996`)**: when `δ < 1`, `ContinuousOn f (Set.Icc 0 1)` cannot simply be
dropped from `dimH_graph_eq_one_of_isDeltaNonflat`: there exists a bounded function
`f : [0, 1] → [0, 1]` that is `(1/5)`-nonflat on `[0, 1]` whose graph has Hausdorff dimension
strictly greater than `1`. See `README.md ## Formalization Notes`. -/
theorem counterexample_dimH_graph_without_continuous :
    ∃ f : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      IsDeltaNonflat (1 / 5) f (Set.Icc 0 1) ∧
      1 < dimH {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = f p.1} := by
  refine ⟨ceFun, fun _ hx ↦ ceFun_mem_Icc hx, ceFun_isDeltaNonflat, ?_⟩
  let G : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = ceFun p.1}
  let d : NNReal := (11 / 10 : NNReal)
  have h1lt : (1 : ℝ≥0∞) < (d : ℝ≥0∞) := by
    dsimp only [d]; norm_cast; norm_num
  refine h1lt.trans_le (le_dimH_of_hausdorffMeasure_ne_zero (d := d) ?_)
  let r₀ : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (-(200 : ℤ)))
  have hr₀_pos : 0 < r₀ := ENNReal.ofReal_pos.mpr (by positivity)
  have hlow : (48 : ℝ≥0∞)⁻¹ ≤ μH[(d : ℝ)] G := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le r₀ hr₀_pos (le_iInf fun t ↦ le_iInf fun ht_cov ↦
      le_iInf fun ht_diam ↦ ?_)
    have hcov_x : Set.Ico (0 : ℝ) 1 ⊆
        ⋃ n : ℕ, {x ∈ Set.Ico (0 : ℝ) 1 | (x, ceFun x) ∈ t n} := by
      intro x hx
      have hxG : (x, ceFun x) ∈ G := ⟨⟨hx.1, hx.2.le⟩, rfl⟩
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (ht_cov hxG)
      exact Set.mem_iUnion.mpr ⟨n, hx, hn⟩
    have h1_le : (1 : ℝ≥0∞) ≤
        48 * ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ) := by
      calc (1 : ℝ≥0∞) = volume (Set.Ico (0 : ℝ) 1) := by
            rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
        _ ≤ volume (⋃ n : ℕ, {x ∈ Set.Ico (0 : ℝ) 1 | (x, ceFun x) ∈ t n}) :=
            measure_mono hcov_x
        _ ≤ ∑' n : ℕ, volume {x ∈ Set.Ico (0 : ℝ) 1 | (x, ceFun x) ∈ t n} :=
            measure_iUnion_le _
        _ ≤ ∑' n : ℕ, 48 * ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ) :=
            tsum_le_tsum fun n ↦ ceFun_fiber_measure_le (ht_diam n)
        _ = 48 * ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ) :=
            ENNReal.tsum_mul_left
    calc (48 : ℝ≥0∞)⁻¹ = (48 : ℝ≥0∞)⁻¹ * 1 := by simp
      _ ≤ (48 : ℝ≥0∞)⁻¹ * (48 * ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ) :
          ℝ≥0∞) := mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = ∑' n : ℕ, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ (d : ℝ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  intro hzero
  rw [hzero] at hlow
  simp at hlow

end Papers.arxiv_2608_27326
