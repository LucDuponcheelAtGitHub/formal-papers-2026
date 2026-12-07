module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Verreault, "Almost sure upper bound
   for sums of random multiplicative functions and critical chaos", arXiv:2608.21354 (v2),
   https://arxiv.org/abs/2608.21354. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21354.LayerEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Smoothing the Quadratic Clock into Consecutive Windows (Lemma 3.3)

This module proves Lemma 3.3 (`lemma_smoothing`, `main.tex:887-1049`) of William Verreault,
*"Almost sure upper bound for sums of random multiplicative functions and critical chaos"*
(`arXiv:2608.21354v2`), under standard Lean axioms, combining:

* Pathwise near-layer smoothing (`clockNearSum_div_le`, `eq:near-clock`);
* Far-layer second-moment decay via Rankin's bound and Mertens' sum (`clockFarSum_integral_le`,
  `eq:far-clock-mean`);
* Short-interval boundary counting (`clockBoundarySum_integral_le`, `eq:boundary-clock-mean`);
* Summable exceptional events `𝓐_ℓ` outside which
  `max_{X_ℓ < x_i ≤ X_{ℓ+1}} V_ℓ(x_i) / x_i ≪ max_{1 ≤ k ≤ J} ∑_{j=k}^{min(k+K_ℓ-1, J)} 𝓤_j + Λ⁻¹`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_21354

/-- Far-layer index set `{1, ..., J_ℓ} \ 𝓝_ℓ(x)`. -/
def farLayerIndices (ℓ : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ x

/-- Far-layer smoothed clock sum `L_{ℓ,far}(x)`. -/
def clockFarSum {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ : ℝ) (ℓ : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ farLayerIndices ℓ x, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ x p ω

/-- Boundary short-interval error sum `W_ℓ(x)`. -/
def clockBoundarySum {Ω : Type*} (f : ℕ → Ω → ℂ) (c₀ : ℝ) (ℓ : ℕ) (x : ℝ) (ω : Ω) : ℝ :=
  ∑ p ∈ macroPrimes ℓ, clockBoundaryPrime f c₀ x p ω

private lemma measurable_clockMainPrime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (c₀ x : ℝ) (p : ℕ) : Measurable (clockMainPrime f c₀ x p) :=
  Finset.measurable_sum _ fun k _ ↦
    ((hf.measurable_strictSmoothSum_strictPrimeSigma (k : ℝ) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
      |>.norm.pow_const 2).const_mul _

private lemma measurable_clockBoundaryPrime {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (c₀ x : ℝ) (p : ℕ) : Measurable (clockBoundaryPrime f c₀ x p) :=
  Finset.measurable_sum _ fun k _ ↦ by
    have hm1 := (hf.measurable_strictSmoothSum_strictPrimeSigma (x / (p : ℝ)) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
    have hm2 := (hf.measurable_strictSmoothSum_strictPrimeSigma (k : ℝ) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
    exact ((hm1.sub hm2).norm.pow_const 2).const_mul _

private lemma measurable_clockFarSum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (c₀ : ℝ) (ℓ : ℕ) (x : ℝ) : Measurable (clockFarSum f c₀ ℓ x) :=
  Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun p _ ↦
    measurable_clockMainPrime hf c₀ x p

private lemma measurable_clockBoundarySum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    (c₀ : ℝ) (ℓ : ℕ) (x : ℝ) : Measurable (clockBoundarySum f c₀ ℓ x) :=
  Finset.measurable_sum _ fun p _ ↦ measurable_clockBoundaryPrime hf c₀ x p

private lemma clockScale_bounds_of_mem_macroGridIndices
    {c₀ B₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hB₀ : 1 ≤ B₀)
    {ℓ i : ℕ} (hℓ6 : 6 ≤ ℓ)
    (hℓ_thr : ⌈max (128 / c₀) (8 * Real.log B₀)⌉₊ + 1 ≤ ℓ)
    (hi : i ∈ macroGridIndices c₀ ℓ) :
    let xi := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
    3 < xi ∧ 2 ≤ clockScale c₀ xi ∧ clockScale c₀ xi ≤ Real.sqrt (layerCutoff ℓ 0) ∧
      B₀ ≤ layerCutoff ℓ 0 ∧ clockScale c₀ xi ≤ xi := by
  intro xi
  obtain ⟨hx_gt, hx_le⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
  have hX3 : 3 ≤ macroEndpoint ℓ := three_le_macroEndpoint ℓ
  have hxi3 : 3 < xi := hX3.trans_lt hx_gt
  have htau0_half : (macroLambda ℓ : ℝ) / 2 ≤ ((macroTau0 ℓ : ℕ) : ℝ) := by
    have hb := (exp_le_macroLambda_and_le ℓ).1
    set xℓ : ℝ := (ℓ : ℝ)
    have hx4 : 4 ≤ xℓ := by dsimp [xℓ]; exact_mod_cast (show 4 ≤ ℓ by omega)
    have h1 : 1 + xℓ / 4 ≤ Real.exp (xℓ / 4) := by linarith [Real.add_one_le_exp (xℓ / 4)]
    have h4pow : (1 + xℓ / 4) ^ 4 ≤ Real.exp xℓ := by
      calc (1 + xℓ / 4) ^ 4 ≤ (Real.exp (xℓ / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp xℓ := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hgt4x : 4 * xℓ ≤ (1 + xℓ / 4) ^ 4 := by
      have hd0 : 0 ≤ xℓ - 4 := by linarith
      nlinarith [sq_nonneg (xℓ - 4), pow_nonneg hd0 3, pow_nonneg hd0 4]
    have hle_nat := two_mul_add_one_le_macroLambda ℓ
    rw [macroTau0_apply, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hlogy0_ge : (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤ Real.log (layerCutoff ℓ 0) := by
    have hlog_eq : Real.log (layerCutoff ℓ 0) = Real.exp ((macroTau0 ℓ : ℕ) : ℝ) := by
      rw [layerCutoff_apply, layerTau_apply, Nat.add_zero, Real.log_exp]
    rw [hlog_eq]
    set u := (macroLambda ℓ : ℝ) / 2
    have hlam_ge27 : (27 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      have he_gt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
        calc (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he_gt 4
          _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h53 : (27 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
      have hexp_ge4 : Real.exp 4 ≤ Real.exp (ℓ : ℝ) :=
        Real.exp_le_exp.mpr (by exact_mod_cast (show 4 ≤ ℓ by omega))
      linarith [(exp_le_macroLambda_and_le ℓ).1]
    have hu_ge : 13 ≤ u := by dsimp [u]; linarith
    have h1 : 1 + u / 3 ≤ Real.exp (u / 3) := by linarith [Real.add_one_le_exp (u / 3)]
    have hcube : (1 + u / 3) ^ 3 ≤ Real.exp u := by
      calc (1 + u / 3) ^ 3 ≤ (Real.exp (u / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp u := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hquad : (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤ (1 + u / 3) ^ 3 := by
      have hrel : (macroLambda ℓ : ℝ) = 2 * u := by dsimp [u]; ring
      rw [hrel]; nlinarith [sq_nonneg u]
    exact hquad.trans (hcube.trans (Real.exp_le_exp.mpr htau0_half))
  have hlam_gt_max : max (128 / c₀) (8 * Real.log B₀) < (macroLambda ℓ : ℝ) := by
    have hℓ_le_lam : (ℓ : ℝ) ≤ (macroLambda ℓ : ℝ) := by
      linarith [(exp_le_macroLambda_and_le ℓ).1, Real.add_one_le_exp (ℓ : ℝ)]
    have hceil : max (128 / c₀) (8 * Real.log B₀) < (ℓ : ℝ) := by
      have h1 : (⌈max (128 / c₀) (8 * Real.log B₀)⌉₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by
        exact_mod_cast hℓ_thr
      linarith [Nat.le_ceil (max (128 / c₀) (8 * Real.log B₀))]
    linarith
  have hlam_ge1 : (1 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have := two_mul_add_one_le_macroLambda ℓ
    exact_mod_cast (show 1 ≤ macroLambda ℓ by omega)
  have hQ_ge2 : 2 ≤ clockScale c₀ xi := by
    have hlog_xi_ge : Real.exp (macroLambda ℓ : ℝ) ≤ Real.log xi := by
      have hgt' : Real.exp (Real.exp (macroLambda ℓ : ℝ)) ≤ xi := by
        rw [← macroEndpoint_apply]; exact hx_gt.le
      have h := Real.log_le_log (Real.exp_pos _) hgt'
      rwa [Real.log_exp] at h
    have hlog_ge2 : (2 : ℝ) ≤ Real.log xi := by
      have h2 : (2 : ℝ) ≤ Real.exp (macroLambda ℓ : ℝ) := by
        linarith [Real.add_one_le_exp (macroLambda ℓ : ℝ)]
      linarith
    rw [clockScale_apply]
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (2 / c₀) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            ((one_le_div hc₀.1).mpr (hc₀.2.le.trans (by norm_num)))
      _ ≤ (Real.log xi) ^ (2 / c₀) :=
          Real.rpow_le_rpow zero_le_two hlog_ge2 (div_nonneg zero_le_two hc₀.1.le)
  have hQ_le_sqrt : clockScale c₀ xi ≤ Real.sqrt (layerCutoff ℓ 0) := by
    have hlam_succ : (macroLambda (ℓ + 1) : ℝ) ≤ 4 * (macroLambda ℓ : ℝ) := by
      have hb0 := (exp_le_macroLambda_and_le ℓ).1
      have hb1 := (exp_le_macroLambda_and_le (ℓ + 1)).2
      have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      have hexp_succ : Real.exp ((ℓ + 1 : ℕ) : ℝ) ≤ 3 * (macroLambda ℓ : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
        nlinarith [Real.exp_pos (ℓ : ℝ)]
      linarith
    have hlog2_xi : Real.log (Real.log xi) ≤ 4 * (macroLambda ℓ : ℝ) := by
      have hle' : xi ≤ Real.exp (Real.exp (macroLambda (ℓ + 1) : ℝ)) := by
        rw [← macroEndpoint_apply]; exact hx_le
      have hlog_le : Real.log xi ≤ Real.exp (macroLambda (ℓ + 1) : ℝ) := by
        have h := Real.log_le_log (by linarith) hle'
        rwa [Real.log_exp] at h
      have h := Real.log_le_log (Real.log_pos (by linarith)) hlog_le
      rw [Real.log_exp] at h
      linarith
    have hlogQ_le : Real.log (clockScale c₀ xi) ≤ (8 / c₀) * (macroLambda ℓ : ℝ) := by
      rw [clockScale_apply, Real.log_rpow (Real.log_pos (by linarith))]
      have := mul_le_mul_of_nonneg_left hlog2_xi (div_nonneg zero_le_two hc₀.1.le)
      linarith [show (2 / c₀) * (4 * (macroLambda ℓ : ℝ)) =
        (8 / c₀) * (macroLambda ℓ : ℝ) by ring]
    have h128 : 128 / c₀ ≤ (macroLambda ℓ : ℝ) := (le_max_left _ _).trans hlam_gt_max.le
    have hlog_sqrt : Real.log (clockScale c₀ xi) ≤ (1 / 2 : ℝ) * Real.log (layerCutoff ℓ 0) := by
      have hquad : (8 / c₀) * (macroLambda ℓ : ℝ) ≤
          (1 / 16 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 :=
        calc (8 / c₀) * (macroLambda ℓ : ℝ)
            = (128 / c₀) * ((1 / 16 : ℝ) * (macroLambda ℓ : ℝ)) := by ring
          _ ≤ (macroLambda ℓ : ℝ) * ((1 / 16 : ℝ) * (macroLambda ℓ : ℝ)) :=
              mul_le_mul_of_nonneg_right h128 (by positivity)
          _ = (1 / 16 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 := by ring
      linarith
    have hy0_pos : 0 < layerCutoff ℓ 0 := by linarith [three_le_layerCutoff ℓ 0]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0_pos]
    calc clockScale c₀ xi = Real.exp (Real.log (clockScale c₀ xi)) :=
          (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log (layerCutoff ℓ 0) * (1 / 2)) :=
          Real.exp_le_exp.mpr (by linarith)
  have hB₀_le_y0 : B₀ ≤ layerCutoff ℓ 0 := by
    have h8log : 8 * Real.log B₀ ≤ (macroLambda ℓ : ℝ) :=
      (le_max_right _ _).trans hlam_gt_max.le
    have hlog_le : Real.log B₀ ≤ Real.log (layerCutoff ℓ 0) := by
      have h1 : Real.log B₀ ≤ (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 := by nlinarith
      linarith
    calc B₀ = Real.exp (Real.log B₀) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (Real.log (layerCutoff ℓ 0)) := Real.exp_le_exp.mpr hlog_le
      _ = layerCutoff ℓ 0 := Real.exp_log (by linarith [three_le_layerCutoff ℓ 0])
  have hQ_le_xi : clockScale c₀ xi ≤ xi := by
    have hy0_lt_xi : layerCutoff ℓ 0 ≤ xi := by
      have hy0_le_X : layerCutoff ℓ 0 ≤ macroEndpoint ℓ := by
        rw [layerCutoff_apply, layerTau_apply, Nat.add_zero, macroTau0_apply, macroEndpoint_apply]
        exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.sub_le _ _)))
      exact hy0_le_X.trans hx_gt.le
    have hsqrt_le : Real.sqrt (layerCutoff ℓ 0) ≤ layerCutoff ℓ 0 := by
      have hy0_ge1 : 1 ≤ layerCutoff ℓ 0 := by linarith [three_le_layerCutoff ℓ 0]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    exact hQ_le_sqrt.trans (hsqrt_le.trans hy0_lt_xi)
  exact ⟨hxi3, hQ_ge2, hQ_le_sqrt, hB₀_le_y0, hQ_le_xi⟩

/-- Step C (`eq:near-clock`, `main.tex:948-972`): pathwise bound on the near-layer clock. -/
private lemma clockNearSum_div_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ C_bt B₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hC_bt : 0 < C_bt)
    (hbt : ∀ b ≥ B₀, ∀ H : ℝ, 2 ≤ H → H ≤ Real.sqrt b →
      H * (∑ p ∈ (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ b / (1 + 1 / H) < (p : ℝ)),
        (1 / (p : ℝ))) ≤ C_bt / Real.log b)
    {ℓ : ℕ} {xi : ℝ} (hxi3 : 3 < xi) (hQ_ge2 : 2 ≤ clockScale c₀ xi)
    (hQ_le_sqrt : clockScale c₀ xi ≤ Real.sqrt (layerCutoff ℓ 0))
    (hB₀_le_y0 : B₀ ≤ layerCutoff ℓ 0) (ω : Ω) :
    (∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) / xi ≤
      (Real.exp 1 * C_bt) * ∑ j ∈ nearLayerIndices ℓ xi, macroLayerEnergy f ℓ j ω := by
  have hxi_pos : 0 < xi := by linarith
  have hQ_pos : 0 < clockScale c₀ xi := by linarith
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [nearLayerIndices_apply] at hj
  set y_prev := layerCutoff ℓ (j - 1)
  set y_curr := layerCutoff ℓ j
  have hy_prev3 : 3 ≤ y_prev := three_le_layerCutoff ℓ (j - 1)
  have hy_prev1 : 1 ≤ y_prev := by linarith
  have hy_hle : y_prev ≤ y_curr := (layerCutoff_strictMono ℓ).monotone (Nat.sub_le j 1)
  have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have hlog_step : Real.log y_curr = Real.exp 1 * Real.log y_prev := by
    dsimp [y_curr, y_prev]
    conv_lhs => rw [← Nat.sub_add_cancel hj_pos]
    exact log_layerCutoff_succ ℓ (j - 1)
  have hint_sup := integrableOn_layerSupNormSq_div_sq hf hy_prev1 hy_hle ω
  have hp_int_le : ∀ p ∈ layerPrimes ℓ j,
      clockMainPrime f c₀ xi p ω / xi ≤
        ∫ z in Set.Ioi (0 : ℝ),
          ((clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
            (layerSupNormSq f y_prev y_curr z ω / z ^ 2) := by
    intro p hp
    rw [layerPrimes_apply] at hp
    rcases Finset.mem_filter.mp hp with ⟨hp_le_j, hp_gt_prev⟩
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le_j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
    have hyc_nn : 0 ≤ y_curr := by linarith
    have hp_le_yc : (p : ℝ) ≤ y_curr :=
      (Nat.le_floor_iff hyc_nn).mp (Nat.le_of_mem_primesLE hp_le_j)
    rw [clockMainPrime_eq_integral f hc₀.1 hxi3 hp_p ω]
    have hdiv_simp :
        ((xi * clockScale c₀ xi / (p : ℝ)) *
          ∫ z in clockWindow c₀ xi p,
            ‖RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω‖ ^ 2 / z ^ 2) / xi =
        (clockScale c₀ xi / (p : ℝ)) *
          ∫ z in clockWindow c₀ xi p,
            ‖RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω‖ ^ 2 / z ^ 2 := by
      field_simp [hxi_pos.ne', hp_pos.ne']
    rw [hdiv_simp, ← integral_const_mul]
    set u_p : ℝ := max y_prev ((p - 1 : ℕ) : ℝ)
    have hu_p_ge1 : 1 ≤ u_p := hy_prev1.trans (le_max_left _ _)
    have hu_p_mem : u_p ∈ Set.Icc y_prev y_curr := by
      refine ⟨le_max_left _ _, max_le hy_hle ?_⟩
      have hpred_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      exact hpred_le.trans hp_le_yc
    have hu_p_lt : u_p < (p : ℝ) :=
      max_lt hp_gt_prev (by exact_mod_cast Nat.sub_lt hp_p.pos zero_lt_one)
    have hno_prime : ∀ q : ℕ, q.Prime → u_p < (q : ℝ) → (p : ℝ) ≤ (q : ℝ) := by
      intro q _ hq_gt
      have hgt_pred : ((p - 1 : ℕ) : ℝ) < (q : ℝ) := (le_max_right _ _).trans_lt hq_gt
      have hnat : p - 1 < q := Nat.cast_lt.mp hgt_pred
      exact_mod_cast (show p ≤ q by omega)
    have hI_sub : clockWindow c₀ xi p ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦ by
      have ha_pos : 0 < xi / ((p : ℝ) * (1 + 1 / clockScale c₀ xi)) := by positivity
      exact ha_pos.trans hz.1
    have hint_lhs : IntegrableOn
        (fun z ↦ (clockScale c₀ xi / (p : ℝ)) *
          (‖RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω‖ ^ 2 / z ^ 2))
        (clockWindow c₀ xi p) := by
      refine ((hint_sup.mono_set hI_sub).const_mul (clockScale c₀ xi / (p : ℝ))).mono' ?_ ?_
      · have hm_z : Measurable (fun z : ℝ ↦
            RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω) := by
          have heq : (fun z : ℝ ↦ RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω) =
              (fun k : ℕ ↦ ∑ n ∈ (Finset.Icc 1 k).filter
                (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) < (p : ℝ)), f n ω) ∘
                Nat.floor :=
            funext fun z ↦ RandomMultiplicative.strictSmoothSum_def f z (p : ℝ) ω
          rw [heq]
          exact Measurable.of_discrete.comp (Monotone.measurable fun _ _ h ↦ Nat.floor_mono h)
        exact (((hm_z.norm.pow_const 2).div (measurable_id.pow_const 2)).const_mul
          _).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z _
        rw [Real.norm_of_nonneg (by positivity),
          RandomMultiplicative.strictSmoothSum_nat_eq_smoothSum_of_no_prime f z
            hu_p_ge1 hu_p_lt hno_prime ω]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (norm_smoothSum_sq_le_layerSupNormSq f hy_prev1 hu_p_mem z ω) (sq_nonneg _))
          (by positivity)
    have hint_rhs_on : IntegrableOn
        (fun z ↦ (clockScale c₀ xi / (p : ℝ)) * (layerSupNormSq f y_prev y_curr z ω / z ^ 2))
        (clockWindow c₀ xi p) :=
      (hint_sup.mono_set hI_sub).const_mul _
    have hle_I : (∫ z in clockWindow c₀ xi p,
          (clockScale c₀ xi / (p : ℝ)) *
            (‖RandomMultiplicative.strictSmoothSum f z (p : ℝ) ω‖ ^ 2 / z ^ 2)) ≤
        ∫ z in clockWindow c₀ xi p,
          (clockScale c₀ xi / (p : ℝ)) * (layerSupNormSq f y_prev y_curr z ω / z ^ 2) := by
      refine setIntegral_mono_on hint_lhs hint_rhs_on measurableSet_Ioo fun z _ ↦ ?_
      rw [RandomMultiplicative.strictSmoothSum_nat_eq_smoothSum_of_no_prime f z
        hu_p_ge1 hu_p_lt hno_prime ω]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (norm_smoothSum_sq_le_layerSupNormSq f hy_prev1 hu_p_mem z ω) (sq_nonneg _))
        (by positivity)
    refine hle_I.trans_eq ?_
    have heq_ind : Set.EqOn
        (fun z ↦ ((clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
          (layerSupNormSq f y_prev y_curr z ω / z ^ 2))
        ((clockWindow c₀ xi p).indicator fun z ↦
          (clockScale c₀ xi / (p : ℝ)) * (layerSupNormSq f y_prev y_curr z ω / z ^ 2))
        (Set.Ioi 0) := fun z _ ↦ by
      by_cases hz : z ∈ clockWindow c₀ xi p
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz]
    have hm_win : MeasurableSet (clockWindow c₀ xi p) := by
      rw [clockWindow_apply]; exact measurableSet_Ioo
    rw [setIntegral_congr_fun measurableSet_Ioi heq_ind,
      setIntegral_indicator hm_win, Set.inter_eq_right.mpr hI_sub]
  have hint_p : ∀ p ∈ layerPrimes ℓ j, IntegrableOn
      (fun z ↦ ((clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
        (layerSupNormSq f y_prev y_curr z ω / z ^ 2)) (Set.Ioi 0) := by
    intro p _
    refine (hint_sup.const_mul (clockScale c₀ xi / (p : ℝ))).mono' ?_ ?_
    · exact ((measurable_const.indicator measurableSet_Ioo).mul
        ((measurable_z_layerSupNormSq f hy_prev1 hy_hle ω).div
          (measurable_id.pow_const 2))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      have hnn_sup := div_nonneg (layerSupNormSq_nonneg f hy_prev1 hy_hle z ω) (sq_nonneg z)
      by_cases hz : z ∈ clockWindow c₀ xi p
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg (by positivity) hnn_sup)]
      · rw [Set.indicator_of_notMem hz, zero_mul, norm_zero]
        exact mul_nonneg (by positivity) hnn_sup
  have hwt_z_le : ∀ z > (0 : ℝ),
      (∑ p ∈ layerPrimes ℓ j,
        (clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) ≤
        (Real.exp 1 * C_bt) * (1 / Real.log y_curr) := by
    intro z hz_pos
    classical
    let active := (layerPrimes ℓ j).filter fun p ↦ z ∈ clockWindow c₀ xi p
    have hsum_act :
        (∑ p ∈ layerPrimes ℓ j,
          (clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) =
          clockScale c₀ xi * ∑ p ∈ active, (1 / (p : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (layerPrimes ℓ j)
        (fun p ↦ z ∈ clockWindow c₀ xi p)]
      have h2 : ∑ p ∈ (layerPrimes ℓ j).filter (fun p ↦ z ∉ clockWindow c₀ xi p),
          (clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z = 0 :=
        Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hp).2 _
      rw [h2, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Set.indicator_of_mem (Finset.mem_filter.mp hp).2, div_eq_mul_one_div]
    rw [hsum_act]
    by_cases hne_act : active.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne_act
      obtain ⟨hp₀_lay, hz_I₀⟩ := Finset.mem_filter.mp hp₀
      rw [layerPrimes_apply] at hp₀_lay
      have hp₀_gt : y_prev < (p₀ : ℝ) := (Finset.mem_filter.mp hp₀_lay).2
      set b := xi / z
      have hb_gt_p₀ : (p₀ : ℝ) < b := by
        dsimp [b]
        have hp₀_pos : (0 : ℝ) < (p₀ : ℝ) := by linarith
        rw [lt_div_iff₀ hz_pos, mul_comm]
        exact (lt_div_iff₀ hp₀_pos).mp hz_I₀.2
      have hy0_le_prev : layerCutoff ℓ 0 ≤ y_prev :=
        (layerCutoff_strictMono ℓ).monotone (Nat.zero_le _)
      have hb_gt_prev : y_prev < b := hp₀_gt.trans hb_gt_p₀
      have hb_ge_y0 : layerCutoff ℓ 0 ≤ b := hy0_le_prev.trans hb_gt_prev.le
      have hb_ge_B₀ : B₀ ≤ b := hB₀_le_y0.trans hb_ge_y0
      have hQ_le_sqrt_b : clockScale c₀ xi ≤ Real.sqrt b :=
        hQ_le_sqrt.trans (Real.sqrt_le_sqrt hb_ge_y0)
      have hsub_bt : active ⊆
          (Nat.primesLE ⌊b⌋₊).filter (fun p : ℕ ↦ b / (1 + 1 / clockScale c₀ xi) < (p : ℝ)) := by
        intro p hp
        obtain ⟨hp_lay, hz_Ip⟩ := Finset.mem_filter.mp hp
        rw [layerPrimes_apply] at hp_lay
        have hp_p : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp_lay).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
        have h1Q_pos : 0 < 1 + 1 / clockScale c₀ xi := by positivity
        have hp_lt_b : (p : ℝ) < b := by
          dsimp [b]
          rw [lt_div_iff₀ hz_pos, mul_comm]
          exact (lt_div_iff₀ hp_pos).mp hz_Ip.2
        have hp_gt_low : b / (1 + 1 / clockScale c₀ xi) < (p : ℝ) := by
          dsimp [b]
          rw [div_div, div_lt_iff₀ (mul_pos hz_pos h1Q_pos)]
          have h1 := (div_lt_iff₀ (mul_pos hp_pos h1Q_pos)).mp hz_Ip.1
          linarith [show z * ((p : ℝ) * (1 + 1 / clockScale c₀ xi)) =
            (p : ℝ) * (z * (1 + 1 / clockScale c₀ xi)) by ring]
        exact Finset.mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith)).mpr hp_lt_b.le, hp_p⟩,
            hp_gt_low⟩
      have hsum_le_bt : clockScale c₀ xi * ∑ p ∈ active, (1 / (p : ℝ)) ≤ C_bt / Real.log b := by
        refine (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_bt fun _ _ _ ↦ by positivity)
          hQ_pos.le).trans ?_
        exact hbt b hb_ge_B₀ (clockScale c₀ xi) hQ_ge2 hQ_le_sqrt_b
      have hlog_prev_pos : 0 < Real.log y_prev := Real.log_pos (by linarith)
      have hlog_prev_le : Real.log y_prev ≤ Real.log b :=
        Real.log_le_log (by linarith) hb_gt_prev.le
      calc clockScale c₀ xi * ∑ p ∈ active, (1 / (p : ℝ))
          ≤ C_bt / Real.log b := hsum_le_bt
        _ ≤ C_bt / Real.log y_prev :=
            div_le_div_of_nonneg_left hC_bt.le hlog_prev_pos hlog_prev_le
        _ = (Real.exp 1 * C_bt) * (1 / Real.log y_curr) := by
            rw [hlog_step]; field_simp [hlog_prev_pos.ne', (Real.exp_pos 1).ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_act, Finset.sum_empty, mul_zero]
      have hlog_yc_pos : 0 < Real.log y_curr := Real.log_pos (by linarith)
      positivity
  calc (∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) / xi
      = ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω / xi :=
        Finset.sum_div (layerPrimes ℓ j) (fun p ↦ clockMainPrime f c₀ xi p ω) xi
    _ ≤ ∑ p ∈ layerPrimes ℓ j, ∫ z in Set.Ioi (0 : ℝ),
          ((clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
            (layerSupNormSq f y_prev y_curr z ω / z ^ 2) := Finset.sum_le_sum hp_int_le
    _ = ∫ z in Set.Ioi (0 : ℝ),
          (∑ p ∈ layerPrimes ℓ j,
            (clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
            (layerSupNormSq f y_prev y_curr z ω / z ^ 2) := by
        rw [← integral_finsetSum _ hint_p]
        refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
        rw [Finset.sum_mul]
    _ ≤ ∫ z in Set.Ioi (0 : ℝ),
          ((Real.exp 1 * C_bt) * (1 / Real.log y_curr)) *
            (layerSupNormSq f y_prev y_curr z ω / z ^ 2) := by
        refine setIntegral_mono_on ?_ (hint_sup.const_mul _) measurableSet_Ioi fun z hz ↦ ?_
        · have hsum_eq : (fun z ↦
              (∑ p ∈ layerPrimes ℓ j,
                (clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
                (layerSupNormSq f y_prev y_curr z ω / z ^ 2)) =
              fun z ↦ ∑ p ∈ layerPrimes ℓ j,
                ((clockWindow c₀ xi p).indicator (fun _ ↦ clockScale c₀ xi / (p : ℝ)) z) *
                  (layerSupNormSq f y_prev y_curr z ω / z ^ 2) :=
            funext fun _ ↦ Finset.sum_mul _ _ _
          rw [hsum_eq]
          exact integrable_finsetSum _ hint_p
        · exact mul_le_mul_of_nonneg_right (hwt_z_le z hz)
            (div_nonneg (layerSupNormSq_nonneg f hy_prev1 hy_hle z ω) (sq_nonneg _))
    _ = (Real.exp 1 * C_bt) * macroLayerEnergy f ℓ j ω := by
        rw [integral_const_mul, mul_assoc, macroLayerEnergy_apply, layerMaxEnergy_apply]

/-- Step D (`eq:far-clock-mean`, `main.tex:974-1001`): expected far-layer clock bound. -/
private lemma clockFarSum_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ C_mert C_rk C₀_rk : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hC_mert : 0 < C_mert)
    (hmert : ∀ y ≥ (3 : ℝ),
      |∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ)) - Real.log (Real.log y)| ≤ C_mert)
    (hC_rk : 0 < C_rk) (hC₀_rk : 0 < C₀_rk)
    (hrankin : ∀ z ≥ (1 : ℝ), ∀ y ≥ (2 : ℝ),
      (((Finset.Icc 1 ⌊z⌋₊).filter
        (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ y)).card : ℝ) ≤
        C₀_rk * z * (Real.log y) ^ C_rk * Real.exp (-(Real.log z) / (2 * Real.log y)))
    {ℓ : ℕ} (hℓ6 : 6 ≤ ℓ) {xi : ℝ} (hxi3 : 3 < xi) (hQ_ge2 : 2 ≤ clockScale c₀ xi) :
    Integrable (clockFarSum f c₀ ℓ xi) μ ∧
      ∫ ω, clockFarSum f c₀ ℓ xi ω ∂μ ≤
        C₀_rk * (4 + C_mert) * xi *
          Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
  have := hf.isProbabilityMeasure
  have hxi_pos : 0 < xi := by linarith
  have hint_ss_sq : ∀ p k : ℕ,
      Integrable (fun ω ↦ ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2) μ := by
    intro p k
    have hm := (hf.measurable_strictSmoothSum_strictPrimeSigma (k : ℝ) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
    set P_lt : ℕ → Prop := fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) < (p : ℝ)
    refine Integrable.of_bound (hm.norm.pow_const 2).aestronglyMeasurable ((k : ℝ) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), RandomMultiplicative.strictSmoothSum_def,
      Nat.floor_natCast]
    have hle : ‖∑ n ∈ (Finset.Icc 1 k).filter P_lt, f n ω‖ ≤ (k : ℝ) := by
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 k).filter P_lt, ‖f n ω‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 k, (1 : ℝ) :=
            (Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ zero_le_one)
        _ = (k : ℝ) := by simp [Nat.card_Icc]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hint_prime : ∀ p : ℕ, Integrable (clockMainPrime f c₀ xi p) μ := fun p ↦
    integrable_finsetSum _ fun k _ ↦ (hint_ss_sq p k).const_mul _
  have hint_far : Integrable (clockFarSum f c₀ ℓ xi) μ :=
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun p _ ↦ hint_prime p
  refine ⟨hint_far, ?_⟩
  have hlam_ge27 : (27 : ℝ) ≤ (macroLambda ℓ : ℝ) := by
    have he_gt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
      calc (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he_gt 4
        _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h53 : (27 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
    have hexp_ge4 : Real.exp 4 ≤ Real.exp (ℓ : ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast (show 4 ≤ ℓ by omega))
    linarith [(exp_le_macroLambda_and_le ℓ).1]
  have hlam_succ : (macroLambda (ℓ + 1) : ℝ) ≤ 4 * (macroLambda ℓ : ℝ) := by
    have hb0 := (exp_le_macroLambda_and_le ℓ).1
    have hb1 := (exp_le_macroLambda_and_le (ℓ + 1)).2
    have he1 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hexp_succ : Real.exp ((ℓ + 1 : ℕ) : ℝ) ≤ 3 * (macroLambda ℓ : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Real.exp_add]; nlinarith [Real.exp_pos (ℓ : ℝ)]
    linarith
  have hp_mean_le : ∀ j ∈ farLayerIndices ℓ xi, ∀ p ∈ layerPrimes ℓ j,
      ∫ ω, clockMainPrime f c₀ xi p ω ∂μ ≤
        C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
          (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ)) := by
    intro j hj p hp
    obtain ⟨hj_Icc, hj_not_near⟩ := Finset.mem_sdiff.mp hj
    rw [layerPrimes_apply] at hp
    obtain ⟨hp_le_j, hp_gt_prev⟩ := Finset.mem_filter.mp hp
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE hp_le_j
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
    by_cases hpx : xi ≤ (p : ℝ)
    · have hzero_L : ∀ ω, clockMainPrime f c₀ xi p ω = 0 := fun ω ↦ by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [Nat.cast_zero,
            RandomMultiplicative.strictSmoothSum_of_lt_one f zero_lt_one (p : ℝ) ω,
            norm_zero, sq, mul_zero, mul_zero]
        · by_cases hwt0 : clockWeight c₀ xi p k = 0
          · rw [hwt0, zero_mul]
          · obtain ⟨z, hz_I, rfl⟩ := clockWeight_ne_zero_witness hwt0
            have hz_lt1 : z < 1 := hz_I.2.trans_le ((div_le_one hp_pos).mpr hpx)
            exact (hk0 (Nat.floor_eq_zero.mpr hz_lt1)).elim
      simp only [show clockMainPrime f c₀ xi p = fun _ ↦ 0 from funext hzero_L, integral_zero]
      positivity
    · push Not at hpx
      have hy_prev_lt_xi : layerCutoff ℓ (j - 1) < xi := hp_gt_prev.trans hpx
      have hfar_sep : (macroLambda ℓ : ℝ) ^ 2 <
          Real.log xi / Real.log (layerCutoff ℓ (j - 1)) := by
        by_contra hle_sep
        push Not at hle_sep
        apply hj_not_near
        rw [nearLayerIndices_apply]
        exact Finset.mem_filter.mpr ⟨hj_Icc, hy_prev_lt_xi, hle_sep⟩
      have hk_bound : ∀ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊,
          clockWeight c₀ xi p k *
            (∫ ω, ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ) ≤
            clockWeight c₀ xi p k * (C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ))) := by
        intro k _
        by_cases hwt0 : clockWeight c₀ xi p k = 0
        · rw [hwt0, zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left ?_ (clockWeight_nonneg hc₀.1 hxi3 p k)
          obtain ⟨z, hz_I, hk_eq⟩ := clockWeight_ne_zero_witness hwt0
          rcases eq_or_ne k 0 with rfl | hk0
          · have h0_fn : (fun ω ↦
                ‖RandomMultiplicative.strictSmoothSum f (0 : ℝ) (p : ℝ) ω‖ ^ 2) = fun _ ↦ 0 :=
              funext fun ω ↦ by
                rw [RandomMultiplicative.strictSmoothSum_of_lt_one f zero_lt_one (p : ℝ) ω,
                  norm_zero, sq, mul_zero]
            rw [Nat.cast_zero, h0_fn, integral_zero]
            positivity
          · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
            have hl2_k : ∫ ω,
                ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ ≤
                C₀_rk * (k : ℝ) * (Real.log (p : ℝ)) ^ C_rk *
                  Real.exp (-(Real.log (k : ℝ)) / (2 * Real.log (p : ℝ))) := by
              have heq_ss : (fun ω ↦
                  ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2) =
                  fun ω ↦ ‖∑ n ∈ (Finset.Icc 1 k).filter
                    (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) < (p : ℝ)),
                    f n ω‖ ^ 2 :=
                funext fun ω ↦ by
                  rw [RandomMultiplicative.strictSmoothSum_def, Nat.floor_natCast]
              rw [heq_ss]
              have hsub_sm : (Finset.Icc 1 k).filter
                  (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) < (p : ℝ)) ⊆
                  (Finset.Icc 1 ⌊(k : ℝ)⌋₊).filter
                    (fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) ≤ (p : ℝ)) := by
                intro n hn
                rw [Nat.floor_natCast]
                rw [Finset.mem_filter] at hn ⊢
                exact ⟨hn.1, hn.2.le⟩
              exact (hf.integral_norm_sum_sq_le _).trans
                ((Nat.cast_le.mpr (Finset.card_le_card hsub_sm)).trans
                  (hrankin (k : ℝ) hk1 (p : ℝ) hp2))
            have ha_pos : 0 < xi / ((p : ℝ) * (1 + 1 / clockScale c₀ xi)) := by
              have : 0 < clockScale c₀ xi := by linarith
              positivity
            have hz_pos : 0 < z := ha_pos.trans hz_I.1
            have hk_le_div : (k : ℝ) ≤ xi / (p : ℝ) := by
              rw [← hk_eq]
              exact (Nat.floor_le hz_pos.le).trans hz_I.2.le
            have hz_gt_q4 : xi / (4 * (p : ℝ)) < (k : ℝ) := by
              have h1Q_le2 : 1 + 1 / clockScale c₀ xi ≤ 2 := by
                have : 1 / clockScale c₀ xi ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                linarith
              have hz_gt : xi / (2 * (p : ℝ)) < z := by
                refine lt_of_le_of_lt ?_ hz_I.1
                exact div_le_div_of_nonneg_left hxi_pos.le (by positivity)
                  (by have := mul_le_mul_of_nonneg_left h1Q_le2 hp_pos.le; linarith)
              have hz_lt_2k : z < 2 * (k : ℝ) := by
                have hlt1 : z < (k : ℝ) + 1 := by rw [← hk_eq]; exact Nat.lt_floor_add_one z
                linarith
              have hq4_eq : xi / (4 * (p : ℝ)) = (xi / (2 * (p : ℝ))) / 2 := by ring
              linarith
            have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
              linarith [three_le_layerCutoff ℓ (j - 1)]
            have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
              have he3 : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
              exact (Real.lt_log_iff_exp_lt hp_pos).mpr (he3.trans_le hp3)
            have hlogk_ge : Real.log xi - 3 * Real.log (p : ℝ) ≤ Real.log (k : ℝ) := by
              have hlog_div : Real.log (xi / (4 * (p : ℝ))) ≤ Real.log (k : ℝ) :=
                Real.log_le_log (by positivity) hz_gt_q4.le
              rw [Real.log_div hxi_pos.ne' (by positivity),
                Real.log_mul (by norm_num) hp_pos.ne'] at hlog_div
              have hlog4 : Real.log 4 ≤ 2 * Real.log (p : ℝ) := by
                have h4_le : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
                have h := Real.log_le_log (by norm_num) h4_le
                rwa [Real.log_pow, Nat.cast_ofNat] at h
              linarith
            have hlogp_le_3prev :
                Real.log (p : ℝ) ≤ 3 * Real.log (layerCutoff ℓ (j - 1)) := by
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
              have hyj_nn : 0 ≤ layerCutoff ℓ j := by linarith [three_le_layerCutoff ℓ j]
              have hp_le_yj : (p : ℝ) ≤ layerCutoff ℓ j :=
                (Nat.le_floor_iff hyj_nn).mp (Nat.le_of_mem_primesLE hp_le_j)
              have hlog_step : Real.log (layerCutoff ℓ j) =
                  Real.exp 1 * Real.log (layerCutoff ℓ (j - 1)) := by
                conv_lhs => rw [← Nat.sub_add_cancel hj1]
                exact log_layerCutoff_succ ℓ (j - 1)
              have he_le3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
              have hprev_pos : 0 < Real.log (layerCutoff ℓ (j - 1)) :=
                Real.log_pos (by linarith [three_le_layerCutoff ℓ (j - 1)])
              calc Real.log (p : ℝ) ≤ Real.log (layerCutoff ℓ j) :=
                    Real.log_le_log hp_pos hp_le_yj
                _ = Real.exp 1 * Real.log (layerCutoff ℓ (j - 1)) := hlog_step
                _ ≤ 3 * Real.log (layerCutoff ℓ (j - 1)) :=
                    mul_le_mul_of_nonneg_right he_le3 hprev_pos.le
            have hquot_ge : (1 / 4 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤
                Real.log (k : ℝ) / Real.log (p : ℝ) := by
              have hxp : (1 / 3 : ℝ) * (macroLambda ℓ : ℝ) ^ 2 ≤
                  Real.log xi / Real.log (p : ℝ) := by
                calc (1 / 3 : ℝ) * (macroLambda ℓ : ℝ) ^ 2
                    ≤ (1 / 3 : ℝ) * (Real.log xi / Real.log (layerCutoff ℓ (j - 1))) :=
                      mul_le_mul_of_nonneg_left hfar_sep.le (by norm_num)
                  _ = Real.log xi / (3 * Real.log (layerCutoff ℓ (j - 1))) := by ring
                  _ ≤ Real.log xi / Real.log (p : ℝ) :=
                      div_le_div_of_nonneg_left (Real.log_pos (by linarith)).le
                        (zero_lt_one.trans hlogp_gt1) hlogp_le_3prev
              have hdiv_sub : Real.log xi / Real.log (p : ℝ) - 3 ≤
                  Real.log (k : ℝ) / Real.log (p : ℝ) := by
                have := div_le_div_of_nonneg_right hlogk_ge (zero_lt_one.trans hlogp_gt1).le
                rwa [sub_div, mul_div_cancel_right₀ _ (zero_lt_one.trans hlogp_gt1).ne'] at this
              nlinarith [sq_nonneg ((macroLambda ℓ : ℝ) - 27)]
            have hexp_k : Real.exp (-(Real.log (k : ℝ)) / (2 * Real.log (p : ℝ))) ≤
                Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
              refine Real.exp_le_exp.mpr ?_
              have hdiv2 : -(Real.log (k : ℝ)) / (2 * Real.log (p : ℝ)) =
                  -(Real.log (k : ℝ) / Real.log (p : ℝ)) / 2 := by ring
              rw [hdiv2]; linarith
            have hlogp_pow : (Real.log (p : ℝ)) ^ C_rk ≤
                Real.exp (4 * C_rk * (macroLambda ℓ : ℝ)) := by
              have hp_le_yJ : (p : ℝ) ≤ layerCutoff ℓ (macroJ ℓ) :=
                ((Nat.le_floor_iff (by linarith [three_le_layerCutoff ℓ j])).mp
                  (Nat.le_of_mem_primesLE hp_le_j)).trans
                  ((layerCutoff_strictMono ℓ).monotone (Finset.mem_Icc.mp hj_Icc).2)
              have hlog_yJ : Real.log (layerCutoff ℓ (macroJ ℓ)) =
                  Real.exp (macroLambda (ℓ + 1) : ℝ) := by
                rw [layerCutoff_macroJ, macroEndpoint_apply, Real.log_exp]
              have h1 : (Real.log (p : ℝ)) ^ C_rk ≤
                  (Real.log (layerCutoff ℓ (macroJ ℓ))) ^ C_rk :=
                Real.rpow_le_rpow (zero_lt_one.trans hlogp_gt1).le
                  (Real.log_le_log hp_pos hp_le_yJ) hC_rk.le
              rw [hlog_yJ, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm] at h1
              exact h1.trans (Real.exp_le_exp.mpr (by nlinarith))
            calc ∫ ω, ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ
                ≤ C₀_rk * (k : ℝ) * (Real.log (p : ℝ)) ^ C_rk *
                    Real.exp (-(Real.log (k : ℝ)) / (2 * Real.log (p : ℝ))) := hl2_k
              _ ≤ C₀_rk * (xi / (p : ℝ)) * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ)) *
                    Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
                  have h1 : C₀_rk * (k : ℝ) ≤ C₀_rk * (xi / (p : ℝ)) :=
                    mul_le_mul_of_nonneg_left hk_le_div hC₀_rk.le
                  have h2 := mul_le_mul h1 hlogp_pow
                    (Real.rpow_nonneg (zero_lt_one.trans hlogp_gt1).le _) (by positivity)
                  exact mul_le_mul h2 hexp_k (Real.exp_pos _).le (by positivity)
              _ = C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
                    (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ)) := by
                  have hexp_mul : Real.exp (4 * C_rk * (macroLambda ℓ : ℝ)) *
                      Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) =
                    Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
                      (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
                    rw [← Real.exp_add]; congr 1; ring
                  calc C₀_rk * (xi / (p : ℝ)) * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ)) *
                        Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)
                      = C₀_rk * (Real.exp (4 * C_rk * (macroLambda ℓ : ℝ)) *
                          Real.exp (-(1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) * (xi / (p : ℝ)) := by
                        ring
                    _ = _ := by rw [hexp_mul]
      simp_rw [clockMainPrime_apply]
      rw [integral_finsetSum _ fun k _ ↦ (hint_ss_sq p k).const_mul _]
      simp_rw [integral_const_mul]
      calc ∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊,
            clockWeight c₀ xi p k *
              (∫ ω, ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ)
          ≤ ∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊,
              clockWeight c₀ xi p k * (C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ))) :=
            Finset.sum_le_sum hk_bound
        _ = (∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊, clockWeight c₀ xi p k) *
              (C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ))) :=
            (Finset.sum_mul _ _ _).symm
        _ = C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ)) := by
            rw [clockWeight_sum_eq_one hc₀.1 hxi3 hp_p, one_mul]
  dsimp only [clockFarSum]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun p _ ↦ hint_prime p]
  have hsum_far :
      ∑ j ∈ farLayerIndices ℓ xi, ∫ ω, (∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) ∂μ ≤
        C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
          (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * xi *
          ∑ p ∈ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊, (1 / (p : ℝ)) := by
    have h1 : ∑ j ∈ farLayerIndices ℓ xi,
          ∫ ω, (∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) ∂μ ≤
        ∑ j ∈ farLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j,
          C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [integral_finsetSum _ fun p _ ↦ hint_prime p]
      exact Finset.sum_le_sum (hp_mean_le j hj)
    refine h1.trans ?_
    have hdisj_far : Set.PairwiseDisjoint (↑(farLayerIndices ℓ xi) : Set ℕ) (layerPrimes ℓ) :=
      (pairwise_disjoint_layerPrimes ℓ).subset (fun _ hj ↦ (Finset.mem_sdiff.mp hj).1)
    rw [← Finset.sum_biUnion hdisj_far]
    have hsub_p : (farLayerIndices ℓ xi).biUnion (layerPrimes ℓ) ⊆
        Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊ := by
      calc (farLayerIndices ℓ xi).biUnion (layerPrimes ℓ)
          ⊆ (Finset.Icc 1 (macroJ ℓ)).biUnion (layerPrimes ℓ) :=
            Finset.biUnion_subset_biUnion_of_subset_left (layerPrimes ℓ) Finset.sdiff_subset
        _ = macroPrimes ℓ := biUnion_layerPrimes_eq_macroPrimes ℓ
        _ ⊆ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊ := by
            rw [macroPrimes_apply]; exact Finset.filter_subset _ _
    calc ∑ p ∈ (farLayerIndices ℓ xi).biUnion (layerPrimes ℓ),
          C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊,
            C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * (xi / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ ↦ by positivity
      _ = C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * xi *
            ∑ p ∈ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊, (1 / (p : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hmert_J : ∑ p ∈ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊, (1 / (p : ℝ)) ≤
      (4 + C_mert) * (macroLambda ℓ : ℝ) := by
    have hyJ3 : 3 ≤ layerCutoff ℓ (macroJ ℓ) := three_le_layerCutoff ℓ (macroJ ℓ)
    have hm := (abs_le.mp (hmert (layerCutoff ℓ (macroJ ℓ)) hyJ3)).2
    have hlog2_yJ : Real.log (Real.log (layerCutoff ℓ (macroJ ℓ))) =
        (macroLambda (ℓ + 1) : ℝ) := by
      rw [layerCutoff_macroJ, macroEndpoint_apply, Real.log_exp, Real.log_exp]
    rw [hlog2_yJ] at hm
    nlinarith
  have hlam_le_exp : (macroLambda ℓ : ℝ) ≤ Real.exp (macroLambda ℓ : ℝ) := by
    linarith [Real.add_one_le_exp (macroLambda ℓ : ℝ)]
  refine hsum_far.trans ?_
  have hexp_eq : Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
      (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * Real.exp (macroLambda ℓ : ℝ) =
    Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
      (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
          (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * xi *
          ∑ p ∈ Nat.primesLE ⌊layerCutoff ℓ (macroJ ℓ)⌋₊, (1 / (p : ℝ))
      ≤ C₀_rk * Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
          (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * xi *
          ((4 + C_mert) * Real.exp (macroLambda ℓ : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact hmert_J.trans (mul_le_mul_of_nonneg_left hlam_le_exp (by positivity))
    _ = C₀_rk * (4 + C_mert) * xi *
          (Real.exp (4 * C_rk * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) * Real.exp (macroLambda ℓ : ℝ)) := by ring
    _ = _ := by rw [hexp_eq]

/-- Step E (`eq:boundary-clock-mean`, `main.tex:1006-1024`): expected boundary clock bound
`𝔼 W_ℓ(x_i) ≤ x_i / (Q + 1) + 1`. -/
private lemma clockBoundarySum_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (ℓ : ℕ) {xi : ℝ} (hxi3 : 3 < xi) :
    Integrable (clockBoundarySum f c₀ ℓ xi) μ ∧
      ∫ ω, clockBoundarySum f c₀ ℓ xi ω ∂μ ≤ xi / (clockScale c₀ xi + 1) + 1 := by
  have := hf.isProbabilityMeasure
  have hxi_pos : 0 < xi := by linarith
  have hQ_pos : 0 < clockScale c₀ xi := zero_lt_one.trans (one_lt_clockScale hc₀ hxi3)
  have hint_diff_sq : ∀ p k : ℕ, Integrable
      (fun ω ↦ ‖RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω -
        RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2) μ := by
    intro p k
    have hm1 := (hf.measurable_strictSmoothSum_strictPrimeSigma (xi / (p : ℝ)) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
    have hm2 := (hf.measurable_strictSmoothSum_strictPrimeSigma (k : ℝ) p).mono
      (RandomMultiplicative.strictPrimeSigma_le hf.measurable p) le_rfl
    set P_lt : ℕ → Prop := fun n ↦ (RandomMultiplicative.largestPrimeFactor n : ℝ) < (p : ℝ)
    refine Integrable.of_bound ((hm1.sub hm2).norm.pow_const 2).aestronglyMeasurable
      ((xi + (k : ℝ)) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb1 : ‖RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω‖ ≤ xi := by
      rcases eq_or_ne p 0 with rfl | hp0
      · rw [Nat.cast_zero, div_zero,
          RandomMultiplicative.strictSmoothSum_of_lt_one f zero_lt_one, norm_zero]
        linarith
      · have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
        rw [RandomMultiplicative.strictSmoothSum_def]
        calc _ ≤ ∑ n ∈ (Finset.Icc 1 ⌊xi / (p : ℝ)⌋₊).filter P_lt, ‖f n ω‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊xi / (p : ℝ)⌋₊, (1 : ℝ) :=
              (Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω).trans
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ zero_le_one)
          _ = (⌊xi / (p : ℝ)⌋₊ : ℝ) := by simp [Nat.card_Icc]
          _ ≤ xi / (p : ℝ) := Nat.floor_le (by positivity)
          _ ≤ xi := div_le_self hxi_pos.le hp1
    have hb2 : ‖RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ≤ (k : ℝ) := by
      rw [RandomMultiplicative.strictSmoothSum_def, Nat.floor_natCast]
      calc _ ≤ ∑ n ∈ (Finset.Icc 1 k).filter P_lt, ‖f n ω‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 k, (1 : ℝ) :=
            (Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ zero_le_one)
        _ = (k : ℝ) := by simp [Nat.card_Icc]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) 2
  have hint_W_prime : ∀ p : ℕ, Integrable (clockBoundaryPrime f c₀ xi p) μ := fun p ↦
    integrable_finsetSum _ fun k _ ↦ (hint_diff_sq p k).const_mul _
  have hint_W : Integrable (clockBoundarySum f c₀ ℓ xi) μ :=
    integrable_finsetSum _ fun p _ ↦ hint_W_prime p
  refine ⟨hint_W, ?_⟩
  let M_set : ℕ → Finset ℕ := fun p ↦
    (Finset.Icc 1 ⌊xi / (p : ℝ)⌋₊).filter fun m ↦
      xi / (1 + 1 / clockScale c₀ xi) < ((p * m : ℕ) : ℝ) ∧
        (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ)
  have hp_W_le : ∀ p ∈ macroPrimes ℓ,
      ∫ ω, clockBoundaryPrime f c₀ xi p ω ∂μ ≤ ((M_set p).card : ℝ) := by
    intro p hp
    rw [macroPrimes_apply] at hp
    have hp_p : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
    have hk_W_le : ∀ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊,
        clockWeight c₀ xi p k *
          (∫ ω, ‖RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω -
            RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ) ≤
          clockWeight c₀ xi p k * ((M_set p).card : ℝ) := by
      intro k hk
      by_cases hwt0 : clockWeight c₀ xi p k = 0
      · rw [hwt0, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (clockWeight_nonneg hc₀ hxi3 p k)
        obtain ⟨z, hz_I, hk_eq⟩ := clockWeight_ne_zero_witness hwt0
        have hk_le_fl : k ≤ ⌊xi / (p : ℝ)⌋₊ := (Finset.mem_Icc.mp hk).2
        let S_pk := (Finset.Ioc k ⌊xi / (p : ℝ)⌋₊).filter
          (fun m ↦ (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ))
        have hdiff_eq : ∀ ω,
            RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω -
              RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω =
              ∑ m ∈ S_pk, f m ω := fun ω ↦ by
          rw [RandomMultiplicative.strictSmoothSum_def, RandomMultiplicative.strictSmoothSum_def,
            Nat.floor_natCast]
          have hpart : Finset.Icc 1 ⌊xi / (p : ℝ)⌋₊ =
              Finset.Icc 1 k ∪ Finset.Ioc k ⌊xi / (p : ℝ)⌋₊ := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hdisj : Disjoint ((Finset.Icc 1 k).filter
              (fun m ↦ (RandomMultiplicative.largestPrimeFactor m : ℝ) < (p : ℝ))) S_pk := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm1).1).2
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm2).1).1
            omega
          rw [hpart, Finset.filter_union, Finset.sum_union hdisj, add_sub_cancel_left]
        have hsub_M : S_pk ⊆ M_set p := by
          intro m hm
          obtain ⟨hm_Ioc, hm_lt_p⟩ := Finset.mem_filter.mp hm
          obtain ⟨hm_gt_k, hm_le_fl⟩ := Finset.mem_Ioc.mp hm_Ioc
          have hz_lt_m : z < (m : ℝ) := by
            have hlt1 : z < (k : ℝ) + 1 := by rw [← hk_eq]; exact Nat.lt_floor_add_one z
            have hle_m : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_gt_k
            exact hlt1.trans_le hle_m
          have h1Q_pos : 0 < 1 + 1 / clockScale c₀ xi := by positivity
          have hpm_gt : xi / (1 + 1 / clockScale c₀ xi) < ((p * m : ℕ) : ℝ) := by
            have h1 := hz_I.1.trans hz_lt_m
            rw [div_lt_iff₀ (mul_pos hp_pos h1Q_pos)] at h1
            rw [div_lt_iff₀ h1Q_pos, Nat.cast_mul]
            linarith [show z * ((p : ℝ) * (1 + 1 / clockScale c₀ xi)) ≤
              (p : ℝ) * (m : ℝ) * (1 + 1 / clockScale c₀ xi) by
                have := mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_left hz_lt_m hp_pos) h1Q_pos
                linarith]
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, hm_le_fl⟩, hpm_gt, hm_lt_p⟩
        have heq_fn : (fun ω ↦
            ‖RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω -
              RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2) =
            fun ω ↦ ‖∑ m ∈ S_pk, f m ω‖ ^ 2 :=
          funext fun ω ↦ by rw [hdiff_eq ω]
        rw [heq_fn]
        exact (hf.integral_norm_sum_sq_le S_pk).trans
          (Nat.cast_le.mpr (Finset.card_le_card hsub_M))
    simp_rw [clockBoundaryPrime_apply]
    rw [integral_finsetSum _ fun k _ ↦ (hint_diff_sq p k).const_mul _]
    simp_rw [integral_const_mul]
    calc ∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊,
          clockWeight c₀ xi p k *
            (∫ ω, ‖RandomMultiplicative.strictSmoothSum f (xi / (p : ℝ)) (p : ℝ) ω -
              RandomMultiplicative.strictSmoothSum f (k : ℝ) (p : ℝ) ω‖ ^ 2 ∂μ)
        ≤ ∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊, clockWeight c₀ xi p k * ((M_set p).card : ℝ) :=
          Finset.sum_le_sum hk_W_le
      _ = (∑ k ∈ Finset.Icc 0 ⌊xi / (p : ℝ)⌋₊, clockWeight c₀ xi p k) * ((M_set p).card : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = ((M_set p).card : ℝ) := by rw [clockWeight_sum_eq_one hc₀ hxi3 hp_p, one_mul]
  have hsum_M_card :
      (∑ p ∈ macroPrimes ℓ, (M_set p).card : ℕ) ≤
        (Finset.Ioc ⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ ⌊xi⌋₊).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun pm ↦ pm.1 * pm.2)
      (fun pm hpm ↦ ?_) (fun pm₁ h₁ pm₂ h₂ heq ↦ ?_)
    · rw [Finset.mem_coe] at hpm ⊢
      rcases pm with ⟨p, m⟩
      rcases Finset.mem_sigma.mp hpm with ⟨hp_mem, hm_mem⟩
      dsimp only at hp_mem hm_mem ⊢
      rw [macroPrimes_apply] at hp_mem
      rcases Finset.mem_filter.mp hm_mem with ⟨hm_Icc, hpm_gt, _⟩
      have hp_p : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp_mem).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_p.pos
      have hm_le_div : (m : ℝ) ≤ xi / (p : ℝ) :=
        (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hm_Icc).2
      have hpm_le_xi : ((p * m : ℕ) : ℝ) ≤ xi := by
        rw [Nat.cast_mul, mul_comm]; exact (le_div_iff₀ hp_pos).mp hm_le_div
      have hfl_lt : ⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ < p * m := by
        have hfl_le : (⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ : ℝ) ≤
            xi / (1 + 1 / clockScale c₀ xi) := Nat.floor_le (by positivity)
        exact_mod_cast (hfl_le.trans_lt hpm_gt)
      exact Finset.mem_Ioc.mpr ⟨hfl_lt, (Nat.le_floor_iff hxi_pos.le).mpr hpm_le_xi⟩
    · rw [Finset.mem_coe] at h₁ h₂
      rcases pm₁ with ⟨p₁, m₁⟩
      rcases pm₂ with ⟨p₂, m₂⟩
      rcases Finset.mem_sigma.mp h₁ with ⟨hp₁, hm₁⟩
      rcases Finset.mem_sigma.mp h₂ with ⟨hp₂, hm₂⟩
      dsimp only at heq hp₁ hm₁ hp₂ hm₂
      rw [macroPrimes_apply] at hp₁ hp₂
      have hp₁_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp₁).1
      have hp₂_p := Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp₂).1
      have hd₁ := largestPrimeFactor_pow_mul_of_lt (k := 1) hp₁_p le_rfl
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1 (Finset.mem_filter.mp hm₁).2.2
      have hd₂ := largestPrimeFactor_pow_mul_of_lt (k := 1) hp₂_p le_rfl
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1 (Finset.mem_filter.mp hm₂).2.2
      rw [pow_one] at hd₁ hd₂
      have hp_eq : p₁ = p₂ := by rw [← hd₁.1, heq, hd₂.1]
      subst hp_eq
      have hm_eq : m₁ = m₂ := by rw [← hd₁.2.2.1, heq, hd₂.2.2.1]
      subst hm_eq; rfl
  dsimp only [clockBoundarySum]
  rw [integral_finsetSum _ fun p _ ↦ hint_W_prime p]
  have hcard_Ioc : ((Finset.Ioc ⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ ⌊xi⌋₊).card : ℝ) ≤
      xi / (clockScale c₀ xi + 1) + 1 := by
    rw [Nat.card_Ioc]
    have hle_fl : ⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ ≤ ⌊xi⌋₊ :=
      Nat.floor_mono (div_le_self hxi_pos.le (by linarith [one_div_pos.mpr hQ_pos]))
    rw [Nat.cast_sub hle_fl]
    have h1 : (⌊xi⌋₊ : ℝ) ≤ xi := Nat.floor_le hxi_pos.le
    have h2 : xi / (1 + 1 / clockScale c₀ xi) <
        (⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have halg : xi - xi / (1 + 1 / clockScale c₀ xi) = xi / (clockScale c₀ xi + 1) := by
      have h1Q_ne : 1 + 1 / clockScale c₀ xi ≠ 0 := by positivity
      have hQ1_ne : clockScale c₀ xi + 1 ≠ 0 := by positivity
      field_simp [hQ_pos.ne', h1Q_ne, hQ1_ne]; ring
    linarith
  calc ∑ p ∈ macroPrimes ℓ, ∫ ω, clockBoundaryPrime f c₀ xi p ω ∂μ
      ≤ ∑ p ∈ macroPrimes ℓ, ((M_set p).card : ℝ) := Finset.sum_le_sum hp_W_le
    _ = ((∑ p ∈ macroPrimes ℓ, (M_set p).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
    _ ≤ ((Finset.Ioc ⌊xi / (1 + 1 / clockScale c₀ xi)⌋₊ ⌊xi⌋₊).card : ℝ) :=
        Nat.cast_le.mpr hsum_M_card
    _ ≤ xi / (clockScale c₀ xi + 1) + 1 := hcard_Ioc

private lemma measureReal_gt_le_integral_div_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hnn : ∀ ω, 0 ≤ X ω) (hint : Integrable X μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ (∫ ω, X ω ∂μ) / t := by
  let E : Set Ω := {ω | t < X ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hX
  rw [le_div_iff₀ ht]
  calc μ.real E * t
      = ∫ _ω in E, t ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in E, X ω ∂μ :=
        setIntegral_mono_on (integrableOn_const (measure_ne_top μ E)) hint.integrableOn hE
          fun _ hω ↦ le_of_lt hω
    _ ≤ ∫ ω, X ω ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall hnn)

/-- **Smoothing the quadratic clock into consecutive layer windows (Lemma 3.3).**
For any `c₀ ∈ (0, 1)` and any Steinhaus or Rademacher RMF `f`, there exist measurable events
`A : ℕ → Set Ω` and an absolute constant `C > 0` (independent of `ω`) such that
`∑_ℓ μ(A_ℓ) < ∞` and, for every `ℓ : ℕ`, every `ω ∉ A_ℓ`, and every sparse-grid index
`i ∈ macroGridIndices c₀ ℓ`,
`V_ℓ(x_i)(ω) / x_i ≤ C * (max_{1 ≤ k ≤ J_ℓ} ∑_{j=k}^{min(k + K_ℓ - 1, J_ℓ)} 𝓤_j(ω) + 1 / Λ_ℓ)`. -/
theorem lemma_smoothing {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : RandomMultiplicative.IsRandomMultiplicative μ f)
    {c₀ : ℝ} (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (A : ℕ → Set Ω) (C : ℝ), 0 < C ∧
      (∀ ℓ : ℕ, MeasurableSet (A ℓ)) ∧
      (∑' ℓ : ℕ, μ (A ℓ)) ≠ ∞ ∧
      ∀ (ℓ : ℕ) ⦃ω : Ω⦄, ω ∉ A ℓ →
        ∀ i ∈ macroGridIndices c₀ ℓ,
          primeQuadraticClock f ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω /
            (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ≤
            C * ((Finset.Icc 1 (macroJ ℓ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_macroJ ℓ⟩⟩
              (fun k ↦ ∑ j ∈ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)),
                macroLayerEnergy f ℓ j ω) + 1 / (macroLambda ℓ : ℝ)) := by
  have := hf.isProbabilityMeasure
  obtain ⟨C_mert, hC_mert_pos, hmert⟩ := lemma_arithmetic_mertens_sum
  obtain ⟨C_bt, hC_bt_pos, B₀_bt, hB₀_ge16, hbt⟩ := lemma_arithmetic_short_interval_prime_sum
  obtain ⟨C_rk, hC_rk_pos, C₀_rk, hC₀_rk_pos, hrankin⟩ := lemma_arithmetic_smooth_count
  set L₀ : ℕ := max 6 (⌈max (128 / c₀) (8 * Real.log B₀_bt)⌉₊ + 1)
  let A : ℕ → Set Ω := fun ℓ ↦
    if ℓ < L₀ then Set.univ
    else
      ⋃ i ∈ macroGridIndices c₀ ℓ,
        ({ω | (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
            clockFarSum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω} ∪
         {ω | (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
            clockBoundarySum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω})
  set C_main : ℝ := max (2 * Real.exp 1 * C_bt) 4
  have hC_main_pos : 0 < C_main := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hA_meas : ∀ ℓ : ℕ, MeasurableSet (A ℓ) := fun ℓ ↦ by
    dsimp only [A]
    split_ifs
    · exact MeasurableSet.univ
    · refine Finset.measurableSet_biUnion _ fun i _ ↦ ?_
      exact (measurableSet_lt measurable_const (measurable_clockFarSum hf c₀ ℓ _)).union
        (measurableSet_lt measurable_const (measurable_clockBoundarySum hf c₀ ℓ _))
  have hsumm_A : Summable (fun ℓ : ℕ ↦ μ.real (A ℓ)) := by
    have hbiUnion_le : ∀ (s : Finset ℕ) (B : ℕ → Set Ω),
        μ.real (⋃ i ∈ s, B i) ≤ ∑ i ∈ s, μ.real (B i) := by
      intro s B
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t hat ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
        exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)
    let g_grid : ℕ → ℝ := fun i ↦
      if i = 0 then 0 else 4 * (2 : ℝ) ^ (2 / c₀) * (i : ℝ) ^ (-(3 / 2 : ℝ))
    have hsumm_g_grid : Summable g_grid := by
      have hp : Summable (fun i : ℕ ↦ (i : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Real.summable_nat_rpow.mpr (by norm_num)
      refine (hp.mul_left (4 * (2 : ℝ) ^ (2 / c₀))).congr fun i ↦ ?_
      dsimp only [g_grid]
      split_ifs with hi0
      · subst hi0; rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero]
      · rfl
    have hsumm_W_part :
        Summable (fun ℓ : ℕ ↦ ∑ i ∈ macroGridIndices c₀ ℓ, g_grid i) := by
      refine summable_of_sum_range_le (c := ∑' i : ℕ, g_grid i)
        (fun ℓ ↦ Finset.sum_nonneg fun i _ ↦ by
          dsimp [g_grid]; split_ifs <;> positivity)
        (fun N ↦ ?_)
      have hdisj_N : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (macroGridIndices c₀) :=
        fun a _ b _ hab ↦ pairwise_disjoint_macroGridIndices hc₀.1 hab
      rw [← Finset.sum_biUnion hdisj_N]
      exact hsumm_g_grid.sum_le_tsum _ fun i _ ↦ by
        dsimp [g_grid]; split_ifs <;> positivity
    set A_grid : ℝ := (4 + Real.log 2) / c₀ + 1
    have hsumm_far_part : Summable (fun ℓ : ℕ ↦
        C₀_rk * (4 + C_mert) *
          Real.exp ((A_grid + 4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
            (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) :=
      (summable_exp_linear_sub_quad (A_grid + 4 * C_rk + 2) (by norm_num)).mul_left _
    refine Summable.of_norm_bounded_eventually_nat (hsumm_far_part.add hsumm_W_part) ?_
    filter_upwards [Filter.Ici_mem_atTop L₀] with ℓ hℓL
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hnot_lt : ¬ ℓ < L₀ := not_lt.mpr hℓL
    dsimp only [A]
    simp only [hnot_lt, ↓reduceIte]
    have hlam_pos : (0 : ℝ) < (macroLambda ℓ : ℝ) := by
      have := two_mul_add_one_le_macroLambda ℓ
      exact_mod_cast (show 0 < macroLambda ℓ by omega)
    have hlam_le_exp : (macroLambda ℓ : ℝ) ≤ Real.exp (macroLambda ℓ : ℝ) := by
      linarith [Real.add_one_le_exp (macroLambda ℓ : ℝ)]
    have hterm_far_W : ∀ i ∈ macroGridIndices c₀ ℓ,
        μ.real ({ω | (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
            clockFarSum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω} ∪
          {ω | (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) / (macroLambda ℓ : ℝ) <
            clockBoundarySum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i : ℝ) ω}) ≤
          C₀_rk * (4 + C_mert) *
            Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) + g_grid i := by
      intro i hi
      set xi := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
      obtain ⟨hxi3, hQ_ge2, _, _, hQ_le_xi⟩ :=
        clockScale_bounds_of_mem_macroGridIndices hc₀ (by linarith)
          ((le_max_left _ _).trans hℓL) ((le_max_right _ _).trans hℓL) hi
      have hxi_pos : 0 < xi := by linarith
      have ht_pos : 0 < xi / (macroLambda ℓ : ℝ) := div_pos hxi_pos hlam_pos
      have hL_nn : ∀ ω, 0 ≤ clockFarSum f c₀ ℓ xi ω := fun ω ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun p _ ↦
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (clockWeight_nonneg hc₀.1 hxi3 p k) (sq_nonneg _)
      obtain ⟨hint_far, hmean_far⟩ := clockFarSum_integral_le hf hc₀ hC_mert_pos hmert
        hC_rk_pos hC₀_rk_pos hrankin ((le_max_left _ _).trans hℓL) hxi3 hQ_ge2
      have hprob_far :
          μ.real {ω | xi / (macroLambda ℓ : ℝ) < clockFarSum f c₀ ℓ xi ω} ≤
            C₀_rk * (4 + C_mert) *
              Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
        have hmk := (measureReal_gt_le_integral_div_of_nonneg
          (measurable_clockFarSum hf c₀ ℓ xi) hL_nn hint_far ht_pos).trans
          (div_le_div_of_nonneg_right hmean_far ht_pos.le)
        have hsimp : (C₀_rk * (4 + C_mert) * xi *
            Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) / (xi / (macroLambda ℓ : ℝ)) =
            C₀_rk * (4 + C_mert) *
              ((macroLambda ℓ : ℝ) *
                Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
                  (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) := by
          field_simp [hxi_pos.ne', hlam_pos.ne']
        rw [hsimp] at hmk
        refine hmk.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        calc (macroLambda ℓ : ℝ) *
              Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)
            ≤ Real.exp (macroLambda ℓ : ℝ) *
                Real.exp ((4 * C_rk + 1) * (macroLambda ℓ : ℝ) -
                  (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hlam_le_exp (Real.exp_pos _).le
          _ = Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
      have hW_nn : ∀ ω, 0 ≤ clockBoundarySum f c₀ ℓ xi ω := fun ω ↦
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (clockWeight_nonneg hc₀.1 hxi3 p k) (sq_nonneg _)
      obtain ⟨hint_W, hmean_W⟩ := clockBoundarySum_integral_le hf hc₀.1 ℓ hxi3
      have hprob_W :
          μ.real {ω | xi / (macroLambda ℓ : ℝ) < clockBoundarySum f c₀ ℓ xi ω} ≤ g_grid i := by
        have hi2 : 2 ≤ i := two_le_of_mem_macroGridIndices hc₀.1 hi
        have hi0 : i ≠ 0 := by omega
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
        have hmk := (measureReal_gt_le_integral_div_of_nonneg
          (measurable_clockBoundarySum hf c₀ ℓ xi) hW_nn hint_W ht_pos).trans
          (div_le_div_of_nonneg_right hmean_W ht_pos.le)
        have hQ_pos : 0 < clockScale c₀ xi := by linarith
        have hquot_W : (xi / (clockScale c₀ xi + 1) + 1) / (xi / (macroLambda ℓ : ℝ)) ≤
            2 * (macroLambda ℓ : ℝ) / clockScale c₀ xi := by
          have h1 : (xi / (clockScale c₀ xi + 1) + 1) / (xi / (macroLambda ℓ : ℝ)) =
              (macroLambda ℓ : ℝ) * (1 / (clockScale c₀ xi + 1) + 1 / xi) := by
            field_simp [hxi_pos.ne', hlam_pos.ne',
              (show clockScale c₀ xi + 1 ≠ 0 by positivity)]
          rw [h1]
          have hq1 : 1 / (clockScale c₀ xi + 1) ≤ 1 / clockScale c₀ xi :=
            one_div_le_one_div_of_le hQ_pos (by linarith)
          have hq2 : 1 / xi ≤ 1 / clockScale c₀ xi :=
            one_div_le_one_div_of_le hQ_pos hQ_le_xi
          calc (macroLambda ℓ : ℝ) * (1 / (clockScale c₀ xi + 1) + 1 / xi)
              ≤ (macroLambda ℓ : ℝ) * (2 / clockScale c₀ xi) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [hq1, hq2,
                    show 1 / clockScale c₀ xi + 1 / clockScale c₀ xi =
                      2 / clockScale c₀ xi by ring])
                  hlam_pos.le
            _ = 2 * (macroLambda ℓ : ℝ) / clockScale c₀ xi := by ring
        have hQ_ge_i2 : (2 : ℝ) ^ (-(2 / c₀)) * (i : ℝ) ^ 2 ≤ clockScale c₀ xi := by
          have hexp_lt : Real.exp ((i : ℝ) ^ c₀) < xi + 1 := by
            dsimp [xi]; rw [RandomMultiplicative.sparseGridPoint_def]
            exact Nat.lt_floor_add_one _
          have hxi_sq : xi + 1 ≤ xi ^ 2 := by nlinarith
          have hlog_ge : (1 / 2 : ℝ) * (i : ℝ) ^ c₀ ≤ Real.log xi := by
            have h := Real.log_le_log (Real.exp_pos _) (hexp_lt.le.trans hxi_sq)
            rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
            linarith
          rw [clockScale_apply]
          calc (2 : ℝ) ^ (-(2 / c₀)) * (i : ℝ) ^ 2
              = ((1 / 2 : ℝ) * (i : ℝ) ^ c₀) ^ (2 / c₀) := by
                  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hi_pos.le _),
                    ← Real.rpow_mul hi_pos.le, mul_div_cancel₀ _ hc₀.1.ne', Real.rpow_two,
                    one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
            _ ≤ (Real.log xi) ^ (2 / c₀) :=
                Real.rpow_le_rpow (by positivity) hlog_ge (div_nonneg zero_le_two hc₀.1.le)
        have hlam_le_i_half : (macroLambda ℓ : ℝ) ≤ 2 * (i : ℝ) ^ (1 / 2 : ℝ) := by
          obtain ⟨hx_gt, _⟩ := (mem_macroGridIndices_iff hc₀.1).mp hi
          have hxi_le_exp : xi ≤ Real.exp ((i : ℝ) ^ c₀) := by
            dsimp [xi]; rw [RandomMultiplicative.sparseGridPoint_def]
            exact Nat.floor_le (Real.exp_pos _).le
          have hexp_lam_lt : Real.exp (macroLambda ℓ : ℝ) < (i : ℝ) ^ c₀ := by
            have h := hx_gt.trans_le hxi_le_exp
            rw [macroEndpoint_apply] at h
            exact Real.exp_lt_exp.mp h
          have hlam_lt_log : (macroLambda ℓ : ℝ) < Real.log (i : ℝ) := by
            have h := Real.log_lt_log (Real.exp_pos _) hexp_lam_lt
            rw [Real.log_exp, Real.log_rpow hi_pos] at h
            have hlog_i_pos : 0 < Real.log (i : ℝ) := Real.log_pos (by exact_mod_cast hi2)
            nlinarith [hc₀.2]
          have hlog_le_half : Real.log (i : ℝ) ≤ 2 * (i : ℝ) ^ (1 / 2 : ℝ) := by
            have h1 := Real.add_one_le_exp ((1 / 2 : ℝ) * Real.log (i : ℝ))
            rw [mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos hi_pos] at h1
            linarith
          exact hlam_lt_log.le.trans hlog_le_half
        dsimp only [g_grid]
        simp only [hi0, ↓reduceIte]
        refine (hmk.trans hquot_W).trans ?_
        have hpos_i2 : 0 < (2 : ℝ) ^ (-(2 / c₀)) * (i : ℝ) ^ 2 := by positivity
        calc 2 * (macroLambda ℓ : ℝ) / clockScale c₀ xi
            ≤ (2 * (2 * (i : ℝ) ^ (1 / 2 : ℝ))) /
                ((2 : ℝ) ^ (-(2 / c₀)) * (i : ℝ) ^ 2) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left hlam_le_i_half zero_le_two) hpos_i2 hQ_ge_i2
          _ = 4 * (2 : ℝ) ^ (2 / c₀) * ((i : ℝ) ^ (1 / 2 : ℝ) / (i : ℝ) ^ 2) := by
              rw [Real.rpow_neg zero_le_two]
              field_simp [(Real.rpow_pos_of_pos zero_lt_two (2 / c₀)).ne', hi_pos.ne']
              ring
          _ = 4 * (2 : ℝ) ^ (2 / c₀) * (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
              congr 1
              rw [div_eq_mul_inv, ← Real.rpow_natCast (i : ℝ) 2, ← Real.rpow_neg hi_pos.le,
                ← Real.rpow_add hi_pos]
              norm_num
      exact (measureReal_union_le _ _).trans (add_le_add hprob_far hprob_W)
    have hcard_exp := card_macroGridIndices_le_exp_macroLambda hc₀.1 ℓ
    calc μ.real (⋃ i ∈ macroGridIndices c₀ ℓ, _)
        ≤ ∑ i ∈ macroGridIndices c₀ ℓ,
            (C₀_rk * (4 + C_mert) *
              Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) + g_grid i) :=
          (hbiUnion_le _ _).trans (Finset.sum_le_sum hterm_far_W)
      _ = ((macroGridIndices c₀ ℓ).card : ℝ) *
            (C₀_rk * (4 + C_mert) *
              Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) +
            ∑ i ∈ macroGridIndices c₀ ℓ, g_grid i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
            (C₀_rk * (4 + C_mert) *
              Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) +
            ∑ i ∈ macroGridIndices c₀ ℓ, g_grid i :=
          add_le_add (mul_le_mul_of_nonneg_right hcard_exp (by positivity)) le_rfl
      _ = C₀_rk * (4 + C_mert) *
            Real.exp ((A_grid + 4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) +
            ∑ i ∈ macroGridIndices c₀ ℓ, g_grid i := by
          congr 1
          have hexp_eq : Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
              Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) =
            Real.exp ((A_grid + 4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
              (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
                (C₀_rk * (4 + C_mert) *
                  Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                    (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2))
              = C₀_rk * (4 + C_mert) *
                  (Real.exp (A_grid * (macroLambda ℓ : ℝ)) *
                    Real.exp ((4 * C_rk + 2) * (macroLambda ℓ : ℝ) -
                      (1 / 8 : ℝ) * (macroLambda ℓ : ℝ) ^ 2)) := by ring
            _ = _ := by rw [hexp_eq]
  have htsum_ne_top : (∑' ℓ : ℕ, μ (A ℓ)) ≠ ∞ := by
    have heq : (fun ℓ : ℕ ↦ μ (A ℓ)) = fun ℓ : ℕ ↦ ENNReal.ofReal (μ.real (A ℓ)) :=
      funext fun ℓ ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (A ℓ))]
    rw [heq]
    exact hsumm_A.tsum_ofReal_ne_top
  refine ⟨A, C_main, hC_main_pos, hA_meas, htsum_ne_top, fun ℓ ω hω i hi ↦ ?_⟩
  by_cases hlt : ℓ < L₀
  · exfalso; apply hω; simp [A, hlt]
  · have hℓL : L₀ ≤ ℓ := not_lt.mp hlt
    have hnot_mem : ω ∉
        ⋃ i' ∈ macroGridIndices c₀ ℓ,
          ({ω' | (RandomMultiplicative.sparseGridPoint c₀ i' : ℝ) / (macroLambda ℓ : ℝ) <
              clockFarSum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i' : ℝ) ω'} ∪
           {ω' | (RandomMultiplicative.sparseGridPoint c₀ i' : ℝ) / (macroLambda ℓ : ℝ) <
              clockBoundarySum f c₀ ℓ (RandomMultiplicative.sparseGridPoint c₀ i' : ℝ) ω'}) := by
      simpa [A, hlt] using hω
    set xi := (RandomMultiplicative.sparseGridPoint c₀ i : ℝ)
    have hnot_i : ¬ (xi / (macroLambda ℓ : ℝ) < clockFarSum f c₀ ℓ xi ω ∨
        xi / (macroLambda ℓ : ℝ) < clockBoundarySum f c₀ ℓ xi ω) :=
      fun hor ↦ hnot_mem (Set.mem_biUnion hi hor)
    push Not at hnot_i
    obtain ⟨hxi3, hQ_ge2, hQ_le_sqrt, hB₀_le_y0, _⟩ :=
      clockScale_bounds_of_mem_macroGridIndices hc₀ (by linarith)
        ((le_max_left _ _).trans hℓL) ((le_max_right _ _).trans hℓL) hi
    have hxi_pos : 0 < xi := by linarith
    have hfar_div : clockFarSum f c₀ ℓ xi ω / xi ≤ 1 / (macroLambda ℓ : ℝ) := by
      have h := div_le_div_of_nonneg_right hnot_i.1 hxi_pos.le
      rwa [div_right_comm, div_self hxi_pos.ne'] at h
    have hW_div : clockBoundarySum f c₀ ℓ xi ω / xi ≤ 1 / (macroLambda ℓ : ℝ) := by
      have h := div_le_div_of_nonneg_right hnot_i.2 hxi_pos.le
      rwa [div_right_comm, div_self hxi_pos.ne'] at h
    set winMax := (Finset.Icc 1 (macroJ ℓ)).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_macroJ ℓ⟩⟩
      (fun k ↦ ∑ j ∈ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)),
        macroLayerEnergy f ℓ j ω)
    have hwinMax_nn : 0 ≤ winMax :=
      (Finset.sum_nonneg fun j _ ↦ macroLayerEnergy_nonneg f ℓ j ω).trans
        (Finset.le_sup' (fun k ↦ ∑ j ∈ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)),
          macroLayerEnergy f ℓ j ω) (Finset.mem_Icc.mpr ⟨le_rfl, one_le_macroJ ℓ⟩))
    have hnear_le_win :
        (∑ j ∈ nearLayerIndices ℓ xi, macroLayerEnergy f ℓ j ω) ≤ winMax := by
      by_cases hne_near : (nearLayerIndices ℓ xi).Nonempty
      · obtain ⟨hk_Icc, hsub_win⟩ := nearLayerIndices_subset_window ℓ xi hne_near
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_win
          fun j _ _ ↦ macroLayerEnergy_nonneg f ℓ j ω).trans
          (Finset.le_sup' (fun k ↦
            ∑ j ∈ Finset.Icc k (min (k + macroWindowWidth ℓ - 1) (macroJ ℓ)),
              macroLayerEnergy f ℓ j ω) hk_Icc)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_near, Finset.sum_empty]
        exact hwinMax_nn
    have hsplit_div : primeQuadraticClock f ℓ xi ω / xi ≤
        2 * ((∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) /
          xi) + 2 * (clockFarSum f c₀ ℓ xi ω / xi) + 2 * (clockBoundarySum f c₀ ℓ xi ω / xi) := by
      have h := div_le_div_of_nonneg_right (primeQuadraticClock_le_split f hc₀.1 hxi3 ℓ ω)
        hxi_pos.le
      dsimp only [clockFarSum, farLayerIndices, clockBoundarySum]
      linarith [show (2 * (∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j,
            clockMainPrime f c₀ xi p ω) +
          2 * (∑ j ∈ (Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ xi,
            ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) +
          2 * (∑ p ∈ macroPrimes ℓ, clockBoundaryPrime f c₀ xi p ω)) / xi =
        2 * ((∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) /
          xi) +
        2 * ((∑ j ∈ (Finset.Icc 1 (macroJ ℓ)) \ nearLayerIndices ℓ xi,
            ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) / xi) +
        2 * ((∑ p ∈ macroPrimes ℓ, clockBoundaryPrime f c₀ xi p ω) / xi) by ring]
    have hnear_part :
        2 * ((∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) /
          xi) ≤ C_main * winMax := by
      calc 2 * ((∑ j ∈ nearLayerIndices ℓ xi, ∑ p ∈ layerPrimes ℓ j, clockMainPrime f c₀ xi p ω) /
              xi)
          ≤ 2 * ((Real.exp 1 * C_bt) * ∑ j ∈ nearLayerIndices ℓ xi, macroLayerEnergy f ℓ j ω) :=
            mul_le_mul_of_nonneg_left
              (clockNearSum_div_le hf hc₀ hC_bt_pos hbt hxi3 hQ_ge2 hQ_le_sqrt hB₀_le_y0 ω)
              zero_le_two
        _ = (2 * Real.exp 1 * C_bt) * ∑ j ∈ nearLayerIndices ℓ xi, macroLayerEnergy f ℓ j ω := by
            ring
        _ ≤ (2 * Real.exp 1 * C_bt) * winMax :=
            mul_le_mul_of_nonneg_left hnear_le_win (by positivity)
        _ ≤ C_main * winMax := mul_le_mul_of_nonneg_right (le_max_left _ _) hwinMax_nn
    have htail_part : 2 * (clockFarSum f c₀ ℓ xi ω / xi) + 2 * (clockBoundarySum f c₀ ℓ xi ω / xi) ≤
        C_main * (1 / (macroLambda ℓ : ℝ)) := by
      have h4 : (4 : ℝ) ≤ C_main := le_max_right _ _
      have hinv_nn : 0 ≤ 1 / (macroLambda ℓ : ℝ) := by positivity
      calc 2 * (clockFarSum f c₀ ℓ xi ω / xi) + 2 * (clockBoundarySum f c₀ ℓ xi ω / xi)
          ≤ 2 * (1 / (macroLambda ℓ : ℝ)) + 2 * (1 / (macroLambda ℓ : ℝ)) := by linarith
        _ = 4 * (1 / (macroLambda ℓ : ℝ)) := by ring
        _ ≤ C_main * (1 / (macroLambda ℓ : ℝ)) := mul_le_mul_of_nonneg_right h4 hinv_nn
    linarith [show C_main * (winMax + 1 / (macroLambda ℓ : ℝ)) =
      C_main * winMax + C_main * (1 / (macroLambda ℓ : ℝ)) by ring]

end Papers.arxiv_2608_21354

end
