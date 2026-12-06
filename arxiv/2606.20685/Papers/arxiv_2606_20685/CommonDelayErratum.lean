/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Cattani, "A Delayed Generalized
   Lotka--Volterra Model for Threshold Instability and Structural Recognition",
   arXiv:2606.20685, https://arxiv.org/abs/2606.20685. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20685.CriticalLyapunov
public import PaperLib.Analysis.ODE.ConstantDelay

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Disproof of the Forward Common-Delay Spectral Criterion (`thm:common-delay-spectral`)

Formal disproof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the literal forward implication (`→`) and `iff` equivalence in `\label{thm:common-delay-spectral}`
(`4_delayed.tex:1673-1704`).

For the scalar delayed logistic system $\dot{x}(\tau) = x(\tau)(1 - x(\tau - \pi / 2))$
($n = 1$, $r = (1)$, $A = (-1)$, $\delta = \pi / 2$, interior equilibrium $x^\ast = (1)$):

1. Combining `critLogODE_globalBound_and_tendsto_zero` with `ODE.isGlobalConstantDelaySol_logistic`
   and `eqOn_of_isLocalDelayedLVSol` yields
   `scalarCriticalLogistic_isEquilibriumAsymptoticallyStable`
   (`IsEquilibriumAsymptoticallyStable`).
2. Simultaneously, the principal Lambert $W$ branch satisfies
   $W_0(-\pi / 2) = i\pi / 2$ (`lambertWStrip 0 (-1 * critDelay) (I * critDelay)`), whose
   characteristic root $\lambda = i$ has $\mathrm{Re}(w / \delta) = 0 \not< 0$, refuting both the
   literal `→` and `↔` statements of `\label{thm:common-delay-spectral}`.

## Main declarations

* `Papers.arxiv_2606_20685.scalarCriticalLogistic_isInteriorEquilibrium`,
  `Papers.arxiv_2606_20685.scalarCriticalLogistic_isDiagonallyDissipative`,
  `Papers.arxiv_2606_20685.scalarCriticalLogistic_isEquilibriumAsymptoticallyStable`,
  `Papers.arxiv_2606_20685.not_common_delay_spectral_forward`,
  `Papers.arxiv_2606_20685.not_thm_common_delay_spectral`,
  `Papers.arxiv_2606_20685.not_thm_common_delay_spectral_iff`.

## Source correspondence

* Refutes the literal forward implication in `\label{thm:common-delay-spectral}`
  (`4_delayed.tex:1673-1704`), while `CommonDelay.lean` provides the
  sharp `spectralBound < 0` equivalence, nonlinear stability sufficiency, and RHP instability
  counterparts.

## Formalization notes

* See `Papers/arxiv_2606_20685/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2606_20685

open Complex Filter MeasureTheory Metric Set Topology
open scoped Matrix

/-! ### 1. DGLV Logistic Bridge and Critical Asymptotic Stability -/

section CriticalLogisticStability

/-- The scalar critical delayed logistic parameters satisfy `IsInteriorEquilibrium`. -/
theorem scalarCriticalLogistic_isInteriorEquilibrium :
    IsInteriorEquilibrium critR critA critXStar := by
  rw [isInteriorEquilibrium_iff, isDelayedLVEquilibrium_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ by simp [critXStar_apply]⟩
  simp [critR_apply, critA_apply, critXStar_apply]

/-- The scalar critical delayed logistic parameters also satisfy `IsDiagonallyDissipative`
with `b = m = (1)`. -/
theorem scalarCriticalLogistic_isDiagonallyDissipative :
    IsDiagonallyDissipative critR critA critDelayMat critR critR := by
  rw [isDiagonallyDissipative_iff]
  refine ⟨fun _ ↦ ⟨by rw [critR_apply]; norm_num, by rw [critR_apply]; norm_num⟩, fun ϕ _ i ↦ ?_⟩
  rw [Fin.eq_zero i]
  simp only [critR_apply, critA_apply, critDelayMat_apply, Fin.sum_univ_one]
  linarith

private lemma scalarCriticalLogistic_glob_of_history (φ : HistorySpace critDelayMat) :
    let h_init : ℝ → ℝ := fun s ↦ extendHistory isInteractionDelay_critDelayMat φ s 0
    let u : ℝ → ℝ := ODE.constantDelaySol critDelay (fun _ a b ↦ a * (1 - b)) h_init
    ODE.IsGlobalConstantDelaySol critDelay (fun _ a b ↦ a * (1 - b)) h_init u ∧
    IsGlobalDelayedLVSol critR critA critDelayMat
      isInteractionDelay_critDelayMat φ (fun t _ ↦ u t) := by
  intro h_init u
  have hh_cont : ContinuousOn h_init (Icc (-critDelay) 0) :=
    ((continuous_apply 0).comp
      (continuous_extendHistory isInteractionDelay_critDelayMat φ)).continuousOn
  have hu_sol : ODE.IsGlobalConstantDelaySol critDelay (fun _ a b ↦ a * (1 - b)) h_init u :=
    ODE.isGlobalConstantDelaySol_logistic critDelay_pos hh_cont
  have hu_ret : ODE.IsGlobalRetardedSol critDelay (fun ϕ ↦ ϕ 0 * (1 - ϕ (-critDelay))) h_init u :=
    ODE.isGlobalRetardedSol_of_isGlobalConstantDelaySol critDelay_pos.le (by fun_prop) hu_sol
  refine ⟨hu_sol, ?_⟩
  rw [isGlobalDelayedLVSol_def, ODE.isGlobalRetardedSol_iff]
  refine ⟨fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · rw [maxDelay_critDelayMat] at ht
    ext i
    rw [Fin.eq_zero i]
    exact hu_sol.eqOn ht
  · rw [maxDelay_critDelayMat]
    exact continuousOn_pi.mpr fun _ ↦ hu_sol.continuousOn
  · rw [hasDerivWithinAt_pi]
    intro i
    rw [Fin.eq_zero i]
    have hL : (fun ϕ : ℝ → ℝ ↦ ϕ 0 * (1 - ϕ (-critDelay))) (ODE.historySegment u t) =
        delayedLVField critR critA critDelayMat
          (ODE.historySegment (fun s (_ : Fin 1) ↦ u s) t) 0 := by
      simp only [ODE.historySegment_apply, add_zero, ← sub_eq_add_neg, delayedLVField_apply,
        critR_apply, critA_apply, critDelayMat_apply, Fin.sum_univ_one]
      ring
    simpa only [hL] using hu_ret.hasDerivWithinAt t ht

private lemma norm_critZ_le_of_abs_le {v : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ s ∈ Icc (-critDelay) 0, |v s| ≤ M) : ‖critZ v 0‖ ≤ 3 * M := by
  rw [critZ_def, zero_sub]
  have h0_mem : (0 : ℝ) ∈ Icc (-critDelay) 0 := ⟨neg_nonpos.mpr critDelay_pos.le, le_rfl⟩
  have h1 : ‖Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) * (v 0 : ℂ)‖ ≤ M := by
    simpa [Real.norm_eq_abs] using hv 0 h0_mem
  have hint_bd : ‖∫ s in (-critDelay)..(0 : ℝ),
      Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)‖ ≤ M * critDelay := by
    have h0 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -critDelay) (b := (0 : ℝ))
      (f := fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)) (C := M)
      fun s hs ↦ by
        rw [uIoc_of_le (neg_nonpos.mpr critDelay_pos.le)] at hs
        rw [norm_mul, Complex.norm_exp, show (-Complex.I * (s : ℂ)).re = 0 by simp,
          Real.exp_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact hv s ⟨hs.1.le, hs.2⟩
    rwa [show |(0 : ℝ) - (-critDelay)| = critDelay by
      rw [sub_neg_eq_add, zero_add, abs_of_pos critDelay_pos]] at h0
  have h2 : ‖Complex.I * ∫ s in (-critDelay)..(0 : ℝ),
      Complex.exp (-Complex.I * (s : ℂ)) * (v s : ℂ)‖ ≤ 2 * M := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hdel_le : critDelay ≤ 2 := by rw [critDelay_def]; linarith [Real.pi_lt_four]
    exact hint_bd.trans ((mul_le_mul_of_nonneg_left hdel_le hM).trans_eq (mul_comm M 2))
  exact (norm_add_le _ _).trans (by linarith)

private lemma abs_log_le_two_mul_abs_sub_one {y : ℝ} (hy_lo : 1 / 2 ≤ y) (_hy_hi : y ≤ 3 / 2) :
    |Real.log y| ≤ 2 * |y - 1| := by
  have hy_pos : 0 < y := by linarith
  rcases le_total y 1 with hy1 | hy1
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hy_pos)
    rw [Real.log_inv] at hinv
    have hinv_eq : y⁻¹ - 1 = (1 - y) / y := by field_simp [hy_pos.ne']
    have hdiv : (1 - y) / y ≤ 2 * (1 - y) := by
      rw [div_le_iff₀ hy_pos]
      nlinarith [sub_nonneg.mpr hy1]
    rw [abs_of_nonpos (Real.log_nonpos hy_pos.le hy1), abs_of_nonpos (sub_nonpos.mpr hy1)]
    linarith
  · have hup : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    rw [abs_of_nonneg (Real.log_nonneg hy1), abs_of_nonneg (sub_nonneg.mpr hy1)]
    linarith

private lemma scalarCriticalLogistic_trajectory_control {ε_v : ℝ} (hεv : 0 < ε_v) :
    ∃ η > (0 : ℝ), ∀ φ : HistorySpace critDelayMat,
      ‖φ - ContinuousMap.const _ critXStar‖ < η →
      ∃ x_glob : ℝ → Fin 1 → ℝ,
        IsGlobalDelayedLVSol critR critA critDelayMat isInteractionDelay_critDelayMat φ x_glob ∧
        (∀ t ≥ (0 : ℝ), |x_glob t 0 - 1| ≤ ε_v) ∧
        Tendsto x_glob atTop (𝓝 critXStar) := by
  let K_init : ℝ := Real.sqrt (36 + 400 * critKappa)
  have hK_pos : 0 < K_init := Real.sqrt_pos.mpr (by have := one_le_critKappa; positivity)
  have hC_pos := critGlobalAmpC_pos
  let η : ℝ := min (1 / 84)
    (min (critStepEps / (2 * K_init)) ((min 1 (ε_v / 2)) / (2 * critGlobalAmpC * K_init)))
  have hη_pos : 0 < η := lt_min (by norm_num)
    (lt_min (div_pos critStepEps_pos (by positivity))
      (div_pos (lt_min zero_lt_one (half_pos hεv)) (by positivity)))
  refine ⟨η, hη_pos, fun φ hφ ↦ ?_⟩
  let φ₀ : HistorySpace critDelayMat := ContinuousMap.const _ critXStar
  have hφ_84 : ‖φ - φ₀‖ < 1 / 84 := hφ.trans_le (min_le_left _ _)
  have hφ_sub_le : ∀ s : Icc (-maxDelay critDelayMat) 0, |φ s 0 - 1| ≤ ‖φ - φ₀‖ := fun s ↦ by
    have h1 : |φ s 0 - 1| = ‖(φ - φ₀) s 0‖ := by simp [φ₀, critXStar_apply, Real.norm_eq_abs]
    rw [h1]
    exact (norm_le_pi_norm ((φ - φ₀) s) 0).trans ((φ - φ₀).norm_coe_le_norm s)
  have hφ_posHistory : φ ∈ PosHistory critDelayMat := by
    rw [mem_posHistory_iff]
    intro s i
    rw [Fin.eq_zero i]
    linarith [abs_le.mp ((hφ_sub_le s).trans hφ_84.le)]
  obtain ⟨hu_sol, hx_glob⟩ := scalarCriticalLogistic_glob_of_history φ
  let h_init : ℝ → ℝ := fun s ↦ extendHistory isInteractionDelay_critDelayMat φ s 0
  let u : ℝ → ℝ := ODE.constantDelaySol critDelay (fun _ a b ↦ a * (1 - b)) h_init
  change ODE.IsGlobalConstantDelaySol critDelay (fun _ a b ↦ a * (1 - b)) h_init u at hu_sol
  change IsGlobalDelayedLVSol critR critA critDelayMat isInteractionDelay_critDelayMat φ
    (fun t _ ↦ u t) at hx_glob
  have hu_pos : ∀ t ≥ -critDelay, 0 < u t := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · have hmem : t ∈ Icc (-critDelay) 0 := ⟨ht, ht0⟩
      rw [hu_sol.eqOn hmem]
      have hmem' : t ∈ Icc (-maxDelay critDelayMat) 0 := by rwa [maxDelay_critDelayMat]
      simpa [h_init, extendHistory_of_mem isInteractionDelay_critDelayMat φ hmem'] using
        hφ_posHistory ⟨t, hmem'⟩ 0
    · exact pos_of_isGlobalDelayedLVSol_posHistory hφ_posHistory hx_glob t (not_le.mp ht0).le 0
  let v : ℝ → ℝ := fun t ↦ Real.log (u t)
  have hv_cont : ContinuousOn v (Ici (-critDelay)) :=
    hu_sol.continuousOn.log fun t ht ↦ (hu_pos t ht).ne'
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt v (-v (t - critDelay) + critNonlin (v (t - critDelay))) (Ici 0) t := by
    intro t ht
    have hdx := (hasDerivWithinAt_pi.mp (hx_glob.hasDerivWithinAt t ht)) 0
    have hu_t_pos : 0 < u t := hu_pos t (by linarith [mem_Ici.mp ht, critDelay_pos])
    have hu_del_pos : 0 < u (t - critDelay) := hu_pos (t - critDelay) (by linarith [mem_Ici.mp ht])
    have hlog := hdx.log hu_t_pos.ne'
    have hrew : delayedLVField critR critA critDelayMat
        (ODE.historySegment (fun s (_ : Fin 1) ↦ u s) t) 0 / u t =
        -v (t - critDelay) + critNonlin (v (t - critDelay)) := by
      simp only [delayedLVField_apply, ODE.historySegment_apply, add_zero, ← sub_eq_add_neg,
        critR_apply, critA_apply, critDelayMat_apply, Fin.sum_univ_one]
      rw [mul_div_cancel_left₀ _ hu_t_pos.ne', critNonlin_def]
      dsimp [v]
      rw [Real.exp_log hu_del_pos]
      ring
    exact hlog.congr_deriv hrew
  let η_φ : ℝ := ‖φ - φ₀‖
  have hηφ_nn : 0 ≤ η_φ := norm_nonneg _
  have hηφ_lt : η_φ < η := hφ
  have hv_init_bd : ∀ s ∈ Icc (-critDelay) 0, |v s| ≤ 2 * η_φ := fun s hs ↦ by
    have hmem' : s ∈ Icc (-maxDelay critDelayMat) 0 := by rwa [maxDelay_critDelayMat]
    have hus : u s = φ ⟨s, hmem'⟩ 0 := by
      rw [hu_sol.eqOn hs]
      exact congrFun (extendHistory_of_mem isInteractionDelay_critDelayMat φ hmem') 0
    have hdiff : |u s - 1| ≤ η_φ := by rw [hus]; exact hφ_sub_le ⟨s, hmem'⟩
    have h12 : 1 / 2 ≤ u s := by linarith [abs_le.mp (hdiff.trans hφ_84.le)]
    have h32 : u s ≤ 3 / 2 := by linarith [abs_le.mp (hdiff.trans hφ_84.le)]
    exact (abs_log_le_two_mul_abs_sub_one h12 h32).trans
      (mul_le_mul_of_nonneg_left hdiff zero_le_two)
  have hc₀_bd : ‖critAlpha * critZ v 0‖ ≤ 6 * η_φ := by
    rw [norm_mul]
    have hz := norm_critZ_le_of_abs_le (by linarith) hv_init_bd
    calc ‖critAlpha‖ * ‖critZ v 0‖ ≤ 1 * (3 * (2 * η_φ)) :=
          mul_le_mul norm_critAlpha_le hz (norm_nonneg _) zero_le_one
      _ = 6 * η_φ := by ring
  let D₀ : ℝ := 20 * η_φ
  have hD₀_nn : 0 ≤ D₀ := by dsimp [D₀]; linarith
  have hrem₀ : ∀ s ∈ Icc (-critDelay) 0, |critRemCurve v 0 s| ≤ D₀ := fun s hs ↦ by
    have happrox := abs_critApprox_le (critAlpha * critZ v 0) 0 s
    have h6_14 : 14 * ‖critAlpha * critZ v 0‖ ≤ 1 := by linarith [hηφ_lt.trans_le (min_le_left _ _)]
    have hsq_le : 14 * ‖critAlpha * critZ v 0‖ ^ 2 ≤ ‖critAlpha * critZ v 0‖ := by
      nlinarith [norm_nonneg (critAlpha * critZ v 0)]
    have htri : |critRemCurve v 0 s| ≤ |v s| + |critApprox (critAlpha * critZ v 0) 0 s| := by
      rw [critRemCurve_def, sub_eq_add_neg]; exact (abs_add_le _ _).trans (by rw [abs_neg])
    linarith [hv_init_bd s hs]
  have hL₀_poly : ‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2 ≤ (K_init * η_φ) ^ 2 := by
    have hK_sq : K_init ^ 2 = 36 + 400 * critKappa :=
      Real.sq_sqrt (by have := one_le_critKappa; positivity)
    have h1 : ‖critAlpha * critZ v 0‖ ^ 2 ≤ 36 * η_φ ^ 2 := by
      calc ‖critAlpha * critZ v 0‖ ^ 2 ≤ (6 * η_φ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc₀_bd 2
        _ = 36 * η_φ ^ 2 := by ring
    calc ‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2
        ≤ 36 * η_φ ^ 2 + critKappa * (20 * η_φ) ^ 2 := add_le_add h1 le_rfl
      _ = (36 + 400 * critKappa) * η_φ ^ 2 := by ring
      _ = (K_init * η_φ) ^ 2 := by rw [mul_pow, hK_sq]
  have hL₀_eps : K_init * η_φ ≤ critStepEps := by
    have hη_br2 : η ≤ critStepEps / (2 * K_init) := (min_le_right _ _).trans (min_le_left _ _)
    calc K_init * η_φ ≤ K_init * η := mul_le_mul_of_nonneg_left hηφ_lt.le hK_pos.le
      _ ≤ K_init * (critStepEps / (2 * K_init)) := mul_le_mul_of_nonneg_left hη_br2 hK_pos.le
      _ = critStepEps / 2 := by field_simp [hK_pos.ne']
      _ ≤ critStepEps := half_le_self critStepEps_pos.le
  have hL₀ : ‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2 ≤ critInitEnergyBound := by
    rw [critInitEnergyBound_def]
    exact hL₀_poly.trans (pow_le_pow_left₀ (by positivity) hL₀_eps 2)
  obtain ⟨hglob_bd, hv_tend⟩ := critLogODE_globalBound_and_tendsto_zero hv_cont hv_deriv hD₀_nn
    hrem₀ hL₀
  have hsqrt_lt : critGlobalAmpC * Real.sqrt (‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2) <
      min 1 (ε_v / 2) := by
    have hη_br3 : η ≤ (min 1 (ε_v / 2)) / (2 * critGlobalAmpC * K_init) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq_le : Real.sqrt (‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2) ≤ K_init * η_φ := by
      calc Real.sqrt (‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2)
          ≤ Real.sqrt ((K_init * η_φ) ^ 2) := Real.sqrt_le_sqrt hL₀_poly
        _ = K_init * η_φ := Real.sqrt_sq (by positivity)
    calc critGlobalAmpC * Real.sqrt (‖critAlpha * critZ v 0‖ ^ 2 + critKappa * D₀ ^ 2)
        ≤ critGlobalAmpC * (K_init * η_φ) := mul_le_mul_of_nonneg_left hsq_le hC_pos.le
      _ < critGlobalAmpC * (K_init * η) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hηφ_lt hK_pos) hC_pos
      _ ≤ critGlobalAmpC * (K_init * ((min 1 (ε_v / 2)) / (2 * critGlobalAmpC * K_init))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_br3 hK_pos.le) hC_pos.le
      _ = (min 1 (ε_v / 2)) / 2 := by field_simp [hC_pos.ne', hK_pos.ne']
      _ < min 1 (ε_v / 2) := half_lt_self (lt_min zero_lt_one (half_pos hεv))
  refine ⟨fun t _ ↦ u t, hx_glob, fun t ht ↦ ?_, ?_⟩
  · have hvt_lt : |v t| < min 1 (ε_v / 2) := (hglob_bd t ht).trans_lt hsqrt_lt
    have hv1 : |v t| ≤ 1 := hvt_lt.le.trans (min_le_left _ _)
    have hu_exp : u t = Real.exp (v t) :=
      (Real.exp_log (hu_pos t (by linarith [critDelay_pos]))).symm
    dsimp only
    rw [hu_exp]
    exact (Real.abs_exp_sub_one_le hv1).trans (by linarith [hvt_lt.trans_le (min_le_right _ _)])
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    rw [Fin.eq_zero i]
    have hev : (fun t : ℝ ↦ u t) =ᶠ[atTop] fun t : ℝ ↦ Real.exp (v t) := by
      refine eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_
      exact (Real.exp_log (hu_pos t (by linarith [critDelay_pos]))).symm
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (v t)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hv_tend
    rw [Real.exp_zero] at hexp_lim
    rw [critXStar_apply]; exact hexp_lim.congr' hev.symm

/-- **Critical delayed logistic stability**: for $n = 1$, $r = (1)$, $A = (-1)$, and the critical
Hopf delay $\delta = \pi / 2$ (where $\lambda = \pm i$ are purely imaginary characteristic roots),
the interior equilibrium $x^\ast = (1)$ is locally asymptotically stable
(`IsEquilibriumAsymptoticallyStable`). -/
theorem scalarCriticalLogistic_isEquilibriumAsymptoticallyStable :
    IsEquilibriumAsymptoticallyStable critR critA critDelayMat
      isInteractionDelay_critDelayMat critXStar := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨η, hη, hctrl⟩ := scalarCriticalLogistic_trajectory_control (half_pos hε)
    refine ⟨η, hη, fun φ hφ ↦ ?_⟩
    obtain ⟨x_glob, hx_glob, hx_bd, _⟩ := hctrl φ hφ
    refine ⟨⟨x_glob, hx_glob⟩, fun Tmax x_loc hx_loc τ hτ ↦ ?_⟩
    have heq : EqOn x_loc x_glob (Ico (-maxDelay critDelayMat) Tmax) :=
      eqOn_of_isLocalDelayedLVSol isInteractionDelay_critDelayMat hx_loc
        (hx_glob.isLocalDelayedLVSol hx_loc.1)
    have hmem : τ ∈ Ico (-maxDelay critDelayMat) Tmax :=
      ⟨(neg_nonpos.mpr (maxDelay_nonneg isInteractionDelay_critDelayMat)).trans hτ.1, hτ.2⟩
    rw [heq hmem]
    refine (pi_norm_lt_iff hε).mpr fun i ↦ ?_
    rw [Fin.eq_zero i, Real.norm_eq_abs, Pi.sub_apply, critXStar_apply]
    exact (hx_bd τ hτ.1).trans_lt (half_lt_self hε)
  · obtain ⟨η₀, hη₀, hctrl⟩ := scalarCriticalLogistic_trajectory_control (zero_lt_one' ℝ)
    refine ⟨η₀, hη₀, fun φ hφ x hx ↦ ?_⟩
    obtain ⟨x_glob, hx_glob, _, hx_tend⟩ := hctrl φ hφ
    have hEq : ∀ t ≥ -maxDelay critDelayMat, x t = x_glob t := fun t ht ↦ by
      let T : ℝ := max (t + 1) 1
      have hT : 0 < T := by positivity
      exact eqOn_of_isLocalDelayedLVSol isInteractionDelay_critDelayMat
        (hx.isLocalDelayedLVSol hT) (hx_glob.isLocalDelayedLVSol hT)
        ⟨ht, (lt_add_one t).trans_le (le_max_left _ _)⟩
    have hev : x =ᶠ[atTop] x_glob :=
      eventually_ge_atTop (-maxDelay critDelayMat) |>.mono hEq
    exact hx_tend.congr' hev.symm

end CriticalLogisticStability

/-! ### 2. Public Erratum Disproof Theorems (`thm:common-delay-spectral`) -/

section CommonDelayErratumDisproofs

/-- Explicit scalar counterexample refuting the forward implication of
`\label{thm:common-delay-spectral}`: at $n = 1$, $r = (1)$, $A = (-1)$, $\delta_0 = \pi / 2$,
$x^\ast = (1)$, the interior equilibrium is locally asymptotically stable
(`IsEquilibriumAsymptoticallyStable`), yet $w = i\pi / 2 \in \mathrm{lambertWStrip}\ 0\ (-1 \cdot
\delta_0)$ has $\mathrm{Re}(w / \delta_0) = 0 \not< 0$. -/
theorem not_common_delay_spectral_forward :
    ∃ (r : Fin 1 → ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
      (xStar : Fin 1 → ℝ),
      IsInteriorEquilibrium r A xStar ∧
      IsEquilibriumAsymptoticallyStable r A (commonDelay (Fin 1) δ₀)
        (isInteractionDelay_commonDelay hδ₀.le) xStar ∧
      ∃ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 ∧
        ∃ m : ℤ, ∃ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w ∧ ¬ ((w / (δ₀ : ℂ)).re < 0) := by
  refine ⟨critR, critA, critDelay, critDelay_pos, critXStar,
    scalarCriticalLogistic_isInteriorEquilibrium,
    scalarCriticalLogistic_isEquilibriumAsymptoticallyStable, -1, ?_, 0,
    Complex.I * (critDelay : ℂ), ?_, ?_⟩
  · have hB : Matrix.diagonal critXStar * critA = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j; simp [critXStar_apply, critA_apply]
    rw [hB, Matrix.charpoly_diagonal]
    simp
  · rw [lambertWStrip_zero_iff]
    refine ⟨?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · calc (Complex.I * (critDelay : ℂ)) * Complex.exp (Complex.I * (critDelay : ℂ))
          = (Complex.I * (critDelay : ℂ)) * Complex.I := by rw [exp_I_mul_critDelay]
        _ = (Complex.I * Complex.I) * (critDelay : ℂ) := by ring
        _ = -1 * (critDelay : ℂ) := by rw [Complex.I_mul_I]
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      exact critDelay_pos
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, one_mul, zero_add]
      rw [critDelay_def]
      linarith [Real.pi_pos]
    · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, critDelay_def,
        Real.cos_pi_div_two]
      norm_num
  · rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr critDelay_pos.ne'), Complex.I_re]
    norm_num

/-- Direct negation of the universal forward implication in `\label{thm:common-delay-spectral}` for
delayed generalized Lotka–Volterra systems. -/
theorem not_thm_common_delay_spectral :
    ¬ (∀ (n : ℕ) (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
        (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (xStar : Fin n → ℝ),
        IsInteriorEquilibrium r A xStar →
        IsEquilibriumAsymptoticallyStable r A (commonDelay (Fin n) δ₀)
          (isInteractionDelay_commonDelay hδ₀.le) xStar →
        ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
          ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w →
            (w / (δ₀ : ℂ)).re < 0) := by
  intro h
  obtain ⟨r, A, δ₀, hδ₀, xStar, hx, hstab, ρ, hρ, m, w, hw, hnot⟩ :=
    not_common_delay_spectral_forward
  exact hnot (h 1 r A δ₀ hδ₀ xStar hx hstab ρ hρ m w hw)

/-- Direct negation of the universal `if and only if` statement of
`\label{thm:common-delay-spectral}` for delayed generalized Lotka–Volterra systems. -/
theorem not_thm_common_delay_spectral_iff :
    ¬ (∀ (n : ℕ) (r : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
        (δ₀ : ℝ) (hδ₀ : 0 < δ₀) (xStar : Fin n → ℝ),
        IsInteriorEquilibrium r A xStar →
        (IsEquilibriumAsymptoticallyStable r A (commonDelay (Fin n) δ₀)
          (isInteractionDelay_commonDelay hδ₀.le) xStar ↔
        ∀ ρ : ℂ, Polynomial.aeval ρ (Matrix.diagonal xStar * A).charpoly = 0 →
          ∀ m : ℤ, ∀ w : ℂ, lambertWStrip m (ρ * (δ₀ : ℂ)) w →
            (w / (δ₀ : ℂ)).re < 0)) := by
  intro h
  exact not_thm_common_delay_spectral fun n r A δ₀ hδ₀ xStar hx hstab ↦
    (h n r A δ₀ hδ₀ xStar hx).mp hstab

end CommonDelayErratumDisproofs

end Papers.arxiv_2606_20685
