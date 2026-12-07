module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.Hessian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.List.Intervals
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Generating Function `G_p`, Hypergeometric Parameters, and Logarithmic Remainder

Formalizes Subsections `\ref{subsec:gram-to-gf}`--`\ref{subsec:branch-point}`
(`sections/regime-ii.tex`), Appendix `\ref{app:hyp-2}` (`appendices/app-hyp-gp.tex`), and the
$C^2$ remainder estimate of Appendix `\ref{app:B1}` (`appendices/app-log-coefficient.tex`) for
`arXiv:2603.23424v2`.
-/

@[expose] public section

open Asymptotics Filter Topology
open scoped PowerSeries ENNReal NNReal BigOperators

namespace Papers.arxiv_2603_23424

section GeneratingSeriesAndRadius
/-- Squared Raney generating function $\mathcal G_p(u) := \sum_{m=0}^{\infty} R_{s,p}(m)^2 u^m$
(`\label{def:Gp}`, `\eqref{eq:Gp-def}`). -/
noncomputable def gpPowerSeries (s p : ℕ) (u : ℂ) : ℂ :=
  ∑' m : ℕ, ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m
theorem gpPowerSeries_def (s p : ℕ) (u : ℂ) : gpPowerSeries s p u =
    ∑' m : ℕ, ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m := rfl
@[simp] theorem gpPowerSeries_zero (s p : ℕ) : gpPowerSeries s p 0 = 1 := by
  rw [gpPowerSeries_def, tsum_eq_single 0 fun m hm ↦ by simp [hm]]; simp [raneyCoeff_zero_right]

/-- Formal power series in `ℂ⟦X⟧` corresponding to `gpPowerSeries s p`. -/
noncomputable def gpSeries (s p : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun m : ℕ ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2
@[simp] theorem coeff_gpSeries (s p m : ℕ) :
    PowerSeries.coeff m (gpSeries s p) = ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 :=
  PowerSeries.coeff_mk _ _

/-- Formal multilinear series in `FormalMultilinearSeries ℂ ℂ ℂ` for `gpPowerSeries`. -/
noncomputable def gpFormalSeries (s p : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2
/-- `gpPowerSeries s p` equals `(gpFormalSeries s p).sum`. -/
theorem gpPowerSeries_eq_sum (s p : ℕ) (u : ℂ) : gpPowerSeries s p u = (gpFormalSeries s p).sum u :=
  tsum_congr fun m ↦ by rw [gpFormalSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, mul_comm]

/-- `gpPowerSeries s p` equals `(gpSeries s p).evalAt`. -/
theorem gpPowerSeries_eq_evalAt (s p : ℕ) (u : ℂ) :
    gpPowerSeries s p u = (gpSeries s p).evalAt u := by
  rw [gpPowerSeries_eq_sum, gpFormalSeries, PowerSeries.evalAt_eq_ofScalarsSum,
    FormalMultilinearSeries.ofScalarsSum]; congr 1; ext m; simp [gpSeries]

/-- Asymptotic constant $C_{s,p} := \frac{p^2}{2\pi}\frac{s^{2p-1}}{(s-1)^{2p+1}}$. -/
noncomputable def gpAsympConst (s p : ℕ) : ℝ :=
  (p : ℝ) ^ 2 / (2 * Real.pi) * (s : ℝ) ^ (2 * p - 1) / (((s : ℝ) - 1) ^ (2 * p + 1))
theorem gpAsympConst_def (s p : ℕ) : gpAsympConst s p =
    (p : ℝ) ^ 2 / (2 * Real.pi) * (s : ℝ) ^ (2 * p - 1) / (((s : ℝ) - 1) ^ (2 * p + 1)) := rfl

/-- Positivity of `gpAsympConst s p` for `2 ≤ s` and `1 ≤ p`. -/
theorem gpAsympConst_pos {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) : 0 < gpAsympConst s p := by
  have : (0 : ℝ) < (s : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hs)
  have : (0 : ℝ) < p := Nat.cast_pos.mpr hp; rw [gpAsympConst_def]; positivity

/-- Identity `raneyAmp s p ^ 2 = gpAsympConst s p` for `2 ≤ s`. -/
theorem raneyAmp_sq_eq {s p : ℕ} (hs : 2 ≤ s) : raneyAmp s p ^ 2 = gpAsympConst s p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [raneyAmp_def, gpAsympConst_def]
  · have hs1 : (0 : ℝ) < (s : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hs)
    rw [raneyAmp_def, MVal_def, gpAsympConst_def]
    simp only [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * s * (s - 1)),
      ← pow_mul, mul_comm p 2, pow_succ ((s : ℝ) - 1) (2 * p), show (s : ℝ) ^ (2 * p) =
        s * (s : ℝ) ^ (2 * p - 1) from by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    field_simp [Real.pi_ne_zero, Nat.cast_ne_zero.mpr (by omega : s ≠ 0), hs1.ne']

/-- Relative $O(1/m)$ error bound for $R_{s,p}(m)^2 / (C_{s,p} \zeta_c^{-2m} m^{-3}) - 1$. -/
theorem raneyCoeff_sq_isAsymptotic_const {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (fun m : ℕ ↦ (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 / (gpAsympConst s p * (zetaC s)⁻¹ ^ (2 * m) *
      (m : ℝ) ^ (-3 : ℤ)) - 1) =O[atTop] fun m : ℕ ↦ ((m : ℝ))⁻¹ := by
  simpa only [← raneyAmp_sq_eq hs] using raneyCoeff_sq_isAsymptotic hs hp

/-- **Squared Raney asymptotic (`\label{prop:Gp-radius}`, `\eqref{eq:Rsquared-asymp}`):**
$R_{s,p}(m)^2 \sim C_{s,p} m^{-3} \zeta_c^{-2m}$ as $m \to \infty$. -/
theorem raneyCoeff_sq_isEquivalent {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (fun m : ℕ ↦ (raneyCoeff s (p : ℤ) m : ℝ) ^ 2) ~[atTop]
      fun m : ℕ ↦ gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ) * (zetaC s)⁻¹ ^ (2 * m) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · exact (by simpa using ((raneyCoeff_sq_isAsymptotic_const hs hp).trans_tendsto
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const 1 : Tendsto (fun m ↦
        (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 / (gpAsympConst s p * (zetaC s)⁻¹ ^ (2 * m) *
          (m : ℝ) ^ (-3 : ℤ))) atTop (𝓝 1)).congr' (by filter_upwards with m; simp [mul_right_comm])
  · filter_upwards [eventually_ge_atTop 1] with m hm; have : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have := (gpAsympConst_pos hs hp).ne'; have := inv_ne_zero (zetaC_ne_zero hs); positivity

private lemma rpow_neg_three_halves_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(3 : ℝ) / 2)) ^ 2 = x ^ (-3 : ℤ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]; norm_num [Real.rpow_intCast]

/-- Absolute summability of `gpPowerSeries s p u` on `‖u‖ ≤ zetaC s ^ 2`. -/
theorem summable_norm_gpPowerSeries_of_norm_le {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ ≤ zetaC s ^ 2) :
    Summable fun m : ℕ ↦ ‖((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m‖ := by
  obtain ⟨C, _, hbd, _⟩ := raneyCoeff_uniform_bound hs; rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ((summable_nat_add_iff 1).mpr
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).mul_left ((C * p * MVal s ^ p)^2)))
  let m' := m + 1; have hm' : (0 : ℝ) < m' := Nat.cast_pos.mpr (Nat.succ_pos m)
  rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine (mul_le_mul (pow_le_pow_left₀ (by exact_mod_cast raneyCoeff_natCast_nonneg s p m')
    (hbd p m' hp (Nat.succ_pos m)) 2) (pow_le_pow_left₀ (norm_nonneg u) hu m')
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_pow, rpow_neg_three_halves_sq hm', zpow_neg, zpow_ofNat]
  linear_combination (C * p * MVal s ^ p) ^ 2 / (m' : ℝ) ^ 3 * (by rw [← pow_mul, ← pow_mul,
    mul_comm m' 2, ← mul_pow, inv_mul_cancel₀ (zetaC_ne_zero hs), one_pow] :
    ((zetaC s)⁻¹ ^ m') ^ 2 * (zetaC s ^ 2) ^ m' = 1)

/-- Summability of `gpPowerSeries s p u` for `‖u‖ ≤ zetaC s ^ 2`. -/
theorem summable_gpPowerSeries_of_norm_le {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ ≤ zetaC s ^ 2) : Summable fun m ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m :=
  (summable_norm_gpPowerSeries_of_norm_le hs hp hu).of_norm

/-- Summability of `gpPowerSeries s p u` on `‖u‖ < zetaC s ^ 2`. -/
theorem summable_gpPowerSeries_of_norm_lt {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ < zetaC s ^ 2) : Summable fun m ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m :=
  summable_gpPowerSeries_of_norm_le hs hp hu.le

/-- Divergence of `gpPowerSeries s p u` when `zetaC s ^ 2 < ‖u‖`. -/
theorem not_summable_gpPowerSeries_of_lt_norm {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : zetaC s ^ 2 < ‖u‖) :
    ¬ Summable fun m : ℕ ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m := by
  intro hsum; have hu_pos : 0 < ‖u‖ := (pow_pos (zetaC_pos hs) 2).trans hu
  have hf1 : Tendsto (fun m : ℕ ↦ (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * ‖u‖ ^ m) atTop (𝓝 0) := by
    simpa [sq_abs] using hsum.tendsto_atTop_zero.norm
  have hf2 := tendsto_pow_const_mul_const_pow_of_lt_one 3
    (div_pos (pow_pos (zetaC_pos hs) 2) hu_pos).le ((div_lt_one hu_pos).mpr hu)
  have h1 := ((raneyCoeff_sq_isAsymptotic_const hs hp).trans_tendsto
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).add_const 1
  simp only [sub_add_cancel, zero_add] at h1
  refine one_ne_zero (tendsto_nhds_unique (h1.congr' ?_)
    (by simpa using (hf1.mul hf2).const_mul (gpAsympConst s p)⁻¹))
  filter_upwards [eventually_ge_atTop 1] with m hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_pow, ← pow_mul (zetaC s) 2 m, inv_pow, zpow_neg, zpow_ofNat]
  field_simp [(gpAsympConst_pos hs hp).ne', zetaC_ne_zero hs, hu_pos.ne', hm_pos.ne']

/-- Sharp summability (`\label{prop:Gp-radius}`): converges iff `‖u‖ ≤ zetaC s ^ 2`. -/
theorem summable_gpPowerSeries_iff {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (u : ℂ) :
    Summable (fun m ↦ ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m) ↔ ‖u‖ ≤ zetaC s ^ 2 :=
  ⟨fun h ↦ not_lt.mp fun hlt ↦ not_summable_gpPowerSeries_of_lt_norm hs hp hlt h,
    summable_gpPowerSeries_of_norm_le hs hp⟩

private lemma le_radius_ofScalars_of_summable {c : ℕ → ℂ} {r : ℝ≥0}
    (hc : Summable fun m : ℕ ↦ ‖c m * (r : ℂ) ^ m‖) :
    (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hc.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  refine FormalMultilinearSeries.le_radius_of_bound _
    (1 + ∑ k ∈ Finset.range N, ‖c k * (r : ℂ) ^ k‖) fun m ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, show ‖c m‖ * (r : ℝ) ^ m = ‖c m * (r : ℂ) ^ m‖ by
    simp [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]]
  by_cases hm : m < N
  · linarith [Finset.single_le_sum (f := fun k ↦ ‖c k * (r : ℂ) ^ k‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr hm)]
  · linarith [(hN m (not_lt.mp hm)).le,
      Finset.sum_nonneg (s := Finset.range N) fun k _ ↦ norm_nonneg (c k * (r : ℂ) ^ k)]

/-- Exact radius of convergence of `gpFormalSeries s p` (`\label{prop:Gp-radius}`). -/
theorem radius_gpFormalSeries_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpFormalSeries s p).radius = ENNReal.ofReal (zetaC s ^ 2) := by
  let r₀ : ℝ≥0 := ⟨zetaC s ^ 2, sq_nonneg _⟩
  refine le_antisymm ?_ (by rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _), gpFormalSeries]; exact
    le_radius_ofScalars_of_summable (r := r₀) (summable_norm_gpPowerSeries_of_norm_le hs hp (by
      rw [Complex.norm_real, Real.norm_of_nonneg r₀.coe_nonneg]; exact le_rfl)))
  by_contra hlt; push Not at hlt; obtain ⟨r, hr_gt, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    hlt; have hr_gt' : r₀ < r := ENNReal.coe_lt_coe.mp (by
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)] at hr_gt; exact hr_gt)
  exact not_summable_gpPowerSeries_of_lt_norm hs hp (u := ((r : ℝ) : ℂ))
    (by rw [Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]; exact NNReal.coe_lt_coe.2 hr_gt')
    (((gpFormalSeries s p).summable (x := ((r : ℝ) : ℂ)) (by
      simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg r.coe_nonneg] using hr_lt)).congr fun m ↦ by
      simp [gpFormalSeries, mul_comm])

/-- Exact radius of convergence of `gpSeries s p` (`\label{prop:Gp-radius}`). -/
theorem radius_gpSeries_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (gpSeries s p).radius = ENNReal.ofReal (zetaC s ^ 2) := by
  rw [PowerSeries.radius_eq_radius_ofScalars ℂ (gpSeries s p), ← radius_gpFormalSeries_eq hs hp]
  exact congrArg FormalMultilinearSeries.radius (FormalMultilinearSeries.ext fun n ↦
    ContinuousMultilinearMap.ext fun v ↦ by simp [gpFormalSeries, gpSeries])

/-- `gpPowerSeries s p` has power series `gpFormalSeries s p` on `Metric.ball 0 (zetaC s ^ 2)`. -/
theorem hasFPowerSeriesOnBall_gpPowerSeries {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    HasFPowerSeriesOnBall (gpPowerSeries s p) (gpFormalSeries s p) 0
      (ENNReal.ofReal (zetaC s ^ 2)) := by
  have hrad := radius_gpFormalSeries_eq hs hp
  exact (funext (gpPowerSeries_eq_sum s p)) ▸ hrad ▸ (gpFormalSeries s p).hasFPowerSeriesOnBall
    (by rw [hrad, ENNReal.ofReal_pos]; exact pow_pos (zetaC_pos hs) 2)

/-- Analyticity of `gpPowerSeries s p` on `Metric.ball 0 (zetaC s ^ 2)`. -/
theorem analyticOnNhd_gpPowerSeries {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) := by
  simpa only [Metric.eball_ofReal] using (hasFPowerSeriesOnBall_gpPowerSeries hs hp).analyticOnNhd
end GeneratingSeriesAndRadius

section EulerOperatorIdentity
/-- First-order Euler differential operator `(p + s * u * d/du) f`. -/
noncomputable def eulerOp (s p : ℕ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  (p : ℂ) * f u + (s : ℂ) * u * deriv f u
theorem eulerOp_def (s p : ℕ) (f : ℂ → ℂ) (u : ℂ) :
    eulerOp s p f u = (p : ℂ) * f u + (s : ℂ) * u * deriv f u := rfl

private lemma hasFPowerSeriesOnBall_deriv_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) :
    HasFPowerSeriesOnBall (deriv f)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((k + 1 : ℕ) : ℂ) * c (k + 1)) 0 r := by
  let ev : (ℂ →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ 1
  simpa only [show ev ∘ fderiv ℂ f = deriv f from rfl, show
    ev.compFormalMultilinearSeries (FormalMultilinearSeries.ofScalars ℂ c).derivSeries =
      FormalMultilinearSeries.ofScalars ℂ fun k ↦ ((k + 1 : ℕ) : ℂ) * c (k + 1) from
    FormalMultilinearSeries.ext fun k ↦ ContinuousMultilinearMap.ext fun v ↦ by
      have h1 := (FormalMultilinearSeries.ofScalars ℂ c).derivSeries_apply_diag k (1 : ℂ)
      rw [FormalMultilinearSeries.ofScalars_apply_eq] at h1
      change ((FormalMultilinearSeries.ofScalars ℂ c).derivSeries k v) 1 = _
      rw [show v = fun i ↦ v i • (1 : ℂ) from funext fun i ↦ by simp,
        ContinuousMultilinearMap.map_smul_univ, smul_apply, h1]; simp [smul_eq_mul]] using
    ev.comp_hasFPowerSeriesOnBall hf.fderiv

private lemma hasFPowerSeriesOnBall_eulerOp_ofScalars {f : ℂ → ℂ} {c : ℕ → ℂ} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 r) (a b : ℂ) :
    HasFPowerSeriesOnBall (fun u ↦ a * f u + b * u * deriv f u)
      (FormalMultilinearSeries.ofScalars ℂ fun m ↦ (a + b * (m : ℂ)) * c m) 0 r := by
  let d : ℕ → ℂ := fun k ↦ ((k + 1 : ℕ) : ℂ) * c (k + 1)
  let hg := hasFPowerSeriesOnBall_deriv_ofScalars hf
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_, hf.r_pos, fun {y} hy ↦ ?_⟩
  · let sc := FormalMultilinearSeries.ofScalars ℂ c; let sd := FormalMultilinearSeries.ofScalars ℂ d
    obtain ⟨C1, _, hC1⟩ := sc.norm_mul_pow_le_of_lt_radius (hρ.trans_le hf.r_le)
    obtain ⟨C2, _, hC2⟩ := sd.norm_mul_pow_le_of_lt_radius (hρ.trans_le hg.r_le)
    refine FormalMultilinearSeries.le_radius_of_bound _ (‖a‖ * C1 + ‖b‖ * (ρ : ℝ) * C2) fun m ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]; have h1 := hC1 m
    rw [FormalMultilinearSeries.ofScalars_norm] at h1; rcases m with _ | k
    · simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, norm_mul] at h1 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h1 (norm_nonneg a), show 0 ≤ ‖b‖ * ρ * C2 by positivity]
    · have h2 := hC2 k; rw [FormalMultilinearSeries.ofScalars_norm] at h2
      rw [show (a + b * ((k + 1 : ℕ) : ℂ)) * c (k + 1) = a * c (k + 1) + b * d k by
        dsimp [d]; push_cast; ring]
      calc ‖a * c (k + 1) + b * d k‖ * (ρ : ℝ) ^ (k + 1)
          ≤ (‖a‖ * ‖c (k + 1)‖ + ‖b‖ * ‖d k‖) * (ρ : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right
              ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul])) (by positivity)
        _ = ‖a‖ * (‖c (k + 1)‖ * (ρ : ℝ) ^ (k + 1)) + ‖b‖ * ρ * (‖d k‖ * (ρ : ℝ) ^ k) := by
            rw [pow_succ']; ring
        _ ≤ ‖a‖ * C1 + ‖b‖ * (ρ : ℝ) * C2 := by gcongr
  · rw [zero_add]; have hfy := hf.hasSum hy; have hdy := hg.hasSum hy; rw [zero_add] at hfy hdy
    have hs1 : HasSum (fun m : ℕ ↦ a * c m * y ^ m) (a * f y) := (hfy.mul_left a).congr_fun
      fun m ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
    have hs2 : HasSum (fun m : ℕ ↦ b * (m : ℂ) * c m * y ^ m) (b * y * deriv f y) := by
      rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero,
        zero_mul, pow_zero, sub_zero]
      exact (hdy.mul_left (b * y)).congr_fun fun k ↦ by
        rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, pow_succ']; push_cast; ring
    exact (hs1.add hs2).congr_fun fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

/-- Applying `eulerOp s p` twice to `gpPowerSeries s p` on `‖u‖ < zetaC s ^ 2`. -/
theorem hasFPowerSeriesOnBall_eulerOp_sq_gpPowerSeries {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    HasFPowerSeriesOnBall ((eulerOp s p)^[2] (gpPowerSeries s p))
      (FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ ((p + m * s : ℕ) : ℂ) ^ 2 *
        ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2) 0 (ENNReal.ofReal (zetaC s ^ 2)) := by
  have h2 := hasFPowerSeriesOnBall_eulerOp_ofScalars (hasFPowerSeriesOnBall_eulerOp_ofScalars
    (hasFPowerSeriesOnBall_gpPowerSeries hs hp) (p : ℂ) (s : ℂ)) (p : ℂ) (s : ℂ)
  change HasFPowerSeriesOnBall ((eulerOp s p)^[2] (gpPowerSeries s p)) _ _ _ at h2
  rwa [show (FormalMultilinearSeries.ofScalars ℂ fun m ↦ ((p : ℂ) + (s : ℂ) * (m : ℂ)) *
        (((p : ℂ) + (s : ℂ) * (m : ℂ)) * ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2)) =
      FormalMultilinearSeries.ofScalars ℂ fun m : ℕ ↦ ((p + m * s : ℕ) : ℂ) ^ 2 *
        ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 from by congr 1; funext m; push_cast; ring] at h2

/-- Termwise expansion of `(eulerOp s p)^[2] (gpPowerSeries s p) u` on `‖u‖ < zetaC s ^ 2`. -/
theorem eulerOp_sq_gpPowerSeries_hasSum {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ < zetaC s ^ 2) : HasSum (fun m : ℕ ↦ ((p + m * s : ℕ) : ℂ) ^ 2 *
      ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 * u ^ m) ((eulerOp s p)^[2] (gpPowerSeries s p) u) :=
  by simpa [smul_eq_mul, mul_comm] using (hasFPowerSeriesOnBall_eulerOp_sq_gpPowerSeries hs
    hp).hasSum (by rwa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right])

/-- **Euler operator identity (`\label{lem:euler-identity}`, `\eqref{eq:euler-identity}`):**
$\sigma_p(\zeta) = \frac{1}{p}(p + s u \frac{d}{du})^2 \mathcal G_p(u)\big|_{u = \zeta^2}$. -/
theorem gramWeight_eq_eulerOp_sq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ζ : ℝ}
    (hζ : |ζ| < zetaC s) : (gramWeight s p ζ : ℂ) =
      (1 / (p : ℂ)) * ((eulerOp s p)^[2] (gpPowerSeries s p) ((ζ : ℂ) ^ 2)) := by
  have hu : ‖(ζ : ℂ) ^ 2‖ < zetaC s ^ 2 := by
    simpa using pow_lt_pow_left₀ (n := 2) hζ (abs_nonneg ζ) (by norm_num)
  have hsum_real : Summable (gramWeightSummand s p ζ) :=
    ((summable_gramWeightSummand_iff hs hp (abs_nonneg ζ)).mpr hζ).congr fun m ↦ by
      rw [gramWeightSummand_eq_choose hp, gramWeightSummand_eq_choose hp]; simp [pow_mul, sq_abs]
  rw [gramWeight_def]; refine (Complex.ofRealCLM.hasSum hsum_real.hasSum).unique
    (((eulerOp_sq_gpPowerSeries_hasSum hs hp hu).mul_left (1 / (p : ℂ))).congr_fun fun m ↦ ?_)
  have hterm : gramWeightSummand s p ζ m = 1 / (p : ℝ) * (((p + m * s : ℕ) : ℝ) ^ 2 *
      (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * (ζ ^ 2) ^ m) := by
    rw [gramWeightSummand_eq_choose hp, raneyCoeff_eq_choose s hp m, ← pow_mul, mul_comm 2 m,
      show ((p + m * s : ℕ) : ℝ) = ((s * m + p : ℕ) : ℝ) by push_cast; ring]
    field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0),
      Nat.cast_ne_zero.mpr (by omega : s * m + p ≠ 0)]
  simpa [Complex.ofRealCLM_apply] using congrArg ((↑) : ℝ → ℂ) hterm
end EulerOperatorIdentity

section HypergeometricRepresentation
/-- Generalized hypergeometric series ${}_A F_B(\alpha;\beta;x)$. -/
noncomputable def genHypergeomSeries (αs βs : List ℂ) (x : ℂ) : ℂ :=
  ∑' m : ℕ, ((αs.map fun a ↦ (ascPochhammer ℂ m).eval a).prod) /
    ((m.factorial : ℂ) * (βs.map fun b ↦ (ascPochhammer ℂ m).eval b).prod) * x ^ m
theorem genHypergeomSeries_def (αs βs : List ℂ) (x : ℂ) : genHypergeomSeries αs βs x =
    ∑' m : ℕ, ((αs.map fun a ↦ (ascPochhammer ℂ m).eval a).prod) /
      ((m.factorial : ℂ) * (βs.map fun b ↦ (ascPochhammer ℂ m).eval b).prod) * x ^ m := rfl

/-- `m`-th hypergeometric coefficient $\frac{\prod_i (\alpha_i)_m}{m! \prod_j (\beta_j)_m}$. -/
noncomputable def genHypergeomCoeff (αs βs : List ℂ) (m : ℕ) : ℂ :=
  ((αs.map fun a ↦ (ascPochhammer ℂ m).eval a).prod) /
    ((m.factorial : ℂ) * (βs.map fun b ↦ (ascPochhammer ℂ m).eval b).prod)
@[simp] theorem genHypergeomCoeff_zero (αs βs : List ℂ) : genHypergeomCoeff αs βs 0 = 1 := by
  simp [genHypergeomCoeff]

/-- Half-list of upper hypergeometric parameters `[(p + k) / s | k ∈ range s]`. -/
noncomputable def gpAlphaHalf (s p : ℕ) : List ℂ :=
  (List.range s).map fun k : ℕ ↦ ((p + k : ℕ) : ℂ) / (s : ℂ)
/-- Full upper hypergeometric parameter list `\eqref{eq:alpha-beta-params}`. -/
noncomputable def gpAlphaList (s p : ℕ) : List ℂ := gpAlphaHalf s p ++ gpAlphaHalf s p
/-- Tail of lower hypergeometric parameters `[(p + l) / (s - 1) | l ∈ Ico 1 s]`. -/
noncomputable def gpBetaTail (s p : ℕ) : List ℂ :=
  (List.Ico 1 s).map fun l : ℕ ↦ ((p + l : ℕ) : ℂ) / ((s - 1 : ℕ) : ℂ)
/-- Full lower hypergeometric parameter list `\eqref{eq:alpha-beta-params}`. -/
noncomputable def gpBetaList (s p : ℕ) : List ℂ := (1 : ℂ) :: (gpBetaTail s p ++ gpBetaTail s p)
@[simp] theorem gpAlphaList_length (s p : ℕ) : (gpAlphaList s p).length = 2 * s := by
  simp [gpAlphaList, gpAlphaHalf]; ring
@[simp] theorem gpBetaList_length {s : ℕ} (hs : 1 ≤ s) (p : ℕ) :
    (gpBetaList s p).length = 2 * s - 1 := by simp [gpBetaList, gpBetaTail]; omega

/-- Positivity of all parameters in `gpAlphaList s p` for `2 ≤ s`, `1 ≤ p`. -/
theorem gpAlphaList_pos_real {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∀ a ∈ gpAlphaList s p, ∃ r : ℝ, 0 < r ∧ a = (r : ℂ) := by
  intro a ha; simp only [gpAlphaList, gpAlphaHalf, List.mem_append, List.mem_map, or_self] at ha
  rcases ha with ⟨k, _, rfl⟩; exact ⟨((p + k : ℕ) : ℝ) / s,
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)), by push_cast; rfl⟩

/-- Positivity of all parameters in `gpBetaList s p` for `2 ≤ s`, `1 ≤ p`. -/
theorem gpBetaList_pos_real {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∀ b ∈ gpBetaList s p, ∃ r : ℝ, 0 < r ∧ b = (r : ℂ) := by
  intro b hb; rw [gpBetaList, List.mem_cons] at hb; rcases hb with rfl | hb
  · exact ⟨1, zero_lt_one, by simp⟩
  · simp only [gpBetaTail, List.mem_append, List.mem_map, or_self] at hb
    rcases hb with ⟨l, _, rfl⟩; exact ⟨((p + l : ℕ) : ℝ) / ((s - 1 : ℕ) : ℝ),
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)), by push_cast; rfl⟩

private lemma ascPochhammer_eval_pos_real_ne_zero {r : ℝ} (hr : 0 < r) (m : ℕ) :
    (ascPochhammer ℂ m).eval (r : ℂ) ≠ 0 := by
  rw [ne_eq, ascPochhammer_eval_eq_zero_iff]; rintro ⟨k, _, hk⟩
  have hre := congrArg Complex.re hk; simp at hre; linarith
private lemma factorial_add_cast (N d : ℕ) : ((N + d).factorial : ℝ) =
    (N.factorial : ℝ) * ∏ i ∈ Finset.range d, ((N + 1 + i : ℕ) : ℝ) := by
  induction d with | zero => simp | succ d ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]; push_cast; ring

private lemma raneyCoeff_mul_fac {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (m : ℕ) :
    (raneyCoeff s (p : ℤ) m : ℝ) * ((m.factorial : ℝ) * (((s - 1) * m + p).factorial : ℝ)) =
      (p : ℝ) * ((s * m + p - 1).factorial : ℝ) := by
  have hsm : m ≤ s * m := Nat.le_mul_of_pos_left m hs
  rw [raneyCoeff_eq_choose s hp m, mul_assoc ((p : ℝ) / _), show
    ((s * m + p).choose m : ℝ) * ((m.factorial : ℝ) * (((s - 1) * m + p).factorial : ℝ)) =
      ((s * m + p : ℕ) : ℝ) * ((s * m + p - 1).factorial : ℝ) from by exact_mod_cast (by
    rw [← mul_assoc, show (s - 1) * m + p = s * m + p - m by rw [Nat.sub_mul, one_mul]; omega,
      Nat.choose_mul_factorial_mul_factorial (by omega), Nat.mul_factorial_pred (by omega)])]
  field_simp [Nat.cast_ne_zero.mpr (by omega : s * m + p ≠ 0)]

private lemma raneyCoeff_succ_ratio {s p : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (m : ℕ) :
    (raneyCoeff s (p : ℤ) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        (∏ l ∈ Finset.Ico 1 s, (((s - 1) * m + p + l : ℕ) : ℝ)) =
      (raneyCoeff s (p : ℤ) m : ℝ) * (∏ k ∈ Finset.range s, ((s * m + p + k : ℕ) : ℝ)) := by
  have hN : ((s * (m + 1) + p - 1).factorial : ℝ) = ((s * m + p - 1).factorial : ℝ) *
      ∏ k ∈ Finset.range s, ((s * m + p + k : ℕ) : ℝ) := by
    rw [show s * (m + 1) + p - 1 = (s * m + p - 1) + s by rw [mul_add, mul_one]; omega,
      factorial_add_cast]; exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by congr 1; omega)
  have hK : (((s - 1) * (m + 1) + p).factorial : ℝ) = (((s - 1) * m + p).factorial : ℝ) *
      ∏ l ∈ Finset.Ico 1 s, (((s - 1) * m + p + l : ℕ) : ℝ) := by
    rw [show (s - 1) * (m + 1) + p = ((s - 1) * m + p) + (s - 1) by ring, factorial_add_cast,
      Finset.prod_Ico_eq_prod_range]
    exact congrArg _ (Finset.prod_congr rfl fun j _ ↦ by congr 1; omega)
  refine mul_left_cancel₀ (by positivity :
    ((m.factorial : ℝ) * (((s - 1) * m + p).factorial : ℝ)) ≠ 0) ?_
  calc _ = (raneyCoeff s (p : ℤ) (m + 1) : ℝ) * (((m + 1).factorial : ℝ) *
          (((s - 1) * (m + 1) + p).factorial : ℝ)) := by
          rw [Nat.factorial_succ, hK]; push_cast; ring
    _ = (p : ℝ) * ((s * (m + 1) + p - 1).factorial : ℝ) := raneyCoeff_mul_fac hs hp (m + 1)
    _ = _ := by rw [hN, ← mul_assoc, ← raneyCoeff_mul_fac hs hp m]; ring

private lemma list_ascPochhammer_prod_succ (L : List ℂ) (m : ℕ) :
    (L.map fun a ↦ (ascPochhammer ℂ (m + 1)).eval a).prod =
      (L.map fun a ↦ (ascPochhammer ℂ m).eval a).prod * (L.map (· + (m : ℂ))).prod := by
  simp only [ascPochhammer_succ_eval]; rw [← List.prod_map_mul]
private lemma prod_mul_add_eq (S : Finset ℕ) {c : ℂ} (hc : c ≠ 0) (p m : ℕ) :
    (∏ i ∈ S, (c * m + p + i)) = c ^ S.card * ∏ i ∈ S, (((p + i : ℕ) : ℂ) / c + (m : ℂ)) := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by push_cast; field_simp [hc]; ring

/-- Exact coefficient identity for `\label{prop:Gp-hypergeom}`:
$R_{s,p}(m)^2 = \frac{\prod (\alpha_i)_m}{m! \prod (\beta_j)_m} \zeta_c^{-2m}$. -/
theorem raneyCoeff_sq_eq_hypergeomCoeff {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (m : ℕ) :
    ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 =
      genHypergeomCoeff (gpAlphaList s p) (gpBetaList s p) m *
        (((zetaC s)⁻¹ ^ 2 : ℝ) : ℂ) ^ m := by
  induction m with
  | zero => simp [raneyCoeff_zero_right]
  | succ m ih =>
    have hs1 : 1 ≤ s := Nat.le_of_lt hs; have hm1_ne : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have hs1_ne : ((s - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat2 := congrArg (fun x : ℝ ↦ (x : ℂ) ^ 2) (raneyCoeff_succ_ratio hs1 hp m)
    push_cast at hrat2; rw [mul_pow, mul_pow, mul_pow, prod_mul_add_eq (Finset.range s)
      (Nat.cast_ne_zero.mpr (by omega : s ≠ 0)) p m, prod_mul_add_eq (Finset.Ico 1 s) hs1_ne p m,
      Finset.card_range, Nat.card_Ico, mul_pow, mul_pow] at hrat2
    let Pa := ∏ k ∈ Finset.range s, (((p + k : ℕ) : ℂ) / (s : ℂ) + (m : ℂ))
    let Pb := ∏ l ∈ Finset.Ico 1 s, (((p + l : ℕ) : ℂ) / ((s - 1 : ℕ) : ℂ) + (m : ℂ))
    have hPa : ((gpAlphaHalf s p).map (· + (m : ℂ))).prod = Pa := by
      rw [gpAlphaHalf, List.map_map, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
      rfl
    have hPb : ((gpBetaTail s p).map (· + (m : ℂ))).prod = Pb := by
      rw [gpBetaTail, List.map_map, ← List.prod_toFinset _ (List.Ico.nodup 1 s),
        List.Ico, List.toFinset_range'_1, Nat.add_sub_cancel' hs1]; rfl
    have hPb_ne : Pb ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
      have hpos : (0 : ℝ) < ((p + l : ℕ) : ℝ) / ((s - 1 : ℕ) : ℝ) + m := add_pos_of_pos_of_nonneg
        (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))) (Nat.cast_nonneg m)
      simpa using Complex.ofReal_ne_zero.mpr hpos.ne'
    have hstep_R : ((raneyCoeff s (p : ℤ) (m + 1) : ℝ) : ℂ) ^ 2 =
        ((raneyCoeff s (p : ℤ) m : ℝ) : ℂ) ^ 2 *
          ((((zetaC s)⁻¹ ^ 2 : ℝ) : ℂ) * Pa ^ 2 / ((m + 1 : ℂ) ^ 2 * Pb ^ 2)) := by
      rw [Complex.ofReal_pow, show (((zetaC s)⁻¹ : ℝ) : ℂ) = (s : ℂ) ^ s / ((s - 1 : ℕ) : ℂ) ^
        (s - 1) from by rw [inv_zetaC_eq s, Nat.cast_sub hs1, Nat.cast_one]; push_cast; rfl]
      field_simp [hm1_ne, hPb_ne, pow_ne_zero (s - 1) hs1_ne]; linear_combination hrat2
    have hb_ne : ((gpBetaList s p).map fun b ↦ (ascPochhammer ℂ m).eval b).prod ≠ 0 :=
      List.prod_ne_zero fun hx ↦ by
        obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hx
        obtain ⟨r, hr, rfl⟩ := gpBetaList_pos_real hs hp b hb
        exact ascPochhammer_eval_pos_real_ne_zero hr m hbeq
    rw [hstep_R, ih, genHypergeomCoeff, genHypergeomCoeff, list_ascPochhammer_prod_succ,
      list_ascPochhammer_prod_succ, show ((gpAlphaList s p).map (· + (m : ℂ))).prod = Pa ^ 2 from
        by rw [gpAlphaList, List.map_append, List.prod_append, hPa, sq],
      show ((gpBetaList s p).map (· + (m : ℂ))).prod = ((m : ℂ) + 1) * Pb ^ 2 from by
        simp [gpBetaList, hPb]; ring, Nat.factorial_succ]; push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m), hb_ne, hm1_ne, hPb_ne]
    rw [pow_succ]; ring

/-- **Hypergeometric representation (`\label{prop:Gp-hypergeom}`):**
$\mathcal G_p(u) = {}_{2s}F_{2s-1}(\alpha;\beta \mid \zeta_c^{-2} u)$. -/
theorem gpPowerSeries_eq_genHypergeomSeries {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) (u : ℂ) :
    gpPowerSeries s p u = genHypergeomSeries (gpAlphaList s p) (gpBetaList s p)
      ((((zetaC s)⁻¹ ^ 2 : ℝ) : ℂ) * u) :=
  tsum_congr fun m ↦ by
    rw [raneyCoeff_sq_eq_hypergeomCoeff hs hp m, genHypergeomCoeff, mul_pow]; ring

/-- Convergence of the ${}_{2s}F_{2s-1}$ series to `gpPowerSeries s p u` on `‖u‖ ≤ zetaC s ^ 2`. -/
theorem hasSum_genHypergeomSeries_of_norm_le {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ ≤ zetaC s ^ 2) :
    HasSum (fun m : ℕ ↦ genHypergeomCoeff (gpAlphaList s p) (gpBetaList s p) m *
      ((((zetaC s)⁻¹ ^ 2 : ℝ) : ℂ) * u) ^ m) (gpPowerSeries s p u) :=
  (summable_gpPowerSeries_of_norm_le hs hp hu).hasSum.congr_fun fun m ↦ by
    rw [raneyCoeff_sq_eq_hypergeomCoeff hs hp m, mul_pow]; ring

private lemma sum_map_range (n : ℕ) (f : ℕ → ℂ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with | zero => simp | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- Sum of upper hypergeometric parameters: $\sum_i \alpha_i = 2p + (s - 1)$. -/
theorem gpAlphaList_sum {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    (gpAlphaList s p).sum = (2 * p + (s - 1) : ℕ) := by
  have hnat : 2 * ∑ k ∈ Finset.range s, (p + k) = s * (2 * p + (s - 1)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    linarith [Finset.sum_range_id_mul_two s]
  rw [gpAlphaList, List.sum_append, gpAlphaHalf, sum_map_range, ← Finset.sum_div, ← two_mul,
    mul_div_assoc', ← Nat.cast_sum, ← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega : s ≠ 0))]

/-- Sum of lower hypergeometric parameters: $\sum_j \beta_j = 1 + 2p + s$. -/
theorem gpBetaList_sum {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    (gpBetaList s p).sum = (1 + 2 * p + s : ℕ) := by
  have hs1 : 1 ≤ s := by omega
  have hnat : 2 * ∑ j ∈ Finset.range (s - 1), (p + (1 + j)) = (s - 1) * (2 * p + s) := by
    have htri := Finset.sum_range_id_mul_two (s - 1)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, smul_eq_mul, smul_eq_mul]
    zify [hs1, show 1 ≤ s - 1 by omega] at htri ⊢; linarith
  rw [gpBetaList, List.sum_cons, List.sum_append, gpBetaTail, show List.Ico 1 s =
      (List.range (s - 1)).map (1 + ·) from by
        rw [← List.Ico.zero_bot, List.Ico.map_add, Nat.zero_add, Nat.sub_add_cancel hs1],
    List.map_map, sum_map_range]; dsimp only [Function.comp_apply]
  rw [← Finset.sum_div, ← two_mul, mul_div_assoc', ← Nat.cast_sum, ← Nat.cast_ofNat (n := 2),
    ← Nat.cast_mul, hnat, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega : s - 1 ≠ 0))]; push_cast; ring

/-- Parametric excess (`\label{cor:parametric-excess}`): $\sum_j \beta_j - \sum_i \alpha_i = 2$. -/
theorem gp_parametric_excess {s : ℕ} (hs : 2 ≤ s) (p : ℕ) :
    (gpBetaList s p).sum - (gpAlphaList s p).sum = 2 := by
  rw [gpBetaList_sum hs p, gpAlphaList_sum hs p]; push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; ring
end HypergeometricRepresentation

section ParameterCancellationAndExponents
/-- Recursive cancellation of common elements (with multiplicity) between two lists. -/
def cancelCommonParamsOn {α : Type*} [DecidableEq α] : List α → List α → List α × List α
  | [], βs => ([], βs)
  | a :: αs, βs => if a ∈ βs then cancelCommonParamsOn αs (βs.erase a)
      else let res := cancelCommonParamsOn αs βs; (a :: res.1, res.2)
/-- Explicit cancellation of common upper and lower hypergeometric parameters. -/
noncomputable def cancelCommonParams (αs βs : List ℂ) : List ℂ × List ℂ :=
  @cancelCommonParamsOn ℂ (Classical.decEq ℂ) αs βs

private lemma cancelCommonParamsOn_spec {α : Type*} [AddCommGroup α] [DecidableEq α]
    (αs βs : List α) : (∀ a ∈ (cancelCommonParamsOn αs βs).1, a ∈ αs) ∧
    (∀ b ∈ (cancelCommonParamsOn αs βs).2, b ∈ βs) ∧
    (∀ a ∈ (cancelCommonParamsOn αs βs).1, a ∉ (cancelCommonParamsOn αs βs).2) ∧
    (cancelCommonParamsOn αs βs).2.length ≤ βs.length ∧ (cancelCommonParamsOn αs βs).1.length +
      βs.length = αs.length + (cancelCommonParamsOn αs βs).2.length ∧
    (cancelCommonParamsOn αs βs).2.sum - (cancelCommonParamsOn αs βs).1.sum = βs.sum - αs.sum := by
  induction αs generalizing βs with
  | nil => simp [cancelCommonParamsOn]
  | cons a αs ih =>
    dsimp only [cancelCommonParamsOn]; split_ifs with ha
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (βs.erase a)
      have her := Nat.sub_add_cancel (List.length_pos_of_mem ha)
      rw [← List.length_erase_of_mem ha] at her; have hs := List.sum_erase ha
      refine ⟨fun x hx ↦ List.mem_cons_of_mem a (h1 x hx), fun y hy ↦ List.mem_of_mem_erase
        (h2 y hy), h3, by omega, by rw [List.length_cons]; omega, by
          rw [h6, List.sum_cons]; abel_nf at hs ⊢; rw [← hs]; abel⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih βs
      refine ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (by rintro rfl; exact List.mem_cons_self)
          (fun hx' ↦ List.mem_cons_of_mem a (h1 x hx')), h2, fun x hx hm ↦ (List.mem_cons.mp
          hx).elim (fun hx' ↦ ha (hx' ▸ h2 _ hm)) (fun hx' ↦ h3 x hx' hm), h4, by dsimp; omega,
        by dsimp; rw [sub_add_eq_sub_sub, sub_right_comm, h6]; abel⟩

private lemma genHypergeomCoeff_cancelCommonParamsOn [DecidableEq ℂ]
    (αs βs : List ℂ) (hb : ∀ b ∈ βs, ∃ r : ℝ, 0 < r ∧ b = (r : ℂ)) (m : ℕ) :
    genHypergeomCoeff (cancelCommonParamsOn αs βs).1 (cancelCommonParamsOn αs βs).2 m =
      genHypergeomCoeff αs βs m := by
  induction αs generalizing βs with
  | nil => simp [cancelCommonParamsOn]
  | cons a αs ih =>
    dsimp only [cancelCommonParamsOn]; split_ifs with ha
    · rw [ih (βs.erase a) (fun b hb' ↦ hb b (List.mem_of_mem_erase hb')), genHypergeomCoeff,
        genHypergeomCoeff, List.map_cons, List.prod_cons]
      obtain ⟨r, hr, rfl⟩ := hb a ha
      rw [← List.prod_map_erase (fun b : ℂ ↦ (ascPochhammer ℂ m).eval b) ha]
      field_simp [ascPochhammer_eval_pos_real_ne_zero hr m]
    · dsimp only; rw [genHypergeomCoeff, List.map_cons, List.prod_cons, ← mul_div_assoc',
        ← genHypergeomCoeff, ih βs hb, genHypergeomCoeff, genHypergeomCoeff,
        List.map_cons, List.prod_cons, mul_div_assoc']

/-- Invariance of `genHypergeomSeries` under cancellation of common positive-real parameters. -/
theorem genHypergeomSeries_cancelCommonParams (αs βs : List ℂ)
    (hb : ∀ b ∈ βs, ∃ r : ℝ, 0 < r ∧ b = (r : ℂ)) (x : ℂ) :
    genHypergeomSeries (cancelCommonParams αs βs).1 (cancelCommonParams αs βs).2 x =
      genHypergeomSeries αs βs x :=
  tsum_congr fun m ↦ congrArg (· * x ^ m)
    (@genHypergeomCoeff_cancelCommonParamsOn (Classical.decEq ℂ) αs βs hb m)

/-- **Reduced hypergeometric data (`\label{lem:reduced-hypergeom-data}`):** for `2 ≤ s`, `1 ≤ p`,
cancellation gives `1 ≤ q`, `q = 2s - 1 - c`, `p' = q + 1`, `∑ β' - ∑ α' = 2`, positivity. -/
theorem gp_reduced_hypergeom_data {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    let ab := cancelCommonParams (gpAlphaList s p) (gpBetaList s p)
    let c := (gpBetaList s p).length - ab.2.length
    1 ≤ ab.2.length ∧ ab.2.length = 2 * s - 1 - c ∧ ab.1.length = ab.2.length + 1 ∧
      ab.2.sum - ab.1.sum = 2 ∧ (∀ a ∈ ab.1, a ∉ ab.2) ∧
      (∀ a ∈ ab.1, ∃ r : ℝ, 0 < r ∧ a = (r : ℂ)) ∧
      (∀ b ∈ ab.2, ∃ r : ℝ, 0 < r ∧ b = (r : ℂ)) ∧
      (∀ x : ℂ, genHypergeomSeries ab.1 ab.2 x =
        genHypergeomSeries (gpAlphaList s p) (gpBetaList s p) x) := by
  intro ab c; obtain ⟨hsub1, hsub2, hdisj, hlen_le, hlen_eq, hsum⟩ :=
    @cancelCommonParamsOn_spec ℂ _ (Classical.decEq ℂ) (gpAlphaList s p) (gpBetaList s p)
  have halpha_pos : ∀ a ∈ ab.1, ∃ r : ℝ, 0 < r ∧ a = (r : ℂ) :=
    fun a ha ↦ gpAlphaList_pos_real hs hp a (hsub1 a ha)
  have hexcess : ab.2.sum - ab.1.sum = 2 := by
    simpa [ab, cancelCommonParams, gp_parametric_excess hs p] using hsum
  have := gpAlphaList_length s p; have := gpBetaList_length (by omega : 1 ≤ s) p
  have hlen_alpha : ab.1.length = ab.2.length + 1 := by
    dsimp only [ab, cancelCommonParams] at *; omega
  have hq_pos : 1 ≤ ab.2.length := by
    by_contra hlt; obtain ⟨a, ha_eq⟩ := List.length_eq_one_iff.mp (by omega : ab.1.length = 1)
    rw [List.length_eq_zero_iff.mp (by omega : ab.2.length = 0), ha_eq] at hexcess
    obtain ⟨r, hr, rfl⟩ := halpha_pos a (by rw [ha_eq]; exact List.mem_singleton_self a)
    have hre := congrArg Complex.re hexcess; simp at hre; linarith
  exact ⟨hq_pos, by dsimp only [ab, c, cancelCommonParams] at *; omega, hlen_alpha, hexcess, hdisj,
    halpha_pos, fun b hb ↦ gpBetaList_pos_real hs hp b (hsub2 b hb),
    fun x ↦ genHypergeomSeries_cancelCommonParams _ _ (gpBetaList_pos_real hs hp) x⟩

/-- Local Frobenius exponents at `ξ = 1` (`\label{lem:xi-one-exponents}`). -/
def frobeniusExponentsAtOne (q : ℕ) : List ℂ := (List.range q).map (Nat.cast : ℕ → ℂ) ++ [(2 : ℂ)]
@[simp] theorem frobeniusExponentsAtOne_one : frobeniusExponentsAtOne 1 = [(0 : ℂ), (2 : ℂ)] := by
  simp [frobeniusExponentsAtOne]
@[simp] theorem frobeniusExponentsAtOne_length (q : ℕ) :
    (frobeniusExponentsAtOne q).length = q + 1 := by simp [frobeniusExponentsAtOne]

private lemma frobeniusExponentsAtOne_eq_natCast {q c : ℕ} (hc : c ≤ 1)
    (i : Fin (frobeniusExponentsAtOne q).length) (hi : (frobeniusExponentsAtOne q)[i] = (c : ℂ)) :
    i.1 = c := by
  change (frobeniusExponentsAtOne q)[i.1] = (c : ℂ) at hi
  simp only [frobeniusExponentsAtOne, List.getElem_append, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range] at hi
  split_ifs at hi with hlt; · exact_mod_cast hi
  · have hre := congrArg Complex.re hi; norm_num at hre; norm_cast at hre; omega

/-- Simplicity of exponent `0` in `frobeniusExponentsAtOne q` (`\label{lem:xi-one-exponents}`). -/
theorem frobeniusExponentsAtOne_zero_simple {q : ℕ} (hq : 1 ≤ q) :
    ∃! i : Fin (frobeniusExponentsAtOne q).length, (frobeniusExponentsAtOne q)[i] = 0 :=
  ⟨⟨0, by simp⟩, by simp [frobeniusExponentsAtOne, show 0 < q by omega], fun j hj ↦
    Fin.ext (frobeniusExponentsAtOne_eq_natCast (c := 0) (by omega) j (by simpa using hj))⟩

/-- Exponent `1` occurs at most once (`\label{lem:xi-one-exponents}`). -/
theorem frobeniusExponentsAtOne_one_at_most_once (q : ℕ) :
    ∀ i j : Fin (frobeniusExponentsAtOne q).length,
      (frobeniusExponentsAtOne q)[i] = 1 → (frobeniusExponentsAtOne q)[j] = 1 → i = j :=
  fun i j hi hj ↦ Fin.ext
    ((frobeniusExponentsAtOne_eq_natCast (c := 1) le_rfl i (by simpa using hi)).trans
     (frobeniusExponentsAtOne_eq_natCast (c := 1) le_rfl j (by simpa using hj)).symm)
end ParameterCancellationAndExponents

section LogarithmicRemainder
/-- Rescaled coefficient $a_m := R_{s,p}(m)^2 \zeta_c^{2m}$ (`\eqref{eq:am-refined}`). -/
noncomputable def gpScaledCoeff (s p m : ℕ) : ℝ :=
  (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * zetaC s ^ (2 * m)
/-- Remainder coefficient of $H(\xi) = \mathcal G_p(\zeta_c^2 \xi) - C_{s,p} \mathrm{Li}_3(\xi)$. -/
noncomputable def gpLogRemCoeff (s p m : ℕ) : ℝ :=
  if m = 0 then 1 else gpScaledCoeff s p m - gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ)
/-- Remainder $H(\xi) = \mathcal G_p(\zeta_c^2 \xi) - C_{s,p} \mathrm{Li}_3(\xi)$. -/
noncomputable def gpLogRemainder (s p : ℕ) (ξ : ℂ) : ℂ :=
  gpPowerSeries s p (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) -
    (gpAsympConst s p : ℂ) * ∑' m : ℕ, ((m + 1 : ℂ) ^ 3)⁻¹ * ξ ^ (m + 1)
theorem gpLogRemainder_def (s p : ℕ) (ξ : ℂ) : gpLogRemainder s p ξ =
    gpPowerSeries s p (((zetaC s ^ 2 : ℝ) : ℂ) * ξ) -
      (gpAsympConst s p : ℂ) * ∑' m : ℕ, ((m + 1 : ℂ) ^ 3)⁻¹ * ξ ^ (m + 1) := rfl

/-- Refined $O(m^{-4})$ asymptotic remainder (`\eqref{eq:am-refined}`), `m ≥ 1`. -/
theorem gpScaledCoeff_sub_asymp_bound {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ K > 0, ∀ m : ℕ, 1 ≤ m → |(raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * zetaC s ^ (2 * m) -
      gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ)| ≤ K / (m : ℝ) ^ 4 := by
  obtain ⟨C, _, hbd⟩ := raneyCoeff_uniform_expansion_repaired hs
  let K := gpAsympConst s p * (C * (p : ℝ) ^ 2 + 2) * (C * (p : ℝ) ^ 2)
  have hC_pos := gpAsympConst_pos hs hp; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  refine ⟨K, by dsimp [K]; positivity, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let D := raneyAmp s p * (zetaC s)⁻¹ ^ m * (m : ℝ) ^ (-(3 : ℝ) / 2)
  let w₀ := raneyAmp s p * (m : ℝ) ^ (-(3 : ℝ) / 2); let ε := (raneyCoeff s (p : ℤ) m : ℝ) / D - 1
  have hD_ne : D ≠ 0 := by
    have := raneyAmp_pos hs hp; have := inv_pos.mpr (zetaC_pos hs); dsimp [D]; positivity
  have hRζ : (raneyCoeff s (p : ℤ) m : ℝ) * zetaC s ^ m = (1 + ε) * w₀ := by
    rw [show (raneyCoeff s (p : ℤ) m : ℝ) = (1 + ε) * D by
      dsimp [ε]; rw [add_sub_cancel, div_mul_cancel₀ _ hD_ne], mul_assoc]; congr 1
    dsimp [D, w₀]; rw [mul_assoc _ ((zetaC s)⁻¹ ^ m), mul_comm ((zetaC s)⁻¹ ^ m), ← mul_assoc,
      mul_assoc, ← mul_pow, inv_mul_cancel₀ (zetaC_ne_zero hs), one_pow, mul_one]
  have hdiff : (raneyCoeff s (p : ℤ) m : ℝ) ^ 2 * zetaC s ^ (2 * m) -
      gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ) = gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ) *
        ((ε + 2) * ε) := by
    rw [← show w₀ ^ 2 = gpAsympConst s p * (m : ℝ) ^ (-3 : ℤ) from by
      dsimp [w₀]; rw [mul_pow, raneyAmp_sq_eq hs, rpow_neg_three_halves_sq hm_pos],
      mul_comm 2 m, pow_mul, ← mul_pow, hRζ, mul_pow]; ring
  have hε : |ε| ≤ C * (p : ℝ) ^ 2 / m := hbd p m hp hm
  have hε2 : |ε + 2| ≤ C * (p : ℝ) ^ 2 + 2 :=
    (abs_add_le ε 2).trans (by norm_num; linarith [hε.trans (div_le_self (by positivity) hm1)])
  rw [hdiff, abs_mul, abs_mul, abs_of_pos hC_pos, abs_of_nonneg (zpow_nonneg hm_pos.le _), abs_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hε2 hε (abs_nonneg _) (by positivity))
    (by positivity)).trans_eq (by dsimp [K]; rw [zpow_neg, zpow_ofNat]; field_simp [hm_pos.ne'])

/-- Absolute convergence of $\sum_{m \ge 1} m^2 |a_m - C_{s,p} m^{-3}| < \infty$. -/
theorem summable_sq_mul_abs_gpScaledCoeff_sub {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * |(raneyCoeff s (p : ℤ) (m + 1) : ℝ) ^ 2 *
      zetaC s ^ (2 * (m + 1)) - gpAsympConst s p * ((m + 1 : ℕ) : ℝ) ^ (-3 : ℤ)| := by
  obtain ⟨K, _, hbd⟩ := gpScaledCoeff_sub_asymp_bound hs hp
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((((summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).const_smul K).congr fun m ↦ by
        simp [Nat.cast_add, Nat.cast_one] : Summable fun m : ℕ ↦ K * (1 / ((m + 1 : ℕ) : ℝ)^2))
  let m' : ℕ := m + 1; have hm' : (0 : ℝ) < m' := Nat.cast_pos.mpr (Nat.succ_pos m)
  exact (mul_le_mul_of_nonneg_left (hbd m' (Nat.succ_pos m)) (by positivity)).trans_eq
    (by dsimp [m']; field_simp [hm'.ne'])

private lemma summable_gpLogRemCoeff_derivs {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (Summable fun m : ℕ ↦ |gpLogRemCoeff s p m|) ∧
    (Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * |gpLogRemCoeff s p (m + 1)|) ∧
    (Summable fun m : ℕ ↦
      (((m + 2 : ℕ) * (m + 1 : ℕ) : ℕ) : ℝ) * |gpLogRemCoeff s p (m + 2)|) := by
  have h2 := summable_sq_mul_abs_gpScaledCoeff_sub hs hp
  refine ⟨(summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ by
      simpa [gpLogRemCoeff, gpScaledCoeff] using le_mul_of_one_le_left (abs_nonneg _)
        (by nlinarith [show (1 : ℝ) ≤ m + 1 by linarith])) h2),
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      simpa [gpLogRemCoeff, gpScaledCoeff] using mul_le_mul_of_nonneg_right
        (by nlinarith [show (1 : ℝ) ≤ m + 1 by linarith]) (abs_nonneg _)) h2,
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
      simpa [gpLogRemCoeff, gpScaledCoeff, add_assoc] using mul_le_mul_of_nonneg_right
        (by push_cast; nlinarith : (((m + 2 : ℕ) * (m + 1 : ℕ) : ℕ) : ℝ) ≤
          ((m + 1 + 1 : ℕ) : ℝ) ^ 2) (abs_nonneg _)) ((summable_nat_add_iff 1).mpr h2)⟩

/-- Power series expansion of `gpLogRemainder s p ξ` on the closed unit disc `‖ξ‖ ≤ 1`. -/
theorem gpLogRemainder_eq_tsum {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    gpLogRemainder s p ξ = ∑' m : ℕ, (gpLogRemCoeff s p m : ℂ) * ξ ^ m := by
  have hsum_gp := summable_gpPowerSeries_of_norm_le hs hp (u := ((zetaC s ^ 2 : ℝ) : ℂ) * ξ) (by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hξ)
  have hsum_li : Summable fun m : ℕ ↦ ((m + 1 : ℂ) ^ 3)⁻¹ * ξ ^ (m + 1) :=
    Summable.of_norm_bounded (g := fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 3) (by
      simpa using (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 3) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))) fun m ↦ by
      rw [← Nat.cast_add_one, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_natCast, one_div]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg ξ) hξ)
  have hsum_rem : Summable fun m : ℕ ↦ (gpLogRemCoeff s p m : ℂ) * ξ ^ m :=
    Summable.of_norm_bounded (g := fun m : ℕ ↦ |gpLogRemCoeff s p m|)
      (summable_gpLogRemCoeff_derivs hs hp).1 fun m ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ)
  rw [gpLogRemainder, gpPowerSeries_def, hsum_gp.tsum_eq_zero_add, hsum_rem.tsum_eq_zero_add,
    ← tsum_mul_left (a := (gpAsympConst s p : ℂ)), add_sub_assoc,
    ← ((summable_nat_add_iff 1).mpr hsum_gp).tsum_sub (hsum_li.mul_left (gpAsympConst s p : ℂ))]
  refine congrArg₂ (· + ·) (by simp [gpLogRemCoeff, raneyCoeff_zero_right]) (tsum_congr fun m ↦ ?_)
  simp only [gpLogRemCoeff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    gpScaledCoeff, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    zpow_neg, zpow_ofNat, mul_pow, ← pow_mul, mul_comm 2 (m + 1)]; push_cast; ring

private lemma hasDerivAt_ofReal_tsum {a : ℕ → ℂ} (ha : Summable fun m : ℕ ↦ ‖a m‖)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ ∑' m : ℕ, a m * (x : ℂ) ^ m)
      (∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * a (m + 1) * (t : ℂ) ^ m) t := by
  let S := FormalMultilinearSeries.ofScalars ℂ a
  have hrad := le_radius_ofScalars_of_summable (c := a) (r := 1) (by simpa using ha)
  have hf : HasFPowerSeriesOnBall (fun z : ℂ ↦ ∑' m : ℕ, a m * z ^ m) S 0 1 :=
    (funext fun z ↦ tsum_congr fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] : S.sum = _) ▸
    (S.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hy : (t : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by simpa [← ENNReal.ofReal_one, Metric.eball_ofReal,
    dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le] using ht.2
  rw [← show deriv (fun z : ℂ ↦ ∑' m : ℕ, a m * z ^ m) (t : ℂ) =
      ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) * a (m + 1) * (t : ℂ) ^ m from by
    have hsum := (hasFPowerSeriesOnBall_deriv_ofScalars hf).hasSum hy; rw [zero_add] at hsum
    exact ((hsum.congr_fun fun m ↦ by simp [smul_eq_mul, mul_comm]).tsum_eq).symm]
  exact (hasDerivAt_deriv_iff.mpr (hf.analyticAt_of_mem hy).differentiableAt).comp_ofReal

/-- $C^2$ regularity of $H(\xi)$ on `[0, 1]` (`appendices/app-log-coefficient.tex`). -/
theorem contDiffOn_gpLogRemainder {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ gpLogRemainder s p (t : ℂ)) (Set.Icc 0 1) := by
  let a0 : ℕ → ℂ := fun m ↦ (gpLogRemCoeff s p m : ℂ)
  let a1 : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * a0 (m + 1)
  let a2 : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ) * a1 (m + 1)
  obtain ⟨hs0, hs1, hs2⟩ := summable_gpLogRemCoeff_derivs hs hp
  have ha0 : Summable fun m : ℕ ↦ ‖a0 m‖ := by simpa [a0, Complex.norm_real] using hs0
  have ha1 : Summable fun m : ℕ ↦ ‖a1 m‖ := hs1.congr fun m ↦ by
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
  have ha2 : Summable fun m : ℕ ↦ ‖a2 m‖ := hs2.congr fun m ↦ by
    simp only [a2, a1, a0, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Nat.cast_mul]; ring
  have hcont : ∀ (c : ℕ → ℂ), (Summable fun m : ℕ ↦ ‖c m‖) →
      ContinuousOn (fun t : ℝ ↦ ∑' m : ℕ, c m * (t : ℂ) ^ m) (Set.Icc 0 1) := fun c hc ↦
    continuousOn_tsum (fun m ↦ (continuous_const.mul
      (Complex.continuous_ofReal.pow m)).continuousOn) hc fun m t ht ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := fun j t ↦ match j with
      | 0 => ∑' m, a0 m * (t : ℂ) ^ m | 1 => ∑' m, a1 m * (t : ℂ) ^ m
      | 2 => ∑' m, a2 m * (t : ℂ) ^ m | _ => 0)
    (fun t ht ↦ (gpLogRemainder_eq_tsum hs hp
      (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2)).symm)
    (fun j _ ↦ match j with
      | 0 => hcont a0 ha0 | 1 => hcont a1 ha1 | 2 => hcont a2 ha2 | _ + 3 => by contradiction)
    (fun j _ t ht ↦ match j with
      | 0 => hasDerivAt_ofReal_tsum ha0 ht | 1 => hasDerivAt_ofReal_tsum ha1 ht
      | _ + 2 => by contradiction)
end LogarithmicRemainder

end Papers.arxiv_2603_23424
