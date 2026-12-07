module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuousLyapunov
public import PaperLib.Probability.StochasticApproximation.StepSize
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2604_23436.AcceleratedSketching

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Step-Size Schedules, Deterministic Recursion Bounds, and Lyapunov Covariance Equations

This module formalizes the deterministic step-size estimates, Chung/Leluc–Portier recursion
wrappers, scalar product-sum bounds, and symmetric continuous Lyapunov equation analysis used in
Sections 4.1–4.2 and Appendix B of Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean
axioms:

1. **Step-size schedule $\varphi_t = C_\varphi / (t + 1)^\varphi$** (`stepSize`):
   positivity, antitonicity, convergence to `0`, Robbins–Monro characterization for
   $\varphi \in (1/2, 1]$, growth $t \varphi_t \to \infty$ for $\varphi < 1$, consecutive ratio
   limits $\varphi_t / \varphi_{t+1} \to 1$ and $t(1 - \varphi_{t-1}/\varphi_t) \to -\varphi$,
   and elementary integral/sum comparison bounds (`sum_rpow_neg_le`, `avg_sqrt_stepSize_le`,
   `avg_inv_mul_stepSize_le`, `sum_inv_stepSize_le`).
2. **Chung / Leluc–Portier Lemma 3 recursion wrappers**:
   convergence to `0` and uniform boundedness (`tendsto_zero_of_stepSize_rec`), general
   subharmonic polynomial rate $u_t = O(\varphi_t^p)$ (`exists_bound_stepSize_pow_of_rec`),
   harmonic polynomial rate (`exists_bound_stepSize_one_pow_of_rec`), and the combined
   Lemma 4.2 rate $u_t = O(\varphi_t)$ (`exists_bound_stepSize_of_rec`).
3. **Scalar product-sum bounds**:
   ordered scalar damping products (`scalarStepProd`), Na et al. Lemma B.3 product-sum estimates
   (`na_product_sum_bound`), the full three-regime asymptotic rate of Lemma B.13
   (`weighted_prod_sum_rate`), and its direct specialization to the covariance-estimation bias
   term (`bias_prod_sum_stepSize_bound`).
4. **Symmetric continuous Lyapunov equation and Proposition 4.4**:
   the shift parameter `lyapunovZeta`, unique symmetric covariance `lyapunovCov`, Hadamard
   spectral entry formula (`lyapunovCov_spectral_entry`, `lyapunovCov_hadamard_entry`), positive
   semidefiniteness (`posSemidef_lyapunovSolve`, `posSemidef_lyapunovCov`), and the algebraic
   reductions of Proposition 4.4 for exact Newton (`lyapunovCov_exact_newton_subharmonic`,
   `lyapunovCov_exact_newton_harmonic`) and unaccelerated sketched Newton
   (`lyapunovCov_unaccelerated_eq`, `lyapunovCov_unaccelerated_integral_eq`).

## Source correspondence

- Section 4.1 (`main.tex`, lines 457–492) & Appendix B.6 (`appendix.tex`, lines 1390–1403):
  `lyapunovZeta`, `lyapunovCov`, `lyapunovCov_spec`, `posSemidef_lyapunovSolve`,
  `posSemidef_lyapunovCov`, `lyapunovCov_exact_newton_subharmonic`,
  `lyapunovCov_exact_newton_harmonic`, `lyapunovCov_unaccelerated_eq`,
  `lyapunovCov_unaccelerated_integral_eq`.
- Appendix B.3 (`appendix.tex`, lines 820–910) & Appendix B.7 (`appendix.tex`, lines 1461–1503):
  `tendsto_zero_of_stepSize_rec`, `exists_bound_stepSize_of_rec`,
  `exists_bound_stepSize_pow_of_rec`, `sum_rpow_neg_le`, `avg_sqrt_stepSize_le`.
- Appendix B.11 (`appendix.tex`, lines 1663–1764):
  `lyapunovCov_spectral_entry`, `lyapunovCov_hadamard_entry`, `scalarStepProd`,
  `na_product_sum_bound`, `weighted_prod_sum_rate`, `bias_prod_sum_stepSize_bound`,
  `avg_inv_mul_stepSize_le`, `sum_inv_stepSize_le`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Polynomial Step-Size Schedule $\varphi_t = C_\varphi / (t + 1)^\varphi$ -/

section StepSizeSchedule

/-- The polynomial step-size schedule $\varphi_t = C_\varphi / (t + 1)^\varphi$, instantiated
directly from `ProbabilityTheory.polyStepSize`. -/
noncomputable def stepSize (C_φ φ : ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.polyStepSize C_φ 1 φ t

/-- Definitional expansion of `stepSize`. -/
theorem stepSize_def (C_φ φ : ℝ) (t : ℕ) :
    stepSize C_φ φ t = C_φ / ((t : ℝ) + 1) ^ φ :=
  ProbabilityTheory.polyStepSize_apply C_φ 1 φ t

/-- For `C_φ > 0`, every step size `stepSize C_φ φ t` is strictly positive. -/
theorem stepSize_pos {C_φ φ : ℝ} (hC : 0 < C_φ) (t : ℕ) : 0 < stepSize C_φ φ t :=
  ProbabilityTheory.polyStepSize_pos hC one_pos t

/-- For `C_φ ≥ 0`, every step size `stepSize C_φ φ t` is nonnegative. -/
theorem stepSize_nonneg {C_φ φ : ℝ} (hC : 0 ≤ C_φ) (t : ℕ) : 0 ≤ stepSize C_φ φ t :=
  ProbabilityTheory.polyStepSize_nonneg hC one_pos t

/-- For `C_φ ≥ 0` and `φ ≥ 0`, the step-size sequence `stepSize C_φ φ` is antitone. -/
theorem stepSize_antitone {C_φ φ : ℝ} (hC : 0 ≤ C_φ) (hφ : 0 ≤ φ) :
    Antitone (stepSize C_φ φ) :=
  ProbabilityTheory.polyStepSize_antitone hC one_pos hφ

/-- For `φ > 0`, the step-size sequence `stepSize C_φ φ` converges to `0`. -/
theorem stepSize_tendsto_zero {C_φ φ : ℝ} (hφ : 0 < φ) :
    Tendsto (stepSize C_φ φ) atTop (𝓝 0) := by
  have htop : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun t : ℕ ↦ C_φ * ((t : ℝ) + 1) ^ (-φ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop hφ).comp htop).const_mul C_φ
  refine hmul.congr fun t ↦ ?_
  rw [stepSize_def, Real.rpow_neg (by positivity), div_eq_mul_inv]

/-- For `C_φ > 0` and `φ ∈ (1/2, 1]`, `stepSize C_φ φ` is a Robbins–Monro step-size schedule. -/
theorem isRobbinsMonroStepSize_stepSize {C_φ φ : ℝ} (hC : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) :
    ProbabilityTheory.IsRobbinsMonroStepSize (stepSize C_φ φ) :=
  (ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff hC one_pos).mpr ⟨hφ1, hφ2⟩

/-- For `C_φ > 0` and `φ > 1/2`, the squared step sizes `stepSize C_φ φ t ^ 2` are summable. -/
theorem summable_stepSize_sq {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ : 1 / 2 < φ) :
    Summable (fun t : ℕ ↦ stepSize C_φ φ t ^ 2) := by
  have hsq : (fun t : ℕ ↦ stepSize C_φ φ t ^ 2) =
      ProbabilityTheory.polyStepSize (C_φ ^ 2) 1 (2 * φ) := by
    ext t
    rw [stepSize_def, ProbabilityTheory.polyStepSize_apply, div_pow, mul_comm 2 φ,
      Real.rpow_mul (by positivity) φ 2, Real.rpow_two]
  rw [hsq, ProbabilityTheory.summable_polyStepSize_iff (sq_pos_of_pos hC) one_pos]
  linarith

/-- For `C_φ > 0` and `φ ≤ 1`, the step sizes `stepSize C_φ φ` are not summable. -/
theorem not_summable_stepSize {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ : φ ≤ 1) :
    ¬ Summable (stepSize C_φ φ) := by
  change ¬ Summable (ProbabilityTheory.polyStepSize C_φ 1 φ)
  rw [ProbabilityTheory.summable_polyStepSize_iff hC one_pos]
  exact not_lt.mpr hφ

/-- For `C_φ > 0` and `φ < 1`, the scaled sequence `t * stepSize C_φ φ t` diverges to `+∞`. -/
theorem tendsto_mul_stepSize_atTop {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ : φ < 1) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * stepSize C_φ φ t) atTop atTop := by
  have htop : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun t : ℕ ↦ (C_φ / 2) * ((t : ℝ) + 1) ^ (1 - φ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos hC)
      (((tendsto_rpow_atTop (sub_pos.mpr hφ)).comp htop).congr fun _ ↦ rfl)
  refine tendsto_atTop_mono' atTop ?_ hpow
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  calc (C_φ / 2) * ((t : ℝ) + 1) ^ (1 - φ)
      = (((t : ℝ) + 1) / 2) * (C_φ / ((t : ℝ) + 1) ^ φ) := by
        rw [Real.rpow_sub hpos, Real.rpow_one]; ring
    _ ≤ (t : ℝ) * (C_φ / ((t : ℝ) + 1) ^ φ) :=
        mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hC.le (Real.rpow_nonneg hpos.le φ))
    _ = (t : ℝ) * stepSize C_φ φ t := by rw [stepSize_def]

/-- Consecutive step-size ratio identity:
`stepSize C_φ φ t / stepSize C_φ φ (t + 1) = (1 + ((t : ℝ) + 1)⁻¹) ^ φ`. -/
private lemma stepSize_div_succ {C_φ φ : ℝ} (hC : C_φ ≠ 0) (t : ℕ) :
    stepSize C_φ φ t / stepSize C_φ φ (t + 1) = (1 + ((t : ℝ) + 1)⁻¹) ^ φ := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hsplit : ((t + 1 : ℕ) : ℝ) + 1 = ((t : ℝ) + 1) * (1 + ((t : ℝ) + 1)⁻¹) := by
    push_cast; field_simp [ht.ne']
  rw [stepSize_def, stepSize_def, hsplit, Real.mul_rpow ht.le (by positivity)]
  have hp1 : ((t : ℝ) + 1) ^ φ ≠ 0 := (Real.rpow_pos_of_pos ht φ).ne'
  have hp2 : (1 + ((t : ℝ) + 1)⁻¹) ^ φ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) φ).ne'
  field_simp [hC, hp1, hp2]

/-- For `C_φ ≠ 0`, the ratio of consecutive step sizes converges to `1`. -/
theorem stepSize_ratio_tendsto_one {C_φ φ : ℝ} (hC : C_φ ≠ 0) :
    Tendsto (fun t : ℕ ↦ stepSize C_φ φ t / stepSize C_φ φ (t + 1)) atTop (𝓝 1) := by
  have hs : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hc : ContinuousAt (fun x : ℝ ↦ (1 + x) ^ φ) 0 :=
    (continuousAt_const.add continuousAt_id).rpow continuousAt_const (Or.inl (by norm_num))
  have hlim : Tendsto (fun t : ℕ ↦ (1 + ((t : ℝ) + 1)⁻¹) ^ φ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hc.tendsto.comp hs
  exact hlim.congr fun t ↦ (stepSize_div_succ hC t).symm

/-- Asymptotic logarithmic derivative of the step-size schedule (`appendix.tex:1722`):
`t * (1 - stepSize C_φ φ (t - 1) / stepSize C_φ φ t) → -φ` as `t → ∞`. -/
theorem tendsto_nat_mul_one_sub_stepSize_ratio {C_φ φ : ℝ} (hC : C_φ ≠ 0) :
    Tendsto (fun t : ℕ ↦ (t : ℝ) * (1 - stepSize C_φ φ (t - 1) / stepSize C_φ φ t))
      atTop (𝓝 (-φ)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ φ) φ 0 := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using hadd.rpow_const (p := φ) (Or.inl (by norm_num))
  have hs_nhds : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
    exact inv_pos.mpr (by exact_mod_cast ht)
  have hslope : Tendsto (fun t : ℕ ↦ -(((1 + (t : ℝ)⁻¹) ^ φ - 1) / (t : ℝ)⁻¹)) atTop (𝓝 (-φ)) :=
    ((hderiv.tendsto_slope_zero_right.comp hs_nhds).neg).congr fun t ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  refine hslope.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hpred : (((t - 1 : ℕ) : ℝ) + 1) = (t : ℝ) := by
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub ht
    linarith
  have hratio : stepSize C_φ φ (t - 1) / stepSize C_φ φ t = (1 + (t : ℝ)⁻¹) ^ φ := by
    have hsplit : (t : ℝ) + 1 = (t : ℝ) * (1 + (t : ℝ)⁻¹) := by field_simp [ht_pos.ne']
    rw [stepSize_def, stepSize_def, hpred, hsplit, Real.mul_rpow ht_pos.le (by positivity)]
    have hp1 : (t : ℝ) ^ φ ≠ 0 := (Real.rpow_pos_of_pos ht_pos φ).ne'
    have hp2 : (1 + (t : ℝ)⁻¹) ^ φ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) φ).ne'
    field_simp [hC, hp1, hp2]
  rw [hratio]
  field_simp [ht_pos.ne']
  ring

/-- Explicit telescoping MVT comparison bound for negative-power sums:
for `0 ≤ α < 1` and all `t : ℕ`,
`∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-α) ≤ (1 / (1 - α)) * (t : ℝ) ^ (1 - α)`. -/
theorem sum_rpow_neg_le_div {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-α) ≤ (1 / (1 - α)) * (t : ℝ) ^ (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hstep : ∀ i : ℕ, ((i : ℝ) + 1) ^ (-α) ≤
      (1 / (1 - α)) * (((i : ℝ) + 1) ^ (1 - α) - (i : ℝ) ^ (1 - α)) := by
    intro i
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - α)) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr h1α.le).continuousOn
    have hdiff : ∀ x ∈ Set.Ioo (i : ℝ) ((i : ℝ) + 1),
        HasDerivAt (fun x : ℝ ↦ x ^ (1 - α)) ((1 - α) * x ^ (-α)) x := fun x hx ↦ by
      have hx0 : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg i) hx.1
      simpa [sub_sub_cancel_left] using Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl hx0.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - α))
      (fun x ↦ (1 - α) * x ^ (-α)) (by linarith : (i : ℝ) < (i : ℝ) + 1) hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt (Nat.cast_nonneg i) hc.1
    have hcr : ((i : ℝ) + 1) ^ (-α) ≤ c ^ (-α) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hc_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos α)
        (Real.rpow_le_rpow hc_pos.le hc.2.le hα0)
    have heq : (1 - α) * c ^ (-α) = ((i : ℝ) + 1) ^ (1 - α) - (i : ℝ) ^ (1 - α) := by
      rw [hslope]; field_simp; ring
    rw [one_div, inv_mul_eq_div, le_div_iff₀' h1α]
    exact (mul_le_mul_of_nonneg_left hcr h1α.le).trans_eq heq
  calc ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-α)
      ≤ ∑ i ∈ Finset.range t,
          (1 / (1 - α)) * (((i : ℝ) + 1) ^ (1 - α) - (i : ℝ) ^ (1 - α)) :=
        Finset.sum_le_sum fun i _ ↦ hstep i
    _ = (1 / (1 - α)) *
          ∑ i ∈ Finset.range t, (((i + 1 : ℕ) : ℝ) ^ (1 - α) - (i : ℝ) ^ (1 - α)) := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
    _ = (1 / (1 - α)) * (t : ℝ) ^ (1 - α) := by
        rw [Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ (1 - α)) t, Nat.cast_zero,
          Real.zero_rpow h1α.ne', sub_zero]

/-- Elementary integral/sum comparison bound for `α ∈ (0, 1)`:
`∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-α) ≤ C * (t : ℝ) ^ (1 - α)`. -/
theorem sum_rpow_neg_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-α) ≤ C * (t : ℝ) ^ (1 - α) :=
  ⟨1 / (1 - α), one_div_pos.mpr (sub_pos.mpr hα1), fun t _ ↦ sum_rpow_neg_le_div hα0.le hα1 t⟩

/-- Average square-root step-size bound (`\eqref{equ:B_t_local_rate_term2}`,
`appendix.tex:904–905`): for `C_φ > 0` and `φ ∈ (1/2, 1]`,
`(1 / t) * ∑_{i=0}^{t-1} √(φ_i) ≤ C * √(φ_t)` for all `t ≥ 1`. -/
theorem avg_sqrt_stepSize_le {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, Real.sqrt (stepSize C_φ φ i) ≤
        C * Real.sqrt (stepSize C_φ φ t) := by
  have hα0 : 0 ≤ φ / 2 := by linarith
  have hα1 : φ / 2 < 1 := by linarith
  have h1α : 0 < 1 - φ / 2 := sub_pos.mpr hα1
  refine ⟨(2 : ℝ) ^ (φ / 2) / (1 - φ / 2), by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsqrt_eq : ∀ n : ℕ, Real.sqrt (stepSize C_φ φ n) =
      Real.sqrt C_φ * ((n : ℝ) + 1) ^ (-(φ / 2)) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [stepSize_def, Real.sqrt_div hC.le, Real.sqrt_eq_rpow (((n : ℝ) + 1) ^ φ),
      ← Real.rpow_mul hn.le, div_eq_mul_inv, ← Real.rpow_neg hn.le]
    ring_nf
  have hsum := sum_rpow_neg_le_div hα0 hα1 t
  have hratio : (t : ℝ) ^ (-(φ / 2)) ≤ (2 : ℝ) ^ (φ / 2) * ((t : ℝ) + 1) ^ (-(φ / 2)) := by
    have hpow : ((t : ℝ) + 1) ^ (φ / 2) ≤ (2 : ℝ) ^ (φ / 2) * (t : ℝ) ^ (φ / 2) :=
      (Real.rpow_le_rpow (by positivity) (by linarith : (t : ℝ) + 1 ≤ 2 * (t : ℝ)) hα0).trans_eq
        (Real.mul_rpow (by norm_num) ht_pos.le)
    have hpos1 : 0 < (t : ℝ) ^ (φ / 2) := Real.rpow_pos_of_pos ht_pos (φ / 2)
    have hpos2 : 0 < ((t : ℝ) + 1) ^ (φ / 2) := Real.rpow_pos_of_pos (by positivity) (φ / 2)
    rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ hpos2, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hpos1]
    linarith
  have htr : (1 / (t : ℝ)) * (t : ℝ) ^ (1 - φ / 2) = (t : ℝ) ^ (-(φ / 2)) := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one, Real.rpow_neg ht_pos.le]
    field_simp [ht_pos.ne']
  calc (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, Real.sqrt (stepSize C_φ φ i)
      = (1 / (t : ℝ)) * (Real.sqrt C_φ * ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-(φ / 2))) := by
        simp_rw [hsqrt_eq, ← Finset.mul_sum]
    _ ≤ (1 / (t : ℝ)) * (Real.sqrt C_φ * ((1 / (1 - φ / 2)) * (t : ℝ) ^ (1 - φ / 2))) := by gcongr
    _ = (Real.sqrt C_φ / (1 - φ / 2)) * (t : ℝ) ^ (-(φ / 2)) := by rw [← htr]; ring
    _ ≤ (Real.sqrt C_φ / (1 - φ / 2)) *
          ((2 : ℝ) ^ (φ / 2) * ((t : ℝ) + 1) ^ (-(φ / 2))) := by gcongr
    _ = ((2 : ℝ) ^ (φ / 2) / (1 - φ / 2)) * Real.sqrt (stepSize C_φ φ t) := by
        rw [hsqrt_eq t]; ring

/-- Average inverse-weighted step-size bound (`appendix.tex:1722`):
for `C_φ > 0` and `φ ∈ (1/2, 1)`,
`(1 / t) * ∑_{i=0}^{t-1} 1 / ((i + 1) * φ_i) ≤ C / (t * φ_t)` for all `t ≥ 1`. -/
theorem avg_inv_mul_stepSize_le {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, 1 / (((i : ℝ) + 1) * stepSize C_φ φ i) ≤
        C / ((t : ℝ) * stepSize C_φ φ t) := by
  have hφ0 : 0 < φ := by linarith
  refine ⟨1 / φ, one_div_pos.mpr hφ0, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hterm : ∀ i : ℕ, 1 / (((i : ℝ) + 1) * stepSize C_φ φ i) =
      (1 / C_φ) * ((i : ℝ) + 1) ^ (-(1 - φ)) := fun i ↦ by
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    rw [stepSize_def, Real.rpow_neg hi.le, Real.rpow_sub hi, Real.rpow_one]
    have hp : ((i : ℝ) + 1) ^ φ ≠ 0 := (Real.rpow_pos_of_pos hi φ).ne'
    field_simp [hC.ne', hi.ne', hp]
  have hsum : ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-(1 - φ)) ≤ (1 / φ) * (t : ℝ) ^ φ := by
    simpa [sub_sub_cancel] using sum_rpow_neg_le_div (by linarith : 0 ≤ 1 - φ) (by linarith) t
  have hpow_le : (t : ℝ) ^ φ ≤ ((t : ℝ) + 1) ^ φ :=
    Real.rpow_le_rpow ht_pos.le (by linarith) hφ0.le
  calc (1 / (t : ℝ)) * ∑ i ∈ Finset.range t, 1 / (((i : ℝ) + 1) * stepSize C_φ φ i)
      = (1 / (t : ℝ)) * ((1 / C_φ) * ∑ i ∈ Finset.range t, ((i : ℝ) + 1) ^ (-(1 - φ))) := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ ≤ (1 / (t : ℝ)) * ((1 / C_φ) * ((1 / φ) * (t : ℝ) ^ φ)) := by gcongr
    _ ≤ (1 / (t : ℝ)) * ((1 / C_φ) * ((1 / φ) * ((t : ℝ) + 1) ^ φ)) := by gcongr
    _ = (1 / φ) / ((t : ℝ) * stepSize C_φ φ t) := by
        rw [stepSize_def]
        have hp : ((t : ℝ) + 1) ^ φ ≠ 0 := (Real.rpow_pos_of_pos (by positivity) φ).ne'
        field_simp [ht_pos.ne', hC.ne', hφ0.ne', hp]

/-- Sum of reciprocal step sizes bound (`appendix.tex:1762`):
for `C_φ > 0` and `φ ≥ 0`, `∑_{i=0}^{t-1} 1 / φ_i ≤ C * t / φ_t` for all `t ≥ 1`. -/
theorem sum_inv_stepSize_le {C_φ φ : ℝ} (hC : 0 < C_φ) (hφ0 : 0 ≤ φ) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∑ i ∈ Finset.range t, 1 / stepSize C_φ φ i ≤ C * (t : ℝ) / stepSize C_φ φ t := by
  refine ⟨1, one_pos, fun t _ ↦ ?_⟩
  have hanti : Antitone (stepSize C_φ φ) := stepSize_antitone hC.le hφ0
  calc ∑ i ∈ Finset.range t, 1 / stepSize C_φ φ i
      ≤ ∑ _i ∈ Finset.range t, 1 / stepSize C_φ φ t :=
        Finset.sum_le_sum fun i hi ↦
          one_div_le_one_div_of_le (stepSize_pos hC t)
            (hanti (Nat.le_of_lt (Finset.mem_range.mp hi)))
    _ = 1 * (t : ℝ) / stepSize C_φ φ t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end StepSizeSchedule

/-! ### 2. Chung / Leluc–Portier Lemma 3 Recursion Wrappers -/

section RecursionWrappers

/-- Convex-combination boundedness helper: if `0 ≤ α n ≤ 1` and
`v (n + 1) ≤ (1 - α n) * v n + α n * C` for all `n ≥ N`, then `v` is bounded above on `ℕ`
by a nonnegative constant. -/
private lemma exists_nonneg_bound_of_convex_rec {v α : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (hα0 : ∀ n ≥ N, 0 ≤ α n) (hα1 : ∀ n ≥ N, α n ≤ 1)
    (hrec : ∀ n ≥ N, v (n + 1) ≤ (1 - α n) * v n + α n * C) :
    ∃ M ≥ 0, ∀ n : ℕ, v n ≤ M := by
  let S : Finset ℝ := (Finset.range (N + 1)).image v ∪ {C}
  have hC_mem : C ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self C)
  let M : ℝ := S.max' ⟨C, hC_mem⟩
  have hCM : C ≤ M := Finset.le_max' S C hC_mem
  have hinit : ∀ k ≤ N, v k ≤ M := fun k hk ↦
    Finset.le_max' S (v k) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩))
  have hge : ∀ n ≥ N, v n ≤ M := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact hinit N le_rfl
    | succ k hk ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hα1 k hk))
      have h2 := mul_le_mul_of_nonneg_left hCM (hα0 k hk)
      linarith [hrec k hk]
  exact ⟨M, hC.trans hCM, fun n ↦ if hn : n ≤ N then hinit n hn else hge n (Nat.le_of_not_le hn)⟩

/-- **Leluc–Portier Lemma 3 convergence wrapper (`appendix.tex:827`)**:
if `0 ≤ u t` and `u (t + 1) ≤ (1 - c * φ_t) * u t + K * φ_t ^ 2` for `t ≥ t₀` with `C_φ > 0`,
`φ ∈ (1/2, 1]`, `c > 0`, and `K ≥ 0`, then `u t → 0` and `u` is uniformly bounded. -/
theorem tendsto_zero_of_stepSize_rec {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t)
    {C_φ φ c K : ℝ} (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hc : 0 < c) (hK : 0 ≤ K) {t₀ : ℕ}
    (hrec : ∀ t ≥ t₀, u (t + 1) ≤ (1 - c * stepSize C_φ φ t) * u t + K * stepSize C_φ φ t ^ 2) :
    Tendsto u atTop (𝓝 0) ∧ ∃ M ≥ 0, ∀ t, u t ≤ M := by
  have hRM := (isRobbinsMonroStepSize_stepSize hC hφ1 hφ2).const_mul hc
  have hα_zero : Tendsto (fun t ↦ c * stepSize C_φ φ t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (stepSize_tendsto_zero (C_φ := C_φ) (by linarith)).const_mul c
  have hα_le : ∀ᶠ t in atTop, c * stepSize C_φ φ t ≤ 1 := by
    filter_upwards [hα_zero.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  have hlim : Tendsto u atTop (𝓝 0) := by
    refine ProbabilityTheory.tendsto_zero_of_contraction_perturbation hu hRM.nonneg
      (fun t ↦ mul_nonneg hK (sq_nonneg _)) hRM.not_summable hα_le tendsto_const_nhds
      ((summable_stepSize_sq hC hφ1).mul_left K) ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simpa only [mul_zero, add_zero] using hrec t ht
  refine ⟨hlim, ?_⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  let S : Finset ℝ := (Finset.range N).image u ∪ {1}
  have h1_mem : (1 : ℝ) ∈ S := Finset.mem_union_right _ (Finset.mem_singleton_self 1)
  let M : ℝ := S.max' ⟨1, h1_mem⟩
  have h1M : (1 : ℝ) ≤ M := Finset.le_max' S 1 h1_mem
  refine ⟨M, by linarith, fun t ↦ ?_⟩
  by_cases ht : t < N
  · exact Finset.le_max' S (u t) (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩))
  · exact (hN t (Nat.le_of_not_lt ht)).le.trans h1M

/-- **General subharmonic Chung / Leluc–Portier rate (`appendix.tex:1463–1468`)**:
for `C_φ > 0`, `φ ∈ (0, 1)`, `c > 0`, `K ≥ 0`, and any real exponent `p`, if `0 ≤ u t` and
`u (t + 1) ≤ (1 - c * φ_t) * u t + K * φ_t ^ (p + 1)` for `t ≥ t₀`, then
`∃ M ≥ 0, ∀ t, u t ≤ M * (stepSize C_φ φ t) ^ p`. -/
theorem exists_bound_stepSize_pow_of_rec {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t)
    {C_φ φ c K p : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hc : 0 < c) (hK : 0 ≤ K) {t₀ : ℕ}
    (hrec : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - c * stepSize C_φ φ t) * u t + K * (stepSize C_φ φ t) ^ (p + 1)) :
    ∃ M ≥ 0, ∀ t, u t ≤ M * (stepSize C_φ φ t) ^ p := by
  let a : ℕ → ℝ := stepSize C_φ φ
  have ha_pos : ∀ t, 0 < a t := stepSize_pos hC
  let s : ℕ → ℝ := fun t ↦ ((t : ℝ) + 1)⁻¹
  have hs_pos : ∀ t, 0 < s t := fun t ↦ inv_pos.mpr (by positivity)
  have htop : Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hs_tendsto : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp htop, Eventually.of_forall hs_pos⟩
  have hratio_pow : ∀ t, (a t / a (t + 1)) ^ p = (1 + s t) ^ (φ * p) := fun t ↦ by
    rw [stepSize_div_succ hC.ne' t, ← Real.rpow_mul (by positivity)]
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (φ * p)) (φ * p) 0 := by
    have hadd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
    simpa using hadd.rpow_const (p := φ * p) (Or.inl (by norm_num))
  have hslope_s : Tendsto (fun t ↦ ((1 + s t) ^ (φ * p) - 1) / s t) atTop (𝓝 (φ * p)) :=
    (hderiv.tendsto_slope_zero_right.comp hs_tendsto).congr fun t ↦ by
      simp [smul_eq_mul, div_eq_inv_mul]
  have hsa_zero : Tendsto (fun t ↦ s t / a t) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun t : ℕ ↦ C_φ⁻¹ * ((t : ℝ) + 1) ^ (-(1 - φ))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hφ1)).comp htop).const_mul C_φ⁻¹
    refine hrpow.congr fun t ↦ ?_
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    rw [show -(1 - φ) = φ - 1 by ring, Real.rpow_sub ht, Real.rpow_one]
    dsimp [s, a]
    rw [stepSize_def]
    field_simp [hC.ne', ht.ne', (Real.rpow_pos_of_pos ht φ).ne']
  have hratio_one : Tendsto (fun t ↦ (a t / a (t + 1)) ^ p) atTop (𝓝 1) := by
    have hc_rpow : ContinuousAt (fun x : ℝ ↦ x ^ p) 1 :=
      continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
    simpa [Function.comp_def, a] using
      hc_rpow.tendsto.comp (stepSize_ratio_tendsto_one (φ := φ) hC.ne')
  have hq_zero : Tendsto (fun t ↦ ((a t / a (t + 1)) ^ p - 1) / a t) atTop (𝓝 0) := by
    have hprod := hslope_s.mul hsa_zero
    rw [mul_zero] at hprod
    refine hprod.congr fun t ↦ ?_
    rw [hratio_pow t]
    field_simp [(hs_pos t).ne', (ha_pos t).ne']
  have hlim_c :
      Tendsto (fun t ↦ (1 - (a t / a (t + 1)) ^ p * (1 - c * a t)) / a t) atTop (𝓝 c) := by
    have hcomb := (hratio_one.const_mul c).sub hq_zero
    rw [mul_one, sub_zero] at hcomb
    refine hcomb.congr fun t ↦ ?_
    field_simp [(ha_pos t).ne']; ring
  have hev_c := hlim_c.eventually (lt_mem_nhds (half_lt_self hc))
  have hev_r2 := hratio_one.eventually (gt_mem_nhds one_lt_two)
  have hev_a : ∀ᶠ t in atTop, c * a t < 1 := by
    have hca : Tendsto (fun t ↦ c * a t) atTop (𝓝 0) := by
      simpa only [mul_zero] using (stepSize_tendsto_zero (C_φ := C_φ) hφ0).const_mul c
    exact hca.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ :=
    (eventually_ge_atTop t₀ |>.and (hev_c.and (hev_r2.and hev_a))).exists_forall_of_atTop
  let w : ℕ → ℝ := fun t ↦ u t / (a t) ^ p
  obtain ⟨M, hM0, hM⟩ := exists_nonneg_bound_of_convex_rec
    (v := w) (α := fun t ↦ (c / 2) * a t) (C := 4 * K / c) (N := N) (by positivity)
    (fun t _ ↦ mul_nonneg (half_pos hc).le (ha_pos t).le)
    (fun t ht ↦ by linarith [(hN t ht).2.2.2])
    (fun t ht ↦ by
      obtain ⟨ht₀, hc_lt, hr_lt, _⟩ := hN t ht
      have hat := ha_pos t; have hat1 := ha_pos (t + 1)
      have hap : 0 < (a t) ^ p := Real.rpow_pos_of_pos hat p
      have hap1 : 0 < (a (t + 1)) ^ p := Real.rpow_pos_of_pos hat1 p
      have hcoeff : (a t / a (t + 1)) ^ p * (1 - c * a t) ≤ 1 - (c / 2) * a t := by
        have hm := mul_lt_mul_of_pos_right hc_lt hat
        rw [div_mul_cancel₀ _ hat.ne'] at hm; linarith
      have hterm1 : (1 - c * a t) * u t / (a (t + 1)) ^ p =
          ((a t / a (t + 1)) ^ p * (1 - c * a t)) * w t := by
        rw [Real.div_rpow hat.le hat1.le]; dsimp [w]; field_simp [hap.ne', hap1.ne']
      have hterm2 : K * (a t) ^ (p + 1) / (a (t + 1)) ^ p =
          (a t / a (t + 1)) ^ p * (K * a t) := by
        rw [Real.rpow_add_one hat.ne' p, Real.div_rpow hat.le hat1.le]; field_simp [hap1.ne']
      calc w (t + 1)
          ≤ ((1 - c * a t) * u t + K * (a t) ^ (p + 1)) / (a (t + 1)) ^ p :=
            div_le_div_of_nonneg_right (hrec t ht₀) hap1.le
        _ = ((a t / a (t + 1)) ^ p * (1 - c * a t)) * w t +
              (a t / a (t + 1)) ^ p * (K * a t) := by rw [add_div, hterm1, hterm2]
        _ ≤ (1 - (c / 2) * a t) * w t + 2 * (K * a t) := by
            have h1 := mul_le_mul_of_nonneg_right hcoeff (div_nonneg (hu t) hap.le)
            have h2 := mul_le_mul_of_nonneg_right hr_lt.le (mul_nonneg hK hat.le)
            linarith
        _ = (1 - (c / 2) * a t) * w t + ((c / 2) * a t) * (4 * K / c) := by
            field_simp [hc.ne']; ring)
  exact ⟨M, hM0, fun t ↦ (div_le_iff₀ (Real.rpow_pos_of_pos (ha_pos t) p)).mp (hM t)⟩

/-- **Harmonic Chung rate wrapper (`φ = 1`)**:
for `C_φ > 0`, `0 < q < c * C_φ`, `K ≥ 0`, if `0 ≤ u t` and
`u (t + 1) ≤ (1 - c * stepSize C_φ 1 t) * u t + K * (stepSize C_φ 1 t) ^ (q + 1)` for `t ≥ t₀`,
then `∃ M ≥ 0, ∀ t, u t ≤ M * (stepSize C_φ 1 t) ^ q`. -/
theorem exists_bound_stepSize_one_pow_of_rec {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t)
    {C_φ c K q : ℝ} (hC : 0 < C_φ) (hq : 0 < q) (hμ : q < c * C_φ) (hK : 0 ≤ K) {t₀ : ℕ}
    (hrec : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - c * stepSize C_φ 1 t) * u t + K * (stepSize C_φ 1 t) ^ (q + 1)) :
    ∃ M ≥ 0, ∀ t, u t ≤ M * (stepSize C_φ 1 t) ^ q := by
  have hrec' : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - (c * C_φ) / ((t : ℝ) + 1)) * u t +
        (K * C_φ ^ (q + 1)) / ((t : ℝ) + 1) ^ (1 + q) := fun t ht ↦ by
    have hstep := hrec t ht
    have h1 : c * stepSize C_φ 1 t = (c * C_φ) / ((t : ℝ) + 1) := by
      rw [stepSize_def, Real.rpow_one]; ring
    have h2 : K * (stepSize C_φ 1 t) ^ (q + 1) =
        (K * C_φ ^ (q + 1)) / ((t : ℝ) + 1) ^ (1 + q) := by
      rw [stepSize_def, Real.rpow_one, Real.div_rpow hC.le (by positivity), add_comm 1 q]; ring
    rwa [h1, h2] at hstep
  obtain ⟨M', hM'0, hM'⟩ := ProbabilityTheory.chung_rate_harmonic_bigO hu one_pos hq hμ
    (mul_nonneg hK (Real.rpow_nonneg hC.le (q + 1))) hrec'
  refine ⟨M' / C_φ ^ q, div_nonneg hM'0 (Real.rpow_nonneg hC.le q), fun t ↦ ?_⟩
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hCq : 0 < C_φ ^ q := Real.rpow_pos_of_pos hC q
  have htq : 0 < ((t : ℝ) + 1) ^ q := Real.rpow_pos_of_pos ht q
  rw [stepSize_def, Real.rpow_one, Real.div_rpow hC.le ht.le,
    show (M' / C_φ ^ q) * (C_φ ^ q / ((t : ℝ) + 1) ^ q) = M' / ((t : ℝ) + 1) ^ q by
      field_simp [hCq.ne', htq.ne'],
    le_div_iff₀' htq]
  exact hM' t

/-- **Lemma 4.2 recursion rate (`\eqref{equ:indicator_x_bound}`, `appendix.tex:893–901`)**:
if `0 ≤ u t` and `u (t + 1) ≤ (1 - c * φ_t) * u t + K * φ_t ^ 2` for `t ≥ t₀` with `C_φ > 0`,
`K ≥ 0`, and either (`φ ∈ (1/2, 1)` and `c > 0`) or (`φ = 1` and `c * C_φ > 1`), then
`∃ M ≥ 0, ∀ t, u t ≤ M * stepSize C_φ φ t`. -/
theorem exists_bound_stepSize_of_rec {u : ℕ → ℝ} (hu : ∀ t, 0 ≤ u t)
    {C_φ φ c K : ℝ} (hC : 0 < C_φ) (hK : 0 ≤ K) {t₀ : ℕ}
    (hregime : ((1 / 2 < φ ∧ φ < 1) ∧ 0 < c) ∨ (φ = 1 ∧ 1 < c * C_φ))
    (hrec : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - c * stepSize C_φ φ t) * u t + K * stepSize C_φ φ t ^ 2) :
    ∃ M ≥ 0, ∀ t, u t ≤ M * stepSize C_φ φ t := by
  rcases hregime with ⟨⟨hφ1, hφ2⟩, hc⟩ | ⟨rfl, hμ⟩
  · exact ProbabilityTheory.chung_rate_subharmonic_bigO hu hC one_pos (by linarith) hφ2 hc hK hrec
  · obtain ⟨M, hM0, hM⟩ := exists_bound_stepSize_one_pow_of_rec hu hC one_pos hμ hK
      (fun t ht ↦ by simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hrec t ht)
    exact ⟨M, hM0, fun t ↦ by simpa only [Real.rpow_one] using hM t⟩

end RecursionWrappers

/-! ### 3. Scalar Product-Sum Bounds (Na et al. Lemma B.3 & Lemma B.13) -/

section ScalarProductSums

/-- Ordered scalar damping product `∏ l ∈ Finset.Ico i j, (1 - φ_seq l * lam)`. -/
def scalarStepProd (φ_seq : ℕ → ℝ) (lam : ℝ) (i j : ℕ) : ℝ :=
  ∏ l ∈ Finset.Ico i j, (1 - φ_seq l * lam)

/-- Definitional expansion of `scalarStepProd`. -/
theorem scalarStepProd_def (φ_seq : ℕ → ℝ) (lam : ℝ) (i j : ℕ) :
    scalarStepProd φ_seq lam i j = ∏ l ∈ Finset.Ico i j, (1 - φ_seq l * lam) :=
  rfl

/-- Empty-interval identity `scalarStepProd φ_seq lam i i = 1`. -/
@[simp, grind =]
theorem scalarStepProd_self (φ_seq : ℕ → ℝ) (lam : ℝ) (i : ℕ) :
    scalarStepProd φ_seq lam i i = 1 := by
  simp [scalarStepProd_def]

/-- When `j ≤ i`, `Finset.Ico i j` is empty and `scalarStepProd φ_seq lam i j = 1`. -/
theorem scalarStepProd_of_ge (φ_seq : ℕ → ℝ) (lam : ℝ) {i j : ℕ} (hji : j ≤ i) :
    scalarStepProd φ_seq lam i j = 1 := by
  rw [scalarStepProd_def, Finset.Ico_eq_empty_of_le hji, Finset.prod_empty]

/-- Right-endpoint recurrence for `scalarStepProd`. -/
theorem scalarStepProd_succ_right (φ_seq : ℕ → ℝ) (lam : ℝ) {i j : ℕ} (hij : i ≤ j) :
    scalarStepProd φ_seq lam i (j + 1) = scalarStepProd φ_seq lam i j * (1 - φ_seq j * lam) := by
  rw [scalarStepProd_def, scalarStepProd_def, Finset.prod_Ico_succ_top hij]

/-- Multiplicative splitting of `scalarStepProd` at an intermediate index `i ≤ k ≤ j`. -/
theorem scalarStepProd_mul_split (φ_seq : ℕ → ℝ) (lam : ℝ) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k ≤ j) :
    scalarStepProd φ_seq lam i k * scalarStepProd φ_seq lam k j =
      scalarStepProd φ_seq lam i j := by
  rw [scalarStepProd_def, scalarStepProd_def, scalarStepProd_def,
    Finset.prod_Ico_consecutive _ hik hkj]

/-- Nonnegativity of `scalarStepProd` when `φ_seq l * lam ≤ 1` on `Finset.Ico i j`. -/
theorem scalarStepProd_nonneg {φ_seq : ℕ → ℝ} {lam : ℝ} {i j : ℕ}
    (h : ∀ l ∈ Finset.Ico i j, φ_seq l * lam ≤ 1) :
    0 ≤ scalarStepProd φ_seq lam i j :=
  Finset.prod_nonneg fun l hl ↦ sub_nonneg.mpr (h l hl)

/-- Exponential damping upper bound for `scalarStepProd` via `ProbabilityTheory.stepClock`. -/
theorem scalarStepProd_le_exp {φ_seq : ℕ → ℝ} {lam : ℝ} {i j : ℕ}
    (hij : i ≤ j) (h : ∀ l ∈ Finset.Ico i j, φ_seq l * lam ≤ 1) :
    scalarStepProd φ_seq lam i j ≤
      Real.exp (-lam * (ProbabilityTheory.stepClock φ_seq j -
        ProbabilityTheory.stepClock φ_seq i)) := by
  have hbound := ProbabilityTheory.prod_one_sub_mul_le_exp_neg_stepClock_sub hij
    (fun l hl ↦ by simpa only [mul_comm] using h l hl)
  simpa only [scalarStepProd_def, mul_comm lam] using hbound

/-- **Na et al. Lemma B.3 product-sum bound (`appendix.tex:1746–1764`)**:
for `C_φ > 0`, `φ ∈ (0, 1)`, `lam > 0`, `m ≥ 1`, and `p ≥ 1`,
`∑_{k=0}^{t} (∏_{l=k+1}^{t} |1 - φ_l lam| ^ m) * φ_k ^ p ≤ M * φ_t ^ (p - 1)` for all `t : ℕ`. -/
theorem na_product_sum_bound {C_φ φ lam p : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hlam : 0 < lam) {m : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ M > 0, ∀ t : ℕ,
      ∑ k ∈ Finset.range (t + 1),
        (∏ l ∈ Finset.Ico (k + 1) (t + 1), |1 - stepSize C_φ φ l * lam| ^ m) *
          (stepSize C_φ φ k) ^ p ≤
        M * (stepSize C_φ φ t) ^ (p - 1) := by
  let a : ℕ → ℝ := stepSize C_φ φ
  let u : ℕ → ℝ := fun t ↦
    ∑ k ∈ Finset.range (t + 1),
      (∏ l ∈ Finset.Ico (k + 1) (t + 1), |1 - a l * lam| ^ m) * (a k) ^ p
  have hu_nn : ∀ t, 0 ≤ u t := fun t ↦
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) m)
        (Real.rpow_nonneg (stepSize_nonneg hC.le k) p)
  have hu_rec : ∀ t, u (t + 1) = |1 - a (t + 1) * lam| ^ m * u t + (a (t + 1)) ^ p := fun t ↦ by
    dsimp [u]
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))]
    ring
  have ha_zero : Tendsto (fun t ↦ a (t + 1) * lam) atTop (𝓝 0) := by
    simpa [Function.comp_def, a] using
      ((stepSize_tendsto_zero (C_φ := C_φ) hφ0).comp (tendsto_add_atTop_nat 1)).mul_const lam
  have hev1 : ∀ᶠ t in atTop, a (t + 1) * lam ≤ 1 := by
    filter_upwards [ha_zero.eventually (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  have hev2 : ∀ᶠ t in atTop, a t / a (t + 1) ≤ 2 := by
    filter_upwards [(stepSize_ratio_tendsto_one (φ := φ) hC.ne').eventually
      (gt_mem_nhds one_lt_two)] with t ht using ht.le
  obtain ⟨t₀, ht₀⟩ := (hev1.and hev2).exists_forall_of_atTop
  have hanti : Antitone a := stepSize_antitone hC.le hφ0.le
  have hrec : ∀ t ≥ t₀,
      u (t + 1) ≤ (1 - (lam / 2) * a t) * u t + 1 * (a t) ^ ((p - 1) + 1) := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := ht₀ t ht
    have hat1 : 0 < a (t + 1) := stepSize_pos hC (t + 1)
    have hnonneg : 0 ≤ 1 - a (t + 1) * lam := sub_nonneg.mpr h1
    have hpow_le : |1 - a (t + 1) * lam| ^ m ≤ 1 - (lam / 2) * a t := by
      rw [abs_of_nonneg hnonneg]
      have hm_le := pow_le_of_le_one hnonneg (by linarith [mul_pos hat1 hlam])
        (Nat.one_le_iff_ne_zero.mp hm)
      have ha_half : a t / 2 ≤ a (t + 1) := by linarith [(div_le_iff₀ hat1).mp h2]
      nlinarith
    have hterm_le : (a (t + 1)) ^ p ≤ (a t) ^ p :=
      Real.rpow_le_rpow hat1.le (hanti (Nat.le_succ t)) (by linarith)
    rw [hu_rec t, one_mul, sub_add_cancel]
    have hmul_le := mul_le_mul_of_nonneg_right hpow_le (hu_nn t)
    linarith
  obtain ⟨M₀, hM₀, hbound⟩ := exists_bound_stepSize_pow_of_rec hu_nn hC hφ0 hφ1 (half_pos hlam)
    zero_le_one hrec
  refine ⟨M₀ + 1, by linarith, fun t ↦ ?_⟩
  have hpos : 0 ≤ (a t) ^ (p - 1) := Real.rpow_nonneg (stepSize_nonneg hC.le t) (p - 1)
  nlinarith [hbound t]

/-- Quadratic remainder bound for a finite product of linear factors:
if `0 ≤ x` and `0 ≤ σ k`, `x * σ k ≤ 1` for all `k ∈ F`, then
`|∏ k ∈ F, (1 - x * σ k) - (1 - x * ∑ k ∈ F, σ k)| ≤ (1 / 2) * x ^ 2 * (∑ k ∈ F, σ k) ^ 2`. -/
private lemma abs_prod_one_sub_sub_linear_le {α : Type*} (F : Finset α)
    {σ : α → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hσ : ∀ k ∈ F, 0 ≤ σ k) (hxσ : ∀ k ∈ F, x * σ k ≤ 1) :
    |∏ k ∈ F, (1 - x * σ k) - (1 - x * ∑ k ∈ F, σ k)| ≤
      (1 / 2) * x ^ 2 * (∑ k ∈ F, σ k) ^ 2 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    have hσF : ∀ k ∈ F, 0 ≤ σ k := fun k hk ↦ hσ k (Finset.mem_insert_of_mem hk)
    have hxσF : ∀ k ∈ F, x * σ k ≤ 1 := fun k hk ↦ hxσ k (Finset.mem_insert_of_mem hk)
    have hσa : 0 ≤ σ a := hσ a (Finset.mem_insert_self a F)
    have hxσa : x * σ a ≤ 1 := hxσ a (Finset.mem_insert_self a F)
    have hSF : 0 ≤ ∑ k ∈ F, σ k := Finset.sum_nonneg hσF
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P := ∏ k ∈ F, (1 - x * σ k)
    set S := ∑ k ∈ F, σ k
    rw [show (1 - x * σ a) * P - (1 - x * (σ a + S)) =
      x ^ 2 * (σ a * S) + (1 - x * σ a) * (P - (1 - x * S)) by ring]
    have h1a0 : 0 ≤ 1 - x * σ a := sub_nonneg.mpr hxσa
    have h1a1 : 1 - x * σ a ≤ 1 := by nlinarith
    calc |x ^ 2 * (σ a * S) + (1 - x * σ a) * (P - (1 - x * S))|
        ≤ |x ^ 2 * (σ a * S)| + |(1 - x * σ a) * (P - (1 - x * S))| := abs_add_le _ _
      _ = x ^ 2 * (σ a * S) + (1 - x * σ a) * |P - (1 - x * S)| := by
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg x) (mul_nonneg hσa hSF)),
            abs_mul, abs_of_nonneg h1a0]
      _ ≤ x ^ 2 * (σ a * S) + 1 * ((1 / 2) * x ^ 2 * S ^ 2) := by
          have hmul := mul_le_mul h1a1 (ih hσF hxσF) (abs_nonneg _) zero_le_one
          linarith
      _ ≤ (1 / 2) * x ^ 2 * (σ a + S) ^ 2 := by
          have hsq : 0 ≤ (1 / 2) * x ^ 2 * (σ a) ^ 2 := by positivity
          linarith [show (1 / 2) * x ^ 2 * (σ a + S) ^ 2 =
            x ^ 2 * (σ a * S) + 1 * ((1 / 2) * x ^ 2 * S ^ 2) + (1 / 2) * x ^ 2 * (σ a) ^ 2
            by ring]

/-- Extending an eventual multiplicative upper bound `f t ≤ M₀ * g t` to all `t ≥ 1` when
`g t > 0` for all `t ≥ 1`. -/
private lemma exists_pos_bound_of_eventually {f g : ℕ → ℝ} (hg : ∀ t : ℕ, 1 ≤ t → 0 < g t)
    {M₀ : ℝ} (hM₀ : 0 < M₀) (hev : ∀ᶠ t in atTop, f t ≤ M₀ * g t) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t → f t ≤ C * g t := by
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  let S : Finset ℝ := {M₀} ∪ (Finset.Ico 1 N).image (fun t ↦ f t / g t)
  have hmem : M₀ ∈ S := Finset.mem_union_left _ (Finset.mem_singleton_self M₀)
  let C : ℝ := S.max' ⟨M₀, hmem⟩
  have hM₀C : M₀ ≤ C := Finset.le_max' S M₀ hmem
  refine ⟨C, lt_of_lt_of_le hM₀ hM₀C, fun t ht ↦ ?_⟩
  by_cases htN : N ≤ t
  · exact (hN t htN).trans (mul_le_mul_of_nonneg_right hM₀C (hg t ht).le)
  · have hmemt : f t / g t ∈ S := Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨t, Finset.mem_Ico.mpr ⟨ht, Nat.lt_of_not_le htN⟩, rfl⟩)
    exact (div_le_iff₀ (hg t ht)).mp (Finset.le_max' S _ hmemt)

/-- **Lemma B.13 (`\label{aux:lem3}`, `appendix.tex:1703–1713`)**:
full three-regime asymptotic rate (`φ ∈ (0, 1/2)`, `φ = 1/2`, `φ ∈ (1/2, 1)`) for the weighted
product sum with positive sequences `ϕ`, `σ`, and perturbed polynomial step-size sequence
`φ_seq i = c_φ / (i + 1) ^ φ + o(1 / (i + 1) ^ φ)`. -/
theorem weighted_prod_sum_rate {l : ℕ} (hl : 1 ≤ l) {ϕ φ_seq : ℕ → ℝ} {σ : Fin l → ℝ}
    {c_ϕ c_φ φ : ℝ}
    (hϕ_pos : ∀ i, 0 < ϕ i) (hc_ϕ : c_ϕ < 0)
    (hϕ_lim : Tendsto (fun i : ℕ ↦ (i : ℝ) * (1 - ϕ (i - 1) / ϕ i)) atTop (𝓝 c_ϕ))
    (hσ_pos : ∀ k, 0 < σ k)
    (hφ_pos : ∀ i, 0 < φ_seq i) (hc_φ : 0 < c_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1)
    (hφ_asymp :
      Asymptotics.IsLittleO atTop
        (fun i : ℕ ↦ φ_seq i - c_φ / ((i : ℝ) + 1) ^ φ)
        (fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ φ)) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      |(1 / ϕ t) *
          ∑ i ∈ Finset.range (t + 1),
            (∏ j ∈ Finset.Ico (i + 1) (t + 1), ∏ k : Fin l, (1 - φ_seq j * σ k)) *
              φ_seq i * ϕ i -
          1 / (∑ k : Fin l, σ k)| ≤
        C *
          if φ < 1 / 2 then φ_seq t
          else if φ = 1 / 2 then
            (1 / 2 - (c_ϕ / c_φ ^ 2) / (∑ k : Fin l, σ k) ^ 2) * φ_seq t
          else
            (-c_ϕ / (∑ k : Fin l, σ k) ^ 2) * (1 / ((t : ℝ) * φ_seq t)) := by
  let s : ℝ := ∑ k : Fin l, σ k
  have hs_pos : 0 < s := Finset.sum_pos (fun k _ ↦ hσ_pos k) ⟨⟨0, hl⟩, Finset.mem_univ _⟩
  have hneg_cϕ : 0 < -c_ϕ := neg_pos.mpr hc_ϕ
  let A : ℕ → ℝ := fun j ↦ ∏ k : Fin l, (1 - φ_seq j * σ k)
  let S : ℕ → ℝ := fun t ↦
    (1 / ϕ t) *
      ∑ i ∈ Finset.range (t + 1), (∏ j ∈ Finset.Ico (i + 1) (t + 1), A j) * φ_seq i * ϕ i
  let e : ℕ → ℝ := fun t ↦ S t - 1 / s
  let u : ℕ → ℝ := fun t ↦ |e t|
  let a : ℕ → ℝ := stepSize c_φ φ
  have hS_rec : ∀ t, S (t + 1) = (ϕ t / ϕ (t + 1)) * A (t + 1) * S t + φ_seq (t + 1) := fun t ↦ by
    dsimp [S]
    rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul, mul_add]
    have hlast : 1 / ϕ (t + 1) * (φ_seq (t + 1) * ϕ (t + 1)) = φ_seq (t + 1) := by
      field_simp [(hϕ_pos (t + 1)).ne']
    have hsplit : ∑ i ∈ Finset.range (t + 1),
        (∏ j ∈ Finset.Ico (i + 1) (t + 2), A j) * φ_seq i * ϕ i =
        A (t + 1) * ∑ i ∈ Finset.range (t + 1),
          (∏ j ∈ Finset.Ico (i + 1) (t + 1), A j) * φ_seq i * ϕ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.prod_Ico_succ_top (Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))]
      ring
    rw [hlast, hsplit]; field_simp [(hϕ_pos t).ne', (hϕ_pos (t + 1)).ne']
  have he_rec : ∀ t, e (t + 1) = (ϕ t / ϕ (t + 1)) * A (t + 1) * e t +
      (1 / s) * ((ϕ t / ϕ (t + 1) - 1) * A (t + 1) + (A (t + 1) - (1 - s * φ_seq (t + 1)))) :=
    fun t ↦ by dsimp [e]; rw [hS_rec t]; field_simp [hs_pos.ne']; ring
  -- Asymptotic equivalence `φ_seq i / a i → 1`
  have hφ_ratio : Tendsto (fun i : ℕ ↦ φ_seq i / a i) atTop (𝓝 1) := by
    have h0 := (Asymptotics.isLittleO_iff_tendsto fun (i : ℕ) h ↦
      (one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1) φ)).ne' h
      |>.elim).mp hφ_asymp
    have h1 : Tendsto (fun i : ℕ ↦ (φ_seq i - a i) / a i) atTop (𝓝 0) := by
      have hdiv := h0.div_const c_φ
      rw [zero_div] at hdiv
      refine hdiv.congr fun i ↦ ?_
      have hp : ((i : ℝ) + 1) ^ φ ≠ 0 :=
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1) φ).ne'
      dsimp only [a]; rw [stepSize_def]; field_simp [hc_φ.ne', hp]
    have h2 := h1.const_add 1
    rw [add_zero] at h2
    refine h2.congr fun i ↦ ?_
    have hai : a i ≠ 0 := (stepSize_pos hc_φ i).ne'
    field_simp [hai]; ring
  have hφ_shift_ratio : Tendsto (fun t : ℕ ↦ φ_seq (t + 1) / a t) atTop (𝓝 1) := by
    have hmul := (hφ_ratio.comp (tendsto_add_atTop_nat 1)).mul
      ((stepSize_ratio_tendsto_one (φ := φ) hc_φ.ne').inv₀ one_ne_zero)
    rw [inv_one, mul_one] at hmul
    refine hmul.congr fun t ↦ ?_
    dsimp only [Function.comp_def, a]
    field_simp [(stepSize_pos hc_φ t).ne', (stepSize_pos hc_φ (t + 1)).ne']
  have hφ_zero : Tendsto (fun t ↦ φ_seq (t + 1)) atTop (𝓝 0) := by
    have hprod := hφ_shift_ratio.mul (stepSize_tendsto_zero (C_φ := c_φ) hφ0)
    rw [one_mul] at hprod
    refine hprod.congr fun t ↦ ?_
    dsimp only [a]
    field_simp [(stepSize_pos hc_φ t).ne']
  have hϕ_shift : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * (1 - ϕ t / ϕ (t + 1))) atTop (𝓝 c_ϕ) :=
    (hϕ_lim.comp (tendsto_add_atTop_nat 1)).congr fun t ↦ by simp
  have hev_ϕ : ∀ᶠ t : ℕ in atTop,
      0 < ϕ t / ϕ (t + 1) - 1 ∧ ϕ t / ϕ (t + 1) - 1 < (2 * (-c_ϕ)) / ((t : ℝ) + 1) := by
    filter_upwards [hϕ_shift.eventually (Ioo_mem_nhds (by linarith : 2 * c_ϕ < c_ϕ) hc_ϕ)] with t ht
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    exact ⟨by nlinarith [ht.2], (lt_div_iff₀ ht1).mpr (by nlinarith [ht.1])⟩
  have hev_φ_bounds : ∀ᶠ t : ℕ in atTop,
      (1 / 2) * a t ≤ φ_seq (t + 1) ∧ φ_seq (t + 1) ≤ 2 * a t ∧
      (1 / 2) * a t ≤ φ_seq t ∧ φ_seq t ≤ 2 * a t := by
    have h1 := hφ_shift_ratio.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)
    have h2 := hφ_ratio.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) one_lt_two)
    filter_upwards [h1, h2] with t ⟨h1l, h1u⟩ ⟨h2l, h2u⟩
    have hat : 0 < a t := stepSize_pos hc_φ t
    exact ⟨by linarith [(lt_div_iff₀ hat).mp h1l], by linarith [(div_lt_iff₀ hat).mp h1u],
      by linarith [(lt_div_iff₀ hat).mp h2l], by linarith [(div_lt_iff₀ hat).mp h2u]⟩
  have hev_sφ : ∀ᶠ t : ℕ in atTop, s * φ_seq (t + 1) ≤ 1 / 2 := by
    have h := hφ_zero.const_mul s; rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht
    exact ht.le
  have hev_inv_le_φ : ∀ᶠ t : ℕ in atTop,
      (2 * (-c_ϕ)) / ((t : ℝ) + 1) ≤ (s / 4) * φ_seq (t + 1) := by
    have htop := (tendsto_mul_stepSize_atTop hc_φ hφ1).eventually
      (eventually_ge_atTop (16 * (-c_ϕ) / s))
    filter_upwards [htop, hev_φ_bounds] with t ht hφb
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hta : 16 * (-c_ϕ) / s ≤ ((t : ℝ) + 1) * a t :=
      ht.trans (mul_le_mul_of_nonneg_right (by linarith) (stepSize_nonneg hc_φ.le t))
    have h1 : (2 * (-c_ϕ)) / ((t : ℝ) + 1) ≤ (s / 8) * a t := by
      rw [div_le_iff₀ ht1]
      have hmul := (div_le_iff₀ hs_pos).mp hta
      nlinarith
    nlinarith [hφb.1]
  have hev_u_rec : ∀ᶠ t : ℕ in atTop,
      u (t + 1) ≤ (1 - (s / 4) * a t) * u t +
        (1 / s) * ((2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2) := by
    filter_upwards [hev_ϕ, hev_φ_bounds, hev_sφ, hev_inv_le_φ] with t hϕb hφb hsφ hinv
    have hφσ : ∀ k ∈ (Finset.univ : Finset (Fin l)), 0 ≤ σ k ∧ φ_seq (t + 1) * σ k ≤ 1 := by
      intro k _
      have hk_le : σ k ≤ s := Finset.single_le_sum (fun j _ ↦ (hσ_pos j).le) (Finset.mem_univ k)
      exact ⟨(hσ_pos k).le, by nlinarith [hφ_pos (t + 1)]⟩
    have hA_nn : 0 ≤ A (t + 1) := Finset.prod_nonneg fun k hk ↦ sub_nonneg.mpr (hφσ k hk).2
    have hA_le1 : A (t + 1) ≤ 1 := Finset.prod_le_one₀
      (fun k hk ↦ sub_nonneg.mpr (hφσ k hk).2)
      (fun k _ ↦ by linarith [mul_pos (hφ_pos (t + 1)) (hσ_pos k)])
    have hR := abs_prod_one_sub_sub_linear_le Finset.univ (hφ_pos (t + 1)).le
      (fun k hk ↦ (hφσ k hk).1) (fun k hk ↦ (hφσ k hk).2)
    have hA_upper : A (t + 1) ≤ 1 - (3 / 4) * s * φ_seq (t + 1) := by
      have h1 : A (t + 1) - (1 - s * φ_seq (t + 1)) ≤ (1 / 2) * (φ_seq (t + 1)) ^ 2 * s ^ 2 := by
        simpa [A, s, mul_comm s] using (le_abs_self _).trans hR
      nlinarith [mul_nonneg hs_pos.le (hφ_pos (t + 1)).le]
    have hcontr_nn : 0 ≤ (ϕ t / ϕ (t + 1)) * A (t + 1) :=
      mul_nonneg (div_nonneg (hϕ_pos t).le (hϕ_pos (t + 1)).le) hA_nn
    have hcontr_le : (ϕ t / ϕ (t + 1)) * A (t + 1) ≤ 1 - (s / 4) * a t := by
      have h1 : (ϕ t / ϕ (t + 1)) * A (t + 1) ≤
          (1 + (2 * (-c_ϕ)) / ((t : ℝ) + 1)) * (1 - (3 / 4) * s * φ_seq (t + 1)) := by
        calc (ϕ t / ϕ (t + 1)) * A (t + 1)
            = (1 + (ϕ t / ϕ (t + 1) - 1)) * A (t + 1) := by ring
          _ ≤ (1 + (2 * (-c_ϕ)) / ((t : ℝ) + 1)) * A (t + 1) :=
              mul_le_mul_of_nonneg_right (by linarith [hϕb.2]) hA_nn
          _ ≤ (1 + (2 * (-c_ϕ)) / ((t : ℝ) + 1)) * (1 - (3 / 4) * s * φ_seq (t + 1)) :=
              mul_le_mul_of_nonneg_left hA_upper (by positivity)
      have hφt1 : 0 < φ_seq (t + 1) := hφ_pos (t + 1)
      have h3 : 0 ≤ ((2 * (-c_ϕ)) / ((t : ℝ) + 1)) * ((3 / 4) * s * φ_seq (t + 1)) := by
        positivity
      nlinarith [hinv, hφb.1]
    have hd_bound :
        |(ϕ t / ϕ (t + 1) - 1) * A (t + 1) + (A (t + 1) - (1 - s * φ_seq (t + 1)))| ≤
          (2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2 := by
      have hR1 : |A (t + 1) - (1 - s * φ_seq (t + 1))| ≤
          (1 / 2) * (φ_seq (t + 1)) ^ 2 * s ^ 2 := by simpa [A, s, mul_comm s] using hR
      have hR' : |A (t + 1) - (1 - s * φ_seq (t + 1))| ≤ 2 * s ^ 2 * (a t) ^ 2 := by
        have hsq : (φ_seq (t + 1)) ^ 2 ≤ 4 * (a t) ^ 2 := by
          nlinarith [hφb.2.1, hφ_pos (t + 1), stepSize_pos (φ := φ) hc_φ t]
        nlinarith [sq_nonneg s]
      calc |(ϕ t / ϕ (t + 1) - 1) * A (t + 1) + (A (t + 1) - (1 - s * φ_seq (t + 1)))|
          ≤ |(ϕ t / ϕ (t + 1) - 1) * A (t + 1)| + |A (t + 1) - (1 - s * φ_seq (t + 1))| :=
            abs_add_le _ _
        _ = (ϕ t / ϕ (t + 1) - 1) * A (t + 1) + |A (t + 1) - (1 - s * φ_seq (t + 1))| := by
            rw [abs_mul, abs_of_pos hϕb.1, abs_of_nonneg hA_nn]
        _ ≤ (2 * (-c_ϕ)) / ((t : ℝ) + 1) * 1 + 2 * s ^ 2 * (a t) ^ 2 := by
            have h1 := mul_le_mul hϕb.2.le hA_le1 hA_nn (by positivity); linarith
        _ = (2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2 := by ring
    dsimp [u]; rw [he_rec t]
    calc |(ϕ t / ϕ (t + 1)) * A (t + 1) * e t +
            (1 / s) * ((ϕ t / ϕ (t + 1) - 1) * A (t + 1) +
              (A (t + 1) - (1 - s * φ_seq (t + 1))))|
        ≤ |(ϕ t / ϕ (t + 1)) * A (t + 1) * e t| +
            |(1 / s) * ((ϕ t / ϕ (t + 1) - 1) * A (t + 1) +
              (A (t + 1) - (1 - s * φ_seq (t + 1))))| := abs_add_le _ _
      _ = (ϕ t / ϕ (t + 1)) * A (t + 1) * |e t| +
            (1 / s) * |(ϕ t / ϕ (t + 1) - 1) * A (t + 1) +
              (A (t + 1) - (1 - s * φ_seq (t + 1)))| := by
          rw [abs_mul, abs_of_nonneg hcontr_nn, abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
      _ ≤ (1 - (s / 4) * a t) * |e t| +
            (1 / s) * ((2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_right hcontr_le (abs_nonneg (e t))
          have h2 := mul_le_mul_of_nonneg_left hd_bound (one_div_pos.mpr hs_pos).le
          linarith
  -- Unified Chung rate with exponent `p = min 1 (1 / φ - 1)` across all three regimes
  have hinv_eq_apow : ∀ t : ℕ, 1 / ((t : ℝ) + 1) = c_φ ^ (-(1 / φ)) * (a t) ^ (1 / φ) := fun t ↦ by
    have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    dsimp [a]
    rw [stepSize_def, Real.div_rpow hc_φ.le (Real.rpow_nonneg ht1.le φ),
      ← Real.rpow_mul ht1.le, mul_one_div_cancel hφ0.ne', Real.rpow_one, Real.rpow_neg hc_φ.le]
    have hc1 : c_φ ^ (1 / φ) ≠ 0 := (Real.rpow_pos_of_pos hc_φ (1 / φ)).ne'
    field_simp [hc1, ht1.ne']
  let p : ℝ := min 1 (1 / φ - 1)
  have hp1_le2 : p + 1 ≤ 2 := by dsimp [p]; linarith [min_le_left (1 : ℝ) (1 / φ - 1)]
  have hp1_le_inv : p + 1 ≤ 1 / φ := by dsimp [p]; linarith [min_le_right (1 : ℝ) (1 / φ - 1)]
  have hev_a1 : ∀ᶠ t : ℕ in atTop, a t ≤ 1 := by
    filter_upwards [(stepSize_tendsto_zero (C_φ := c_φ) hφ0).eventually
      (gt_mem_nhds zero_lt_one)] with t ht using ht.le
  obtain ⟨t₀, ht₀⟩ := (hev_u_rec.and hev_a1).exists_forall_of_atTop
  let K : ℝ := (1 / s) * ((2 * (-c_ϕ)) * c_φ ^ (-(1 / φ)) + 2 * s ^ 2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hrec_all : ∀ t ≥ t₀, u (t + 1) ≤ (1 - (s / 4) * a t) * u t + K * (a t) ^ (p + 1) := by
    intro t ht
    obtain ⟨hstep, ha1⟩ := ht₀ t ht
    have hpow_inv : (a t) ^ (1 / φ) ≤ (a t) ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_ge (stepSize_pos hc_φ t) ha1 hp1_le_inv
    have hpow_sq : (a t) ^ 2 ≤ (a t) ^ (p + 1) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge (stepSize_pos hc_φ t) ha1 hp1_le2
    have h1 : (2 * (-c_ϕ)) / ((t : ℝ) + 1) ≤
        ((2 * (-c_ϕ)) * c_φ ^ (-(1 / φ))) * (a t) ^ (p + 1) := by
      rw [div_eq_mul_one_div, hinv_eq_apow t, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow_inv (by positivity)
    have h2 : 2 * s ^ 2 * (a t) ^ 2 ≤ 2 * s ^ 2 * (a t) ^ (p + 1) :=
      mul_le_mul_of_nonneg_left hpow_sq (by positivity)
    have hsum_le : (1 / s) * ((2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2) ≤
        K * (a t) ^ (p + 1) := by
      calc (1 / s) * ((2 * (-c_ϕ)) / ((t : ℝ) + 1) + 2 * s ^ 2 * (a t) ^ 2)
          ≤ (1 / s) * (((2 * (-c_ϕ)) * c_φ ^ (-(1 / φ))) * (a t) ^ (p + 1) +
              2 * s ^ 2 * (a t) ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) (one_div_pos.mpr hs_pos).le
        _ = K * (a t) ^ (p + 1) := by dsimp [K]; ring
    linarith
  obtain ⟨M₀, hM₀, hbound⟩ := exists_bound_stepSize_pow_of_rec (fun t ↦ abs_nonneg (e t))
    hc_φ hφ0 hφ1 (by positivity : 0 < s / 4) hK hrec_all
  -- Conclude in each of the three regimes
  by_cases hlt : φ < 1 / 2
  · have hp_eq : p = 1 := min_eq_left (by rw [le_sub_iff_add_le, le_div_iff₀ hφ0]; linarith)
    simp only [hlt, ↓reduceIte]
    refine exists_pos_bound_of_eventually (f := u) (g := φ_seq) (fun t _ ↦ hφ_pos t)
      (M₀ := 2 * (M₀ + 1)) (by linarith) ?_
    filter_upwards [hev_φ_bounds] with t hφb
    have h1 := hbound t; rw [hp_eq, Real.rpow_one] at h1
    nlinarith [stepSize_pos (φ := φ) hc_φ t, hφb.2.2.1]
  · by_cases heq : φ = 1 / 2
    · have hp_eq : p = 1 := by dsimp [p]; rw [heq]; norm_num
      simp only [hlt, ↓reduceIte]
      simp only [heq, ↓reduceIte]
      let coeff : ℝ := 1 / 2 - (c_ϕ / c_φ ^ 2) / s ^ 2
      have hcoeff_pos : 0 < coeff := by
        dsimp [coeff]
        have hneg := div_neg_of_neg_of_pos (div_neg_of_neg_of_pos hc_ϕ (sq_pos_of_pos hc_φ))
          (sq_pos_of_pos hs_pos)
        linarith
      refine exists_pos_bound_of_eventually (f := u) (g := fun t ↦ coeff * φ_seq t)
        (fun t _ ↦ mul_pos hcoeff_pos (hφ_pos t)) (M₀ := 2 * (M₀ + 1) / coeff) (by positivity) ?_
      filter_upwards [hev_φ_bounds] with t hφb
      have h1 := hbound t; rw [hp_eq, Real.rpow_one] at h1
      rw [show (2 * (M₀ + 1) / coeff) * (coeff * φ_seq t) = 2 * (M₀ + 1) * φ_seq t by
        field_simp [hcoeff_pos.ne']]
      nlinarith [stepSize_pos (φ := φ) hc_φ t, hφb.2.2.1]
    · have hgt : 1 / 2 < φ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hp_eq : p = 1 / φ - 1 :=
        min_eq_right (by rw [sub_le_iff_le_add, div_le_iff₀ hφ0]; linarith)
      simp only [hlt, heq, ↓reduceIte]
      let coeff : ℝ := -c_ϕ / s ^ 2
      have hcoeff_pos : 0 < coeff := div_pos hneg_cϕ (sq_pos_of_pos hs_pos)
      refine exists_pos_bound_of_eventually (f := u)
        (g := fun t ↦ coeff * (1 / ((t : ℝ) * φ_seq t)))
        (fun t ht ↦ mul_pos hcoeff_pos
          (one_div_pos.mpr (mul_pos (by exact_mod_cast ht) (hφ_pos t))))
        (M₀ := 2 * (M₀ + 1) * c_φ ^ (1 / φ) / coeff) (by positivity) ?_
      filter_upwards [hev_φ_bounds, eventually_ge_atTop (1 : ℕ)] with t hφb ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hat : 0 < a t := stepSize_pos hc_φ t
      have hapow_eq : (a t) ^ (1 / φ - 1) = c_φ ^ (1 / φ) / (((t : ℝ) + 1) * a t) := by
        rw [Real.rpow_sub hat, Real.rpow_one]
        have h1 := hinv_eq_apow t
        have hc_pos : 0 < c_φ ^ (1 / φ) := Real.rpow_pos_of_pos hc_φ (1 / φ)
        rw [Real.rpow_neg hc_φ.le] at h1
        have h2 : (a t) ^ (1 / φ) = c_φ ^ (1 / φ) / ((t : ℝ) + 1) := by
          have h := congrArg (fun z ↦ c_φ ^ (1 / φ) * z) h1
          rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at h
          rw [← h]; ring
        rw [h2, div_div]
      rw [show (2 * (M₀ + 1) * c_φ ^ (1 / φ) / coeff) * (coeff * (1 / ((t : ℝ) * φ_seq t))) =
          2 * (M₀ + 1) * c_φ ^ (1 / φ) / ((t : ℝ) * φ_seq t) by field_simp [hcoeff_pos.ne']]
      have hdiv_le : 1 / (((t : ℝ) + 1) * a t) ≤ 2 / ((t : ℝ) * φ_seq t) := by
        rw [div_le_div_iff₀ (mul_pos (by positivity) hat) (mul_pos ht_pos (hφ_pos t))]
        nlinarith [hφb.2.2.2, ht_pos, hat]
      have h1 := hbound t; rw [hp_eq] at h1
      calc u t ≤ M₀ * (a t) ^ (1 / φ - 1) := h1
        _ ≤ (M₀ + 1) * (a t) ^ (1 / φ - 1) := by
            nlinarith [Real.rpow_nonneg hat.le (1 / φ - 1)]
        _ = (M₀ + 1) * c_φ ^ (1 / φ) * (1 / (((t : ℝ) + 1) * a t)) := by rw [hapow_eq]; ring
        _ ≤ (M₀ + 1) * c_φ ^ (1 / φ) * (2 / ((t : ℝ) * φ_seq t)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = 2 * (M₀ + 1) * c_φ ^ (1 / φ) / ((t : ℝ) * φ_seq t) := by ring

/-- Specialization of Lemma B.13 (`appendix.tex:1718–1722`) to the covariance-estimation bias term
with `ϕ = φ_seq = stepSize C_φ φ`, `φ ∈ (1/2, 1)`, and two positive eigenvalues `lam₁, lam₂ > 0`. -/
theorem bias_prod_sum_stepSize_bound {C_φ φ lam₁ lam₂ : ℝ} (hC : 0 < C_φ)
    (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      |(1 / stepSize C_φ φ t) *
          ∑ k ∈ Finset.range (t + 1),
            (∏ l ∈ Finset.Ico (k + 1) (t + 1),
              (1 - stepSize C_φ φ l * lam₁) * (1 - stepSize C_φ φ l * lam₂)) *
              (stepSize C_φ φ k) ^ 2 -
          1 / (lam₁ + lam₂)| ≤
        C / ((t : ℝ) * stepSize C_φ φ t) := by
  let σ : Fin 2 → ℝ := ![lam₁, lam₂]
  have hσ_pos : ∀ k : Fin 2, 0 < σ k := fun k ↦ by fin_cases k <;> assumption
  have hsum : ∑ k : Fin 2, σ k = lam₁ + lam₂ := by simp [Fin.sum_univ_two, σ]
  have hasymp : Asymptotics.IsLittleO atTop
      (fun i : ℕ ↦ stepSize C_φ φ i - C_φ / ((i : ℝ) + 1) ^ φ)
      (fun i : ℕ ↦ 1 / ((i : ℝ) + 1) ^ φ) := by
    have hzero : (fun i : ℕ ↦ stepSize C_φ φ i - C_φ / ((i : ℝ) + 1) ^ φ) = 0 := by
      ext i; simp [stepSize_def]
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  obtain ⟨C₀, hC₀, hbound⟩ := weighted_prod_sum_rate (l := 2) (by norm_num)
    (stepSize_pos hC) (by linarith : -φ < 0)
    (tendsto_nat_mul_one_sub_stepSize_ratio (φ := φ) hC.ne')
    hσ_pos (stepSize_pos hC) hC (by linarith) hφ2 hasymp
  refine ⟨C₀ * (φ / (lam₁ + lam₂) ^ 2), by positivity, fun t ht ↦ ?_⟩
  have h := hbound t ht
  have hnot_lt : ¬ φ < 1 / 2 := not_lt.mpr hφ1.le
  have hne : φ ≠ 1 / 2 := ne_of_gt hφ1
  simp only [hnot_lt, hne, ↓reduceIte, hsum] at h
  have hprod : ∀ i : ℕ,
      (∏ j ∈ Finset.Ico (i + 1) (t + 1), ∏ k : Fin 2, (1 - stepSize C_φ φ j * σ k)) *
        stepSize C_φ φ i * stepSize C_φ φ i =
      (∏ l ∈ Finset.Ico (i + 1) (t + 1),
        (1 - stepSize C_φ φ l * lam₁) * (1 - stepSize C_φ φ l * lam₂)) *
        (stepSize C_φ φ i) ^ 2 := fun i ↦ by
    simp [Fin.prod_univ_two, σ, sq, mul_assoc]
  simp_rw [hprod] at h
  simpa only [neg_neg, mul_one_div, mul_div_assoc] using h

end ScalarProductSums

/-! ### 4. Symmetric Continuous Lyapunov Equation & Proposition 4.4 -/

section ContinuousLyapunov

variable {d : ℕ}

/-- The harmonic-regime Lyapunov shift $\zeta = \mathbf{1}_{\{\varphi = 1\}} / (2 C_\varphi)$
from `\eqref{equ:lyp}` (`main.tex:466`). -/
noncomputable def lyapunovZeta (C_φ φ : ℝ) : ℝ :=
  if φ = 1 then 1 / (2 * C_φ) else 0

/-- Definitional expansion of `lyapunovZeta`. -/
theorem lyapunovZeta_def (C_φ φ : ℝ) :
    lyapunovZeta C_φ φ = if φ = 1 then 1 / (2 * C_φ) else 0 :=
  rfl

/-- In the subharmonic regime `φ ≠ 1`, the Lyapunov shift `lyapunovZeta C_φ φ` vanishes. -/
theorem lyapunovZeta_of_ne_one {C_φ φ : ℝ} (hφ : φ ≠ 1) :
    lyapunovZeta C_φ φ = 0 := by
  simp [lyapunovZeta_def, hφ]

/-- In the harmonic regime `φ = 1`, `lyapunovZeta C_φ 1 = 1 / (2 * C_φ)`. -/
@[simp, grind =]
theorem lyapunovZeta_one (C_φ : ℝ) :
    lyapunovZeta C_φ 1 = 1 / (2 * C_φ) := by
  simp [lyapunovZeta_def]

/-- For `C_φ ≥ 0`, `lyapunovZeta C_φ φ` is nonnegative. -/
theorem lyapunovZeta_nonneg {C_φ φ : ℝ} (hC : 0 ≤ C_φ) :
    0 ≤ lyapunovZeta C_φ φ := by
  rw [lyapunovZeta_def]
  split_ifs <;> positivity

/-- The asymptotic covariance matrix $\Sigma^\star$ solving the symmetric continuous Lyapunov
equation `\eqref{equ:lyp}` (`main.tex:464`):
`[(R - ζ • 1)] * X + X * [(R - ζ • 1)] = Γ`, defined via `Matrix.lyapunovSolve`. -/
noncomputable def lyapunovCov (R Γ : Matrix (Fin d) (Fin d) ℝ) (C_φ φ : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.lyapunovSolve (R - lyapunovZeta C_φ φ • 1) Γ

/-- Definitional expansion of `lyapunovCov`. -/
theorem lyapunovCov_def (R Γ : Matrix (Fin d) (Fin d) ℝ) (C_φ φ : ℝ) :
    lyapunovCov R Γ C_φ φ = Matrix.lyapunovSolve (R - lyapunovZeta C_φ φ • 1) Γ :=
  rfl

/-- **Existence and uniqueness of the Lyapunov covariance (`main.tex:464–470`)**:
when `R - lyapunovZeta C_φ φ • 1` is positive definite and `Γ` is symmetric,
`lyapunovCov R Γ C_φ φ` is the unique symmetric solution of
`(R - ζ • 1) * X + X * (R - ζ • 1) = Γ`. -/
theorem lyapunovCov_spec {R Γ : Matrix (Fin d) (Fin d) ℝ} {C_φ φ : ℝ}
    (hR : (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef) (hΓ : Γ.IsSymm) :
    ((lyapunovCov R Γ C_φ φ).IsSymm ∧
        (R - lyapunovZeta C_φ φ • 1) * lyapunovCov R Γ C_φ φ +
          lyapunovCov R Γ C_φ φ * (R - lyapunovZeta C_φ φ • 1) = Γ) ∧
      ∀ X : Matrix (Fin d) (Fin d) ℝ,
        X.IsSymm ∧
          (R - lyapunovZeta C_φ φ • 1) * X + X * (R - lyapunovZeta C_φ φ • 1) = Γ →
        X = lyapunovCov R Γ C_φ φ :=
  ⟨⟨hR.isSymm_lyapunovSolve_of_isSymm hΓ, hR.mul_lyapunovSolve_add Γ⟩,
    fun _ ⟨_, heq⟩ ↦ (hR.lyapunovSolve_eq_of_eq heq).symm⟩

/-- **Hadamard spectral formula for `Matrix.lyapunovSolve` (`appendix.tex:1665–1672`)**:
if `S.PosDef` with orthogonal diagonalization `Uᵀ * S * U = Matrix.diagonal lam`
(`U * Uᵀ = 1`, `∀ i, 0 < lam i`), then
`(Uᵀ * Matrix.lyapunovSolve S Γ * U) p q = (Uᵀ * Γ * U) p q / (lam p + lam q)`. -/
theorem lyapunovCov_spectral_entry {S Γ U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hS : S.PosDef) (hU1 : U * Uᵀ = 1)
    (hdiag : Uᵀ * S * U = Matrix.diagonal lam) (hlam : ∀ i, 0 < lam i) (p q : Fin d) :
    (Uᵀ * Matrix.lyapunovSolve S Γ * U) p q = (Uᵀ * Γ * U) p q / (lam p + lam q) := by
  set X : Matrix (Fin d) (Fin d) ℝ := Matrix.lyapunovSolve S Γ
  set Y : Matrix (Fin d) (Fin d) ℝ := Uᵀ * X * U
  have hEq : S * X + X * S = Γ := hS.mul_lyapunovSolve_add Γ
  have hSX : Uᵀ * (S * X) * U = Matrix.diagonal lam * Y := by
    rw [← hdiag]
    calc Uᵀ * (S * X) * U
        = Uᵀ * S * (U * Uᵀ) * X * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * S * U) * (Uᵀ * X * U) := by simp only [Matrix.mul_assoc]
  have hXS : Uᵀ * (X * S) * U = Y * Matrix.diagonal lam := by
    rw [← hdiag]
    calc Uᵀ * (X * S) * U
        = Uᵀ * X * (U * Uᵀ) * S * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᵀ * X * U) * (Uᵀ * S * U) := by simp only [Matrix.mul_assoc]
  have hY : Matrix.diagonal lam * Y + Y * Matrix.diagonal lam = Uᵀ * Γ * U := by
    have h := congrArg (fun M ↦ Uᵀ * M * U) hEq
    simpa only [Matrix.mul_add, Matrix.add_mul, hSX, hXS] using h
  have hpq : (Matrix.diagonal lam * Y + Y * Matrix.diagonal lam) p q = (Uᵀ * Γ * U) p q := by
    rw [hY]
  rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hpq
  exact eq_div_of_mul_eq (add_pos (hlam p) (hlam q)).ne' (by linarith)

/-- Spectral entry formula specialized to `lyapunovCov R Γ C_φ φ` (`appendix.tex:1671`):
when `Uᵀ * R * U = Matrix.diagonal lam`,
`(Uᵀ * lyapunovCov R Γ C_φ φ * U) p q = (Uᵀ * Γ * U) p q / (lam p + lam q - 2 * ζ)`. -/
theorem lyapunovCov_hadamard_entry {R Γ U : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    {C_φ φ : ℝ}
    (hR : (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1)
    (hdiag : Uᵀ * R * U = Matrix.diagonal lam)
    (hlam : ∀ i, lyapunovZeta C_φ φ < lam i) (p q : Fin d) :
    (Uᵀ * lyapunovCov R Γ C_φ φ * U) p q =
      (Uᵀ * Γ * U) p q / (lam p + lam q - 2 * lyapunovZeta C_φ φ) := by
  let ζ : ℝ := lyapunovZeta C_φ φ
  have hdiag' : Uᵀ * (R - ζ • 1) * U = Matrix.diagonal (fun i ↦ lam i - ζ) := by
    calc Uᵀ * (R - ζ • 1) * U
        = Uᵀ * R * U - ζ • (Uᵀ * U) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
      _ = Matrix.diagonal lam - ζ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [hdiag, hU2]
      _ = Matrix.diagonal (fun i ↦ lam i - ζ) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
  have h := lyapunovCov_spectral_entry (Γ := Γ) hR hU1 hdiag'
    (fun i ↦ sub_pos.mpr (hlam i)) p q
  simpa only [lyapunovCov_def, show (lam p - ζ) + (lam q - ζ) = lam p + lam q - 2 * ζ by ring]
    using h

/-- **Positive semidefiniteness of the continuous Lyapunov solution (`main.tex:469`)**:
if `S.PosDef` and `Γ.PosSemidef`, then `(Matrix.lyapunovSolve S Γ).PosSemidef`. -/
theorem posSemidef_lyapunovSolve {S Γ : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (hΓ : Γ.PosSemidef) :
    (Matrix.lyapunovSolve S Γ).PosSemidef := by
  have hH : S.IsHermitian := hS.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set lam : Fin d → ℝ := hH.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : S = U * Matrix.diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hH.spectral_theorem
  have hdiag : Uᵀ * S * U = Matrix.diagonal lam := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have hlam : ∀ i, 0 < lam i := hS.eigenvalues_pos
  set X : Matrix (Fin d) (Fin d) ℝ := Matrix.lyapunovSolve S Γ
  set Y : Matrix (Fin d) (Fin d) ℝ := Uᵀ * X * U
  set Ξ : Matrix (Fin d) (Fin d) ℝ := Uᵀ * Γ * U
  have hΞ_psd : Ξ.PosSemidef := by
    simpa [Ξ, conjTranspose_eq_transpose_of_trivial] using hΓ.conjTranspose_mul_mul_same U
  have hX_herm : X.IsHermitian := hS.isHermitian_lyapunovSolve_of_isHermitian hΓ.isHermitian
  have hY_herm : Y.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    dsimp [Y]
    rw [transpose_mul, transpose_mul, transpose_transpose,
      show Xᵀ = X by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hX_herm.eq,
      Matrix.mul_assoc]
  have hY_psd : Y.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hY_herm, fun v ↦ ?_⟩
    have hint_pq : ∀ p q : Fin d,
        IntegrableOn (fun t : ℝ ↦ (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t))
          (Set.Ioi 0) := fun p q ↦
      (integrableOn_exp_mul_Ioi (by linarith [hlam p, hlam q]) 0).const_mul _
    have hval_pq : ∀ p q : Fin d,
        v p * (Y p q * v q) =
          ∫ t in Set.Ioi (0 : ℝ), (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) := by
      intro p q
      have hent := lyapunovCov_spectral_entry (Γ := Γ) hS hU1 hdiag hlam p q
      have hpos : 0 < lam p + lam q := add_pos (hlam p) (hlam q)
      have hexp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam p + lam q) * t) =
          1 / (lam p + lam q) := by
        rw [integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero]; field_simp [hpos.ne']
      rw [MeasureTheory.integral_const_mul, hexp]
      change v p * ((Uᵀ * Matrix.lyapunovSolve S Γ * U) p q * v q) = _
      rw [hent]; change v p * (Ξ p q / (lam p + lam q) * v q) = _; ring
    have hquad_eq : star v ⬝ᵥ (Y *ᵥ v) =
        ∫ t in Set.Ioi (0 : ℝ),
          ∑ p : Fin d, ∑ q : Fin d, (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) := by
      calc star v ⬝ᵥ (Y *ᵥ v)
          = ∑ p : Fin d, ∑ q : Fin d, v p * (Y p q * v q) := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ p : Fin d, ∑ q : Fin d,
              ∫ t in Set.Ioi (0 : ℝ),
                (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) := by simp_rw [hval_pq]
        _ = ∑ p : Fin d, ∫ t in Set.Ioi (0 : ℝ),
              ∑ q : Fin d, (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) :=
            Finset.sum_congr rfl fun p _ ↦
              (MeasureTheory.integral_finsetSum _ fun q _ ↦ hint_pq p q).symm
        _ = ∫ t in Set.Ioi (0 : ℝ),
              ∑ p : Fin d, ∑ q : Fin d,
                (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) :=
            (MeasureTheory.integral_finsetSum _ fun p _ ↦
              integrable_finsetSum _ fun q _ ↦ hint_pq p q).symm
    rw [hquad_eq]
    refine MeasureTheory.integral_nonneg fun t ↦ ?_
    let w : Fin d → ℝ := fun p ↦ v p * Real.exp (-lam p * t)
    have hrewrite : star w ⬝ᵥ (Ξ *ᵥ w) =
        ∑ p : Fin d, ∑ q : Fin d, (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, w]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hexp : Real.exp (-lam p * t) * Real.exp (-lam q * t) =
          Real.exp (-(lam p + lam q) * t) := by rw [← Real.exp_add]; congr 1; ring
      calc v p * Real.exp (-lam p * t) * (Ξ p q * (v q * Real.exp (-lam q * t)))
          = (v p * Ξ p q * v q) * (Real.exp (-lam p * t) * Real.exp (-lam q * t)) := by ring
        _ = (v p * Ξ p q * v q) * Real.exp (-(lam p + lam q) * t) := by rw [hexp]
    rw [← hrewrite]
    exact hΞ_psd.dotProduct_mulVec_nonneg w
  have hX_eq : X = (Uᵀ)ᴴ * Y * Uᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
    dsimp [Y]
    calc X = (U * Uᵀ) * X * (U * Uᵀ) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * X * U) * Uᵀ := by simp only [Matrix.mul_assoc]
  rw [hX_eq]
  exact hY_psd.conjTranspose_mul_mul_same Uᵀ

/-- Positive semidefiniteness of `lyapunovCov R Γ C_φ φ` (`main.tex:469`). -/
theorem posSemidef_lyapunovCov {R Γ : Matrix (Fin d) (Fin d) ℝ} {C_φ φ : ℝ}
    (hR : (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (hΓ : Γ.PosSemidef) :
    (lyapunovCov R Γ C_φ φ).PosSemidef :=
  posSemidef_lyapunovSolve hR hΓ

/-- **Proposition 4.4(a), subharmonic regime (`main.tex:478`, `appendix.tex:1392`)**:
for exact Newton (`R = 1`, `Γ = Ω`) with `φ ≠ 1`, `lyapunovCov 1 Ω C_φ φ = (1 / 2) • Ω`. -/
theorem lyapunovCov_exact_newton_subharmonic (Ω : Matrix (Fin d) (Fin d) ℝ)
    {C_φ φ : ℝ} (hφ : φ ≠ 1) :
    lyapunovCov 1 Ω C_φ φ = (1 / 2 : ℝ) • Ω := by
  rw [lyapunovCov_def, lyapunovZeta_of_ne_one hφ, zero_smul, sub_zero]
  refine Matrix.PosDef.lyapunovSolve_eq_of_eq Matrix.PosDef.one ?_
  rw [Matrix.one_mul, Matrix.mul_one, ← add_smul]
  norm_num

/-- **Proposition 4.4(a), harmonic regime (`main.tex:478`, `appendix.tex:1392`)**:
for exact Newton (`R = 1`, `Γ = Ω`) with `φ = 1` and `1 / 2 < C_φ`,
`lyapunovCov 1 Ω C_φ 1 = (C_φ / (2 * C_φ - 1)) • Ω`. -/
theorem lyapunovCov_exact_newton_harmonic (Ω : Matrix (Fin d) (Fin d) ℝ)
    {C_φ : ℝ} (hC : 1 / 2 < C_φ) :
    lyapunovCov 1 Ω C_φ 1 = (C_φ / (2 * C_φ - 1)) • Ω := by
  rw [lyapunovCov_def, lyapunovZeta_one]
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) - (1 / (2 * C_φ)) • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (1 - 1 / (2 * C_φ)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [sub_smul, one_smul]
  have hpos : 0 < 1 - 1 / (2 * C_φ) := by
    rw [sub_pos, div_lt_one (by linarith : 0 < 2 * C_φ)]; linarith
  rw [h1]
  refine Matrix.PosDef.lyapunovSolve_eq_of_eq (Matrix.PosDef.one.smul hpos) ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    ← add_smul]
  have hcoeff : (C_φ / (2 * C_φ - 1)) * (1 - 1 / (2 * C_φ)) +
      (1 - 1 / (2 * C_φ)) * (C_φ / (2 * C_φ - 1)) = 1 := by
    have h1' : 2 * C_φ ≠ 0 := by linarith
    have h2' : 2 * C_φ - 1 ≠ 0 := by linarith
    rw [one_sub_div h1']
    calc C_φ / (2 * C_φ - 1) * ((2 * C_φ - 1) / (2 * C_φ)) +
          (2 * C_φ - 1) / (2 * C_φ) * (C_φ / (2 * C_φ - 1))
        = (2 * C_φ) / (2 * C_φ) * ((2 * C_φ - 1) / (2 * C_φ - 1)) := by ring
      _ = 1 := by rw [div_self h1', div_self h2', mul_one]
  rw [hcoeff, one_smul]

/-- **Proposition 4.4(a), optimal harmonic case (`main.tex:479–481`, `appendix.tex:1392`)**:
at `φ = C_φ = 1`, the exact Newton limiting covariance satisfies `lyapunovCov 1 Ω 1 1 = Ω`. -/
theorem lyapunovCov_exact_newton_harmonic_one (Ω : Matrix (Fin d) (Fin d) ℝ) :
    lyapunovCov 1 Ω 1 1 = Ω := by
  rw [lyapunovCov_exact_newton_harmonic Ω (by norm_num)]
  norm_num

/-- **Proposition 4.4(b), unaccelerated marginal operator reduction (`\eqref{equ:unacc:cov}`,
`main.tex:482–488`, `appendix.tex:1398–1402`)**: when `γ = 1`, `expectedMarginalOp α β 1 Z τ`
reduces to `(1 - Z) ^ τ` inside the Lyapunov covariance equation. -/
theorem lyapunovCov_unaccelerated_eq (α β : ℝ)
    (Z Γ : Matrix (Fin d) (Fin d) ℝ) (τ : ℕ) (C_φ φ : ℝ) :
    lyapunovCov (1 - expectedMarginalOp α β 1 Z τ) Γ C_φ φ =
      lyapunovCov (1 - (1 - Z) ^ τ) Γ C_φ φ := by
  rw [expectedMarginalOp_gamma_one]

/-- **Proposition 4.4(b), full unaccelerated Lyapunov reduction (`\eqref{equ:unacc:cov}`,
`main.tex:482–488`, `appendix.tex:1398–1402`)**: when `γ = 1`, both the expected marginal operator
$K^\star = (I - Z)^\tau$ and the noise covariance
$\Gamma^\star = \mathbb{E}[(I - \tilde{K}^\star) \Omega (I - \tilde{K}^\star)^\top]$
reduce to their unaccelerated sketch-and-project counterparts built from `sketchComplProd`. -/
theorem lyapunovCov_unaccelerated_integral_eq {Ω_prob : Type*} [MeasurableSpace Ω_prob]
    (μ : Measure Ω_prob) (α β : ℝ)
    (Z_seq : Ω_prob → ℕ → Matrix (Fin d) (Fin d) ℝ) (Z Ω_mat : Matrix (Fin d) (Fin d) ℝ)
    (τ : ℕ) (C_φ φ : ℝ) :
    lyapunovCov (1 - expectedMarginalOp α β 1 Z τ)
        (∫ ω, (1 - sketchMarginalOp α β 1 (Z_seq ω) τ) * Ω_mat *
          (1 - sketchMarginalOp α β 1 (Z_seq ω) τ)ᵀ ∂μ) C_φ φ =
      lyapunovCov (1 - (1 - Z) ^ τ)
        (∫ ω, (1 - sketchComplProd (Z_seq ω) τ) * Ω_mat *
          (1 - sketchComplProd (Z_seq ω) τ)ᵀ ∂μ) C_φ φ := by
  rw [expectedMarginalOp_gamma_one]
  simp_rw [sketchMarginalOp_gamma_one]

end ContinuousLyapunov

end Papers.arxiv_2604_23436
