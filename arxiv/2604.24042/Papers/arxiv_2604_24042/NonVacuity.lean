module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "Lobe Dynamics,
   Phase-Space Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat
   Qubit", arXiv:2604.24042 (v1), https://arxiv.org/abs/2604.24042. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous
public import Papers.arxiv_2604_24042.HamiltonianSkeleton
public import Papers.arxiv_2604_24042.InvariantGraphReduction
public import Papers.arxiv_2604_24042.MelnikovSplitting
public import Papers.arxiv_2604_24042.MelnikovTransport
public import Papers.arxiv_2604_24042.Model
public import Papers.arxiv_2604_24042.VariationalDichotomy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Joint Non-Vacuity Witnesses for the Nonautonomous Kerr-Cat Qubit Paper

Verifies joint satisfiability of every major hypothesis bundle across Sections 2–5 and Appendix A
Table 1 (`Kerr_cat_qubit_Arxiv.tex:1362-1380`) of Stephen Wiggins, *Lobe Dynamics, Phase-Space
Transport, and Non-Adiabatic Leakage Thresholds in the Nonautonomous Kerr-Cat Qubit*
(`arXiv:2604.24042v1`):

* Table 1 baseline parameters: `κ = 1`, `K = 1`, `p₀ = 3 / 2`, `pMax = 5 / 2`, `γ = 3 / 2`,
  `tc = 5`, `σ = 3 / 10`.
* Autonomous baseline & frozen equilibria (`Model.lean`): sub-threshold asymptotic stability
  (`p₀ = 1 / 4`), super-threshold saddle & Lyapunov instability (`p₀ = 3 / 2`, both `Δ = 0` and
  nonzero detuning `Δ = 1`), and distinct frozen nonzero equilibria.
* Undamped Hamiltonian skeleton & source discrepancy witnesses (`HamiltonianSkeleton.lean`):
  saddle, homoclinic orbit with `p₀ / K = 3 / 2 ≠ 2`, and concrete parity and time-orientation
  obstructions.
* Nonautonomous preparation & invariant-graph reduction (`VariationalDichotomy.lean`,
  `InvariantGraphReduction.lean`): subcritical (`pMax = 1 / 4`) and supercritical Table 1
  (`pMax = 5 / 2`) dichotomy regimes, small-detuning roughness, late-time positive quintic restoring
  coefficients, moving branch limit `18^(1/4)`, and frozen-root failure at `t = 5`.
* Gate-stage Melnikov transport & separation (`MelnikovSplitting.lean`, `MelnikovTransport.lean`):
  exact `M(0) = -(3 / 2)`, concrete sub-threshold separation at `A = 1 / 10` (`Δ = 1 / 10`), and
  concrete super-threshold two-crossing turnstile transport at Figure 3 amplitude `A = 6`
  (`Δ = 1 / 10`), proving `1 / 10 < kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10) < 6`.
-/

public section

namespace Papers.arxiv_2604_24042

open Filter MeasureTheory Set Topology

/-! ### 1. Table 1 Autonomous Baseline, Hamiltonian Skeleton, and Discrepancy Witnesses -/

section AutonomousAndHamiltonianWitnesses

/-- Joint non-vacuity of the autonomous baseline (`Model.lean`) on Table 1 hardware parameters
`κ = 1, K = 1`: sub-threshold local asymptotic stability at `(p₀ = 1/4, Δ = 0)` together with
super-threshold Lyapunov instability and nonzero frozen equilibria at `(p₀ = 3/2, Δ = 0)` and
detuned `(p₀ = 3/2, Δ = 1)`. -/
theorem table1_autonomous_nonvacuity :
    ODE.IsLocallyAsymptoticallyStable (planarKpoField 1 0 1 (1 / 4)) (0, 0) ∧
      ¬ ODE.IsLyapunovStable (planarKpoField 1 0 1 (3 / 2)) (0, 0) ∧
      ¬ ODE.IsLyapunovStable (planarKpoField 1 1 1 (3 / 2)) (0, 0) ∧
      planarKpoField 1 0 1 (3 / 2) (frozenResonantEqPos 1 1 (3 / 2)) = (0, 0) ∧
      planarKpoField 1 0 1 (3 / 2) (frozenResonantEqNeg 1 1 (3 / 2)) = (0, 0) ∧
      frozenResonantEqPos 1 1 (3 / 2) ≠ (0, 0) ∧
      frozenResonantEqPos 1 1 (3 / 2) ≠ frozenResonantEqNeg 1 1 (3 / 2) := by
  have hsub : (1 / 4 : ℝ) < kpoThreshold 1 0 := by rw [kpoThreshold_zero_detuning]; norm_num
  have hsup0 : kpoThreshold 1 0 < |(3 / 2 : ℝ)| := by rw [kpoThreshold_zero_detuning]; norm_num
  have hsup1 : kpoThreshold 1 1 < |(3 / 2 : ℝ)| := by
    rw [kpoThreshold_def]
    have hlt : Real.sqrt (1 ^ 2 + (1 / 2 : ℝ) ^ 2) < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] using hlt
  have hpos_ne0 : frozenResonantEqPos 1 1 (3 / 2) ≠ (0, 0) := by
    intro h
    have hx := frozenResonantEqPos_fst_pos (κ := 1) (K := 1) (pVal := 3 / 2)
      one_pos zero_le_one (by norm_num)
    rw [h] at hx
    exact (lt_irrefl (0 : ℝ)) hx
  have hpos_ne_neg : frozenResonantEqPos 1 1 (3 / 2) ≠ frozenResonantEqNeg 1 1 (3 / 2) := by
    intro h
    have hx := frozenResonantEqPos_fst_pos (κ := 1) (K := 1) (pVal := 3 / 2)
      one_pos zero_le_one (by norm_num)
    have hfst := congrArg Prod.fst h
    rw [frozenResonantEqNeg_eq_neg, Prod.fst_neg] at hfst
    linarith
  exact ⟨origin_locallyAsymptoticallyStable_of_lt_threshold one_pos (by norm_num) hsub,
    origin_not_isLyapunovStable_of_gt_threshold hsup0,
    origin_not_isLyapunovStable_of_gt_threshold hsup1,
    planarKpoField_frozenResonantEqPos one_pos zero_le_one (by norm_num),
    planarKpoField_frozenResonantEqNeg one_pos zero_le_one (by norm_num),
    hpos_ne0, hpos_ne_neg⟩

/-- Joint non-vacuity of the undamped Hamiltonian skeleton (`HamiltonianSkeleton.lean`) and the
three localized source discrepancy refutations on Table 1 parameters `K = 1, p₀ = 3 / 2`. -/
theorem table1_hamiltonian_skeleton_nonvacuity :
    Dynamics.IsPlanarHyperbolicSaddle
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 1 (3 / 2)))
        (0, 0) ∧
      Dynamics.IsHomoclinicOrbit
        (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 1 (3 / 2)))
        (0, 0) (canonicalHomoclinic 1 (3 / 2)) ∧
      canonicalLobeArea 1 (3 / 2) = 3 / 2 ∧
      canonicalLobeArea 1 (3 / 2) ≠ 4 * (3 / 2 : ℝ) / (3 * 1) ∧
      (1 / 2 : ℝ) * ∫ t : ℝ,
          ((canonicalHomoclinic 1 (3 / 2) t).1 *
              deriv (fun s ↦ (canonicalHomoclinic 1 (3 / 2) s).2) t -
            (canonicalHomoclinic 1 (3 / 2) t).2 *
              deriv (fun s ↦ (canonicalHomoclinic 1 (3 / 2) s).1) t) = -(3 / 2) ∧
      ¬ (∀ t : ℝ, (canonicalHomoclinic 1 (3 / 2) (-t)).2 =
          -(canonicalHomoclinic 1 (3 / 2) t).2) ∧
      ¬ HasDerivAt (paperHomoclinicAnsatz 1 (3 / 2))
          (TauCeti.stdSymplecticForm.hamiltonianVectorField (effectiveHamiltonian 0 1 (3 / 2))
            (paperHomoclinicAnsatz 1 (3 / 2) 0)) 0 := by
  have hhom := isHomoclinicOrbit_canonicalHomoclinic one_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have harea : canonicalLobeArea 1 (3 / 2) = 3 / 2 := by rw [canonicalLobeArea_def]; norm_num
  have hsigned := canonicalHomoclinic_signed_area one_pos (by norm_num : (0 : ℝ) < 3 / 2)
  rw [harea] at hsigned
  exact ⟨isPlanarHyperbolicSaddle_effectiveHamiltonian_zero (Δ := 0) (K := 1) (p₀ := 3 / 2)
      (by norm_num),
    hhom, harea, canonicalLobeArea_ne_paper_claim one_pos (by norm_num : (0 : ℝ) < 3 / 2),
    hsigned, not_odd_snd_of_isHomoclinicOrbit one_pos hhom,
    paperHomoclinicAnsatz_not_hasDerivAt_zero one_pos (by norm_num : (0 : ℝ) < 3 / 2)⟩

end AutonomousAndHamiltonianWitnesses

/-! ### 2. Table 1 Nonautonomous Preparation & Invariant-Graph Reduction Witnesses -/

section PreparationWitnesses

/-- Joint non-vacuity of subcritical (`pMax = 1/4`) and Table 1 supercritical (`κ = 1, K = 1,
pMax = 5/2, γ = 3/2, tc = 5`) variational dichotomy regimes (`VariationalDichotomy.lean`) and
invariant-graph reduction moving branches (`InvariantGraphReduction.lean`), including nonzero
detuning roughness and concrete non-solution verification for `reducedFrozenRoot` at `t = 5`. -/
theorem table1_preparation_nonvacuity :
    (∃ c₀ > 0, ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
      Dynamics.HasUniformContMuDichotomyOn univ
        (detunedVariationalEvol 1 Δ (logisticPump (1 / 4) (3 / 2) 5)) Real.exp) ∧
      ¬ Dynamics.HasUniformContMuDichotomyOn univ
        (variationalEvol 1 (logisticPump (5 / 2) (3 / 2) 5)) Real.exp ∧
      (∃ T_neg : ℝ, Dynamics.HasUniformContMuDichotomyOn (Iic T_neg)
        (variationalEvol 1 (logisticPump (5 / 2) (3 / 2) 5)) Real.exp ∧
        ∀ s t, s ≤ t → t ≤ T_neg →
          ‖variationalEvol 1 (logisticPump (5 / 2) (3 / 2) 5) t s‖ ≤
            Real.exp (-(1 / 4 : ℝ) * (t - s))) ∧
      (∃ T_pos c₀ : ℝ, 0 < c₀ ∧ ∀ {Δ : ℝ}, |Δ| ≤ c₀ →
        Dynamics.HasUniformContMuDichotomyOn (Ici T_pos)
          (detunedVariationalEvol 1 Δ (logisticPump (5 / 2) (3 / 2) 5)) Real.exp) ∧
      (∃ T₁ ≥ (5 : ℝ), ∀ t ≥ T₁,
        a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10) t < 0) ∧
      Tendsto (movingBranch (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
          (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))) 5 1)
        atTop (𝓝 ((18 : ℝ) ^ (1 / 4 : ℝ))) ∧
      Tendsto (fun t ↦
          movingBranch (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
            (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))) 5 1 t -
          reducedFrozenRoot (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
            (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))) t)
        atTop (𝓝 0) ∧
      ¬ HasDerivAt (reducedFrozenRoot (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
          (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))))
        (reducedQuinticRHS (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
          (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))) 5
          (reducedFrozenRoot (reducedCoeffMu 1 (logisticPump (5 / 2) (3 / 2) 5))
            (reducedCoeffB 1 (a3Forward 1 1 (logisticPump (5 / 2) (3 / 2) 5) 5 (-1 / 10))) 5))
        5 := by
  let p : ℝ → ℝ := logisticPump (5 / 2) (3 / 2) 5
  let a₃ : ℝ → ℝ := a3Forward 1 1 p 5 (-1 / 10)
  let μ : ℝ → ℝ := reducedCoeffMu 1 p
  let b : ℝ → ℝ := reducedCoeffB 1 a₃
  have hp_cont : Continuous p := continuous_logisticPump (5 / 2) (3 / 2) 5
  have hp_lim : Tendsto p atTop (𝓝 (5 / 2)) :=
    tendsto_logisticPump_atTop (pMax := 5 / 2) (tc := 5) (by norm_num)
  have hbranch := tendsto_movingBranch_kpo_atTop (κ := 1) (K := 1) (pMax := 5 / 2)
    zero_le_one hp_cont hp_lim (by norm_num) one_pos 5 (-1 / 10) 5 1
  have h18 : ((5 / 2 - 1 / 2) * (4 * (5 / 2) - 1) / (1 : ℝ) ^ 2) = 18 := by norm_num
  rw [h18] at hbranch
  have ha3_cont : Continuous a₃ :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_a3Forward hp_cont 5 (-1 / 10) s).continuousAt
  have hμ_lim : Tendsto μ atTop (𝓝 2) := by
    rw [show (2 : ℝ) = 5 / 2 - 1 / 2 by norm_num]
    exact (exists_lateTime_pos_reducedCoeffs zero_le_one hp_cont hp_lim (by norm_num)
      one_pos 5 (-1 / 10)).1
  have hb_lim : Tendsto b atTop (𝓝 (1 / 9)) := by
    rw [show (1 / 9 : ℝ) = 1 ^ 2 / (4 * (5 / 2) - 1) by norm_num]
    exact (exists_lateTime_pos_reducedCoeffs zero_le_one hp_cont hp_lim (by norm_num)
      one_pos 5 (-1 / 10)).2.1
  have hsub := tendsto_movingBranch_sub_reducedFrozenRoot_atTop
    (continuous_reducedCoeffMu hp_cont) (continuous_reducedCoeffB ha3_cont)
    hμ_lim (by norm_num) hb_lim (by norm_num) 5 1
  have hp5 : p 5 = 5 / 4 := by simp [p, logisticPump_apply]; norm_num
  have hμ5_pos : 0 < μ 5 := by simp [μ, hp5]; norm_num
  have ha5 : a₃ 5 = -1 / 10 := a3Forward_at_T 1 1 p 5 (-1 / 10)
  have hb5_val : b 5 = 1 / 10 := by simp [b, ha5]; norm_num
  have hb5_pos : 0 < b 5 := by rw [hb5_val]; norm_num
  have hd_p : HasDerivAt p (15 / 16) 5 := by
    have hsub5 : HasDerivAt (fun t : ℝ ↦ -(3 / 2) * (t - 5)) (-(3 / 2)) 5 := by
      convert ((hasDerivAt_id' 5).sub_const 5).const_mul (-(3 / 2 : ℝ)) using 1; ring
    have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(3 / 2) * (t - 5))) (-(3 / 2)) 5 := by
      simpa using (hsub5.exp).const_add 1
    have hq := (hasDerivAt_const 5 (5 / 2 : ℝ)).div hden (by norm_num)
    convert hq using 1
    · funext t; simp [p, logisticPump_apply]
    · norm_num
  have hd_μ : HasDerivAt μ (15 / 16) 5 := by
    rw [show μ = fun t ↦ p t - 1 / 2 from funext (reducedCoeffMu_apply 1 p)]
    exact hd_p.sub_const (1 / 2 : ℝ)
  have hd_a3 : HasDerivAt a₃ (-(4 * p 5 - 1) * a₃ 5 - 1) 5 :=
    hasDerivAt_a3Forward hp_cont 5 (-1 / 10) 5
  have hd_b : HasDerivAt b (3 / 5) 5 := by
    rw [show b = fun t ↦ -1 * a₃ t from funext (reducedCoeffB_apply 1 a₃)]
    have heq : -1 * (-(4 * p 5 - 1) * a₃ 5 - 1) = (3 / 5 : ℝ) := by rw [hp5, ha5]; norm_num
    rw [← heq]
    exact hd_a3.const_mul (-1 : ℝ)
  have hne : (15 / 16 : ℝ) * b 5 - μ 5 * (3 / 5) ≠ 0 := by
    have hμ5_val : μ 5 = 3 / 4 := by simp [μ, hp5]; norm_num
    rw [hμ5_val, hb5_val]; norm_num
  exact ⟨subcritical_logistic_detuned_hasUniformDichotomy one_pos (by norm_num) (by norm_num) 5,
    supercritical_logistic_not_hasUniformDichotomy one_pos (by norm_num) (by norm_num) 5,
    earlyTime_logistic_exists_stable_halfLine one_pos (by norm_num) (by norm_num) 5,
    lateTime_logistic_detuned_hasUniformDichotomy one_pos (by norm_num) (by norm_num) 5,
    a3Forward_logistic_eventually_neg (by norm_num) (by norm_num) one_pos 5 (-1 / 10),
    hbranch, hsub, not_solution_reducedFrozenRoot hμ5_pos hb5_pos hd_μ hd_b hne⟩

end PreparationWitnesses

/-! ### 3. Concrete Table 1 Melnikov Sub-Threshold and Super-Threshold Witnesses -/

section MelnikovWitnesses

private lemma abs_mul_exp_neg_half_sq_le_one_loc (z : ℝ) :
    |z| * Real.exp (-z ^ 2 / 2) ≤ 1 := by
  have hsq : 0 ≤ (|z| - 1) ^ 2 := sq_nonneg _
  rw [sub_sq, sq_abs] at hsq
  have hle : |z| ≤ Real.exp (z ^ 2 / 2) :=
    (by linarith : |z| ≤ z ^ 2 / 2 + 1).trans (Real.add_one_le_exp _)
  rw [show -z ^ 2 / 2 = -(z ^ 2 / 2) by ring, Real.exp_neg,
    mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
  exact hle

private lemma integrable_sech_sq_loc {K p₀ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) :
    Integrable (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) volume := by
  have h := canonicalHomoclinic_signed_area_integrable hK hp₀
  have heq : (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) =
      fun t ↦ -(K / (2 * p₀ ^ 2)) *
        ((canonicalHomoclinic K p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).2) t -
          (canonicalHomoclinic K p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic K p₀ s).1) t) := by
    funext t
    rw [(canonicalHomoclinic_symplectic_integrand hK hp₀.le t).2]
    field_simp [hK.ne', hp₀.ne']
  rw [heq]
  exact h.const_mul _

private lemma sech_sq_integral_eq {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∫ t : ℝ, (1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2 = 1 / p₀ := by
  have hsub : ∫ t : ℝ,
      ((canonicalHomoclinic 1 p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic 1 p₀ s).2) t -
        (canonicalHomoclinic 1 p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic 1 p₀ s).1) t) =
      -(2 * p₀) := by
    have h := canonicalHomoclinic_signed_area one_pos hp₀
    rw [canonicalLobeArea_def, div_one] at h
    linarith
  have heq : (fun t : ℝ ↦ (1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) =
      fun t ↦ -(1 / (2 * p₀ ^ 2)) *
        ((canonicalHomoclinic 1 p₀ t).1 * deriv (fun s ↦ (canonicalHomoclinic 1 p₀ s).2) t -
          (canonicalHomoclinic 1 p₀ t).2 * deriv (fun s ↦ (canonicalHomoclinic 1 p₀ s).1) t) := by
    funext t
    rw [(canonicalHomoclinic_symplectic_integrand one_pos hp₀.le t).2]
    field_simp [hp₀.ne']
  rw [heq, integral_const_mul, hsub]
  field_simp [hp₀.ne']

private lemma abs_melnikovKernelG_le {K p₀ σ : ℝ} (hK : 0 < K) (hp₀ : 0 < p₀) (hσ : 0 < σ)
    (t₀ : ℝ) : |melnikovKernelG K p₀ σ t₀| ≤ 1 / (K * σ) := by
  rw [melnikovKernelG_eq_sech_sq hK hp₀.le σ t₀, abs_mul, abs_of_pos (div_pos hp₀ hK)]
  have hle : ∀ t : ℝ, ‖((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
      Real.cosh (2 * p₀ * t) ^ 2‖ ≤ (1 / σ) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) := fun t ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.cosh_pos _) 2)]
    have hz := abs_mul_exp_neg_half_sq_le_one_loc ((t + t₀) / σ)
    have hgauss : |(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))| ≤ 1 / σ := by
      have hexp : -(t + t₀) ^ 2 / (2 * σ ^ 2) = -((t + t₀) / σ) ^ 2 / 2 := by ring
      have heq : (t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2)) =
          ((t + t₀) / σ * Real.exp (-((t + t₀) / σ) ^ 2 / 2)) / σ := by
        rw [hexp]; ring
      rw [heq, abs_div, abs_of_pos hσ, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact div_le_div_of_nonneg_right hz hσ.le
    calc |(t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))| /
          Real.cosh (2 * p₀ * t) ^ 2
        ≤ (1 / σ) / Real.cosh (2 * p₀ * t) ^ 2 :=
          div_le_div_of_nonneg_right hgauss (pow_pos (Real.cosh_pos _) 2).le
      _ = (1 / σ) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) := by ring
  have hint_sech := integrable_sech_sq_loc hK hp₀
  have hnorm_le : |∫ t : ℝ, ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
      Real.cosh (2 * p₀ * t) ^ 2| ≤ 1 / (σ * p₀) := by
    calc |∫ t : ℝ, ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
            Real.cosh (2 * p₀ * t) ^ 2|
        ≤ ∫ t : ℝ, ‖((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
            Real.cosh (2 * p₀ * t) ^ 2‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t : ℝ ↦ ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
              Real.cosh (2 * p₀ * t) ^ 2)
      _ ≤ ∫ t : ℝ, (1 / σ) * ((1 : ℝ) / Real.cosh (2 * p₀ * t) ^ 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hint_sech.const_mul _) (Filter.Eventually.of_forall hle)
      _ = (1 / σ) * (1 / p₀) := by rw [integral_const_mul, sech_sq_integral_eq hp₀]
      _ = 1 / (σ * p₀) := by ring
  calc (p₀ / K) * |∫ t : ℝ, ((t + t₀) / σ ^ 2 * Real.exp (-(t + t₀) ^ 2 / (2 * σ ^ 2))) /
        Real.cosh (2 * p₀ * t) ^ 2|
      ≤ (p₀ / K) * (1 / (σ * p₀)) := mul_le_mul_of_nonneg_left hnorm_le (by positivity)
    _ = 1 / (K * σ) := by field_simp [hK.ne', hp₀.ne', hσ.ne']

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ (1 - x)⁻¹ := inv_anti₀ (sub_pos.mpr hx) h1
    _ = 1 / (1 - x) := (one_div _).symm

private lemma exp_half_neg_ge : (10 / 17 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  have hexp : Real.exp (1 / 2 : ℝ) ^ 2 < (17 / 10 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hhalf : Real.exp (1 / 2 : ℝ) < 17 / 10 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma exp_nine_eighths_neg_ge : (5 / 16 : ℝ) < Real.exp (-(9 / 8 : ℝ)) := by
  have h1 : Real.exp (1 : ℝ) < 14 / 5 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 :=
    (exp_le_inv_one_sub (by norm_num : (1 / 8 : ℝ) < 1)).trans_eq (by norm_num)
  have h3 : Real.exp (9 / 8 : ℝ) < 16 / 5 := by
    rw [show (9 / 8 : ℝ) = 1 + 1 / 8 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 8 : ℝ)]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
  linarith

private lemma cosh_le_of_abs_le {x : ℝ} : Real.cosh x = Real.cosh |x| := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

private lemma inv_cosh_sq_three_fifths_ge :
    ∀ x : ℝ, |x| ≤ 3 / 5 → (3 / 5 : ℝ) ≤ 1 / Real.cosh x ^ 2 := by
  intro x hx
  have hexp_hi : Real.exp (3 / 5 : ℝ) ≤ 125 / 64 := by
    have h1 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 :=
      (exp_le_inv_one_sub (by norm_num : (1 / 5 : ℝ) < 1)).trans_eq (by norm_num)
    rw [show (3 / 5 : ℝ) = (3 : ℕ) * (1 / 5 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 3).trans_eq (by norm_num)
  have hexp_lo : Real.exp (-(3 / 5 : ℝ)) ≤ 5 / 8 := by
    rw [Real.exp_neg]
    have h1 : (8 / 5 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by linarith [Real.add_one_le_exp (3 / 5 : ℝ)]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hch_abs : Real.cosh |x| ≤ Real.cosh (3 / 5 : ℝ) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)] using hx)
  have hch : Real.cosh x ≤ 165 / 128 := by
    rw [cosh_le_of_abs_le]
    refine hch_abs.trans ?_
    rw [Real.cosh_eq]
    linarith
  have hsq : Real.cosh x ^ 2 ≤ (165 / 128 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos _).le hch 2
  exact (by norm_num : (3 / 5 : ℝ) ≤ 1 / (165 / 128 : ℝ) ^ 2).trans
    (one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2) hsq)

private lemma inv_cosh_sq_nine_fifths_le :
    ∀ x : ℝ, 9 / 5 ≤ x → (1 : ℝ) / Real.cosh x ^ 2 ≤ 1 / 7 := by
  intro x hx
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; linarith
  have he45 : (1296 / 625 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
    have h1 : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    rw [show (4 / 5 : ℝ) = (4 : ℕ) * (1 / 5 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (1296 / 625 : ℝ) = (6 / 5 : ℝ) ^ 4).symm ▸
      pow_le_pow_left₀ (by norm_num) h1 4
  have he95 : (55 / 10 : ℝ) ≤ Real.exp (9 / 5 : ℝ) := by
    rw [show (9 / 5 : ℝ) = 1 + 4 / 5 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ), Real.exp_pos (4 / 5 : ℝ)]
  have hch : (55 / 20 : ℝ) ≤ Real.cosh x := by
    have h1 : Real.cosh (9 / 5 : ℝ) ≤ Real.cosh x := Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; exact hx)
    have h2 : (55 / 20 : ℝ) ≤ Real.cosh (9 / 5 : ℝ) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(9 / 5 : ℝ))]
    exact h2.trans h1
  have hsq : (7 : ℝ) ≤ Real.cosh x ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hsq

private lemma inv_cosh_sq_three_tenths_ge :
    ∀ x : ℝ, |x| ≤ 3 / 10 → (4 / 5 : ℝ) ≤ 1 / Real.cosh x ^ 2 := by
  intro x hx
  have hexp_hi : Real.exp (3 / 10 : ℝ) ≤ 1000 / 729 := by
    have h1 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
      (exp_le_inv_one_sub (by norm_num : (1 / 10 : ℝ) < 1)).trans_eq (by norm_num)
    rw [show (3 / 10 : ℝ) = (3 : ℕ) * (1 / 10 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h1 3).trans_eq (by norm_num)
  have hexp_lo : Real.exp (-(3 / 10 : ℝ)) ≤ 10 / 13 := by
    rw [Real.exp_neg]
    have h1 : (13 / 10 : ℝ) ≤ Real.exp (3 / 10 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 10 : ℝ)]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hch_abs : Real.cosh |x| ≤ Real.cosh (3 / 10 : ℝ) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 10)] using hx)
  have hch : Real.cosh x ≤ 11 / 10 := by
    rw [cosh_le_of_abs_le]
    refine hch_abs.trans ?_
    rw [Real.cosh_eq]
    linarith
  have hsq : Real.cosh x ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.cosh_pos _).le hch 2
  exact (by norm_num : (4 / 5 : ℝ) ≤ 1 / (11 / 10 : ℝ) ^ 2).trans
    (one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2) hsq)

private lemma inv_cosh_sq_two_le :
    ∀ x : ℝ, 2 ≤ x → (1 : ℝ) / Real.cosh x ^ 2 ≤ 1 / 12 := by
  intro x hx
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9; linarith
  have he2 : (729 / 100 : ℝ) ≤ Real.exp (2 : ℝ) := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    nlinarith
  have hch : (729 / 200 : ℝ) ≤ Real.cosh x := by
    have h1 : Real.cosh (2 : ℝ) ≤ Real.cosh x := Real.cosh_le_cosh.mpr
      (by rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; exact hx)
    have h2 : (729 / 200 : ℝ) ≤ Real.cosh (2 : ℝ) := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(2 : ℝ))]
    exact h2.trans h1
  have hsq : (12 : ℝ) ≤ Real.cosh x ^ 2 := by nlinarith
  exact one_div_le_one_div_of_le (by norm_num) hsq

private lemma integral_eq_setIntegral_Ioi_add_neg_loc {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = ∫ x in Set.Ioi (0 : ℝ), (f x + f (-x)) := by
  have hadd := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hf
  rw [compl_Iic, MeasureTheory.integral_Iic_eq_integral_Iio] at hadd
  have hfold : ∫ x in Set.Iio (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f (-x) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_neg_eq_self]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x <;> simp [hx]
  rw [← hadd, hfold, add_comm, ← integral_add hf.integrableOn hf.comp_neg.integrableOn]

private lemma melnikovKernelG_table1_lower_bound :
    (1 / 4 : ℝ) < melnikovKernelG 1 (3 / 2) (3 / 10) (2 / 5) := by
  have hK : (0 : ℝ) < 1 := one_pos
  have hp₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hσ : (0 : ℝ) < 3 / 10 := by norm_num
  rw [melnikovKernelG_eq_sech_sq hK hp₀.le (3 / 10) (2 / 5)]
  let f : ℝ → ℝ := fun u ↦
    (u / (3 / 10) ^ 2 * Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2))) /
      Real.cosh (2 * (3 / 2) * (u - 2 / 5)) ^ 2
  let g : ℝ → ℝ := fun u ↦ f u + f (-u)
  have hcont_f : Continuous f := by
    refine (((continuous_id.div_const _).mul
      (Real.continuous_exp.comp (((continuous_id.pow 2).neg).div_const _))).div
      ((Real.continuous_cosh.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).pow 2)
      fun _ ↦ pow_ne_zero 2 (Real.cosh_pos _).ne')
  have hint_f : Integrable f volume := by
    have hcomp := (integrable_sech_sq_loc hK hp₀).const_mul (1 / (3 / 10 : ℝ))
    have hdom : Integrable (fun u ↦ (1 / (3 / 10 : ℝ)) *
        ((1 : ℝ) / Real.cosh (2 * (3 / 2) * (u - 2 / 5)) ^ 2)) volume :=
      hcomp.comp_sub_right (2 / 5 : ℝ)
    refine hdom.mono hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (Real.cosh_pos _) 2),
      Real.norm_of_nonneg (by positivity)]
    have hz := abs_mul_exp_neg_half_sq_le_one_loc (u / (3 / 10))
    have hgauss : |u / (3 / 10) ^ 2 * Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2))| ≤
        1 / (3 / 10 : ℝ) := by
      have hexp : -u ^ 2 / (2 * (3 / 10 : ℝ) ^ 2) = -(u / (3 / 10)) ^ 2 / 2 := by ring
      have heq : u / (3 / 10) ^ 2 * Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2)) =
          (u / (3 / 10) * Real.exp (-(u / (3 / 10)) ^ 2 / 2)) / (3 / 10) := by
        rw [hexp]; ring
      rw [heq, abs_div, abs_of_pos hσ, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact div_le_div_of_nonneg_right hz hσ.le
    calc |u / (3 / 10) ^ 2 * Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2))| /
          Real.cosh (2 * (3 / 2) * (u - 2 / 5)) ^ 2
        ≤ (1 / (3 / 10 : ℝ)) / Real.cosh (2 * (3 / 2) * (u - 2 / 5)) ^ 2 :=
          div_le_div_of_nonneg_right hgauss (pow_pos (Real.cosh_pos _) 2).le
      _ = (1 / (3 / 10 : ℝ)) * ((1 : ℝ) / Real.cosh (2 * (3 / 2) * (u - 2 / 5)) ^ 2) := by ring
  have hint_g : IntegrableOn g (Ioi (0 : ℝ)) volume := (hint_f.add hint_f.comp_neg).integrableOn
  have htrans : ∫ t : ℝ, ((t + 2 / 5) / (3 / 10) ^ 2 *
        Real.exp (-(t + 2 / 5) ^ 2 / (2 * (3 / 10) ^ 2))) /
      Real.cosh (2 * (3 / 2) * t) ^ 2 = ∫ u in Ioi (0 : ℝ), g u := by
    have h1 : ∫ t : ℝ, ((t + 2 / 5) / (3 / 10) ^ 2 *
          Real.exp (-(t + 2 / 5) ^ 2 / (2 * (3 / 10) ^ 2))) /
        Real.cosh (2 * (3 / 2) * t) ^ 2 = ∫ u : ℝ, f u := by
      rw [show (fun t : ℝ ↦ ((t + 2 / 5) / (3 / 10) ^ 2 *
            Real.exp (-(t + 2 / 5) ^ 2 / (2 * (3 / 10) ^ 2))) /
          Real.cosh (2 * (3 / 2) * t) ^ 2) = fun t ↦ f (t + 2 / 5) from
        funext fun t ↦ by simp [f], MeasureTheory.integral_add_right_eq_self]
    rw [h1, integral_eq_setIntegral_Ioi_add_neg_loc hint_f]
  have hg_eq : ∀ u : ℝ, g u = (u / (3 / 10) ^ 2 * Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2))) *
      (1 / Real.cosh (3 * (u - 2 / 5)) ^ 2 - 1 / Real.cosh (3 * (u + 2 / 5)) ^ 2) := fun u ↦ by
    dsimp [g, f]
    rw [show -(-u) ^ 2 = -u ^ 2 by ring,
      show 2 * (3 / 2) * (-u - 2 / 5) = -(3 * (u + 2 / 5)) by ring, Real.cosh_neg,
      show (2 : ℝ) * (3 / 2) * (u - 2 / 5) = 3 * (u - 2 / 5) by ring]
    ring
  have hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := fun u hu ↦ by
    rw [hg_eq]
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hcosh_le : Real.cosh (3 * (u - 2 / 5)) ≤ Real.cosh (3 * (u + 2 / 5)) := by
      rw [Real.cosh_le_cosh, abs_le]
      rw [abs_of_pos (by positivity : 0 < 3 * (u + 2 / 5))]
      constructor <;> linarith
    have hsq_le := pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le 2
    exact mul_nonneg (mul_nonneg (div_nonneg hu_pos.le (by positivity)) (Real.exp_pos _).le)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos (Real.cosh_pos _) 2) hsq_le))
  have hI1_lb : ∀ u ∈ Icc (1 / 5 : ℝ) (3 / 10 : ℝ),
      (20 / 9 : ℝ) * (10 / 17) * (3 / 5 - 1 / 7) ≤ g u := fun u hu ↦ by
    rw [hg_eq]
    have hu1 : (20 / 9 : ℝ) ≤ u / (3 / 10) ^ 2 := by
      rw [le_div_iff₀ (by norm_num)]; linarith [hu.1]
    have hexp : (10 / 17 : ℝ) ≤ Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2)) := by
      have hsq : u ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
      have harg : -(1 / 2 : ℝ) ≤ -u ^ 2 / (2 * (3 / 10) ^ 2) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      exact exp_half_neg_ge.le.trans (Real.exp_le_exp.mpr harg)
    have hsech1 : (3 / 5 : ℝ) ≤ 1 / Real.cosh (3 * (u - 2 / 5)) ^ 2 :=
      inv_cosh_sq_three_fifths_ge _ (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hsech2 : 1 / Real.cosh (3 * (u + 2 / 5)) ^ 2 ≤ 1 / 7 :=
      inv_cosh_sq_nine_fifths_le _ (by linarith [hu.1])
    have hdiff : (3 / 5 - 1 / 7 : ℝ) ≤
        1 / Real.cosh (3 * (u - 2 / 5)) ^ 2 - 1 / Real.cosh (3 * (u + 2 / 5)) ^ 2 := by linarith
    exact mul_le_mul (mul_le_mul hu1 hexp (by norm_num) (by linarith)) hdiff (by norm_num)
      (by positivity)
  have hI2_lb : ∀ u ∈ Icc (3 / 10 : ℝ) (9 / 20 : ℝ),
      (10 / 3 : ℝ) * (5 / 16) * (4 / 5 - 1 / 12) ≤ g u := fun u hu ↦ by
    rw [hg_eq]
    have hu1 : (10 / 3 : ℝ) ≤ u / (3 / 10) ^ 2 := by
      rw [le_div_iff₀ (by norm_num)]; linarith [hu.1]
    have hexp : (5 / 16 : ℝ) ≤ Real.exp (-u ^ 2 / (2 * (3 / 10) ^ 2)) := by
      have hsq : u ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
      have harg : -(9 / 8 : ℝ) ≤ -u ^ 2 / (2 * (3 / 10) ^ 2) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      exact exp_nine_eighths_neg_ge.le.trans (Real.exp_le_exp.mpr harg)
    have hsech1 : (4 / 5 : ℝ) ≤ 1 / Real.cosh (3 * (u - 2 / 5)) ^ 2 :=
      inv_cosh_sq_three_tenths_ge _ (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have hsech2 : 1 / Real.cosh (3 * (u + 2 / 5)) ^ 2 ≤ 1 / 12 :=
      inv_cosh_sq_two_le _ (by linarith [hu.1])
    have hdiff : (4 / 5 - 1 / 12 : ℝ) ≤
        1 / Real.cosh (3 * (u - 2 / 5)) ^ 2 - 1 / Real.cosh (3 * (u + 2 / 5)) ^ 2 := by linarith
    exact mul_le_mul (mul_le_mul hu1 hexp (by norm_num) (by linarith)) hdiff (by norm_num)
      (by positivity)
  have hint_sub : ∫ u in Icc (1 / 5 : ℝ) (9 / 20 : ℝ), g u ≤ ∫ u in Ioi (0 : ℝ), g u :=
    MeasureTheory.setIntegral_mono_set hint_g (ae_restrict_of_forall_mem measurableSet_Ioi hg_nn)
      (Filter.Eventually.of_forall fun u hu ↦ mem_Ioi.mpr (by linarith [hu.1]))
  have hIoc_split : ∫ u in Ioc (1 / 5 : ℝ) (9 / 20 : ℝ), g u =
      (∫ u in (1 / 5 : ℝ)..(3 / 10 : ℝ), g u) + (∫ u in (3 / 10 : ℝ)..(9 / 20 : ℝ), g u) := by
    have hcont_g : Continuous g := hcont_f.add (hcont_f.comp continuous_neg)
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 5 : ℝ) ≤ 9 / 20)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (1 / 5) (3 / 10))
      (hcont_g.intervalIntegrable (3 / 10) (9 / 20))).symm
  have hIcc_eq_Ioc : ∫ u in Icc (1 / 5 : ℝ) (9 / 20 : ℝ), g u =
      ∫ u in Ioc (1 / 5 : ℝ) (9 / 20 : ℝ), g u := MeasureTheory.integral_Icc_eq_integral_Ioc
  have hint1 : (1 / 10 : ℝ) * ((20 / 9 : ℝ) * (10 / 17) * (3 / 5 - 1 / 7)) ≤
      ∫ u in (1 / 5 : ℝ)..(3 / 10 : ℝ), g u := by
    have hcont_g : Continuous g := hcont_f.add (hcont_f.comp continuous_neg)
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 / 5 : ℝ) ≤ 3 / 10)
      (continuous_const.intervalIntegrable _ _) (hcont_g.intervalIntegrable (1 / 5) (3 / 10))
      hI1_lb
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hint2 : (3 / 20 : ℝ) * ((10 / 3 : ℝ) * (5 / 16) * (4 / 5 - 1 / 12)) ≤
      ∫ u in (3 / 10 : ℝ)..(9 / 20 : ℝ), g u := by
    have hcont_g : Continuous g := hcont_f.add (hcont_f.comp continuous_neg)
    have hm := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (3 / 10 : ℝ) ≤ 9 / 20)
      (continuous_const.intervalIntegrable _ _) (hcont_g.intervalIntegrable (3 / 10) (9 / 20))
      hI2_lb
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  rw [htrans]
  have hsum : (1 / 4 : ℝ) < ((3 / 2 : ℝ) / 1) *
      ((1 / 10 : ℝ) * ((20 / 9 : ℝ) * (10 / 17) * (3 / 5 - 1 / 7)) +
        (3 / 20 : ℝ) * ((10 / 3 : ℝ) * (5 / 16) * (4 / 5 - 1 / 12))) := by norm_num
  have hmono : ((3 / 2 : ℝ) / 1) *
      ((1 / 10 : ℝ) * ((20 / 9 : ℝ) * (10 / 17) * (3 / 5 - 1 / 7)) +
        (3 / 20 : ℝ) * ((10 / 3 : ℝ) * (5 / 16) * (4 / 5 - 1 / 12))) ≤
      ((3 / 2 : ℝ) / 1) * ∫ u in Ioi (0 : ℝ), g u := by
    gcongr
    linarith [hint_sub, hIcc_eq_Ioc, hIoc_split, hint1, hint2]
  exact hsum.trans_le hmono

/-- Quantitative Table 1 bounds on `kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10)`:
`1 / 10 < A_crit < 6` (`Kerr_cat_qubit_Arxiv.tex`, Table 1 and Fig 3/4). -/
theorem table1_criticalAmplitude_bounds :
    (1 / 10 : ℝ) < kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10) ∧
      kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10) < 6 := by
  have hK : (0 : ℝ) < 1 := one_pos
  have hp₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hσ : (0 : ℝ) < 3 / 10 := by norm_num
  have hGmax_pos : 0 < melnikovKernelMax 1 (3 / 2) (3 / 10) :=
    melnikovKernelMax_pos hK hp₀ hσ
  have hGmax_le : melnikovKernelMax 1 (3 / 2) (3 / 10) ≤ 10 / 3 := by
    rw [melnikovKernelMax_apply]
    exact (le_abs_self _).trans
      ((abs_melnikovKernelG_le hK hp₀ hσ _).trans_eq (by norm_num))
  have hGmax_gt : (1 / 4 : ℝ) < melnikovKernelMax 1 (3 / 2) (3 / 10) :=
    melnikovKernelG_table1_lower_bound.trans_le
      (melnikovKernelG_le_melnikovKernelMax hK hp₀ hσ (2 / 5))
  have hcrit : kpoCriticalAmplitude 1 (3 / 2) 1 (3 / 10) =
      (3 / 2) / melnikovKernelMax 1 (3 / 2) (3 / 10) := by
    rw [kpoCriticalAmplitude_apply, canonicalLobeArea_def]; norm_num
  rw [hcrit]
  constructor
  · exact (lt_div_iff₀ hGmax_pos).mpr (by linarith)
  · exact (div_lt_iff₀ hGmax_pos).mpr (by linarith)

/-- Joint non-vacuity of the gate-stage Melnikov theory (`MelnikovSplitting.lean` and
`MelnikovTransport.lean`) on Table 1 + Figure 3 parameters (`κ = 1, K = 1, p₀ = 3/2, σ = 3/10`,
detuning `Δ = 1/10`): exact baseline `M(0) = -(3 / 2)`, uniform manifold separation at
sub-threshold amplitude `A = 1 / 10`, and two distinct transversal homoclinic crossings with
global perturbed homoclinic orbits at Figure 3 super-threshold amplitude `A = 6`. -/
theorem table1_melnikov_transport_nonvacuity :
    Dynamics.aperiodicMelnikov (canonicalHomoclinic 1 (3 / 2))
        (kpoGatePerturbation 1 (1 / 10) 6 (3 / 10)) 0 = -(3 / 2) ∧
      (∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0,
        ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
          Dynamics.IsPerturbedHyperbolicSaddle
            (TauCeti.stdSymplecticForm.hamiltonianVectorField
              (effectiveHamiltonian 0 1 (3 / 2)))
            (kpoGatePerturbation 1 (1 / 10) (1 / 10) (3 / 10)) (0, 0) r₀ C ε (γ_ε ε) ∧
          (∀ t₀ : ℝ, Dynamics.IsPrimaryUnstableCrossing
            (TauCeti.stdSymplecticForm.hamiltonianVectorField
              (effectiveHamiltonian 0 1 (3 / 2)))
            (kpoGatePerturbation 1 (1 / 10) (1 / 10) (3 / 10)) (canonicalHomoclinic 1 (3 / 2))
            (Dynamics.normalCrossSectionDir
              (TauCeti.stdSymplecticForm.hamiltonianVectorField
                (effectiveHamiltonian 0 1 (3 / 2)))
              (canonicalHomoclinic 1 (3 / 2)))
            (γ_ε ε) r₀ C_dec α ε t₀ (d_u ε t₀)) ∧
          (∀ t₀ : ℝ, Dynamics.IsPrimaryStableCrossing
            (TauCeti.stdSymplecticForm.hamiltonianVectorField
              (effectiveHamiltonian 0 1 (3 / 2)))
            (kpoGatePerturbation 1 (1 / 10) (1 / 10) (3 / 10)) (canonicalHomoclinic 1 (3 / 2))
            (Dynamics.normalCrossSectionDir
              (TauCeti.stdSymplecticForm.hamiltonianVectorField
                (effectiveHamiltonian 0 1 (3 / 2)))
              (canonicalHomoclinic 1 (3 / 2)))
            (γ_ε ε) r₀ C_dec α ε t₀ (d_s ε t₀)) ∧
          (∀ t₀ : ℝ, d_u ε t₀ < d_s ε t₀ ∧ d_u ε t₀ ≠ d_s ε t₀)) ∧
      (∃ t₁ ∈ Set.Ioo 0 (melnikovPeakTime 1 (3 / 2) (3 / 10)),
        ∃ t₂ ∈ Set.Ioi (melnikovPeakTime 1 (3 / 2) (3 / 10)),
          Dynamics.aperiodicMelnikov (canonicalHomoclinic 1 (3 / 2))
              (kpoGatePerturbation 1 (1 / 10) 6 (3 / 10)) t₁ = 0 ∧
            Dynamics.aperiodicMelnikov (canonicalHomoclinic 1 (3 / 2))
              (kpoGatePerturbation 1 (1 / 10) 6 (3 / 10)) t₂ = 0 ∧
            ∃ ε₁ > 0, ∃ r₀ > 0, ∃ C > 0, ∃ C_dec > 0, ∃ α > 0, ∃ C_t > 0,
              ∃ (γ_ε : ℝ → ℝ → ℝ × ℝ) (d_u d_s : ℝ → ℝ → ℝ), ∀ ε ∈ Set.Ioo 0 ε₁,
                Dynamics.IsPerturbedHyperbolicSaddle
                  (TauCeti.stdSymplecticForm.hamiltonianVectorField
                    (effectiveHamiltonian 0 1 (3 / 2)))
                  (kpoGatePerturbation 1 (1 / 10) 6 (3 / 10)) (0, 0) r₀ C ε (γ_ε ε) ∧
                ∃ t_ε₁ ∈ Set.Ioo 0 (melnikovPeakTime 1 (3 / 2) (3 / 10)),
                  ∃ t_ε₂ ∈ Set.Ioi (melnikovPeakTime 1 (3 / 2) (3 / 10)),
                    t_ε₁ < t_ε₂ ∧ |t_ε₁ - t₁| ≤ C_t * ε ∧ |t_ε₂ - t₂| ≤ C_t * ε ∧
                    d_u ε t_ε₁ = d_s ε t_ε₁ ∧ d_u ε t_ε₂ = d_s ε t_ε₂ ∧
                    deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε₁ ≠ 0 ∧
                    deriv (fun τ ↦ d_u ε τ - d_s ε τ) t_ε₂ ≠ 0 ∧
                    (∃ ψ₁ : ℝ → ℝ × ℝ,
                      (∀ t : ℝ, HasDerivAt ψ₁
                        (TauCeti.stdSymplecticForm.hamiltonianVectorField
                          (effectiveHamiltonian 0 1 (3 / 2)) (ψ₁ t) +
                          ε • kpoGatePerturbation 1 (1 / 10) 6 (3 / 10) t (ψ₁ t)) t) ∧
                      ψ₁ t_ε₁ = canonicalHomoclinic 1 (3 / 2) 0 +
                        d_u ε t_ε₁ • Dynamics.normalCrossSectionDir
                          (TauCeti.stdSymplecticForm.hamiltonianVectorField
                            (effectiveHamiltonian 0 1 (3 / 2)))
                          (canonicalHomoclinic 1 (3 / 2)) ∧
                      (∀ t : ℝ, ‖ψ₁ t - canonicalHomoclinic 1 (3 / 2) (t - t_ε₁)‖ ≤ r₀) ∧
                      (∀ t ≤ t_ε₁, ‖ψ₁ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε₁))) ∧
                      (∀ t ≥ t_ε₁, ‖ψ₁ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε₁)))) ∧
                    (∃ ψ₂ : ℝ → ℝ × ℝ,
                      (∀ t : ℝ, HasDerivAt ψ₂
                        (TauCeti.stdSymplecticForm.hamiltonianVectorField
                          (effectiveHamiltonian 0 1 (3 / 2)) (ψ₂ t) +
                          ε • kpoGatePerturbation 1 (1 / 10) 6 (3 / 10) t (ψ₂ t)) t) ∧
                      ψ₂ t_ε₂ = canonicalHomoclinic 1 (3 / 2) 0 +
                        d_u ε t_ε₂ • Dynamics.normalCrossSectionDir
                          (TauCeti.stdSymplecticForm.hamiltonianVectorField
                            (effectiveHamiltonian 0 1 (3 / 2)))
                          (canonicalHomoclinic 1 (3 / 2)) ∧
                      (∀ t : ℝ, ‖ψ₂ t - canonicalHomoclinic 1 (3 / 2) (t - t_ε₂)‖ ≤ r₀) ∧
                      (∀ t ≤ t_ε₂, ‖ψ₂ t - γ_ε ε t‖ ≤ C_dec * Real.exp (α * (t - t_ε₂))) ∧
                      (∀ t ≥ t_ε₂, ‖ψ₂ t - γ_ε ε t‖ ≤ C_dec * Real.exp (-α * (t - t_ε₂))))) := by
  have heval0 : Dynamics.aperiodicMelnikov (canonicalHomoclinic 1 (3 / 2))
      (kpoGatePerturbation 1 (1 / 10) 6 (3 / 10)) 0 = -(3 / 2) := by
    rw [aperiodicMelnikov_canonical_eval_zero 1 (1 / 10) 6 one_pos
      (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num), canonicalLobeArea_def]
    norm_num
  have ⟨hA_lo, hA_hi⟩ := table1_criticalAmplitude_bounds
  exact ⟨heval0,
    kpo_gate_separated_of_lt_critical (1 / 10) one_pos (by norm_num) (by norm_num) one_pos
      (by norm_num) hA_lo,
    kpo_gate_two_transversal_crossings_of_gt_critical (1 / 10) one_pos (by norm_num)
      (by norm_num) one_pos hA_hi⟩

end MelnikovWitnesses

end Papers.arxiv_2604_24042

end
