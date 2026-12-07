module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.LimitingOracles
public import Papers.arxiv_2610_16845.StochasticMoments
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Limiting Oracle Risks, Uniform Error Rates, and Zero-Budget Counterexamples

Appendix B.5 full-domain lower and upper oracle bounds, Theorem 3.2 (`thm:oracle-limits` and
`eq:oracle-limit-errors`) in both deterministic and stochastic `IsFreshBinarySGD` forms, and the
`τ = 0` counterexamples of `arXiv:2610.16845v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.deterministicOracleRisk_standardized_lower` /
  `deterministicStableOracleRisk_standardized_upper`: uniform `O(b)` lower and upper bounds for
  standardized oracle risks.
* `Papers.arxiv_2610_16845.deterministicOracleRisk_unscaled_lower` /
  `deterministicStableOracleRisk_unscaled_upper`: uniform `O(b log(1 / b))` lower and upper
  bounds for unscaled oracle risks.
* `Papers.arxiv_2610_16845.thm_oracle_limits_uniform` / `thm_oracle_limits` (and deterministic
  and stable counterparts): uniform error rates (`eq:oracle-limit-errors`) and convergence
  `R_A^*(M_q) → L_A(τ)` (`thm:oracle-limits`).
* `Papers.arxiv_2610_16845.deterministicOracleRisk_unscaled_one_step` /
  `tendsto_deterministicOracleRisk_unscaled_one_step` /
  `tendsto_deterministicOracleRisk_unscaled_zero_budget_atTop`: `τ = 0` counterexamples attaining
  limits `1 / 4` and `0`.

## Source correspondence

* Section 3 (`thm:oracle-limits`, `eq:oracle-limit-errors`, `main.tex` lines 501–521) and
  Appendix B, Subsection B.5 (`main.tex` lines 1316–1379) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Elementary Helpers -/

private lemma deterministicOracleRisk_le_deterministicStableOracleRisk (A : FeatureScaling)
    {q σSq s r : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (M : ℕ) :
    deterministicOracleRisk A q σSq s r M ≤ deterministicStableOracleRisk A q σSq s r M :=
  le_deterministicStableOracleRisk A q σSq s r M fun _ hα _ hk ↦
    deterministicOracleRisk_le A hq0 hq1 hσ hs hr hα.1 hk

private lemma deterministicRareRisk_nonneg' {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (α : ℝ) (k : ℕ) : 0 ≤ deterministicRareRisk .unscaled q 1 4 0 α k := by
  rw [deterministicRareRisk_eq_momentPair]
  have hm :=
    momentPair_nonneg .unscaled hq0 hq1 zero_le_one (by norm_num : (0 : ℝ) ≤ 4) le_rfl α k
  linarith only [hm.1, mul_nonneg (rareWeight_nonneg q) hm.2]

private lemma one_sub_four_mul_rareVar_le_rareWeight {q : ℝ} (hq0 : 0 ≤ q) (hq2 : q ≤ 1 / 2) :
    1 - 4 * rareVar q ≤ rareWeight q := by
  linarith only [one_sub_rareWeight_le_four_mul_rareVar hq0 hq2]

private lemma rareVar_le_self (q : ℝ) : rareVar q ≤ q := by
  rw [rareVar_def]; nlinarith only [sq_nonneg q]

private lemma one_le_log_inv_of_le_one_ninth {b : ℝ} (hb0 : 0 < b) (hb9 : b ≤ 1 / 9) :
    1 ≤ Real.log (1 / b) := by
  have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith only [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 2 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith only [hmul]
  have hexp1 : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith only [hhalf, Real.exp_pos (1 / 2 : ℝ)]
  have h9 : (9 : ℝ) ≤ 1 / b := (le_div_iff₀ hb0).mpr (by linarith only [hb9])
  exact (Real.log_exp 1).symm.trans_le
    (Real.log_le_log (Real.exp_pos 1) (by linarith only [hexp1, h9]))

private lemma mul_log_inv_le_two_sqrt {b : ℝ} (hb0 : 0 < b) :
    b * Real.log (1 / b) ≤ 2 * Real.sqrt b := by
  have hs0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hlog : Real.log (1 / b) ≤ 2 * (Real.sqrt b)⁻¹ := by
    rw [show 1 / b = ((Real.sqrt b)⁻¹) ^ 2 by rw [inv_pow, Real.sq_sqrt hb0.le, one_div],
      Real.log_pow]
    push_cast; linarith only [Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)]
  calc b * Real.log (1 / b) ≤ b * (2 * (Real.sqrt b)⁻¹) := mul_le_mul_of_nonneg_left hlog hb0.le
    _ = 2 * ((Real.sqrt b * Real.sqrt b) * (Real.sqrt b)⁻¹) := by
        rw [Real.mul_self_sqrt hb0.le]; ring
    _ = 2 * Real.sqrt b := by rw [mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1),
        show (1 - x) * (1 - (k : ℝ) * x) = 1 - ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 by
          push_cast; ring, show 0 ≤ (k : ℝ) * x ^ 2 by positivity]

private lemma unscaledCommonFactor_pow_le_exp {α : ℝ} (hα3 : α ≤ 3) (k : ℕ) :
    unscaledCommonFactor α ^ k ≤ Real.exp (-((k : ℝ) * α) / 2) := by
  have hstep : unscaledCommonFactor α ≤ Real.exp (-(α / 2)) := by
    rw [unscaledCommonFactor_def]
    refine (pow_le_pow_left₀ (by linarith only [hα3])
      (by linarith only [Real.add_one_le_exp (-(α / 4))] :
        1 - α / 4 ≤ Real.exp (-(α / 4))) 2).trans_eq ?_
    rw [sq, ← Real.exp_add]; congr 1; ring
  exact (pow_le_pow_left₀ (unscaledCommonFactor_nonneg α) hstep k).trans_eq
    (by rw [← Real.exp_nat_mul]; congr 1; ring)

private lemma abs_unscaled_common_transient_le {s ν α b : ℝ} (r t : ℝ) {k : ℕ}
    (hs : 0 ≤ s) (hν : 0 ≤ ν) (hα0 : 0 ≤ α) (hα3 : α ≤ 3)
    (hAb : unscaledCommonFactor α ^ k ≤ b) :
    |(unscaledCommonFactor α ^ k * (s / 4) +
        (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α +
        limitingRareFlowUnscaled r ν α t) / 2 -
      limitingTrajectoryUnscaled r ν α t| ≤ b * (s / 4 + 3 * ν / 5) / 2 := by
  have hA0 : 0 ≤ unscaledCommonFactor α ^ k := pow_nonneg (unscaledCommonFactor_nonneg α) k
  obtain ⟨hg0, hg3⟩ := unscaledCommonNoise_bounds hν hα0 hα3
  rw [show (unscaledCommonFactor α ^ k * (s / 4) +
        (1 - unscaledCommonFactor α ^ k) * unscaledCommonNoise ν α +
        limitingRareFlowUnscaled r ν α t) / 2 - limitingTrajectoryUnscaled r ν α t =
      unscaledCommonFactor α ^ k * (s / 4 - unscaledCommonNoise ν α) / 2 by
      rw [limitingTrajectoryUnscaled_def]; ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_nonneg hA0]
  have hbd : |s / 4 - unscaledCommonNoise ν α| ≤ s / 4 + 3 * ν / 5 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ s / 4), abs_of_nonneg hg0]; linarith only [hg3]
  exact div_le_div_of_nonneg_right
    (mul_le_mul hAb hbd (abs_nonneg _) (hA0.trans hAb)) (by norm_num)

private lemma tendsto_rareVar_zero {ι : Type*} {F : Filter ι} {q : ι → ℝ}
    (hq : Tendsto q F (nhds 0)) : Tendsto (fun i ↦ rareVar (q i)) F (nhds 0) := by
  simpa [rareVar_def] using hq.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hq)

private lemma tendsto_sqrt_nat_atTop {ι : Type*} {F : Filter ι} {M : ι → ℕ}
    (hM : Tendsto M F atTop) : Tendsto (fun i ↦ Real.sqrt (M i : ℝ)) F atTop := by
  rw [tendsto_atTop]; intro B
  filter_upwards [hM.eventually (eventually_ge_atTop (Nat.ceil (max B 0 ^ 2) + 1))] with i hi
  exact (le_max_left B 0).trans ((Real.sqrt_sq (le_max_right B 0)).symm.le.trans
    (Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hi.trans' (Nat.le_succ _))))))

/-! ### Appendix B.5: Uniform Lower and Upper Bounds over Full Oracle Domains -/

/-- Uniform `O(b)` lower bound for `deterministicOracleRisk .standardized` over all rates `α ≥ 0`
and stops `k ≤ M` (`main.tex:1318-1321`). -/
theorem deterministicOracleRisk_standardized_lower (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ C ≥ 0, ∀ {q : ℝ} {M : ℕ},
      0 ≤ q → q ≤ 1 / 2 → rareVar q ≤ 1 / 9 → (M : ℝ) * rareVar q ≤ T₁ →
        limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q) - C * rareVar q ≤
          deterministicOracleRisk .standardized q ν s r M := by
  obtain ⟨Cu, hCu, hU⟩ := uniform_approx_standardized s r ν T₁ hs hr hν hT
  obtain ⟨Ls, hLs, hLip⟩ := limitingTrajectoryStd_lipschitz_rate s r ν T₁ hs hr hν hT
  have hv : 0 ≤ initialSubgroupSignal s r := by rw [initialSubgroupSignal_def]; positivity
  let C := max (Cu + 9 * Ls) (2 * initialSubgroupSignal s r)
  refine ⟨C, by dsimp [C]; positivity, fun {q M} hq0 hq2 hb9 hMT ↦ ?_⟩
  have hb0 := rareVar_nonneg hq0 (by linarith only [hq2])
  refine le_deterministicOracleRisk .standardized q ν s r M fun α hα k hk ↦ ?_
  have ht0 : 0 ≤ (k : ℝ) * rareVar q := mul_nonneg (Nat.cast_nonneg k) hb0
  have htT : (k : ℝ) * rareVar q ≤ (M : ℝ) * rareVar q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb0
  have htT₁ : (k : ℝ) * rareVar q ≤ T₁ := htT.trans hMT
  rcases le_total (stdRateCutoff (rareVar q)) α with hcut | hcut
  · have hge := deterministicRareRisk_standardized_ge_cutoff hq0 hq2 hν hs hr hcut k
    have hL0 : limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q) ≤
        initialSubgroupSignal s r / 2 := by
      have h0 := limitingOracleRisk_le .standardized s r ν ((M : ℝ) * rareVar q)
        ⟨le_rfl, zero_le_one⟩
      rwa [← limitingTrajectoryStd_eq_limitingObjective s r ν 0 _ (by norm_num),
        limitingTrajectoryStd_zero_rate] at h0
    have h2v := mul_le_mul_of_nonneg_right (le_max_right (Cu + 9 * Ls)
      (2 * initialSubgroupSignal s r)) hb0
    have hwv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (one_sub_four_mul_rareVar_le_rareWeight hq0 hq2) hv) (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [hge, hL0, h2v, hwv,
      show (1 - 4 * rareVar q) * initialSubgroupSignal s r / 2 =
        initialSubgroupSignal s r / 2 - (2 * initialSubgroupSignal s r) * rareVar q by ring]
  · have hα3 : α ≤ 3 := hcut.trans (stdRateCutoff_le_three hb9)
    have hlo : limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q) - Cu * rareVar q ≤
        deterministicRareRisk .standardized q ν s r α k :=
      by linarith only [(abs_le.mp (hU hq0 hq2 ⟨hα, hα3⟩ htT₁)).1]
    have htraj : limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q) -
          9 * Ls * rareVar q ≤
        limitingTrajectoryStd s r ν α ((k : ℝ) * rareVar q) := by
      rcases le_total α 2 with hα2 | hα2
      · linarith only
          [limit_trajectory_reduction_standardized (s := s) (r := r) hν hα hα2 ht0 htT,
            (by positivity : 0 ≤ (9 : ℝ) * Ls * rareVar q)]
      · have hred2 := limit_trajectory_reduction_standardized (s := s) (r := r) hν
          (by norm_num) le_rfl ht0 htT
        have hlip := hLip ⟨hα, hα3⟩
          ⟨(by norm_num : (0 : ℝ) ≤ 2), (by norm_num : (2 : ℝ) ≤ 3)⟩ ⟨ht0, htT₁⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hα2)] at hlip
        have hα_sub : α - 2 ≤ 9 * rareVar q :=
          by linarith only [hcut, (stdRateCutoff_sub_two_le hb0 hb9).2]
        have hdiff : Ls * (α - 2) ≤ 9 * Ls * rareVar q :=
          (mul_le_mul_of_nonneg_left hα_sub hLs).trans_eq (by ring)
        linarith only [hred2, hdiff, (abs_le.mp hlip).1]
    have hC := mul_le_mul_of_nonneg_right (le_max_left (Cu + 9 * Ls)
      (2 * initialSubgroupSignal s r)) hb0
    linarith only [hlo, htraj, hC]

/-- Uniform `O(b)` upper bound for `deterministicStableOracleRisk .standardized` (and hence for
`deterministicOracleRisk .standardized`) (`main.tex:1342-1344`). -/
theorem deterministicStableOracleRisk_standardized_upper (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ C ≥ 0, ∀ {q : ℝ} {M : ℕ},
      0 ≤ q → q ≤ 1 / 2 → (M : ℝ) * rareVar q ≤ T₁ →
        deterministicStableOracleRisk .standardized q ν s r M ≤
          limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q) + C * rareVar q := by
  obtain ⟨Cu, hCu, hU⟩ := uniform_approx_standardized s r ν T₁ hs hr hν hT
  refine ⟨Cu, hCu, fun {q M} hq0 hq2 hMT ↦ ?_⟩
  obtain ⟨α, hα, heq, -⟩ :=
    exists_mem_Icc_limitingObjective_eq .standardized s r ν ((M : ℝ) * rareVar q)
  have hhi : deterministicRareRisk .standardized q ν s r α M ≤
      limitingTrajectoryStd s r ν α ((M : ℝ) * rareVar q) + Cu * rareVar q :=
    by linarith only [(abs_le.mp (hU hq0 hq2 ⟨hα.1, hα.2.trans (by norm_num)⟩ hMT)).2]
  rw [limitingTrajectoryStd_eq_limitingObjective_of_mem_Icc s r ν _ hα, heq] at hhi
  exact (deterministicStableOracleRisk_le .standardized hq0 (by linarith only [hq2]) hν hs hr
    (Icc_zero_one_subset_Ico_commonBlockStabRate_one .standardized hq0 (by linarith only [hq2]) hα)
    le_rfl).trans hhi

/-- Uniform `O(b log(1 / b))` lower bound for `deterministicOracleRisk .unscaled` over all rates
`α ≥ 0` and stops `k ≤ M` (`main.tex:1323-1340`). -/
theorem deterministicOracleRisk_unscaled_lower (s r ν T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT : 0 ≤ T₁) :
    ∃ b₀ > 0, ∃ C ≥ 0, ∀ {q : ℝ} {M : ℕ},
      0 < q → q ≤ 1 / 2 → rareVar q ≤ b₀ → (M : ℝ) * rareVar q ≤ T₁ →
        limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) -
            C * rareVar q * Real.log (1 / rareVar q) ≤
          deterministicOracleRisk .unscaled q ν s r M := by
  obtain ⟨bu, hbu, Cu, hCu, hU⟩ := uniform_approx_unscaled s r ν T₁ hs hr hν hT
  obtain ⟨Lu, hLu, hLip⟩ := limitingTrajectoryUnscaled_lipschitz_rate r ν T₁ hr hν hT
  let C := max (Cu + 9 * Lu + (s / 4 + 3 * ν / 5) / 2) (4 * r)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨min bu (1 / 64), lt_min hbu (by norm_num), C, hC0, fun {q M} hq0 hq2 hqb hMT ↦ ?_⟩
  have hq1 : q < 1 := by linarith only [hq2]
  have hb_pos : 0 < rareVar q := rareVar_pos hq0 hq1
  have hb64 : rareVar q ≤ 1 / 64 := hqb.trans (min_le_right _ _)
  have hb9 : rareVar q ≤ 1 / 9 := hb64.trans (by norm_num)
  have hlog1 : 1 ≤ Real.log (1 / rareVar q) := one_le_log_inv_of_le_one_ninth hb_pos hb9
  have hlog_pos : 0 < Real.log (1 / rareVar q) := by linarith only [hlog1]
  have hsqrt : Real.sqrt (rareVar q) ≤ 1 / 8 := (Real.sqrt_le_sqrt hb64).trans_eq
    (by rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  have hfour_log : 4 * rareVar q * Real.log (1 / rareVar q) ≤ 1 := by
    rw [mul_assoc]; linarith only [mul_log_inv_le_two_sqrt hb_pos, hsqrt]
  have hb_le_blog : rareVar q ≤ rareVar q * Real.log (1 / rareVar q) :=
    le_mul_of_one_le_right hb_pos.le hlog1
  have hL0 : limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) ≤ r / 2 := by
    have h0 := limitingOracleRisk_le .unscaled s r ν ((M : ℝ) * rareVar q) ⟨le_rfl, zero_le_one⟩
    rwa [← limitingTrajectoryUnscaled_eq_limitingObjective s r ν 0 _ (by norm_num),
      limitingTrajectoryUnscaled_zero_rate] at h0
  refine le_deterministicOracleRisk .unscaled q ν s r M fun α hα k hk ↦ ?_
  have ht0 : 0 ≤ (k : ℝ) * rareVar q := mul_nonneg (Nat.cast_nonneg k) hb_pos.le
  have htT : (k : ℝ) * rareVar q ≤ (M : ℝ) * rareVar q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hb_pos.le
  have htT₁ : (k : ℝ) * rareVar q ≤ T₁ := htT.trans hMT
  have hw := one_sub_four_mul_rareVar_le_rareWeight hq0.le hq2
  have hC4 : 4 * r * rareVar q * Real.log (1 / rareVar q) ≤
      C * rareVar q * Real.log (1 / rareVar q) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hb_pos.le) hlog_pos.le
  have h2rb : 2 * r * rareVar q ≤ 2 * r * rareVar q * Real.log (1 / rareVar q) := by
    rw [mul_assoc (2 * r)]; exact mul_le_mul_of_nonneg_left hb_le_blog (by positivity)
  rcases le_total (unscaledRateCutoff (rareVar q)) α with hcut | hcut
  · have hge := deterministicRareRisk_unscaled_ge_cutoff hq0.le hq2 hν hs hr hcut k
    have hwr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hr)
      (by norm_num : (0 : ℝ) ≤ 2)
    have h0 : 0 ≤ 2 * r * rareVar q * Real.log (1 / rareVar q) := by positivity
    linarith only [hge, hwr, hL0, hC4, h2rb, h0,
      show (1 - 4 * rareVar q) * r / 2 = r / 2 - 2 * r * rareVar q by ring]
  · have hα3 : α ≤ 3 := hcut.trans (unscaledRateCutoff_le_three hb9)
    rcases le_total (2 * Real.log (1 / rareVar q)) ((k : ℝ) * α) with hlarge | hsmall
    · have hA_le_b : unscaledCommonFactor α ^ k ≤ rareVar q := by
        refine (unscaledCommonFactor_pow_le_exp hα3 k).trans ?_
        calc Real.exp (-((k : ℝ) * α) / 2) ≤ Real.exp (-Real.log (1 / rareVar q)) :=
              Real.exp_le_exp.mpr (by linarith only [hlarge])
          _ = rareVar q := by
              rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hb_pos), one_div, inv_inv]
      have htrans := (abs_le.mp
        (abs_unscaled_common_transient_le r ((k : ℝ) * rareVar q) hs hν hα hα3 hA_le_b)).1
      have htraj : limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) -
            9 * Lu * rareVar q ≤
          limitingTrajectoryUnscaled r ν α ((k : ℝ) * rareVar q) := by
        rcases le_total α 2 with hα2 | hα2
        · linarith only [limit_trajectory_reduction_unscaled (s := s) (r := r) hν hα hα2 ht0 htT,
            (by positivity : 0 ≤ (9 : ℝ) * Lu * rareVar q)]
        · have hred2 := limit_trajectory_reduction_unscaled (s := s) (r := r) hν
            (by norm_num) le_rfl ht0 htT
          have hlip := hLip ⟨hα, hα3⟩
            ⟨(by norm_num : (0 : ℝ) ≤ 2), (by norm_num : (2 : ℝ) ≤ 3)⟩ ⟨ht0, htT₁⟩
          rw [abs_of_nonneg (sub_nonneg.mpr hα2)] at hlip
          have hα_sub : α - 2 ≤ 9 * rareVar q :=
            by linarith only [hcut, (unscaledRateCutoff_sub_two_le hb_pos.le hb9).2]
          have hdiff : Lu * (α - 2) ≤ 9 * Lu * rareVar q :=
            (mul_le_mul_of_nonneg_left hα_sub hLu).trans_eq (by ring)
          linarith only [hred2, hdiff, (abs_le.mp hlip).1]
      have hlo := (abs_le.mp (hU hq0.le hq2 (hqb.trans (min_le_left _ _)) hα hcut htT₁)).1
      have hCb : (Cu + 9 * Lu + (s / 4 + 3 * ν / 5) / 2) * rareVar q ≤
          C * rareVar q * Real.log (1 / rareVar q) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _ :
          Cu + 9 * Lu + (s / 4 + 3 * ν / 5) / 2 ≤ C) hb_pos.le).trans
          ((mul_le_mul_of_nonneg_left hb_le_blog hC0).trans_eq (by ring))
      linarith only [hlo, htrans, htraj, hCb]
    · have hD_ge : 1 - 2 * rareVar q * α ≤ rareDiagMultiplier (rareVar q) α := by
        rw [rareDiagMultiplier_def]
        have hle : 2 - α + 3 * rareVar q * α ≤ 2 :=
          by linarith only [mul_nonneg (by linarith only [hb9] : 0 ≤ 1 - 3 * rareVar q) hα]
        linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg hb_pos.le hα)]
      have hba : 2 * rareVar q * α ≤ 1 :=
        by linarith only [mul_le_mul hb64 hα3 hα (by norm_num : (0 : ℝ) ≤ 1 / 64)]
      have hpow_ge : 1 - 4 * rareVar q * Real.log (1 / rareVar q) ≤
          rareDiagMultiplier (rareVar q) α ^ k := by
        have h1 := one_sub_mul_le_one_sub_pow hba k
        have h2 := pow_le_pow_left₀ (by linarith only [hba]) hD_ge k
        have h3 : (k : ℝ) * (2 * rareVar q * α) ≤ 4 * rareVar q * Real.log (1 / rareVar q) := calc
          (k : ℝ) * (2 * rareVar q * α) = 2 * rareVar q * ((k : ℝ) * α) := by ring
          _ ≤ 2 * rareVar q * (2 * Real.log (1 / rareVar q)) :=
              mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = 4 * rareVar q * Real.log (1 / rareVar q) := by ring
        linarith only [h1, h2, h3]
      have hgeom := deterministicRareRisk_ge_rare_geom .unscaled hq0.le hq1.le hν hs hr α k
      have hD0 := rareDiagMultiplier_nonneg hb_pos.le (rareVar_le_quarter q) α
      have hsum0 : 0 ≤ rareVar q * α ^ 2 * ν *
          ∑ j ∈ Finset.range k, rareDiagMultiplier (rareVar q) α ^ j :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hD0 _)
      have hmain :
          (1 / 2 - 2 * rareVar q) * (r * (1 - 4 * rareVar q * Real.log (1 / rareVar q))) ≤
            deterministicRareRisk .unscaled q ν s r α k :=
        (mul_le_mul (by linarith only [hw] : 1 / 2 - 2 * rareVar q ≤ rareWeight q / 2)
          (by linarith only [mul_le_mul_of_nonneg_left hpow_ge hr, hsum0])
          (mul_nonneg hr (by linarith only [hfour_log]))
          (by linarith only [rareWeight_nonneg q])).trans hgeom
      have halg :
          (1 / 2 - 2 * rareVar q) * (r * (1 - 4 * rareVar q * Real.log (1 / rareVar q))) =
            r / 2 - 2 * r * rareVar q - 2 * r * rareVar q * Real.log (1 / rareVar q) +
              8 * r * rareVar q * (rareVar q * Real.log (1 / rareVar q)) := by ring
      have h8pos : 0 ≤ 8 * r * rareVar q * (rareVar q * Real.log (1 / rareVar q)) := by positivity
      linarith only [hmain, halg, h8pos, h2rb, hC4, hL0]

/-- Uniform `O(b log(1 / b))` upper bound for `deterministicStableOracleRisk .unscaled` (and hence
for `deterministicOracleRisk .unscaled`) (`main.tex:1344-1356`). -/
theorem deterministicStableOracleRisk_unscaled_upper (s r ν T₀ T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ b₀ > 0, ∃ C ≥ 0, ∀ {q : ℝ} {M : ℕ},
      0 < q → q ≤ 1 / 2 → rareVar q ≤ b₀ → T₀ ≤ (M : ℝ) * rareVar q →
        (M : ℝ) * rareVar q ≤ T₁ →
          deterministicStableOracleRisk .unscaled q ν s r M ≤
            limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) +
              C * rareVar q * Real.log (1 / rareVar q) := by
  obtain ⟨bu, hbu, Cu, hCu, hU⟩ :=
    uniform_approx_unscaled s r ν T₁ hs hr hν (hT₀.le.trans hT₁)
  obtain ⟨Lu, hLu, hLip⟩ :=
    limitingTrajectoryUnscaled_lipschitz_rate r ν T₁ hr hν (hT₀.le.trans hT₁)
  let C := Lu * (2 / T₀) + (s / 4 + 3 * ν / 5) / 2 + Cu
  refine ⟨min bu (min (1 / 9) ((T₀ / 4) ^ 2)),
    lt_min hbu (lt_min (by norm_num) (sq_pos_of_pos (by linarith only [hT₀]))),
    C, by dsimp [C]; positivity, fun {q M} hq0 hq2 hqb hMT₀ hMT₁ ↦ ?_⟩
  have hq1 : q < 1 := by linarith only [hq2]
  have hb_pos : 0 < rareVar q := rareVar_pos hq0 hq1
  have hb9 : rareVar q ≤ 1 / 9 := hqb.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlog1 : 1 ≤ Real.log (1 / rareVar q) := one_le_log_inv_of_le_one_ninth hb_pos hb9
  have hlog_pos : 0 < Real.log (1 / rareVar q) := by linarith only [hlog1]
  have hsqrt : Real.sqrt (rareVar q) ≤ T₀ / 4 :=
    (Real.sqrt_le_sqrt (hqb.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
      (Real.sqrt_sq (by linarith only [hT₀]))
  let α_tail := 2 * rareVar q * Real.log (1 / rareVar q) / ((M : ℝ) * rareVar q)
  have hT_pos : 0 < (M : ℝ) * rareVar q := hT₀.trans_le hMT₀
  have htail_le_one : α_tail ≤ 1 := by
    dsimp [α_tail]; rw [div_le_one hT_pos]
    linarith only [mul_log_inv_le_two_sqrt hb_pos, hsqrt, hMT₀]
  obtain ⟨αU, hαU, heq, -⟩ :=
    exists_mem_Icc_limitingObjective_eq .unscaled s r ν ((M : ℝ) * rareVar q)
  let αq := max αU α_tail
  have hαq0 : 0 ≤ αq := le_max_of_le_left hαU.1
  have hαq1 : αq ≤ 1 := max_le hαU.2 htail_le_one
  have hcut1 : (1 : ℝ) ≤ unscaledRateCutoff (rareVar q) := by
    rw [unscaledRateCutoff_def, le_div_iff₀ (by linarith only [hb9])]; linarith only [hb_pos]
  have hMαq : 2 * Real.log (1 / rareVar q) ≤ (M : ℝ) * αq := by
    have hmul : (M : ℝ) * α_tail = 2 * Real.log (1 / rareVar q) := by
      dsimp [α_tail]; field_simp [hb_pos.ne', left_ne_zero_of_mul hT_pos.ne']
    exact hmul.symm.le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg M))
  have hA_le_b : unscaledCommonFactor αq ^ M ≤ rareVar q := by
    refine (unscaledCommonFactor_pow_le_exp (hαq1.trans (by norm_num)) M).trans ?_
    calc Real.exp (-((M : ℝ) * αq) / 2) ≤ Real.exp (-Real.log (1 / rareVar q)) :=
          Real.exp_le_exp.mpr (by linarith only [hMαq])
      _ = rareVar q := by
          rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hb_pos), one_div, inv_inv]
  have hstable := deterministicStableOracleRisk_le .unscaled hq0.le hq1.le hν hs hr
    (Icc_zero_one_subset_Ico_commonBlockStabRate_one .unscaled hq0.le hq1.le ⟨hαq0, hαq1⟩)
    (le_rfl : M ≤ M)
  have hhi := (abs_le.mp (hU hq0.le hq2 (hqb.trans (min_le_left _ _)) hαq0
    (hαq1.trans hcut1) hMT₁)).2
  have htrans := (abs_le.mp (abs_unscaled_common_transient_le r ((M : ℝ) * rareVar q)
    hs hν hαq0 (hαq1.trans (by norm_num)) hA_le_b)).2
  have hlip := hLip ⟨hαq0, hαq1.trans (by norm_num)⟩ ⟨hαU.1, hαU.2.trans (by norm_num)⟩
    ⟨hT_pos.le, hMT₁⟩
  have hα_diff : |αq - αU| ≤ 2 * rareVar q * Real.log (1 / rareVar q) / T₀ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (le_max_left _ _))]
    rcases le_total αU α_tail with h | h
    · dsimp [αq]; rw [max_eq_right h]
      linarith only [div_le_div_of_nonneg_left (by positivity :
        0 ≤ 2 * rareVar q * Real.log (1 / rareVar q)) hT₀ hMT₀, hαU.1]
    · dsimp [αq]; rw [max_eq_left h, sub_self]; positivity
  have htraj : limitingTrajectoryUnscaled r ν αq ((M : ℝ) * rareVar q) ≤
      limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) +
        Lu * (2 / T₀) * rareVar q * Real.log (1 / rareVar q) := by
    have h2 : limitingTrajectoryUnscaled r ν αU ((M : ℝ) * rareVar q) =
        limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q) := by
      rw [limitingTrajectoryUnscaled_eq_limitingObjective_of_mem_Icc s r ν _ hαU, heq]
    linarith only [(abs_le.mp hlip).2, h2,
      (mul_le_mul_of_nonneg_left hα_diff hLu).trans_eq (by ring :
        Lu * (2 * rareVar q * Real.log (1 / rareVar q) / T₀) =
          Lu * (2 / T₀) * rareVar q * Real.log (1 / rareVar q))]
  have hblog :
      0 ≤ ((s / 4 + 3 * ν / 5) / 2 + Cu) * (rareVar q * (Real.log (1 / rareVar q) - 1)) :=
    mul_nonneg (by positivity) (mul_nonneg hb_pos.le (sub_nonneg.mpr hlog1))
  dsimp [C]
  linarith only [hstable, hhi, htrans, htraj, hblog]

/-! ### Theorem 3.2: Uniform Error Rates and Limiting Oracle Convergence -/

private lemma thm_oracle_limits_uniform_det_of
    (R : FeatureScaling → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hR_lo : ∀ A q ν s r, 0 ≤ q → q ≤ 1 → 0 ≤ ν → 0 ≤ s → 0 ≤ r → ∀ M,
      deterministicOracleRisk A q ν s r M ≤ R A q ν s r M)
    (hR_hi : ∀ A q ν s r, 0 ≤ q → q ≤ 1 → 0 ≤ ν → 0 ≤ s → 0 ≤ r → ∀ M,
      R A q ν s r M ≤ deterministicStableOracleRisk A q ν s r M)
    (s r ν T₀ T₁ : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ C_S ≥ 0, ∃ C_U ≥ 0,
      ∀ {q : ℝ} {M : ℕ},
        0 < q → q ≤ q₀ → T₀ ≤ (M : ℝ) * rareVar q → (M : ℝ) * rareVar q ≤ T₁ →
          |R .standardized q ν s r M -
              limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q)| ≤ C_S * rareVar q ∧
            |R .unscaled q ν s r M -
              limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q)| ≤
                C_U * rareVar q * Real.log (1 / rareVar q) := by
  have hT₁0 : 0 ≤ T₁ := hT₀.le.trans hT₁
  obtain ⟨CS_lo, hCS_lo, hS_lo⟩ :=
    deterministicOracleRisk_standardized_lower s r ν T₁ hs hr hν hT₁0
  obtain ⟨CS_hi, hCS_hi, hS_hi⟩ :=
    deterministicStableOracleRisk_standardized_upper s r ν T₁ hs hr hν hT₁0
  obtain ⟨b_lo, hb_lo, CU_lo, hCU_lo, hU_lo⟩ :=
    deterministicOracleRisk_unscaled_lower s r ν T₁ hs hr hν hT₁0
  obtain ⟨b_hi, hb_hi, CU_hi, hCU_hi, hU_hi⟩ :=
    deterministicStableOracleRisk_unscaled_upper s r ν T₀ T₁ hs hr hν hT₀ hT₁
  refine ⟨min (1 / 8) (min b_lo b_hi), lt_min (by norm_num) (lt_min hb_lo hb_hi),
    (min_le_left _ _).trans_lt (by norm_num), max CS_lo CS_hi, le_max_of_le_left hCS_lo,
    max CU_lo CU_hi, le_max_of_le_left hCU_lo, fun {q M} hq0 hqq₀ hMT₀ hMT₁ ↦ ?_⟩
  have hq2 : q ≤ 1 / 2 := hqq₀.trans ((min_le_left _ _).trans (by norm_num))
  have hq1 : q ≤ 1 := by linarith only [hq2]
  have hb0 := rareVar_pos hq0 (by linarith only [hq2])
  have hb9 : rareVar q ≤ 1 / 9 :=
    rareVar_le_one_ninth_of_le_one_eighth (hqq₀.trans (min_le_left _ _))
  have hbb_lo : rareVar q ≤ b_lo :=
    (rareVar_le_self q).trans (hqq₀.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hbb_hi : rareVar q ≤ b_hi :=
    (rareVar_le_self q).trans (hqq₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hlog0 : 0 ≤ Real.log (1 / rareVar q) :=
    le_trans zero_le_one (one_le_log_inv_of_le_one_ninth hb0 hb9)
  have hS1 := (hS_lo hq0.le hq2 hb9 hMT₁).trans
    (hR_lo .standardized q ν s r hq0.le hq1 hν hs hr M)
  have hS2 := (hR_hi .standardized q ν s r hq0.le hq1 hν hs hr M).trans (hS_hi hq0.le hq2 hMT₁)
  have hU1 := (hU_lo hq0 hq2 hbb_lo hMT₁).trans
    (hR_lo .unscaled q ν s r hq0.le hq1 hν hs hr M)
  have hU2 :=
    (hR_hi .unscaled q ν s r hq0.le hq1 hν hs hr M).trans (hU_hi hq0 hq2 hbb_hi hMT₀ hMT₁)
  exact ⟨abs_le.mpr ⟨by nlinarith only [hS1, le_max_left CS_lo CS_hi, hb0],
      by nlinarith only [hS2, le_max_right CS_lo CS_hi, hb0]⟩,
    abs_le.mpr ⟨by nlinarith only [hU1, le_max_left CU_lo CU_hi, mul_nonneg hb0.le hlog0],
      by nlinarith only [hU2, le_max_right CU_lo CU_hi, mul_nonneg hb0.le hlog0]⟩⟩

/-- Deterministic uniform error bounds (`eq:oracle-limit-errors`) for
`deterministicOracleRisk`. -/
theorem thm_oracle_limits_uniform_det (s r ν T₀ T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ C_S ≥ 0, ∃ C_U ≥ 0,
      ∀ {q : ℝ} {M : ℕ},
        0 < q → q ≤ q₀ → T₀ ≤ (M : ℝ) * rareVar q → (M : ℝ) * rareVar q ≤ T₁ →
          |deterministicOracleRisk .standardized q ν s r M -
              limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q)| ≤ C_S * rareVar q ∧
            |deterministicOracleRisk .unscaled q ν s r M -
              limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q)| ≤
                C_U * rareVar q * Real.log (1 / rareVar q) :=
  thm_oracle_limits_uniform_det_of deterministicOracleRisk
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ le_rfl)
    (fun A _ _ _ _ hq0 hq1 hν' hs' hr' M ↦
      deterministicOracleRisk_le_deterministicStableOracleRisk A hq0 hq1 hν' hs' hr' M)
    s r ν T₀ T₁ hs hr hν hT₀ hT₁

/-- Deterministic uniform error bounds (`eq:oracle-limit-errors`) for
`deterministicStableOracleRisk`. -/
theorem thm_oracle_limits_uniform_det_stable (s r ν T₀ T₁ : ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ C_S ≥ 0, ∃ C_U ≥ 0,
      ∀ {q : ℝ} {M : ℕ},
        0 < q → q ≤ q₀ → T₀ ≤ (M : ℝ) * rareVar q → (M : ℝ) * rareVar q ≤ T₁ →
          |deterministicStableOracleRisk .standardized q ν s r M -
              limitingOracleRisk .standardized s r ν ((M : ℝ) * rareVar q)| ≤ C_S * rareVar q ∧
            |deterministicStableOracleRisk .unscaled q ν s r M -
              limitingOracleRisk .unscaled s r ν ((M : ℝ) * rareVar q)| ≤
                C_U * rareVar q * Real.log (1 / rareVar q) :=
  thm_oracle_limits_uniform_det_of deterministicStableOracleRisk
    (fun A _ _ _ _ hq0 hq1 hν' hs' hr' M ↦
      deterministicOracleRisk_le_deterministicStableOracleRisk A hq0 hq1 hν' hs' hr' M)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ le_rfl) s r ν T₀ T₁ hs hr hν hT₀ hT₁

/-- Theorem 3.2 uniform finite-prevalence error rates (`eq:oracle-limit-errors`) for
`oracleRareRisk` under any `IsFreshBinarySGD` probability model. -/
theorem thm_oracle_limits_uniform (βStar : Fin 2 → ℝ) {σSq T₀ T₁ : ℝ}
    (hσ : 0 ≤ σSq) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ C_S ≥ 0, ∃ C_U ≥ 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q : ℝ} {M : ℕ},
          IsFreshBinarySGD P I J ε ITest JTest q σSq → q ≤ q₀ →
            T₀ ≤ (M : ℝ) * rareVar q → (M : ℝ) * rareVar q ≤ T₁ →
              |oracleRareRisk P .standardized q I J ε ITest JTest βStar M -
                  limitingOracleRisk .standardized ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq
                    ((M : ℝ) * rareVar q)| ≤ C_S * rareVar q ∧
                |oracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
                  limitingOracleRisk .unscaled ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq
                    ((M : ℝ) * rareVar q)| ≤ C_U * rareVar q * Real.log (1 / rareVar q) := by
  obtain ⟨q₀, hq₀, hq₀_lt, CS, hCS, CU, hCU, hdet⟩ :=
    thm_oracle_limits_uniform_det ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq T₀ T₁
      (sq_nonneg _) (sq_nonneg _) hσ hT₀ hT₁
  refine ⟨q₀, hq₀, hq₀_lt, CS, hCS, CU, hCU, fun hmodel hqq₀ hMT₀ hMT₁ ↦ ?_⟩
  rw [oracleRareRisk_eq_deterministicOracleRisk hmodel .standardized βStar _,
    oracleRareRisk_eq_deterministicOracleRisk hmodel .unscaled βStar _]
  exact hdet hmodel.hq_pos hqq₀ hMT₀ hMT₁

/-- Theorem 3.2 uniform finite-prevalence error rates (`eq:oracle-limit-errors`) for
`stableOracleRareRisk` under any `IsFreshBinarySGD` probability model. -/
theorem thm_oracle_limits_uniform_stable (βStar : Fin 2 → ℝ) {σSq T₀ T₁ : ℝ}
    (hσ : 0 ≤ σSq) (hT₀ : 0 < T₀) (hT₁ : T₀ ≤ T₁) :
    ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ C_S ≥ 0, ∃ C_U ≥ 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q : ℝ} {M : ℕ},
          IsFreshBinarySGD P I J ε ITest JTest q σSq → q ≤ q₀ →
            T₀ ≤ (M : ℝ) * rareVar q → (M : ℝ) * rareVar q ≤ T₁ →
              |stableOracleRareRisk P .standardized q I J ε ITest JTest βStar M -
                  limitingOracleRisk .standardized ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq
                    ((M : ℝ) * rareVar q)| ≤ C_S * rareVar q ∧
                |stableOracleRareRisk P .unscaled q I J ε ITest JTest βStar M -
                  limitingOracleRisk .unscaled ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq
                    ((M : ℝ) * rareVar q)| ≤ C_U * rareVar q * Real.log (1 / rareVar q) := by
  obtain ⟨q₀, hq₀, hq₀_lt, CS, hCS, CU, hCU, hdet⟩ :=
    thm_oracle_limits_uniform_det_stable ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq T₀ T₁
      (sq_nonneg _) (sq_nonneg _) hσ hT₀ hT₁
  refine ⟨q₀, hq₀, hq₀_lt, CS, hCS, CU, hCU, fun hmodel hqq₀ hMT₀ hMT₁ ↦ ?_⟩
  rw [stableOracleRareRisk_eq_deterministicStableOracleRisk hmodel .standardized βStar _,
    stableOracleRareRisk_eq_deterministicStableOracleRisk hmodel .unscaled βStar _]
  exact hdet hmodel.hq_pos hqq₀ hMT₀ hMT₁

private lemma tendsto_oracle_limits_of_bound {ι : Type*} {F : Filter ι}
    {q : ι → ℝ} {M : ι → ℕ} (A : FeatureScaling) {s r ν τ : ℝ}
    (R : FeatureScaling → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (hq_pos : ∀ᶠ i in F, 0 < q i) (hq_lim : Tendsto q F (nhds 0))
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds τ))
    (hbound : ∀ {T₀ T₁ : ℝ}, 0 < T₀ → T₀ ≤ T₁ →
      ∃ q₀ > 0, q₀ < 1 / 2 ∧ ∃ CS ≥ 0, ∃ CU ≥ 0, ∀ {q' : ℝ} {M' : ℕ},
        0 < q' → q' ≤ q₀ → T₀ ≤ (M' : ℝ) * rareVar q' → (M' : ℝ) * rareVar q' ≤ T₁ →
          |R .standardized q' ν s r M' -
              limitingOracleRisk .standardized s r ν ((M' : ℝ) * rareVar q')| ≤ CS * rareVar q' ∧
            |R .unscaled q' ν s r M' -
              limitingOracleRisk .unscaled s r ν ((M' : ℝ) * rareVar q')| ≤
                CU * rareVar q' * Real.log (1 / rareVar q')) :
    Tendsto (fun i ↦ R A (q i) ν s r (M i)) F (nhds (limitingOracleRisk A s r ν τ)) := by
  obtain ⟨q₀, hq₀, hq₀2, CS, -, CU, hCU, hunif⟩ :=
    hbound (T₀ := τ / 2) (T₁ := 2 * τ) (by linarith only [hτ]) (by linarith only [hτ])
  have hb_lim := tendsto_rareVar_zero hq_lim
  have hT_ev : ∀ᶠ i in F, τ / 2 ≤ (M i : ℝ) * rareVar (q i) ∧
      (M i : ℝ) * rareVar (q i) ≤ 2 * τ :=
    (hMb_lim.eventually (le_mem_nhds (by linarith only [hτ] : τ / 2 < τ))).and
      (hMb_lim.eventually (ge_mem_nhds (by linarith only [hτ] : τ < 2 * τ)))
  have hq_ev : ∀ᶠ i in F, 0 < q i ∧ q i ≤ q₀ :=
    hq_pos.and (hq_lim.eventually (ge_mem_nhds hq₀))
  let Lt : ℝ := match A with
    | .standardized => (initialSubgroupSignal s r + ν) / 2
    | .unscaled => (r + 8 * ν / 7) / 2
  have hup_t : Tendsto (fun i ↦ Lt * |(M i : ℝ) * rareVar (q i) - τ|) F (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Lt)).mul
      ((hMb_lim.sub (tendsto_const_nhds (x := τ))).abs)
  have htime : Tendsto (fun i ↦ |limitingOracleRisk A s r ν ((M i : ℝ) * rareVar (q i)) -
      limitingOracleRisk A s r ν τ|) F (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_t
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [hT_ev] with i ⟨hi0, _⟩
    have hi0' : 0 ≤ (M i : ℝ) * rareVar (q i) := (by linarith only [hτ] : 0 ≤ τ / 2).trans hi0
    cases A with
    | standardized => exact abs_limitingOracleRisk_standardized_sub_le hs hr hν hi0' hτ.le
    | unscaled => exact abs_limitingOracleRisk_unscaled_sub_le (s := s) hr hν hi0' hτ.le
  have herr : Tendsto (fun i ↦ |R A (q i) ν s r (M i) -
      limitingOracleRisk A s r ν ((M i : ℝ) * rareVar (q i))|) F (nhds 0) := by
    cases A with
    | standardized =>
        have hle : ∀ᶠ i in F, |R .standardized (q i) ν s r (M i) -
            limitingOracleRisk .standardized s r ν ((M i : ℝ) * rareVar (q i))| ≤
            CS * rareVar (q i) := by
          filter_upwards [hq_ev, hT_ev] with i ⟨hqi0, hqiq₀⟩ ⟨hT0, hT1⟩
          exact (hunif hqi0 hqiq₀ hT0 hT1).1
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using (tendsto_const_nhds (x := CS)).mul hb_lim)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hle
    | unscaled =>
        have hle : ∀ᶠ i in F, |R .unscaled (q i) ν s r (M i) -
            limitingOracleRisk .unscaled s r ν ((M i : ℝ) * rareVar (q i))| ≤
            2 * CU * Real.sqrt (rareVar (q i)) := by
          filter_upwards [hq_ev, hT_ev] with i ⟨hqi0, hqiq₀⟩ ⟨hT0, hT1⟩
          have hbi0 := rareVar_pos hqi0 (by linarith only [hqiq₀, hq₀2])
          calc |R .unscaled (q i) ν s r (M i) -
                limitingOracleRisk .unscaled s r ν ((M i : ℝ) * rareVar (q i))|
              ≤ CU * (rareVar (q i) * Real.log (1 / rareVar (q i))) :=
                (hunif hqi0 hqiq₀ hT0 hT1).2.trans_eq (mul_assoc _ _ _)
            _ ≤ CU * (2 * Real.sqrt (rareVar (q i))) :=
                mul_le_mul_of_nonneg_left (mul_log_inv_le_two_sqrt hbi0) hCU
            _ = 2 * CU * Real.sqrt (rareVar (q i)) := by ring
        have hup : Tendsto (fun i ↦ 2 * CU * Real.sqrt (rareVar (q i))) F (nhds 0) := by
          simpa using (tendsto_const_nhds (x := 2 * CU)).mul
            ((Real.continuous_sqrt.tendsto 0).comp hb_lim)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hle
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using herr.add htime) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun i ↦ by rw [Real.norm_eq_abs]; exact abs_sub_le _ _ _)

/-- Theorem 3.2 deterministic oracle risk convergence (`thm:oracle-limits`):
as `q → 0⁺` and `M_q * rareVar q → τ ∈ (0, ∞)`, `deterministicOracleRisk` converges to
`limitingOracleRisk A s r ν τ`. -/
theorem thm_oracle_limits_det {ι : Type*} {F : Filter ι} {q : ι → ℝ} {M : ι → ℕ}
    (A : FeatureScaling) {s r ν τ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (hq_pos : ∀ᶠ i in F, 0 < q i) (hq_lim : Tendsto q F (nhds 0))
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds τ)) :
    Tendsto (fun i ↦ deterministicOracleRisk A (q i) ν s r (M i)) F
      (nhds (limitingOracleRisk A s r ν τ)) :=
  tendsto_oracle_limits_of_bound A deterministicOracleRisk hs hr hν hτ hq_pos hq_lim hMb_lim
    fun {T₀ T₁} hT₀ hT₁ ↦ thm_oracle_limits_uniform_det s r ν T₀ T₁ hs hr hν hT₀ hT₁

/-- Deterministic limit convergence for `deterministicStableOracleRisk` (`thm:oracle-limits`). -/
theorem thm_oracle_limits_det_stable {ι : Type*} {F : Filter ι} {q : ι → ℝ} {M : ι → ℕ}
    (A : FeatureScaling) {s r ν τ : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) (hν : 0 ≤ ν) (hτ : 0 < τ)
    (hq_pos : ∀ᶠ i in F, 0 < q i) (hq_lim : Tendsto q F (nhds 0))
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds τ)) :
    Tendsto (fun i ↦ deterministicStableOracleRisk A (q i) ν s r (M i)) F
      (nhds (limitingOracleRisk A s r ν τ)) :=
  tendsto_oracle_limits_of_bound A deterministicStableOracleRisk hs hr hν hτ hq_pos hq_lim
    hMb_lim fun {T₀ T₁} hT₀ hT₁ ↦
      thm_oracle_limits_uniform_det_stable s r ν T₀ T₁ hs hr hν hT₀ hT₁

/-- Theorem 3.2 stochastic oracle risk convergence (`thm:oracle-limits`):
along any family of `IsFreshBinarySGD` models with `q → 0` and `M_q * rareVar q → τ ∈ (0, ∞)`,
`oracleRareRisk` converges to `limitingOracleRisk A ((βStar 0)²) ((βStar 1)²) σSq τ`. -/
theorem thm_oracle_limits {ι : Type*} {F : Filter ι} (Ω : ι → Type*)
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (I J ε : ∀ i, ℕ → Ω i → ℝ) (ITest JTest : ∀ i, Ω i → ℝ)
    (q : ι → ℝ) (M : ι → ℕ) (A : FeatureScaling) (βStar : Fin 2 → ℝ) {σSq τ : ℝ}
    (hσ : 0 ≤ σSq) (hτ : 0 < τ)
    (hmodel : ∀ᶠ i in F, IsFreshBinarySGD (P i) (I i) (J i) (ε i) (ITest i) (JTest i) (q i) σSq)
    (hq_lim : Tendsto q F (nhds 0))
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds τ)) :
    Tendsto
      (fun i ↦ oracleRareRisk (P i) A (q i) (I i) (J i) (ε i) (ITest i) (JTest i) βStar (M i))
      F (nhds (limitingOracleRisk A ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq τ)) :=
  (thm_oracle_limits_det A (sq_nonneg _) (sq_nonneg _) hσ hτ (hmodel.mono fun _ hi ↦ hi.hq_pos)
    hq_lim hMb_lim).congr'
    (hmodel.mono fun i hi ↦ (oracleRareRisk_eq_deterministicOracleRisk hi A βStar (M i)).symm)

/-- Theorem 3.2 stochastic convergence for `stableOracleRareRisk`. -/
theorem thm_oracle_limits_stable {ι : Type*} {F : Filter ι} (Ω : ι → Type*)
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (I J ε : ∀ i, ℕ → Ω i → ℝ) (ITest JTest : ∀ i, Ω i → ℝ)
    (q : ι → ℝ) (M : ι → ℕ) (A : FeatureScaling) (βStar : Fin 2 → ℝ) {σSq τ : ℝ}
    (hσ : 0 ≤ σSq) (hτ : 0 < τ)
    (hmodel : ∀ᶠ i in F, IsFreshBinarySGD (P i) (I i) (J i) (ε i) (ITest i) (JTest i) (q i) σSq)
    (hq_lim : Tendsto q F (nhds 0))
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds τ)) :
    Tendsto
      (fun i ↦
        stableOracleRareRisk (P i) A (q i) (I i) (J i) (ε i) (ITest i) (JTest i) βStar (M i))
      F (nhds (limitingOracleRisk A ((βStar 0) ^ 2) ((βStar 1) ^ 2) σSq τ)) :=
  (thm_oracle_limits_det_stable A (sq_nonneg _) (sq_nonneg _) hσ hτ
    (hmodel.mono fun _ hi ↦ hi.hq_pos) hq_lim hMb_lim).congr'
    (hmodel.mono fun i hi ↦
      (stableOracleRareRisk_eq_deterministicStableOracleRisk hi A βStar (M i)).symm)

/-! ### Why Positive Budget `τ > 0` Matters (`main.tex:1372-1379`) -/

/-- Exact completed-square identity for the one-step unscaled risk at `s = 4, r = 0, ν = 1`. -/
theorem deterministicRareRisk_unscaled_one_step_eq (q α : ℝ)
    (hden : 1 + 16 * rareVar q * rareWeight q ≠ 0) :
    deterministicRareRisk .unscaled q 1 4 0 α 1 =
      ((1 + 16 * rareVar q * rareWeight q) / 16) *
          (α - 2 / (1 + 16 * rareVar q * rareWeight q)) ^ 2 +
        (1 / 2 - 1 / (4 * (1 + 16 * rareVar q * rareWeight q))) := by
  rw [deterministicRareRisk_def, rescaledMomentPair_succ, rescaledMomentPair_zero,
    commonStep_unscaled, rareDiagMultiplier_def]
  dsimp only
  have hinv : (1 + 16 * rareVar q * rareWeight q) *
      (1 + 16 * rareVar q * rareWeight q)⁻¹ = 1 := mul_inv_cancel₀ hden
  rw [div_eq_mul_inv (2 : ℝ), div_eq_mul_inv (1 : ℝ) (4 * _), mul_inv]
  linear_combination ((α - (1 + 16 * rareVar q * rareWeight q)⁻¹) / 4) * hinv

/-- Exact one-step oracle risk `R_U*(1) = 1 / 2 - 1 / (4(1 + 16bw))` at `s = 4, r = 0, ν = 1`
(`main.tex:1375`). -/
theorem deterministicOracleRisk_unscaled_one_step {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    deterministicOracleRisk .unscaled q 1 4 0 1 =
      1 / 2 - 1 / (4 * (1 + 16 * rareVar q * rareWeight q)) := by
  have hb0 := rareVar_nonneg hq0 hq1
  have hw0 := rareWeight_nonneg q
  have hden_pos : 0 < 1 + 16 * rareVar q * rareWeight q := by positivity
  let αStar := 2 / (1 + 16 * rareVar q * rareWeight q)
  have hαStar0 : 0 ≤ αStar := by dsimp [αStar]; positivity
  refine le_antisymm ?_ ?_
  · have hle := deterministicOracleRisk_le .unscaled hq0 hq1 zero_le_one
      (by norm_num : (0 : ℝ) ≤ 4) le_rfl hαStar0 (le_rfl : (1 : ℕ) ≤ 1)
    rw [deterministicRareRisk_unscaled_one_step_eq q αStar hden_pos.ne'] at hle
    simpa [αStar] using hle
  · refine le_deterministicOracleRisk .unscaled q 1 4 0 1 fun α hα k hk ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · rw [deterministicRareRisk_def, rescaledMomentPair_zero]
      linarith only [(by positivity : 0 < 1 / (4 * (1 + 16 * rareVar q * rareWeight q)))]
    · rw [deterministicRareRisk_unscaled_one_step_eq q α hden_pos.ne']
      have hsq : 0 ≤ ((1 + 16 * rareVar q * rareWeight q) / 16) * (α - αStar) ^ 2 := by
        positivity
      dsimp [αStar] at hsq; linarith only [hsq]

/-- Stochastic one-step oracle risk identity for `s = (βStar 0)² = 4`, `r = (βStar 1)² = 0`,
`σSq = 1` under `IsFreshBinarySGD`. -/
theorem oracleRareRisk_unscaled_one_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ}
    {q : ℝ} {βStar : Fin 2 → ℝ} (h : IsFreshBinarySGD P I J ε ITest JTest q 1)
    (hs : (βStar 0) ^ 2 = 4) (hr : (βStar 1) ^ 2 = 0) :
    oracleRareRisk P .unscaled q I J ε ITest JTest βStar 1 =
      1 / 2 - 1 / (4 * (1 + 16 * rareVar q * rareWeight q)) := by
  rw [oracleRareRisk_eq_deterministicOracleRisk h .unscaled βStar 1, hs, hr]
  exact deterministicOracleRisk_unscaled_one_step h.hq_pos.le (by linarith only [h.hq_lt])

/-- First `τ = 0` counterexample (`M_q = 1`, `M_q b → 0`): for `s = 4, r = 0, ν = 1`,
`R_U*(1) → 1 / 4` as `q → 0` (`main.tex:1375`). -/
theorem tendsto_deterministicOracleRisk_unscaled_one_step {ι : Type*} {F : Filter ι}
    {q : ι → ℝ} (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq1 : ∀ᶠ i in F, q i ≤ 1)
    (hq_lim : Tendsto q F (nhds 0)) :
    Tendsto (fun i ↦ deterministicOracleRisk .unscaled (q i) 1 4 0 1) F (nhds (1 / 4)) := by
  have hb_lim := tendsto_rareVar_zero hq_lim
  have hw_lim : Tendsto (fun i ↦ rareWeight (q i)) F (nhds 1) := by
    simpa [rareWeight_def] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_lim).pow 2
  have hden_lim :
      Tendsto (fun i ↦ 4 * (1 + 16 * rareVar (q i) * rareWeight (q i))) F (nhds 4) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds.mul hb_lim).mul hw_lim))
  have hlim : Tendsto (fun i ↦ 1 / 2 - 1 / (4 * (1 + 16 * rareVar (q i) * rareWeight (q i)))) F
      (nhds (1 / 4)) := by
    convert (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden_lim (by norm_num)) using 2
    norm_num
  exact hlim.congr' ((hq0.and hq1).mono fun i ⟨hi0, hi1⟩ ↦
    (deterministicOracleRisk_unscaled_one_step hi0 hi1).symm)

/-- Stochastic family version of the `M_q = 1` counterexample attaining limit `1 / 4`. -/
theorem tendsto_oracleRareRisk_unscaled_one_step {ι : Type*} {F : Filter ι} (Ω : ι → Type*)
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (I J ε : ∀ i, ℕ → Ω i → ℝ) (ITest JTest : ∀ i, Ω i → ℝ)
    (q : ι → ℝ) (βStar : Fin 2 → ℝ) (hs : (βStar 0) ^ 2 = 4) (hr : (βStar 1) ^ 2 = 0)
    (hmodel : ∀ᶠ i in F, IsFreshBinarySGD (P i) (I i) (J i) (ε i) (ITest i) (JTest i) (q i) 1)
    (hq_lim : Tendsto q F (nhds 0)) :
    Tendsto
      (fun i ↦ oracleRareRisk (P i) .unscaled (q i) (I i) (J i) (ε i) (ITest i) (JTest i)
        βStar 1)
      F (nhds (1 / 4)) :=
  (tendsto_deterministicOracleRisk_unscaled_one_step (hmodel.mono fun _ hi ↦ hi.hq_pos.le)
    (hmodel.mono fun _ hi ↦ by linarith only [hi.hq_lt]) hq_lim).congr'
    (hmodel.mono fun i hi ↦ by
      dsimp only
      rw [oracleRareRisk_eq_deterministicOracleRisk hi .unscaled βStar 1, hs, hr])

/-- Stable-oracle version of the zero-budget counterexample (`M_q → ∞`, `M_q b → 0`, limit `0`,
`main.tex:1377-1379`). -/
theorem tendsto_deterministicStableOracleRisk_unscaled_zero_budget_atTop
    {ι : Type*} {F : Filter ι} {q : ι → ℝ} {M : ι → ℕ}
    (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0))
    (hM_lim : Tendsto M F atTop)
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds 0)) :
    Tendsto (fun i ↦ deterministicStableOracleRisk .unscaled (q i) 1 4 0 (M i)) F (nhds 0) := by
  let α : ι → ℝ := fun i ↦ (Real.sqrt (M i : ℝ))⁻¹
  have hsqrt_top := tendsto_sqrt_nat_atTop hM_lim
  have hMα_lim : Tendsto (fun i ↦ (M i : ℝ) * α i) F atTop := by
    refine tendsto_atTop_mono' F ?_ hsqrt_top
    filter_upwards [hM_lim.eventually (eventually_ge_atTop 1)] with i hi
    have hMi0 : 0 < (M i : ℝ) := by positivity
    have hid : (M i : ℝ) * α i = Real.sqrt (M i : ℝ) := by
      dsimp [α]; conv_lhs => arg 1; rw [← Real.mul_self_sqrt hMi0.le]
      rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hMi0).ne', mul_one]
    exact hid.ge
  have hrisk_lim : Tendsto (fun i ↦ deterministicRareRisk .unscaled (q i) 1 4 0 (α i) (M i)) F
      (nhds 0) := by
    simpa using tendsto_deterministicRareRisk_unscaled_vanishing_rate_atTop zero_le_one
      (by norm_num : (0 : ℝ) ≤ 4) le_rfl zero_le_one hq0 hq_lim
      (Filter.Eventually.of_forall fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _))
      (tendsto_inv_atTop_zero.comp hsqrt_top) (hMb_lim.eventually (ge_mem_nhds zero_lt_one))
      hMα_lim
  have hle : ∀ᶠ i in F, 0 ≤ deterministicStableOracleRisk .unscaled (q i) 1 4 0 (M i) ∧
      deterministicStableOracleRisk .unscaled (q i) 1 4 0 (M i) ≤
        deterministicRareRisk .unscaled (q i) 1 4 0 (α i) (M i) := by
    filter_upwards [hq0, hq_lim.eventually (ge_mem_nhds zero_lt_one),
      hM_lim.eventually (eventually_ge_atTop 1)] with i hqi0 hqi1 hMi1
    have hα_mem : α i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨inv_nonneg.mpr (Real.sqrt_nonneg _), inv_le_one_of_one_le₀
        ((by simp : (1 : ℝ) = Real.sqrt 1).trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hMi1)))⟩
    exact ⟨le_deterministicStableOracleRisk .unscaled (q i) 1 4 0 (M i) fun α' _ k _ ↦
        deterministicRareRisk_nonneg' hqi0 hqi1 α' k,
      deterministicStableOracleRisk_le .unscaled hqi0 hqi1 zero_le_one
        (by norm_num : (0 : ℝ) ≤ 4) le_rfl
        (Icc_zero_one_subset_Ico_commonBlockStabRate_one .unscaled hqi0 hqi1 hα_mem) le_rfl⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrisk_lim
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Second `τ = 0` counterexample (`M_q → ∞`, `M_q b → 0`): for `s = 4, r = 0, ν = 1`, taking
`α_q = M_q^(-1/2)` forces `deterministicOracleRisk .unscaled` to converge to `0`
(`main.tex:1377-1379`). -/
theorem tendsto_deterministicOracleRisk_unscaled_zero_budget_atTop {ι : Type*} {F : Filter ι}
    {q : ι → ℝ} {M : ι → ℕ} (hq0 : ∀ᶠ i in F, 0 ≤ q i) (hq_lim : Tendsto q F (nhds 0))
    (hM_lim : Tendsto M F atTop)
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds 0)) :
    Tendsto (fun i ↦ deterministicOracleRisk .unscaled (q i) 1 4 0 (M i)) F (nhds 0) := by
  have hst := tendsto_deterministicStableOracleRisk_unscaled_zero_budget_atTop
    hq0 hq_lim hM_lim hMb_lim
  have hle : ∀ᶠ i in F, 0 ≤ deterministicOracleRisk .unscaled (q i) 1 4 0 (M i) ∧
      deterministicOracleRisk .unscaled (q i) 1 4 0 (M i) ≤
        deterministicStableOracleRisk .unscaled (q i) 1 4 0 (M i) := by
    filter_upwards [hq0, hq_lim.eventually (ge_mem_nhds zero_lt_one)] with i hqi0 hqi1
    exact ⟨le_deterministicOracleRisk .unscaled (q i) 1 4 0 (M i) fun α' _ k _ ↦
        deterministicRareRisk_nonneg' hqi0 hqi1 α' k,
      deterministicOracleRisk_le_deterministicStableOracleRisk .unscaled hqi0 hqi1 zero_le_one
        (by norm_num : (0 : ℝ) ≤ 4) le_rfl (M i)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hst
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Stochastic family version of the `M_q → ∞, M_q b → 0` zero-budget counterexample attaining
limit `0`. -/
theorem tendsto_oracleRareRisk_unscaled_zero_budget_atTop {ι : Type*} {F : Filter ι}
    (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] (I J ε : ∀ i, ℕ → Ω i → ℝ) (ITest JTest : ∀ i, Ω i → ℝ)
    (q : ι → ℝ) (M : ι → ℕ) (βStar : Fin 2 → ℝ) (hs : (βStar 0) ^ 2 = 4)
    (hr : (βStar 1) ^ 2 = 0)
    (hmodel : ∀ᶠ i in F, IsFreshBinarySGD (P i) (I i) (J i) (ε i) (ITest i) (JTest i) (q i) 1)
    (hq_lim : Tendsto q F (nhds 0)) (hM_lim : Tendsto M F atTop)
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds 0)) :
    Tendsto
      (fun i ↦ oracleRareRisk (P i) .unscaled (q i) (I i) (J i) (ε i) (ITest i) (JTest i)
        βStar (M i))
      F (nhds 0) :=
  (tendsto_deterministicOracleRisk_unscaled_zero_budget_atTop
    (hmodel.mono fun _ hi ↦ hi.hq_pos.le) hq_lim hM_lim hMb_lim).congr'
    (hmodel.mono fun i hi ↦ by
      dsimp only
      rw [oracleRareRisk_eq_deterministicOracleRisk hi .unscaled βStar (M i), hs, hr])

/-- Stochastic family version of `stableOracleRareRisk` in the `M_q → ∞, M_q b → 0`
counterexample. -/
theorem tendsto_stableOracleRareRisk_unscaled_zero_budget_atTop {ι : Type*} {F : Filter ι}
    (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (P i)] (I J ε : ∀ i, ℕ → Ω i → ℝ) (ITest JTest : ∀ i, Ω i → ℝ)
    (q : ι → ℝ) (M : ι → ℕ) (βStar : Fin 2 → ℝ) (hs : (βStar 0) ^ 2 = 4)
    (hr : (βStar 1) ^ 2 = 0)
    (hmodel : ∀ᶠ i in F, IsFreshBinarySGD (P i) (I i) (J i) (ε i) (ITest i) (JTest i) (q i) 1)
    (hq_lim : Tendsto q F (nhds 0)) (hM_lim : Tendsto M F atTop)
    (hMb_lim : Tendsto (fun i ↦ (M i : ℝ) * rareVar (q i)) F (nhds 0)) :
    Tendsto
      (fun i ↦ stableOracleRareRisk (P i) .unscaled (q i) (I i) (J i) (ε i) (ITest i) (JTest i)
        βStar (M i))
      F (nhds 0) :=
  (tendsto_deterministicStableOracleRisk_unscaled_zero_budget_atTop
    (hmodel.mono fun _ hi ↦ hi.hq_pos.le) hq_lim hM_lim hMb_lim).congr'
    (hmodel.mono fun i hi ↦ by
      dsimp only
      rw [stableOracleRareRisk_eq_deterministicStableOracleRisk hi .unscaled βStar (M i), hs, hr])

end Papers.arxiv_2610_16845
