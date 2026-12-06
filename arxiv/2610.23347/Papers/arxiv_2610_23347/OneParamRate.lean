module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Rovira, "Uniform transport processes
   and the Brownian sheet: the one-parameter rate of convergence is preserved", arXiv:2610.23347,
   https://arxiv.org/abs/2610.23347. Original paper copyright (c) 2026 Carles Rovira, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.IncrementTail
public import Papers.arxiv_2610_23347.SkorohodTransport

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.IntegrableExpMul
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# One-Parameter Convergence Rate `(H3)` for Skorohod Uniform Transport Processes

Establishes the Gorostiza–Griego one-parameter strong approximation rate `(H3)` for
`skorohodTransport n W τ` on `[0, 1]` under standard Lean axioms:

1. **Exponential and renewal Chernoff bounds (`mgf_id_expMeasure_one_le`,
   `prob_arrival_sub_exp_gt_le`, `prob_arrival_le_one_of_expMeasure`,
   `prob_arrival_gt_four_of_expMeasure`)**: quadratic moment-generating bound on `[-1/2, 1/2]`
   for `Exp(1)` and exponential deviation inequalities for arrival times `arrival X m` of i.i.d.
   exponential holding increments.
2. **Grid crossing bound (`abs_sub_le_of_incrementRunningMaxAbs`)**: bounds `|f u - f v|` on
   `[0, 4]` by `((n : ℝ) * Δ + 3) * δ` from dyadic-grid `incrementRunningMaxAbs` controls at
   mesh `1 / n`.
3. **Main `(H3)` rate (`prob_sup_abs_skorohodTransport_sub_gt_le`)**: for every `q > 0`, there
   exist `α_q > 0` and `n_q ≥ 3` such that for all `n ≥ n_q` and any independent Brownian motion
   `W` and i.i.d. `Exp(2 n^2)` clocks `τ`,
   `P(sup_{t ∈ [0, 1]} |skorohodTransport n W τ t - W t| > α_q oneParamRate n) ≤ n^{-q}`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_23347

/-! ### 1. Exponential and renewal Chernoff bounds -/

private lemma hasLaw_scale_expMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} (hr : 0 < r) {X : Ω → ℝ≥0}
    (hX_law : HasLaw (fun ω ↦ (X ω : ℝ)) (expMeasure r) P) :
    HasLaw (fun ω ↦ r * (X ω : ℝ)) (expMeasure 1) P := by
  have hscale : HasLaw (fun u : ℝ ↦ r * u) (expMeasure 1) (expMeasure r) := by
    refine ⟨(measurable_const_mul r).aemeasurable, ?_⟩
    rw [TauCeti.Probability.expMeasure_map_const_mul hr, div_self hr.ne']
  exact hscale.comp hX_law

/-- Moment-generating upper bound for the unit-rate exponential distribution on `[-1/2, 1/2]`:
`mgf id (expMeasure 1) θ ≤ exp (θ + 2 * θ ^ 2)`. -/
theorem mgf_id_expMeasure_one_le {θ : ℝ} (hθ1 : -(1 / 2) ≤ θ) (hθ2 : θ ≤ 1 / 2) :
    mgf id (expMeasure 1) θ ≤ Real.exp (θ + 2 * θ ^ 2) := by
  have habs : |θ| ≤ 1 / 2 := abs_le.mpr ⟨hθ1, hθ2⟩
  have h1m_abs : 1 / 2 ≤ 1 - |θ| := by linarith [habs]
  have h1m : 1 / 2 ≤ 1 - θ := by linarith [h1m_abs, le_abs_self θ]
  have h1m_ne : 1 - θ ≠ 0 := by linarith
  have hdiv : 1 / (1 - θ) = 1 + θ + θ ^ 2 / (1 - θ) := by
    field_simp
    ring
  have hquad : θ ^ 2 / (1 - θ) ≤ 2 * θ ^ 2 := by
    calc θ ^ 2 / (1 - θ)
        ≤ θ ^ 2 / (1 / 2) := div_le_div_of_nonneg_left (sq_nonneg θ) (by norm_num) h1m
      _ = 2 * θ ^ 2 := by ring
  rw [TauCeti.Probability.mgf_id_expMeasure one_pos (by linarith), hdiv]
  calc 1 + θ + θ ^ 2 / (1 - θ)
      ≤ (θ + 2 * θ ^ 2) + 1 := by linarith
    _ ≤ Real.exp (θ + 2 * θ ^ 2) := Real.add_one_le_exp (θ + 2 * θ ^ 2)

/-- Two-sided Chernoff tail bound for the centered rescaled renewal arrival time
`r * arrival X m - m` of independent `Exp(r)` holding increments. -/
theorem prob_arrival_sub_exp_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r : ℝ} (hr : 0 < r) {X : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (fun ω ↦ (X j ω : ℝ)) (expMeasure r) P)
    (m : ℕ) {θ : ℝ} (hθ1 : 0 ≤ θ) (hθ2 : θ ≤ 1 / 2) (x : ℝ) :
    P.real {ω | x < |r * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|} ≤
      2 * Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := by
  have hprob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let Z : ℕ → Ω → ℝ := fun j ω ↦ r * (X j ω : ℝ)
  let Y : ℕ → Ω → ℝ := fun j ω ↦ Z j ω - 1
  have hZ_law (j : ℕ) : HasLaw (Z j) (expMeasure 1) P :=
    hasLaw_scale_expMeasure_one hr (hX_law j)
  have hY_meas (j : ℕ) : Measurable (Y j) :=
    ((measurable_coe_nnreal_real.comp (hX_meas j)).const_mul r).sub measurable_const
  have hY_indep : iIndepFun Y P :=
    hX_indep.comp (fun _ u ↦ r * (u : ℝ) - 1) fun _ ↦
      (measurable_coe_nnreal_real.const_mul r).sub measurable_const
  have hint_Y (j : ℕ) {t : ℝ} (ht2 : t ≤ 1 / 2) :
      Integrable (fun ω ↦ Real.exp (t * Y j ω)) P := by
    have hint1 : Integrable (fun u : ℝ ↦ Real.exp (t * u)) (expMeasure 1) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
    have hintZ : Integrable (fun ω ↦ Real.exp (t * Z j ω)) P :=
      (hZ_law j).integrable_fun_comp hint1
    have heq : (fun ω ↦ Real.exp (t * Y j ω)) =
        fun ω ↦ Real.exp (-t) * Real.exp (t * Z j ω) := by
      ext ω
      rw [← Real.exp_add]
      congr 1
      dsimp only [Y]
      ring
    rw [heq]
    exact hintZ.const_mul (Real.exp (-t))
  have hmgf_Y (j : ℕ) {t : ℝ} (ht1 : -(1 / 2) ≤ t) (ht2 : t ≤ 1 / 2) :
      mgf (Y j) P t ≤ Real.exp (2 * t ^ 2) := by
    have hadd : Y j = fun ω ↦ Z j ω + (-1) := rfl
    have hZ_mgf : mgf (Z j) P t = mgf id (expMeasure 1) t := by
      have hfun := congrArg (fun f : ℝ → ℝ ↦ f t) (mgf_id_map (hZ_law j).aemeasurable)
      simpa only [(hZ_law j).map_eq] using hfun.symm
    rw [hadd, mgf_add_const, hZ_mgf]
    calc mgf id (expMeasure 1) t * Real.exp (t * -1)
        ≤ Real.exp (t + 2 * t ^ 2) * Real.exp (t * -1) :=
          mul_le_mul_of_nonneg_right (mgf_id_expMeasure_one_le ht1 ht2) (Real.exp_pos _).le
      _ = Real.exp (2 * t ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  let S : Ω → ℝ := ∑ j ∈ Finset.range m, Y j
  have hS_eq (ω : Ω) :
      S ω = r * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ) := by
    simp only [S, Finset.sum_apply, Y, Z, TauCeti.Probability.arrival_def, NNReal.coe_sum,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hint_S {t : ℝ} (ht2 : t ≤ 1 / 2) :
      Integrable (fun ω ↦ Real.exp (t * S ω)) P :=
    hY_indep.integrable_exp_mul_sum hY_meas fun j _ ↦ hint_Y j ht2
  have hmgf_S {t : ℝ} (ht1 : -(1 / 2) ≤ t) (ht2 : t ≤ 1 / 2) :
      mgf S P t ≤ Real.exp (2 * (m : ℝ) * t ^ 2) := by
    have hsum_mgf : mgf S P t = ∏ j ∈ Finset.range m, mgf (Y j) P t :=
      hY_indep.mgf_sum hY_meas (Finset.range m)
    rw [hsum_mgf]
    calc ∏ j ∈ Finset.range m, mgf (Y j) P t
        ≤ ∏ _ ∈ Finset.range m, Real.exp (2 * t ^ 2) := by
          gcongr with j
          · exact fun _ _ ↦ mgf_nonneg
          · exact hmgf_Y j ht1 ht2
      _ = (Real.exp (2 * t ^ 2)) ^ m := by
          rw [Finset.prod_const, Finset.card_range]
      _ = Real.exp (2 * (m : ℝ) * t ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have h_upper : P.real {ω | x ≤ S ω} ≤ Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := by
    calc P.real {ω | x ≤ S ω}
        ≤ Real.exp (-θ * x) * mgf S P θ :=
          measure_ge_le_exp_mul_mgf x hθ1 (hint_S hθ2)
      _ ≤ Real.exp (-θ * x) * Real.exp (2 * (m : ℝ) * θ ^ 2) :=
          mul_le_mul_of_nonneg_left (hmgf_S (by linarith) hθ2) (Real.exp_pos _).le
      _ = Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := (Real.exp_add _ _).symm
  have h_lower : P.real {ω | S ω ≤ -x} ≤ Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := by
    have hnt1 : -(1 / 2) ≤ -θ := by linarith
    have hnt2 : -θ ≤ 0 := by linarith
    have hnt3 : -θ ≤ 1 / 2 := by linarith
    calc P.real {ω | S ω ≤ -x}
        ≤ Real.exp (-(-θ) * (-x)) * mgf S P (-θ) :=
          measure_le_le_exp_mul_mgf (-x) hnt2 (hint_S hnt3)
      _ ≤ Real.exp (-(-θ) * (-x)) * Real.exp (2 * (m : ℝ) * (-θ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hmgf_S hnt1 hnt3) (Real.exp_pos _).le
      _ = Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hsub : {ω | x < |r * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|} ⊆
      {ω | x ≤ S ω} ∪ {ω | S ω ≤ -x} := by
    intro ω hω
    simp only [mem_ofPred_eq, Set.mem_union, ← hS_eq ω] at hω ⊢
    rcases lt_abs.mp hω with h1 | h2
    · exact Or.inl h1.le
    · exact Or.inr (by linarith)
  calc P.real {ω | x < |r * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|}
      ≤ P.real ({ω | x ≤ S ω} ∪ {ω | S ω ≤ -x}) := measureReal_mono hsub
    _ ≤ P.real {ω | x ≤ S ω} + P.real {ω | S ω ≤ -x} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-θ * x + 2 * (m : ℝ) * θ ^ 2) := by linarith

/-- Lower-tail Chernoff bound for `arrival X (4 * n ^ 2)` with i.i.d. `Exp(2 * n ^ 2)`
increments: `P(arrival X (4 * n ^ 2) ≤ 1) ≤ (exp 1 / 4) ^ (2 * n ^ 2)`. -/
theorem prob_arrival_le_one_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (fun ω ↦ (X j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P) :
    P.real {ω | (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ) ≤ 1} ≤
      (Real.exp 1 / 4) ^ (2 * n ^ 2) := by
  have hprob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let r : ℝ := 2 * (n : ℝ) ^ 2
  have hr : 0 < r := by positivity
  let Z : ℕ → Ω → ℝ := fun j ω ↦ r * (X j ω : ℝ)
  have hZ_meas (j : ℕ) : Measurable (Z j) :=
    (measurable_coe_nnreal_real.comp (hX_meas j)).const_mul r
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ u ↦ r * (u : ℝ)) fun _ ↦ measurable_coe_nnreal_real.const_mul r
  have hZ_law (j : ℕ) : HasLaw (Z j) (expMeasure 1) P :=
    hasLaw_scale_expMeasure_one hr (hX_law j)
  have hint_Z (j : ℕ) : Integrable (fun ω ↦ Real.exp ((-1 : ℝ) * Z j ω)) P :=
    (hZ_law j).integrable_fun_comp
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by norm_num))
  have hmgf_Z (j : ℕ) : mgf (Z j) P (-1) = 1 / 2 := by
    have hfun := congrArg (fun f : ℝ → ℝ ↦ f (-1)) (mgf_id_map (hZ_law j).aemeasurable)
    rw [← hfun, (hZ_law j).map_eq, TauCeti.Probability.mgf_id_expMeasure one_pos (by norm_num)]
    norm_num
  let S : Ω → ℝ := ∑ j ∈ Finset.range (4 * n ^ 2), Z j
  have hS_eq (ω : Ω) : S ω = r * (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ) := by
    simp only [S, Finset.sum_apply, Z, TauCeti.Probability.arrival_def, NNReal.coe_sum,
      Finset.mul_sum]
  have hint_S : Integrable (fun ω ↦ Real.exp ((-1 : ℝ) * S ω)) P :=
    hZ_indep.integrable_exp_mul_sum hZ_meas fun j _ ↦ hint_Z j
  have hmgf_S : mgf S P (-1) = (1 / 2 : ℝ) ^ (4 * n ^ 2) := by
    rw [show S = ∑ j ∈ Finset.range (4 * n ^ 2), Z j from rfl,
      hZ_indep.mgf_sum hZ_meas (Finset.range (4 * n ^ 2))]
    simp_rw [hmgf_Z]
    rw [Finset.prod_const, Finset.card_range]
  have hset : {ω | (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ) ≤ 1} =
      {ω | S ω ≤ r} := by
    ext ω
    simp only [mem_ofPred_eq, hS_eq ω]
    exact ⟨fun h ↦ mul_le_of_le_one_right hr.le h,
      fun h ↦ le_of_mul_le_mul_left (by simpa [mul_one] using h) hr⟩
  rw [hset]
  calc P.real {ω | S ω ≤ r}
      ≤ Real.exp (-(-1 : ℝ) * r) * mgf S P (-1) :=
        measure_le_le_exp_mul_mgf r (by norm_num) hint_S
    _ = Real.exp r * (1 / 2 : ℝ) ^ (4 * n ^ 2) := by
        rw [hmgf_S, neg_neg, one_mul]
    _ = (Real.exp 1) ^ (2 * n ^ 2) * (1 / 4 : ℝ) ^ (2 * n ^ 2) := by
        have h_exp : Real.exp r = (Real.exp 1) ^ (2 * n ^ 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          simp only [r, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_one]
        have h_half : (1 / 2 : ℝ) ^ (4 * n ^ 2) = (1 / 4 : ℝ) ^ (2 * n ^ 2) := by
          rw [show 4 * n ^ 2 = 2 * (2 * n ^ 2) from by ring, pow_mul]
          norm_num
        rw [h_exp, h_half]
    _ = (Real.exp 1 / 4) ^ (2 * n ^ 2) := by
        rw [← mul_pow, mul_one_div]

/-- Upper-tail Chernoff bound for `arrival X (4 * n ^ 2)` with i.i.d. `Exp(2 * n ^ 2)`
increments: `P(4 < arrival X (4 * n ^ 2)) ≤ (2 / exp 1) ^ (4 * n ^ 2)`. -/
theorem prob_arrival_gt_four_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 0 < n) {X : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (fun ω ↦ (X j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P) :
    P.real {ω | 4 < (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ)} ≤
      (2 / Real.exp 1) ^ (4 * n ^ 2) := by
  have hprob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  let r : ℝ := 2 * (n : ℝ) ^ 2
  have hr : 0 < r := by positivity
  let Z : ℕ → Ω → ℝ := fun j ω ↦ r * (X j ω : ℝ)
  have hZ_meas (j : ℕ) : Measurable (Z j) :=
    (measurable_coe_nnreal_real.comp (hX_meas j)).const_mul r
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun _ u ↦ r * (u : ℝ)) fun _ ↦ measurable_coe_nnreal_real.const_mul r
  have hZ_law (j : ℕ) : HasLaw (Z j) (expMeasure 1) P :=
    hasLaw_scale_expMeasure_one hr (hX_law j)
  have hint_Z (j : ℕ) : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * Z j ω)) P :=
    (hZ_law j).integrable_fun_comp
      ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by norm_num))
  have hmgf_Z (j : ℕ) : mgf (Z j) P (1 / 2) = 2 := by
    have hfun := congrArg (fun f : ℝ → ℝ ↦ f (1 / 2)) (mgf_id_map (hZ_law j).aemeasurable)
    rw [← hfun, (hZ_law j).map_eq, TauCeti.Probability.mgf_id_expMeasure one_pos (by norm_num)]
    norm_num
  let S : Ω → ℝ := ∑ j ∈ Finset.range (4 * n ^ 2), Z j
  have hS_eq (ω : Ω) : S ω = r * (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ) := by
    simp only [S, Finset.sum_apply, Z, TauCeti.Probability.arrival_def, NNReal.coe_sum,
      Finset.mul_sum]
  have hint_S : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * S ω)) P :=
    hZ_indep.integrable_exp_mul_sum hZ_meas fun j _ ↦ hint_Z j
  have hmgf_S : mgf S P (1 / 2) = (2 : ℝ) ^ (4 * n ^ 2) := by
    rw [show S = ∑ j ∈ Finset.range (4 * n ^ 2), Z j from rfl,
      hZ_indep.mgf_sum hZ_meas (Finset.range (4 * n ^ 2))]
    simp_rw [hmgf_Z]
    rw [Finset.prod_const, Finset.card_range]
  have hsub : {ω | 4 < (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ)} ⊆
      {ω | 4 * r ≤ S ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, hS_eq ω] at hω ⊢
    rw [mul_comm 4 r]
    exact mul_le_mul_of_nonneg_left hω.le hr.le
  calc P.real {ω | 4 < (TauCeti.Probability.arrival X (4 * n ^ 2) ω : ℝ)}
      ≤ P.real {ω | 4 * r ≤ S ω} := measureReal_mono hsub
    _ ≤ Real.exp (-(1 / 2 : ℝ) * (4 * r)) * mgf S P (1 / 2) :=
        measure_ge_le_exp_mul_mgf (4 * r) (by norm_num) hint_S
    _ = Real.exp (-(4 * (n : ℝ) ^ 2)) * (2 : ℝ) ^ (4 * n ^ 2) := by
        rw [hmgf_S]
        congr 2
        dsimp only [r]
        ring
    _ = (Real.exp (-1)) ^ (4 * n ^ 2) * (2 : ℝ) ^ (4 * n ^ 2) := by
        rw [← Real.exp_nat_mul]
        congr 2
        simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_neg_one]
    _ = (2 / Real.exp 1) ^ (4 * n ^ 2) := by
        rw [← mul_pow, Real.exp_neg, mul_comm, ← div_eq_mul_inv]

/-! ### 2. Grid crossing bound via `incrementRunningMaxAbs` -/

private lemma abs_grid_sub_le {f : ℝ≥0 → ℝ} (hf : Continuous f) {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hinc : ∀ j ∈ Finset.range (4 * n),
      incrementRunningMaxAbs (fun u (_ : Unit) ↦ f u)
        ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) () ≤ δ) :
    ∀ (d a : ℕ), a + d ≤ 4 * n →
      |f (((a + d : ℕ) : ℝ≥0) / (n : ℝ≥0)) - f ((a : ℝ≥0) / (n : ℝ≥0))| ≤ (d : ℝ) * δ := by
  let g : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (n : ℝ≥0)
  have hstep : ∀ k < 4 * n, |f (g (k + 1)) - f (g k)| ≤ δ := fun k hk ↦ by
    have hk_mem : k ∈ Finset.range (4 * n) := Finset.mem_range.mpr hk
    have hgk_le : g k ≤ g (k + 1) := by
      dsimp only [g]
      gcongr
      omega
    have hle_inc := ProbabilityTheory.le_incrementRunningMaxAbs_of_mem_Icc
      (W := fun u (_ : Unit) ↦ f u) (ω := ()) hf (s := g k) (u := g (k + 1)) (t := g (k + 1))
      ⟨hgk_le, le_rfl⟩
    exact hle_inc.trans (hinc k hk_mem)
  intro d
  induction d with
  | zero =>
    intro a _
    simp
  | succ d ih =>
    intro a had
    have had_lt : a + d < 4 * n := by omega
    have h1 := hstep (a + d) had_lt
    have h2 := ih a (by omega)
    calc |f (g (a + (d + 1))) - f (g a)|
        = |f (g (a + d + 1)) - f (g (a + d)) + (f (g (a + d)) - f (g a))| := by
          congr 1
          rw [add_assoc]
          ring
      _ ≤ |f (g (a + d + 1)) - f (g (a + d))| + |f (g (a + d)) - f (g a)| := abs_add_le _ _
      _ ≤ δ + (d : ℝ) * δ := add_le_add h1 h2
      _ = ((d + 1 : ℕ) : ℝ) * δ := by
          push_cast
          ring

private lemma mem_Icc_grid_idx {n : ℕ} (hn : 0 < n) {w : ℝ≥0} (hw : w ≤ 4) :
    let j := min ⌊(n : ℝ) * (w : ℝ)⌋₊ (4 * n - 1)
    j < 4 * n ∧
      w ∈ Set.Icc ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ∧
      (j : ℝ) ≤ (n : ℝ) * (w : ℝ) ∧ (n : ℝ) * (w : ℝ) ≤ (j : ℝ) + 1 := by
  intro j
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h4n_pos : 0 < 4 * n := by omega
  have hj_lt : j < 4 * n := (min_le_right _ _).trans_lt (Nat.sub_lt h4n_pos Nat.one_pos)
  refine ⟨hj_lt, ?_, ?_, ?_⟩
  · by_cases hle : ⌊(n : ℝ) * (w : ℝ)⌋₊ ≤ 4 * n - 1
    · have hj_eq : j = ⌊(n : ℝ) * (w : ℝ)⌋₊ := min_eq_left hle
      have hlo : (j : ℝ) ≤ (n : ℝ) * (w : ℝ) := by
        rw [hj_eq]
        exact Nat.floor_le (by positivity)
      have hhi : (n : ℝ) * (w : ℝ) < (j : ℝ) + 1 := by
        rw [hj_eq]
        exact Nat.lt_floor_add_one _
      refine ⟨?_, ?_⟩
      · simp only [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast]
        rw [div_le_iff₀ hn_pos]
        linarith
      · simp only [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast]
        push_cast
        rw [le_div_iff₀ hn_pos]
        linarith
    · have h4n_le : 4 * n ≤ ⌊(n : ℝ) * (w : ℝ)⌋₊ := by omega
      have h4n_real : (4 * n : ℝ) ≤ (n : ℝ) * (w : ℝ) := by
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mp h4n_le
      have hw_eq : (w : ℝ) = 4 := by
        have h4w : 4 ≤ (w : ℝ) := le_of_mul_le_mul_left (by linarith) hn_pos
        have hw4 : (w : ℝ) ≤ 4 := hw
        linarith
      have hj_eq : j = 4 * n - 1 := min_eq_right (by omega)
      have hj1 : j + 1 = 4 * n := by omega
      refine ⟨?_, ?_⟩
      · simp only [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, hw_eq]
        rw [div_le_iff₀ hn_pos]
        have : (j : ℝ) ≤ 4 * (n : ℝ) := by
          rw [hj_eq]
          exact_mod_cast Nat.sub_le (4 * n) 1
        linarith
      · simp only [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, hj1, hw_eq]
        push_cast
        rw [mul_div_cancel_right₀ _ hn_pos.ne']
  · exact le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
  · by_cases hle : ⌊(n : ℝ) * (w : ℝ)⌋₊ ≤ 4 * n - 1
    · dsimp only [j]
      rw [min_eq_left hle]
      exact (Nat.lt_floor_add_one _).le
    · have h4n_le : 4 * n ≤ ⌊(n : ℝ) * (w : ℝ)⌋₊ := by omega
      have h4n_real : (4 * n : ℝ) ≤ (n : ℝ) * (w : ℝ) := by
        exact_mod_cast (Nat.le_floor_iff (by positivity)).mp h4n_le
      have hw_eq : (w : ℝ) = 4 := by
        have h4w : 4 ≤ (w : ℝ) := le_of_mul_le_mul_left (by linarith) hn_pos
        have hw4 : (w : ℝ) ≤ 4 := hw
        linarith
      have hj_eq : j = 4 * n - 1 := min_eq_right (by omega)
      have hj1 : (j : ℝ) + 1 = 4 * (n : ℝ) := by
        have : j + 1 = 4 * n := by omega
        exact_mod_cast this
      rw [hw_eq]
      linarith

private lemma abs_sub_le_of_incrementRunningMaxAbs_le {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : 0 < n) {δ Δ : ℝ} (hδ : 0 ≤ δ)
    (hinc : ∀ j ∈ Finset.range (4 * n),
      incrementRunningMaxAbs (fun u (_ : Unit) ↦ f u)
        ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) () ≤ δ)
    {u v : ℝ≥0} (huv_le : u ≤ v) (hv : v ≤ 4) (huv : |(u : ℝ) - (v : ℝ)| ≤ Δ) :
    |f u - f v| ≤ ((n : ℝ) * Δ + 3) * δ := by
  have hu : u ≤ 4 := huv_le.trans hv
  let g : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) / (n : ℝ≥0)
  let a := min ⌊(n : ℝ) * (u : ℝ)⌋₊ (4 * n - 1)
  let b := min ⌊(n : ℝ) * (v : ℝ)⌋₊ (4 * n - 1)
  obtain ⟨ha_lt, ha_mem, ha_lo, ha_hi⟩ := mem_Icc_grid_idx hn hu
  obtain ⟨hb_lt, hb_mem, hb_lo, hb_hi⟩ := mem_Icc_grid_idx hn hv
  have hab : a ≤ b :=
    min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_left huv_le (by positivity)))
  have h1 : |f u - f (g a)| ≤ δ := by
    have hle := ProbabilityTheory.le_incrementRunningMaxAbs_of_mem_Icc
      (W := fun w (_ : Unit) ↦ f w) (ω := ()) hf ha_mem
    exact hle.trans (hinc a (Finset.mem_range.mpr ha_lt))
  have h2 : |f v - f (g b)| ≤ δ := by
    have hle := ProbabilityTheory.le_incrementRunningMaxAbs_of_mem_Icc
      (W := fun w (_ : Unit) ↦ f w) (ω := ()) hf hb_mem
    exact hle.trans (hinc b (Finset.mem_range.mpr hb_lt))
  have hgrid : |f (g a) - f (g b)| ≤ ((b : ℝ) - (a : ℝ)) * δ := by
    have hba := abs_grid_sub_le hf hn hinc (b - a) a (by omega)
    have hsum_eq : a + (b - a) = b := Nat.add_sub_cancel' hab
    rw [hsum_eq, Nat.cast_sub hab] at hba
    rwa [abs_sub_comm]
  have hba_bound : (b : ℝ) - (a : ℝ) ≤ (n : ℝ) * Δ + 1 := by
    have huv_diff : (v : ℝ) - (u : ℝ) ≤ Δ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv_le))] at huv
      exact huv
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hnd : (n : ℝ) * ((v : ℝ) - (u : ℝ)) ≤ (n : ℝ) * Δ :=
      mul_le_mul_of_nonneg_left huv_diff hn_nonneg
    linarith
  have htri : |f u - f v| ≤ |f u - f (g a)| + |f (g a) - f (g b)| + |f v - f (g b)| := by
    calc |f u - f v|
        = |(f u - f (g a)) + ((f (g a) - f (g b)) + (f (g b) - f v))| := by
          congr 1
          ring
      _ ≤ |f u - f (g a)| + |(f (g a) - f (g b)) + (f (g b) - f v)| := abs_add_le _ _
      _ ≤ |f u - f (g a)| + (|f (g a) - f (g b)| + |f (g b) - f v|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |f u - f (g a)| + |f (g a) - f (g b)| + |f v - f (g b)| := by
          rw [abs_sub_comm (f (g b)) (f v)]
          ring
  calc |f u - f v|
      ≤ δ + ((b : ℝ) - (a : ℝ)) * δ + δ := by linarith
    _ ≤ δ + ((n : ℝ) * Δ + 1) * δ + δ := by
        gcongr
    _ = ((n : ℝ) * Δ + 3) * δ := by ring

/-- Grid crossing bound for continuous functions on `[0, 4]` from `incrementRunningMaxAbs`
bounds on subintervals `[j / n, (j + 1) / n]`. -/
theorem abs_sub_le_of_incrementRunningMaxAbs {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {n : ℕ} (hn : 0 < n) {δ Δ : ℝ} (hδ : 0 ≤ δ)
    (hinc : ∀ j ∈ Finset.range (4 * n),
      incrementRunningMaxAbs (fun u (_ : Unit) ↦ f u)
        ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) () ≤ δ)
    {u v : ℝ≥0} (hu : u ≤ 4) (hv : v ≤ 4) (huv : |(u : ℝ) - (v : ℝ)| ≤ Δ) :
    |f u - f v| ≤ ((n : ℝ) * Δ + 3) * δ := by
  rcases le_total u v with hle | hle
  · exact abs_sub_le_of_incrementRunningMaxAbs_le hf hn hδ hinc hle hv huv
  · rw [abs_sub_comm]
    rw [abs_sub_comm (u : ℝ) (v : ℝ)] at huv
    exact abs_sub_le_of_incrementRunningMaxAbs_le hf hn hδ hinc hle hu huv

/-! ### 3. Analytic bounds and bad-event estimates for `(H3)` -/

private lemma exp_div_four_pow_le_rpow {n : ℕ} {q : ℝ} (hq : 0 < q) (hn : 7 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (n : ℝ))
    (h43 : q + 4 ≤ 2 * (n : ℝ) * Real.log (4 / 3)) :
    (Real.exp 1 / 4) ^ (2 * n ^ 2) ≤ (n : ℝ) ^ (-(q + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_le : Real.exp 1 / 4 ≤ 3 / 4 := by linarith [Real.exp_one_lt_three]
  have hpow1 : (Real.exp 1 / 4) ^ (2 * n ^ 2) ≤ (3 / 4 : ℝ) ^ (2 * n ^ 2) :=
    pow_le_pow_left₀ (by positivity) hexp_le _
  refine hpow1.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hn_pos]
  have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ from by norm_num, Real.log_inv]
  rw [hlog34]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hprod1 : (q + 2) * Real.log (n : ℝ) ≤ (q + 4) * (n : ℝ) :=
    mul_le_mul (by linarith) hlog hlog_nn (by positivity)
  have hprod2 : (q + 4) * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 * Real.log (4 / 3) := by
    calc (q + 4) * (n : ℝ)
        ≤ (2 * (n : ℝ) * Real.log (4 / 3)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h43 hn_pos.le
      _ = 2 * (n : ℝ) ^ 2 * Real.log (4 / 3) := by ring
  have hcast : ((2 * n ^ 2 : ℕ) : ℝ) = 2 * (n : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  linarith

private lemma two_div_exp_pow_le_rpow {n : ℕ} {q : ℝ} (hq : 0 < q) (hn : 7 ≤ n)
    (hlog : Real.log (n : ℝ) ≤ (n : ℝ))
    (h54 : q + 4 ≤ 2 * (n : ℝ) * Real.log (5 / 4)) :
    (2 / Real.exp 1) ^ (4 * n ^ 2) ≤ (n : ℝ) ^ (-(q + 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp_le : 2 / Real.exp 1 ≤ 4 / 5 :=
    (div_le_iff₀ (Real.exp_pos 1)).mpr (by linarith [Real.exp_one_gt_d9])
  have hpow1 : (2 / Real.exp 1) ^ (4 * n ^ 2) ≤ (4 / 5 : ℝ) ^ (4 * n ^ 2) :=
    pow_le_pow_left₀ (by positivity) hexp_le _
  refine hpow1.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow,
    Real.log_rpow hn_pos]
  have hlog45 : Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) := by
    rw [show (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ from by norm_num, Real.log_inv]
  rw [hlog45]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog54_nn : 0 ≤ Real.log (5 / 4 : ℝ) := Real.log_nonneg (by norm_num)
  have hprod1 : (q + 2) * Real.log (n : ℝ) ≤ (q + 4) * (n : ℝ) :=
    mul_le_mul (by linarith) hlog hlog_nn (by positivity)
  have hprod2 : (q + 4) * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 * Real.log (5 / 4) := by
    have h2 : 2 * (n : ℝ) ^ 2 * Real.log (5 / 4) ≤ 4 * (n : ℝ) ^ 2 * Real.log (5 / 4) := by
      have hnn : 0 ≤ (n : ℝ) ^ 2 * Real.log (5 / 4) := by positivity
      linarith
    calc (q + 4) * (n : ℝ)
        ≤ (2 * (n : ℝ) * Real.log (5 / 4)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right h54 hn_pos.le
      _ = 2 * (n : ℝ) ^ 2 * Real.log (5 / 4) := by ring
      _ ≤ 4 * (n : ℝ) ^ 2 * Real.log (5 / 4) := h2
  have hcast : ((4 * n ^ 2 : ℕ) : ℝ) = 4 * (n : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  linarith

private lemma prob_biUnion_arrival_sub_exp_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 7 ≤ n) {q : ℝ}
    (hlog1 : 1 ≤ Real.log (n : ℝ)) (hlog_q : 32 * (q + 4) ≤ Real.log (n : ℝ))
    (hlog_n : Real.log (n : ℝ) ≤ (n : ℝ)) {X : ℕ → Ω → ℝ≥0}
    (hX_meas : ∀ j, Measurable (X j)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (fun ω ↦ (X j ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P) :
    P.real (⋃ m ∈ Finset.range (4 * n ^ 2 + 1),
      {ω | (n : ℝ) * Real.log (n : ℝ) <
        |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|}) ≤
      10 * (n : ℝ) ^ (-(q + 2)) := by
  have hprob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  let θ : ℝ := Real.log (n : ℝ) / (16 * (n : ℝ))
  have hθ1 : 0 ≤ θ := by positivity
  have hθ2 : θ ≤ 1 / 2 := by
    dsimp only [θ]
    have h16 : Real.log (n : ℝ) / (16 * (n : ℝ)) ≤ (n : ℝ) / (16 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hlog_n (by positivity)
    have hsimp : (n : ℝ) / (16 * (n : ℝ)) = 1 / 16 := by field_simp
    linarith
  have hterm : ∀ m ∈ Finset.range (4 * n ^ 2 + 1),
      P.real {ω | (n : ℝ) * Real.log (n : ℝ) <
        |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|} ≤
        2 * (n : ℝ) ^ (-(q + 4)) := by
    intro m hm
    have hm_le : (m : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch := prob_arrival_sub_exp_gt_le hr hX_meas hX_indep hX_law m hθ1 hθ2
      ((n : ℝ) * Real.log (n : ℝ))
    have hexp_bound :
        -θ * ((n : ℝ) * Real.log (n : ℝ)) + 2 * (m : ℝ) * θ ^ 2 ≤
          -(q + 4) * Real.log (n : ℝ) := by
      have hm_mul : 2 * (m : ℝ) * θ ^ 2 ≤ 2 * (4 * (n : ℝ) ^ 2) * θ ^ 2 := by
        gcongr
      have hquad :
          -θ * ((n : ℝ) * Real.log (n : ℝ)) + 2 * (4 * (n : ℝ) ^ 2) * θ ^ 2 =
            -(Real.log (n : ℝ)) ^ 2 / 32 := by
        dsimp only [θ]
        field_simp
        ring
      have hq_quad : (q + 4) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / 32 := by
        have h1 : 32 * (q + 4) * Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right hlog_q (by positivity)
        linarith
      linarith
    have hrpow : Real.exp (-(q + 4) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(q + 4)) := by
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    refine hch.trans ?_
    rw [← hrpow]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) (by norm_num)
  refine (measureReal_biUnion_finset_le (μ := P) (Finset.range (4 * n ^ 2 + 1))
    fun m ↦ {ω | (n : ℝ) * Real.log (n : ℝ) <
      |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|}).trans ?_
  calc ∑ m ∈ Finset.range (4 * n ^ 2 + 1),
          P.real {ω | (n : ℝ) * Real.log (n : ℝ) <
            |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival X m ω : ℝ) - (m : ℝ)|}
      ≤ ∑ _ ∈ Finset.range (4 * n ^ 2 + 1), 2 * (n : ℝ) ^ (-(q + 4)) :=
        Finset.sum_le_sum hterm
    _ = ((4 * n ^ 2 + 1 : ℕ) : ℝ) * (2 * (n : ℝ) ^ (-(q + 4))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (5 * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-(q + 4))) := by
        have h1n : (1 : ℝ) ≤ (n : ℝ) ^ 2 :=
          one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
        have hcard : ((4 * n ^ 2 + 1 : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ 2 := by
          push_cast
          linarith
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 10 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(q + 4))) := by
        rw [Real.rpow_two]
        ring
    _ = 10 * (n : ℝ) ^ (-(q + 2)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

private lemma prob_biUnion_increment_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 7 ≤ n) {q : ℝ} (hq : 0 < q)
    (hlog1 : 1 ≤ Real.log (n : ℝ)) {E : ℕ → Ω → ℝ≥0}
    (hE_law : ∀ m, HasLaw (fun ω ↦ (E m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P) :
    let x₅ : ℝ := (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
    P.real (⋃ m ∈ Finset.range (4 * n ^ 2), {ω | x₅ < (E m ω : ℝ)}) ≤
      4 * (n : ℝ) ^ (-(q + 2)) := by
  intro x₅
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hx5 : 0 ≤ x₅ := by positivity
  have hterm : ∀ m ∈ Finset.range (4 * n ^ 2),
      P.real {ω | x₅ < (E m ω : ℝ)} ≤ (n : ℝ) ^ (-(q + 4)) := by
    intro m _
    rw [(hE_law m).measureReal_eq (p := fun y ↦ x₅ < y) measurableSet_Ioi,
      show {x : ℝ | x₅ < x} = Set.Ioi x₅ from rfl,
      TauCeti.Probability.measureReal_Ioi_expMeasure hr x₅,
      ite_eq_left_iff.mpr fun h ↦ absurd hx5 h]
    have hmul : 2 * (n : ℝ) ^ 2 * x₅ = (q + 4) * Real.log (n : ℝ) := by
      dsimp only [x₅]
      field_simp
    rw [hmul, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (-(q + 4)), neg_mul]
  calc P.real (⋃ m ∈ Finset.range (4 * n ^ 2), {ω | x₅ < (E m ω : ℝ)})
      ≤ ∑ m ∈ Finset.range (4 * n ^ 2), P.real {ω | x₅ < (E m ω : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range (4 * n ^ 2), (n : ℝ) ^ (-(q + 4)) :=
        Finset.sum_le_sum hterm
    _ = ((4 * n ^ 2 : ℕ) : ℝ) * (n : ℝ) ^ (-(q + 4)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 4 * ((n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(q + 4))) := by
        rw [Real.rpow_two]
        push_cast
        ring
    _ = 4 * (n : ℝ) ^ (-(q + 2)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

private lemma prob_biUnion_brownian_grid_gt_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (hn : 7 ≤ n) {q : ℝ} (hq : 0 < q) (hlog1 : 1 ≤ Real.log (n : ℝ))
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (hW_meas : ∀ t, Measurable (W t)) (hW_cont : ∀ ω, Continuous (W · ω)) :
    let δ : ℝ := Real.sqrt (2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ))
    P.real (⋃ j ∈ Finset.range (4 * n),
      {ω | δ < incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0))
        (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω}) ≤
      16 * (n : ℝ) ^ (-(q + 2)) := by
  intro δ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hterm : ∀ j ∈ Finset.range (4 * n),
      P.real {ω | δ < incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0))
        (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω} ≤
        4 * (n : ℝ) ^ (-(q + 3)) := by
    intro j _
    let s : ℝ≥0 := (j : ℝ≥0) / (n : ℝ≥0)
    let t : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)
    have hst : s < t := by
      dsimp only [s, t]
      refine div_lt_div_of_pos_right ?_ (by exact_mod_cast hn_pos)
      exact_mod_cast Nat.lt_succ_self j
    have hdiff : (t : ℝ) - (s : ℝ) = 1 / (n : ℝ) := by
      dsimp only [s, t]
      rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      push_cast
      ring
    have htail := hW.toIsPreBrownianReal.measureReal_lt_incrementRunningMaxAbs_le
      (fun u ↦ (hW_meas u).stronglyMeasurable) hW_cont hst hδ
    refine htail.trans_eq ?_
    rw [hdiff]
    have hδ2 : δ ^ 2 = 2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hexp_eq : -δ ^ 2 / (2 * (1 / (n : ℝ))) = -(q + 3) * Real.log (n : ℝ) := by
      rw [hδ2]
      field_simp
    rw [hexp_eq, mul_comm (-(q + 3)) (Real.log (n : ℝ)), ← Real.rpow_def_of_pos hn_pos]
  calc P.real (⋃ j ∈ Finset.range (4 * n),
        {ω | δ < incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0))
          (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω})
      ≤ ∑ j ∈ Finset.range (4 * n),
          P.real {ω | δ < incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0))
            (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _ ∈ Finset.range (4 * n), 4 * (n : ℝ) ^ (-(q + 3)) :=
        Finset.sum_le_sum hterm
    _ = ((4 * n : ℕ) : ℝ) * (4 * (n : ℝ) ^ (-(q + 3))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 16 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(q + 3))) := by
        rw [Real.rpow_one]
        push_cast
        ring
    _ = 16 * (n : ℝ) ^ (-(q + 2)) := by
        rw [← Real.rpow_add hn_pos]
        congr 2
        ring

private lemma pathwise_skorohodTransport_sub_le {Ω : Type*} {n : ℕ} (hn : 7 ≤ n)
    {q : ℝ} (hq : 0 < q) (hlog1 : 1 ≤ Real.log (n : ℝ))
    (hlog_q : 32 * (q + 4) ≤ Real.log (n : ℝ)) (hlog_n : Real.log (n : ℝ) ≤ (n : ℝ))
    (W : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) {ω : Ω} (hW_cont : Continuous (W · ω))
    (hW0 : W 0 ω = 0)
    (h_arr : Tendsto (fun k ↦ TauCeti.Probability.arrival (skorohodDuration n W τ) k ω)
      atTop atTop)
    (h1 : 1 < (TauCeti.Probability.arrival (skorohodDuration n W τ) (4 * n ^ 2) ω : ℝ))
    (h2 : (TauCeti.Probability.arrival τ (4 * n ^ 2) ω : ℝ) ≤ 4)
    (h3 : ∀ m ∈ Finset.range (4 * n ^ 2 + 1),
      |2 * (n : ℝ) ^ 2 *
          (TauCeti.Probability.arrival (skorohodDuration n W τ) m ω : ℝ) - (m : ℝ)| ≤
        (n : ℝ) * Real.log (n : ℝ))
    (h4 : ∀ m ∈ Finset.range (4 * n ^ 2 + 1),
      |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)| ≤
        (n : ℝ) * Real.log (n : ℝ))
    (h5 : ∀ m ∈ Finset.range (4 * n ^ 2),
      (skorohodDuration n W τ m ω : ℝ) ≤
        (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2))
    (h6 : ∀ j ∈ Finset.range (4 * n),
      incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω ≤
        Real.sqrt (2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ))) :
    sSup ((fun t ↦ |skorohodTransport n W τ t ω - W t ω|) '' Set.Icc (0 : ℝ≥0) 1) ≤
      1 * oneParamRate n := by
  have hn_pos_nat : 0 < n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let E := skorohodDuration n W τ
  let x₅ : ℝ := (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
  let δ : ℝ := Real.sqrt (2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ))
  let Δ : ℝ := Real.log (n : ℝ) / (n : ℝ) + x₅
  have hx5 : 0 ≤ x₅ := by positivity
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hlog_128 : 128 < Real.log (n : ℝ) := by linarith
  have h_sqrt_log : 10 < Real.sqrt (Real.log (n : ℝ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have h_log_pow : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) := by
    simpa [Real.rpow_two] using
      Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num : (2 : ℝ) ≤ 5 / 2)
  have h_sqrt_le_n : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    exact le_self_pow₀ h1n two_ne_zero
  have hrate_eq : oneParamRate n = (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ) :=
    oneParamRate_eq_div_sqrt n
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ≥0) 1,
      |skorohodTransport n W τ t ω - W t ω| ≤ (9 / 64 : ℝ) * oneParamRate n := by
    intro t ht
    let m := TauCeti.Probability.renewalCountNat E t ω
    have hm_arr : TauCeti.Probability.arrival E m ω ≤ t ∧
        t < TauCeti.Probability.arrival E (m + 1) ω :=
      (TauCeti.Probability.renewalCountNat_eq_iff h_arr).mp rfl
    have hm_lt : m < 4 * n ^ 2 := by
      by_contra! hm_ge
      have hmono := TauCeti.Probability.monotone_arrival E ω hm_ge
      have h1_le_t : (1 : ℝ) < (t : ℝ) :=
        h1.trans_le ((NNReal.coe_le_coe.mpr hmono).trans (NNReal.coe_le_coe.mpr hm_arr.1))
      have ht1 : (t : ℝ) ≤ 1 := NNReal.coe_le_one.mpr ht.2
      linarith
    have hm_mem1 : m ∈ Finset.range (4 * n ^ 2 + 1) := Finset.mem_range.mpr (by omega)
    have hm_mem : m ∈ Finset.range (4 * n ^ 2) := Finset.mem_range.mpr hm_lt
    have hpart1 :
        |skorohodTransport n W τ t ω -
            skorohodTransport n W τ (TauCeti.Probability.arrival E m ω) ω| ≤
          (1 / 64 : ℝ) * oneParamRate n := by
      have hlip := abs_skorohodTransport_sub_le n W τ t (TauCeti.Probability.arrival E m ω) ω
      have hdiff_t : |(t : ℝ) - (TauCeti.Probability.arrival E m ω : ℝ)| ≤ x₅ := by
        have hlo : (TauCeti.Probability.arrival E m ω : ℝ) ≤ (t : ℝ) :=
          NNReal.coe_le_coe.mpr hm_arr.1
        have hhi : (t : ℝ) < (TauCeti.Probability.arrival E (m + 1) ω : ℝ) :=
          NNReal.coe_lt_coe.mpr hm_arr.2
        have hsucc : (TauCeti.Probability.arrival E (m + 1) ω : ℝ) =
            (TauCeti.Probability.arrival E m ω : ℝ) + (E m ω : ℝ) := by
          exact_mod_cast TauCeti.Probability.arrival_succ E m ω
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        linarith [h5 m hm_mem]
      have h_nx5 : (n : ℝ) * x₅ ≤ (1 / 64 : ℝ) * oneParamRate n := by
        have h1 : (n : ℝ) * x₅ = (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ)) := by
          dsimp only [x₅]
          field_simp
        have h2 : (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ)) ≤
            (Real.log (n : ℝ)) ^ 2 / (64 * (n : ℝ)) := by
          have hq32 : q + 4 ≤ Real.log (n : ℝ) / 32 := by linarith
          have hmul := mul_le_mul_of_nonneg_right hq32 (by positivity : 0 ≤ Real.log (n : ℝ))
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * (n : ℝ))
          calc (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ))
              ≤ (Real.log (n : ℝ) / 32 * Real.log (n : ℝ)) / (2 * (n : ℝ)) := hdiv
            _ = (Real.log (n : ℝ)) ^ 2 / (64 * (n : ℝ)) := by ring
        have h3 : (Real.log (n : ℝ)) ^ 2 / (64 * (n : ℝ)) ≤
            (1 / 64 : ℝ) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by
          rw [show (1 / 64 : ℝ) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) =
              (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (64 * Real.sqrt (n : ℝ)) from by ring]
          have hdiv_log : (Real.log (n : ℝ)) ^ 2 / (64 * (n : ℝ)) ≤
              (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (64 * (n : ℝ)) :=
            div_le_div_of_nonneg_right h_log_pow (by positivity)
          have hdiv_sq : (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (64 * (n : ℝ)) ≤
              (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / (64 * Real.sqrt (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left h_sqrt_le_n (by norm_num))
          exact hdiv_log.trans hdiv_sq
        rw [hrate_eq]
        linarith
      exact hlip.trans ((mul_le_mul_of_nonneg_left hdiff_t hn_pos.le).trans h_nx5)
    have h_arr_eq : skorohodTransport n W τ (TauCeti.Probability.arrival E m ω) ω =
        W (TauCeti.Probability.arrival τ m ω) ω := by
      rw [skorohodTransport_arrival_eq hn_pos_nat W τ h_arr m, hW0, sub_zero]
    have hpart2 :
        |W (TauCeti.Probability.arrival τ m ω) ω - W t ω| ≤ (1 / 8 : ℝ) * oneParamRate n := by
      have hu4 : TauCeti.Probability.arrival τ m ω ≤ 4 := by
        have hmono := TauCeti.Probability.monotone_arrival τ ω hm_lt.le
        exact NNReal.coe_le_coe.mp ((NNReal.coe_le_coe.mpr hmono).trans h2)
      have hv4 : t ≤ 4 := ht.2.trans (by norm_num)
      have huv_diff : |(TauCeti.Probability.arrival τ m ω : ℝ) - (t : ℝ)| ≤ Δ := by
        have hlo : (TauCeti.Probability.arrival E m ω : ℝ) ≤ (t : ℝ) :=
          NNReal.coe_le_coe.mpr hm_arr.1
        have hsucc : (TauCeti.Probability.arrival E (m + 1) ω : ℝ) =
            (TauCeti.Probability.arrival E m ω : ℝ) + (E m ω : ℝ) := by
          exact_mod_cast TauCeti.Probability.arrival_succ E m ω
        have hhi : (t : ℝ) < (TauCeti.Probability.arrival E m ω : ℝ) + (E m ω : ℝ) :=
          hsucc ▸ (NNReal.coe_lt_coe.mpr hm_arr.2)
        have h_tv : |(TauCeti.Probability.arrival E m ω : ℝ) - (t : ℝ)| ≤ x₅ := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
          linarith [h5 m hm_mem]
        have h_2n2 : 2 * (n : ℝ) ^ 2 * |(TauCeti.Probability.arrival τ m ω : ℝ) - (t : ℝ)| ≤
            2 * (n : ℝ) * Real.log (n : ℝ) + 2 * (n : ℝ) ^ 2 * x₅ := by
          have h_lhs :
              2 * (n : ℝ) ^ 2 * |(TauCeti.Probability.arrival τ m ω : ℝ) - (t : ℝ)| =
                |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) -
                  2 * (n : ℝ) ^ 2 * (t : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
          have h_m1 := h4 m hm_mem1
          have h_m2 := h3 m hm_mem1
          have h_m3 :
              |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) -
                  2 * (n : ℝ) ^ 2 * (t : ℝ)| ≤
                2 * (n : ℝ) ^ 2 * x₅ := by
            rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 2)]
            exact mul_le_mul_of_nonneg_left h_tv (by positivity)
          have htri :
              |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) -
                  2 * (n : ℝ) ^ 2 * (t : ℝ)| ≤
                |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)| +
                  |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) - (m : ℝ)| +
                  |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) -
                    2 * (n : ℝ) ^ 2 * (t : ℝ)| := by
            have heq :
                2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) -
                    2 * (n : ℝ) ^ 2 * (t : ℝ) =
                  (2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)) +
                    (((m : ℝ) - 2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ)) +
                      (2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) -
                        2 * (n : ℝ) ^ 2 * (t : ℝ))) := by ring
            rw [heq]
            calc |(_ : ℝ) + ((_ : ℝ) + _)|
                ≤ |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)| +
                    |((m : ℝ) - 2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ)) +
                      (2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) -
                        2 * (n : ℝ) ^ 2 * (t : ℝ))| := abs_add_le _ _
              _ ≤ _ := by
                  have hadd := abs_add_le
                    ((m : ℝ) - 2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ))
                    (2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) -
                      2 * (n : ℝ) ^ 2 * (t : ℝ))
                  rw [abs_sub_comm (m : ℝ)] at hadd
                  linarith
          rw [h_lhs]
          linarith
        have h_div := div_le_div_of_nonneg_right h_2n2 (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2)
        refine h_div.trans_eq' ?_ |>.trans_eq ?_
        · field_simp
        · dsimp only [Δ]
          field_simp
      have hgrid := abs_sub_le_of_incrementRunningMaxAbs hW_cont hn_pos_nat hδ h6 hu4 hv4
        huv_diff
      have hnΔ3 : (n : ℝ) * Δ + 3 ≤ 5 * Real.log (n : ℝ) := by
        have h_nx5 : (n : ℝ) * x₅ ≤ Real.log (n : ℝ) := by
          have h1 : (n : ℝ) * x₅ = (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ)) := by
            dsimp only [x₅]
            field_simp
          have hq2n : q + 4 ≤ 2 * (n : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hq2n (by positivity : 0 ≤ Real.log (n : ℝ))
          have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * (n : ℝ))
          rw [h1]
          calc (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ))
              ≤ (2 * (n : ℝ) * Real.log (n : ℝ)) / (2 * (n : ℝ)) := hdiv
            _ = Real.log (n : ℝ) := by field_simp
        have h_nΔ : (n : ℝ) * Δ = Real.log (n : ℝ) + (n : ℝ) * x₅ := by
          dsimp only [Δ]
          field_simp
        linarith
      have hδ_le : δ ≤ Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ)) := by
        have hq3 : 2 * (q + 3) ≤ Real.log (n : ℝ) / 16 := by linarith
        have hmul := mul_le_mul_of_nonneg_right hq3 (by positivity : 0 ≤ Real.log (n : ℝ))
        have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
        have hsq : 2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ) ≤
            (Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ))) ^ 2 := by
          calc 2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ)
              ≤ (Real.log (n : ℝ) / 16 * Real.log (n : ℝ)) / (n : ℝ) := hdiv
            _ = (Real.log (n : ℝ)) ^ 2 / (16 * (n : ℝ)) := by ring
            _ = (Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ))) ^ 2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]
                ring
        calc δ = Real.sqrt (2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ)) := rfl
          _ ≤ Real.sqrt ((Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ))) ^ 2) :=
              Real.sqrt_le_sqrt hsq
          _ = Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ)) :=
              Real.sqrt_sq (by positivity)
      have h_prod : ((n : ℝ) * Δ + 3) * δ ≤ (1 / 8 : ℝ) * oneParamRate n := by
        have h_mul : ((n : ℝ) * Δ + 3) * δ ≤
            (5 * Real.log (n : ℝ)) * (Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ))) :=
          mul_le_mul hnΔ3 hδ_le hδ (by positivity)
        have h_rpow :
            (Real.log (n : ℝ)) ^ (5 / 2 : ℝ) =
              (Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ)) := by
          rw [show (5 / 2 : ℝ) = (2 : ℝ) + (1 / 2 : ℝ) from by norm_num,
            Real.rpow_add (by linarith), Real.rpow_two, ← Real.sqrt_eq_rpow]
        have h_10 : (5 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤
            (1 / 8 : ℝ) * ((Real.log (n : ℝ)) ^ 2 * Real.sqrt (Real.log (n : ℝ))) := by
          have h_ten_le : (5 / 4 : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by linarith
          have hmul := mul_le_mul_of_nonneg_left h_ten_le (sq_nonneg (Real.log (n : ℝ)))
          linarith
        have h_div : (5 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) ≤
            (1 / 8 : ℝ) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) := by
          rw [h_rpow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right h_10 (Real.sqrt_nonneg (n : ℝ))
        rw [hrate_eq]
        calc ((n : ℝ) * Δ + 3) * δ
            ≤ (5 * Real.log (n : ℝ)) * (Real.log (n : ℝ) / (4 * Real.sqrt (n : ℝ))) := h_mul
          _ = (5 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 / Real.sqrt (n : ℝ) := by ring
          _ ≤ (1 / 8 : ℝ) * ((Real.log (n : ℝ)) ^ (5 / 2 : ℝ) / Real.sqrt (n : ℝ)) := h_div
      exact hgrid.trans h_prod
    have htri : |skorohodTransport n W τ t ω - W t ω| ≤
        |skorohodTransport n W τ t ω -
            skorohodTransport n W τ (TauCeti.Probability.arrival E m ω) ω| +
          |W (TauCeti.Probability.arrival τ m ω) ω - W t ω| := by
      rw [← h_arr_eq]
      exact abs_sub_le _ _ _
    linarith
  have hne : ((fun t ↦ |skorohodTransport n W τ t ω - W t ω|) '' Set.Icc (0 : ℝ≥0) 1).Nonempty :=
    ⟨|skorohodTransport n W τ 0 ω - W 0 ω|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hsup : sSup ((fun t ↦ |skorohodTransport n W τ t ω - W t ω|) '' Set.Icc (0 : ℝ≥0) 1) ≤
      (9 / 64 : ℝ) * oneParamRate n := by
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hpt t ht
  have hr_pos : 0 < oneParamRate n := oneParamRate_pos (by omega)
  linarith

/-! ### 4. Main `(H3)` theorem -/

/-- **One-parameter rate `(H3)` for the Skorohod uniform transport process**: for every `q > 0`,
there exist `α_q > 0` and `n_q ≥ 3` depending only on `q` such that for all `n ≥ n_q` and every
independent Brownian motion `W` and i.i.d. `Exp(2 n^2)` holding-time sequence `τ`,
`P(sup_{t ∈ [0, 1]} |skorohodTransport n W τ t - W t| > α_q oneParamRate n) ≤ n^{-q}`. -/
theorem prob_sup_abs_skorohodTransport_sub_gt_le :
    ∀ q : ℝ, 0 < q →
      ∃ (α_q : ℝ) (n_q : ℕ), 0 < α_q ∧ 3 ≤ n_q ∧
        ∀ n ≥ n_q,
          ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
            {W : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → ℝ≥0},
            IsBrownianReal W P →
            (∀ t, Measurable (W t)) →
            (∀ ω, Continuous (W · ω)) →
            (∀ m, Measurable (τ m)) →
            iIndepFun τ P →
            (∀ m, HasLaw (fun ω ↦ (τ m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P) →
            IndepFun (fun ω t ↦ W t ω) (fun ω m ↦ τ m ω) P →
            P.real {ω | α_q * oneParamRate n <
              sSup ((fun t ↦ |skorohodTransport n W τ t ω - W t ω|) '' Set.Icc (0 : ℝ≥0) 1)} ≤
              (n : ℝ) ^ (-q) := by
  intro q hq
  let n_q : ℕ := max 7 (max ⌈Real.exp (max 1 (32 * (q + 4)))⌉₊
    (max ⌈(q + 4) / (2 * Real.log (4 / 3))⌉₊
      (max ⌈(q + 4) / (2 * Real.log (5 / 4))⌉₊ (4 * ⌈q + 4⌉₊ ^ 2 + 1))))
  refine ⟨1, n_q, one_pos, by omega, ?_⟩
  intro n hn_ge Ω _ P W τ hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep
  have hprob : IsProbabilityMeasure P := hτ_indep.isProbabilityMeasure
  have hn7 : 7 ≤ n := (le_max_left 7 _).trans hn_ge
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_tail := (le_max_right 7 _).trans hn_ge
  have h_exp_le : Real.exp (max 1 (32 * (q + 4))) ≤ (n : ℝ) :=
    Nat.ceil_le.mp ((le_max_left _ _).trans hn_tail)
  have h_max_log : max 1 (32 * (q + 4)) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.exp_pos _) h_exp_le
    rwa [Real.log_exp] at h1
  have hlog1 : 1 ≤ Real.log (n : ℝ) := (le_max_left _ _).trans h_max_log
  have hlog_q : 32 * (q + 4) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans h_max_log
  have hlog_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have h43 : q + 4 ≤ 2 * (n : ℝ) * Real.log (4 / 3) := by
    have hc : (q + 4) / (2 * Real.log (4 / 3)) ≤ (n : ℝ) :=
      Nat.ceil_le.mp ((le_max_left _ _).trans ((le_max_right _ _).trans hn_tail))
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (4 / 3))).mp hc
    linarith
  have hlog54_pos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have h54 : q + 4 ≤ 2 * (n : ℝ) * Real.log (5 / 4) := by
    have hc : (q + 4) / (2 * Real.log (5 / 4)) ≤ (n : ℝ) :=
      Nat.ceil_le.mp ((le_max_left _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hn_tail)))
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * Real.log (5 / 4))).mp hc
    linarith
  let E := skorohodDuration n W τ
  have hE_meas : ∀ m, Measurable (E m) := measurable_skorohodDuration n hW_meas hW_cont hτ_meas
  have hE_indep : iIndepFun E P :=
    iIndepFun_skorohodDuration hn0 hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep
  have hE_law : ∀ m, HasLaw (fun ω ↦ (E m ω : ℝ)) (expMeasure (2 * (n : ℝ) ^ 2)) P :=
    hasLaw_skorohodDuration hn0 hW hW_meas hW_cont hτ_meas hτ_indep hτ_law hWτ_indep
  let x₅ : ℝ := (q + 4) * Real.log (n : ℝ) / (2 * (n : ℝ) ^ 2)
  let δ : ℝ := Real.sqrt (2 * (q + 3) * Real.log (n : ℝ) / (n : ℝ))
  let B_w0 : Set Ω := {ω | W 0 ω ≠ 0}
  let B_arr : Set Ω :=
    {ω | ¬ Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop}
  let B₁ : Set Ω := {ω | (TauCeti.Probability.arrival E (4 * n ^ 2) ω : ℝ) ≤ 1}
  let B₂ : Set Ω := {ω | 4 < (TauCeti.Probability.arrival τ (4 * n ^ 2) ω : ℝ)}
  let B₃ : Set Ω := ⋃ m ∈ Finset.range (4 * n ^ 2 + 1),
    {ω | (n : ℝ) * Real.log (n : ℝ) <
      |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) - (m : ℝ)|}
  let B₄ : Set Ω := ⋃ m ∈ Finset.range (4 * n ^ 2 + 1),
    {ω | (n : ℝ) * Real.log (n : ℝ) <
      |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)|}
  let B₅ : Set Ω := ⋃ m ∈ Finset.range (4 * n ^ 2), {ω | x₅ < (E m ω : ℝ)}
  let B₆ : Set Ω := ⋃ j ∈ Finset.range (4 * n),
    {ω | δ < incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0))
      (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω}
  have hP_w0 : P.real B_w0 = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp hW.eval_zero_ae_eq_zero
  have hP_arr : P.real B_arr = 0 := by
    have hE_law' : ∀ m, HasLaw (fun ω ↦ (E m ω : ℝ))
        (expMeasure (((2 : ℝ≥0) * (n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ)) P := by
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_natCast] using
        hE_law
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (r := (2 : ℝ≥0) * (n : ℝ≥0) ^ 2) hE_indep hE_law')
  have hP_B1 : P.real B₁ ≤ (n : ℝ) ^ (-(q + 2)) :=
    (prob_arrival_le_one_of_expMeasure hn0 hE_meas hE_indep hE_law).trans
      (exp_div_four_pow_le_rpow hq hn7 hlog_n h43)
  have hP_B2 : P.real B₂ ≤ (n : ℝ) ^ (-(q + 2)) :=
    (prob_arrival_gt_four_of_expMeasure hn0 hτ_meas hτ_indep hτ_law).trans
      (two_div_exp_pow_le_rpow hq hn7 hlog_n h54)
  have hP_B3 : P.real B₃ ≤ 10 * (n : ℝ) ^ (-(q + 2)) :=
    prob_biUnion_arrival_sub_exp_gt_le hn7 hlog1 hlog_q hlog_n hE_meas hE_indep hE_law
  have hP_B4 : P.real B₄ ≤ 10 * (n : ℝ) ^ (-(q + 2)) :=
    prob_biUnion_arrival_sub_exp_gt_le hn7 hlog1 hlog_q hlog_n hτ_meas hτ_indep hτ_law
  have hP_B5 : P.real B₅ ≤ 4 * (n : ℝ) ^ (-(q + 2)) :=
    prob_biUnion_increment_gt_le hn7 hq hlog1 hE_law
  have hP_B6 : P.real B₆ ≤ 16 * (n : ℝ) ^ (-(q + 2)) :=
    prob_biUnion_brownian_grid_gt_le hn7 hq hlog1 hW hW_meas hW_cont
  let B := B_w0 ∪ B_arr ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆
  have hsub : {ω | 1 * oneParamRate n <
      sSup ((fun t ↦ |skorohodTransport n W τ t ω - W t ω|) '' Set.Icc (0 : ℝ≥0) 1)} ⊆ B := by
    intro ω hω
    by_contra hnot
    simp only [B, mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨⟨hw0', harr'⟩, hb1'⟩, hb2'⟩, hb3'⟩, hb4'⟩, hb5'⟩, hb6'⟩
    have hw0 : W 0 ω = 0 := not_ne_iff.mp hw0'
    have harr : Tendsto (fun k ↦ TauCeti.Probability.arrival E k ω) atTop atTop :=
      not_not.mp harr'
    have hb1 : 1 < (TauCeti.Probability.arrival E (4 * n ^ 2) ω : ℝ) := not_le.mp hb1'
    have hb2 : (TauCeti.Probability.arrival τ (4 * n ^ 2) ω : ℝ) ≤ 4 := not_lt.mp hb2'
    have hb3 : ∀ m ∈ Finset.range (4 * n ^ 2 + 1),
        |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival E m ω : ℝ) - (m : ℝ)| ≤
          (n : ℝ) * Real.log (n : ℝ) := fun m hm ↦ by
      by_contra hgt
      exact hb3' (mem_iUnion₂.mpr ⟨m, hm, not_le.mp hgt⟩)
    have hb4 : ∀ m ∈ Finset.range (4 * n ^ 2 + 1),
        |2 * (n : ℝ) ^ 2 * (TauCeti.Probability.arrival τ m ω : ℝ) - (m : ℝ)| ≤
          (n : ℝ) * Real.log (n : ℝ) := fun m hm ↦ by
      by_contra hgt
      exact hb4' (mem_iUnion₂.mpr ⟨m, hm, not_le.mp hgt⟩)
    have hb5 : ∀ m ∈ Finset.range (4 * n ^ 2), (E m ω : ℝ) ≤ x₅ := fun m hm ↦ by
      by_contra hgt
      exact hb5' (mem_iUnion₂.mpr ⟨m, hm, not_le.mp hgt⟩)
    have hb6 : ∀ j ∈ Finset.range (4 * n),
        incrementRunningMaxAbs W ((j : ℝ≥0) / (n : ℝ≥0)) (((j + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0)) ω ≤
          δ := fun j hj ↦ by
      by_contra hgt
      exact hb6' (mem_iUnion₂.mpr ⟨j, hj, not_le.mp hgt⟩)
    have hsup := pathwise_skorohodTransport_sub_le hn7 hq hlog1 hlog_q hlog_n W τ
      (hW_cont ω) hw0 harr hb1 hb2 hb3 hb4 hb5 hb6
    exact not_le.mpr (mem_ofPred_eq.mp hω) hsup
  have hP_union : P.real B ≤ 42 * (n : ℝ) ^ (-(q + 2)) := by
    have u1 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆
    have u2 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
    have u3 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr ∪ B₁ ∪ B₂ ∪ B₃) B₄
    have u4 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr ∪ B₁ ∪ B₂) B₃
    have u5 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr ∪ B₁) B₂
    have u6 := measureReal_union_le (μ := P) (B_w0 ∪ B_arr) B₁
    have u7 := measureReal_union_le (μ := P) B_w0 B_arr
    linarith
  have h42 : 42 * (n : ℝ) ^ (-(q + 2)) ≤ (n : ℝ) ^ (-q) := by
    have h_le_n2 : (42 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
      calc (42 : ℝ) ≤ (7 : ℝ) ^ 2 := by norm_num
        _ ≤ (n : ℝ) ^ 2 := by gcongr
    calc 42 * (n : ℝ) ^ (-(q + 2))
        ≤ (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-(q + 2)) := by
          rw [Real.rpow_two]
          exact mul_le_mul_of_nonneg_right h_le_n2 (by positivity)
      _ = (n : ℝ) ^ (-q) := by
          rw [← Real.rpow_add hn_pos]
          congr 1
          ring
  exact (measureReal_mono hsub).trans (hP_union.trans h42)

end Papers.arxiv_2610_23347
