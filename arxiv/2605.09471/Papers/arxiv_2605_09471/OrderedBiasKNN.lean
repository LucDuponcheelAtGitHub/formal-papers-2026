module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.OrderedBias

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Adaptive kNN Regression, Uncalibrated Radius Counterexample, and Gaussian Witness

Companion to `Papers.arxiv_2605_09471.OrderedBias` completing Section 4.1 of
`JMLR-sections/adaptable-config.tex`:

1. **Counterexample to uncalibrated `C₀ = 1`**:
   `rawConfidenceRadius_uncalibrated_counterexample` constructs an explicit `P ∈ transferClass`
   where `2 * rawConfidenceRadius` fails with probability `1 > δ = 1 / 2`.
2. **Adaptive kNN nonparametric regression (`adaptable-config.tex:139-166`)**:
   `knnOrderPerm`, `knnSortedVector`, `knnIntersectionEstimator`,
   `knnOrderPerm_uniformGrid_dist_le`, `knnOracleRate_le`,
   `knnIntersectionEstimator_highProb_le`, and `knnIntersectionEstimator_mse_le`.
3. **Non-vacuous multivariate Gaussian witness**: `orderedBias_gaussian_witness` verifies joint
   hypothesis satisfiability of `intersectionEstimator_highProb_le` and
   `intersectionEstimator_adaptationCost_le`.

## Main declarations

- `rawConfidenceRadius_uncalibrated_counterexample`
- `knnOrderPerm`, `knnSortedVector`,
  `knnIntersectionEstimator`,
  `measurable_knnIntersectionEstimator`,
  `prefixEstimator_knnSortedVector_eq`,
  `knnOrderPerm_uniformGrid_dist_le`, `knnOracleRate_le`,
  `knnIntersectionEstimator_highProb_le`,
  `knnIntersectionEstimator_mse_le`
- `orderedBias_gaussian_witness`

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Eq. (4.2) counterexample witness:
    `rawConfidenceRadius_uncalibrated_counterexample`.
  - Adaptive kNN remark (lines 139–166): `knnOrderPerm`, `knnSortedVector`,
    `knnIntersectionEstimator`, `knnOrderPerm_uniformGrid_dist_le`, `knnOracleRate_le`,
    `knnIntersectionEstimator_highProb_le`, `knnIntersectionEstimator_mse_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Counterexample to Uncalibrated `C₀ = 1` in Eq. (4.2) -/

section Counterexample

/-- **Counterexample to uncalibrated `C₀ = 1` in Eq. (4.2)**:
taking `d = 1`, `m = 1`, `n = ![1, 1]`, `τ = 1`, `Cτ = 10 ^ 6`, `δ = 1 / 2`, and `P` equal to
the product of the symmetric two-point distribution `±5` on coordinate `0` and `Measure.dirac 0`
on coordinate `1` yields `P ∈ transferClass 1 1 0 ![1, 1] 1 (10 ^ 6)` with `targetMean P = 0`,
yet `P.real {ω | 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 < ‖prefixEstimator ![1, 1] ω 0 -
targetMean P‖} = 1 > 1 / 2`, demonstrating that a `Cτ`-dependent calibration factor `C₀(Cτ)` is
required in Eq. (4.2). -/
theorem rawConfidenceRadius_uncalibrated_counterexample :
    ∃ P ∈ transferClass 1 1 (0 : Fin 1 → ℝ) ![1, 1] 1 (10 ^ 6),
      targetMean P = 0 ∧
      P.real {ω | 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 <
          ‖prefixEstimator ![1, 1] ω 0 - targetMean P‖} = 1 ∧
      (1 / 2 : ℝ) < P.real {ω | 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 <
          ‖prefixEstimator ![1, 1] ω 0 - targetMean P‖} := by
  let v : EuclideanSpace ℝ (Fin 1) := (5 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac v + (1 / 2 : ℝ≥0∞) • Measure.dirac (-v)
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := ![μ₀, Measure.dirac 0]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  have hμ₁_prob : IsProbabilityMeasure (μ 1) := by dsimp [μ]; infer_instance
  have hμ_prob : ∀ k : Fin 2, IsProbabilityMeasure (μ k) :=
    Fin.forall_fin_two.mpr ⟨hμ₀_prob, hμ₁_prob⟩
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) := Measure.pi μ
  have _ : IsProbabilityMeasure P := inferInstance
  have hv_norm : ‖v‖ = 5 := by simp [v, norm_smul, PiLp.norm_single]
  have hv_neg_norm : ‖-v‖ = 5 := by rw [norm_neg, hv_norm]
  have hdirac_int : ∀ x : EuclideanSpace ℝ (Fin 1),
      Integrable (fun z ↦ z) ((1 / 2 : ℝ≥0∞) • Measure.dirac x) := fun x ↦
    (integrable_dirac (f := id) (by simp)).smul_measure (by norm_num)
  have hP_mean : ∀ k : Fin 2, ∫ ω, ω k ∂P = 0 := fun k ↦ by
    have hmp := measurePreserving_eval μ k
    have heq : ∫ ω, ω k ∂P = ∫ x : EuclideanSpace ℝ (Fin 1), x ∂(P.map (Function.eval k)) :=
      (integral_map (μ := P) (φ := Function.eval k) (f := id)
        (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id).symm
    rw [heq, hmp.map_eq]
    fin_cases k
    · change ∫ x : EuclideanSpace ℝ (Fin 1), x ∂μ₀ = 0
      dsimp only [μ₀]
      rw [integral_add_measure (hdirac_int v) (hdirac_int (-v)), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      simp [ENNReal.toReal_inv]
    · simp [μ]
  have hexp_bound : (1 / 2 : ℝ) ≤ (10 ^ 6 : ℝ) * Real.exp (-(25 / 2 : ℝ)) := by
    have hexp13 : Real.exp 13 ≤ 3 ^ 13 := calc Real.exp 13 = Real.exp ((13 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 13 := Real.exp_nat_mul 1 13
      _ ≤ 3 ^ 13 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 13
    have hexp_pos : Real.exp (25 / 2 : ℝ) ≤ 2 * 10 ^ 6 :=
      (Real.exp_le_exp.mpr (by norm_num)).trans (hexp13.trans (by norm_num))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
  have hP_mem : P ∈ transferClass 1 1 (0 : Fin 1 → ℝ) ![1, 1] 1 (10 ^ 6) := by
    refine ⟨inferInstance, zero_lt_one, by positivity, fun k ↦ by fin_cases k <;> simp,
      iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id, 0,
      const_mem_biasBall (fun _ ↦ le_rfl) 0, fun k ↦ hP_mean k, fun k a ha t ht ↦ ?_⟩
    have hm_sub : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | t < ⟪a, x⟫_ℝ} :=
      measurableSet_lt measurable_const (by fun_prop)
    have hpre : {ω : Fin 2 → EuclideanSpace ℝ (Fin 1) | t < ⟪a, ω k - (0 : Fin 2 → _) k⟫_ℝ} =
        Function.eval k ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | t < ⟪a, x⟫_ℝ} := by ext ω; simp
    rw [hpre, (measurePreserving_eval μ k).measureReal_preimage hm_sub.nullMeasurableSet]
    fin_cases k
    · dsimp only [μ, Matrix.cons_val_zero]
      by_cases ht5 : 5 ≤ t
      · have hnot_v : v ∉ {x | t < ⟪a, x⟫_ℝ} := fun hmem ↦ by
          have := ((le_abs_self _).trans (abs_real_inner_le_norm a v)).trans_eq
            (by rw [ha, hv_norm, one_mul])
          linarith [Set.mem_ofPred_eq.mp hmem]
        have hnot_nv : -v ∉ {x | t < ⟪a, x⟫_ℝ} := fun hmem ↦ by
          have := ((le_abs_self _).trans (abs_real_inner_le_norm a (-v))).trans_eq
            (by rw [ha, hv_neg_norm, one_mul])
          linarith [Set.mem_ofPred_eq.mp hmem]
        have hzero : (μ ((fun i ↦ i) ⟨0, by decide⟩)).real {x | t < ⟪a, x⟫_ℝ} = 0 := by
          simp [Measure.real, μ, μ₀, Measure.dirac_apply' _ hm_sub, hnot_v, hnot_nv]
        rw [hzero]; positivity
      · push Not at ht5
        have hle_half : μ₀ {x | t < ⟪a, x⟫_ℝ} ≤ (1 / 2 : ℝ≥0∞) := by
          simp only [μ₀, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm_sub]
          by_cases hv_mem : v ∈ {x | t < ⟪a, x⟫_ℝ}
          · have hnv_not : -v ∉ {x | t < ⟪a, x⟫_ℝ} := by
              simp only [Set.mem_ofPred_eq, inner_neg_right, not_lt] at hv_mem ⊢; linarith
            simp [hv_mem, hnv_not]
          · by_cases hnv_mem : -v ∈ {x | t < ⟪a, x⟫_ℝ} <;> simp [hv_mem, hnv_mem]
        have hreal_half : μ₀.real {x | t < ⟪a, x⟫_ℝ} ≤ 1 / 2 :=
          (ENNReal.toReal_mono (by simp) hle_half).trans (by norm_num)
        refine hreal_half.trans (hexp_bound.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr ?_) (by positivity)))
        have ht2 : t ^ 2 ≤ 25 := by nlinarith
        dsimp [Matrix.cons_val_zero]; norm_num; linarith
    · have hnot0 : (0 : EuclideanSpace ℝ (Fin 1)) ∉ {x | t < ⟪a, x⟫_ℝ} := by simp [ht.not_gt]
      have hzero : (μ ((fun i ↦ i) ⟨1, by decide⟩)).real {x | t < ⟪a, x⟫_ℝ} = 0 := by
        simp [Measure.real, μ, Measure.dirac_apply' _ hm_sub, hnot0]
      rw [hzero]; positivity
  have htarget : targetMean P = 0 := by rw [targetMean_def, hP_mean 0]
  have hrad_lt : 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 < 5 := by
    have he27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4_lt : (4 : ℝ) < Real.exp 2 := calc (4 : ℝ) < (2.7 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he27.le 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog4 : Real.log 4 < 2 := (Real.log_lt_log (by norm_num) h4_lt).trans_eq (Real.log_exp 2)
    have hsqrt_lt : Real.sqrt (Real.log 4) < 3 / 2 :=
      (Real.sqrt_lt_sqrt (Real.log_nonneg (by norm_num)) (by linarith)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hIic0 : Finset.Iic (0 : Fin 2) = {0} := by ext k; simp
    rw [rawConfidenceRadius_def, hIic0, Finset.sum_singleton]; norm_num; linarith
  have hev_prob : P.real {ω | 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 <
      ‖prefixEstimator ![1, 1] ω 0 - targetMean P‖} = 1 := by
    have hsub : {ω : Fin 2 → EuclideanSpace ℝ (Fin 1) | ‖ω 0‖ = 5} ⊆
        {ω | 2 * rawConfidenceRadius 1 1 ![1, 1] 1 (1 / 2) 0 <
          ‖prefixEstimator ![1, 1] ω 0 - targetMean P‖} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [prefixEstimator_zero (by simp), htarget, sub_zero, hω]; exact hrad_lt
    have hm5 : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ = 5} :=
      continuous_norm.measurable (MeasurableSet.singleton 5)
    have h5_one : P.real {ω : Fin 2 → EuclideanSpace ℝ (Fin 1) | ‖ω 0‖ = 5} = 1 := by
      change P.real (Function.eval 0 ⁻¹' {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ = 5}) = 1
      rw [(measurePreserving_eval μ 0).measureReal_preimage hm5.nullMeasurableSet]
      have hset_one : μ₀ {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ = 5} = 1 := by
        simp only [μ₀, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hm5,
          Set.indicator_of_mem, Set.mem_ofPred_eq, hv_norm, hv_neg_norm, Pi.one_apply, mul_one,
          one_div]
        exact ENNReal.inv_two_add_inv_two
      simp [Measure.real, μ, hset_one]
    have hge := measureReal_mono hsub (measure_ne_top P _)
    rw [h5_one] at hge; exact le_antisymm measureReal_le_one hge
  exact ⟨P, hP_mem, htarget, hev_prob, by linarith⟩

end Counterexample

/-! ### 2. Adaptive kNN Regressor for Nonparametric Regression -/

section AdaptiveKNN

/-- Permutation sorting `Fin m` design points by increasing distance `|X i - x₀|`. -/
@[expose] def knnOrderPerm (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i ↦ |X i - x₀|)

lemma knnOrderPerm_def (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) :
    knnOrderPerm m x₀ X = Tuple.sort (fun i ↦ |X i - x₀|) := rfl

/-- Distances `|X (knnOrderPerm m x₀ X i) - x₀|` are monotone in `i : Fin m`. -/
theorem monotone_dist_knnOrderPerm (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) :
    Monotone (fun i ↦ |X (knnOrderPerm m x₀ X i) - x₀|) :=
  Tuple.monotone_sort (fun i ↦ |X i - x₀|)

/-- Rearranged 1-D Euclidean response vector `(Y_{(1)}, ..., Y_{(m)})` indexed by
`Fin ((m - 1) + 1)` (defined as `0` when `m = 0`). -/
@[expose] def knnSortedVector (m : ℕ) (x₀ : ℝ) (X Y : Fin m → ℝ) :
    Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin 1) :=
  if hm : 1 ≤ m then
    fun i ↦ Y (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) i)) •
      EuclideanSpace.single 0 (1 : ℝ)
  else
    fun _ ↦ 0

lemma knnSortedVector_def (m : ℕ) (x₀ : ℝ) (X Y : Fin m → ℝ) :
    knnSortedVector m x₀ X Y =
      if hm : 1 ≤ m then
        fun i ↦ Y (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) i)) •
          EuclideanSpace.single 0 (1 : ℝ)
      else
        fun _ ↦ 0 := rfl

/-- Measurability of `Y ↦ knnSortedVector m x₀ X Y`. -/
@[fun_prop]
theorem measurable_knnSortedVector (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) :
    Measurable (knnSortedVector m x₀ X) := by
  by_cases hm : 1 ≤ m
  · have hfn : knnSortedVector m x₀ X = fun Y i ↦
        Y (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) i)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
      ext Y i j; simp [knnSortedVector_def, hm]
    rw [hfn]
    exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).smul_const _
  · have hfn : knnSortedVector m x₀ X = fun _ _ ↦ 0 := by
      ext Y i j; simp [knnSortedVector_def, hm]
    rw [hfn]; exact measurable_const

/-- Data-driven adaptive kNN regressor (`adaptable-config.tex:139-166`) obtained by running
`intersectionEstimator` on `knnSortedVector m x₀ X Y` with `d = 1`, `n = 1`, `τ = 1`, `Cτ = 1`. -/
@[expose]
def knnIntersectionEstimator (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) (δ : ℝ) (Y : Fin m → ℝ) : ℝ :=
  (intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ (knnSortedVector m x₀ X Y)) 0

lemma knnIntersectionEstimator_def (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) (δ : ℝ) (Y : Fin m → ℝ) :
    knnIntersectionEstimator m x₀ X δ Y =
      (intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ (knnSortedVector m x₀ X Y)) 0 := rfl

/-- Measurability of `Y ↦ knnIntersectionEstimator m x₀ X δ Y`. -/
@[fun_prop]
theorem measurable_knnIntersectionEstimator (m : ℕ) (x₀ : ℝ) (X : Fin m → ℝ) (δ : ℝ) :
    Measurable (knnIntersectionEstimator m x₀ X δ) :=
  (EuclideanSpace.proj 0).continuous.measurable.comp
    ((measurable_intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ).comp
      (measurable_knnSortedVector m x₀ X))

/-- Each prefix estimator on `knnSortedVector m x₀ X Y` equals the `(r + 1)`-nearest-neighbor
average (and agrees with the `n₀ = 0, \widetilde{θ}_0 = 0` transfer prefix estimator at `r.succ`).
-/
theorem prefixEstimator_knnSortedVector_eq {m : ℕ} (hm : 1 ≤ m) (x₀ : ℝ) (X Y : Fin m → ℝ)
    (r : Fin ((m - 1) + 1)) :
    (prefixEstimator (fun _ ↦ 1) (knnSortedVector m x₀ X Y) r) 0 =
      ((r.1 + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.Iic r,
        Y (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) k))) ∧
    prefixEstimator (fun _ ↦ 1) (knnSortedVector m x₀ X Y) r =
      prefixEstimator (Fin.cases 0 (fun _ : Fin ((m - 1) + 1) ↦ 1))
        (Fin.cases 0 (knnSortedVector m x₀ X Y)) r.succ := by
  have hN : ∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ) = (r.1 + 1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one, Fin.card_Iic, Nat.cast_add,
      Nat.cast_one]
  constructor
  · have hvec : knnSortedVector m x₀ X Y = fun i ↦
        Y (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) i)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext i j; simp [knnSortedVector_def, hm]
    rw [prefixEstimator_def, hvec, hN]
    simp only [PiLp.smul_apply, smul_eq_mul, Nat.cast_one, one_smul]
    congr 1
    rw [← Finset.sum_smul, PiLp.smul_apply, smul_eq_mul, PiLp.single_eq_same, mul_one]
  · simp only [prefixEstimator_def]
    have hIic_succ : Finset.Iic r.succ = insert 0 ((Finset.Iic r).image Fin.succ) := by
      ext k; cases k using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.succ_le_succ_iff, Finset.mem_Iic]
    have h0_not : (0 : Fin (((m - 1) + 1) + 1)) ∉ (Finset.Iic r).image Fin.succ := by simp
    rw [hIic_succ, Finset.sum_insert h0_not, Finset.sum_insert h0_not,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h),
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    simp

/-- For the uniform fixed design `X i = (i.1 + 1 : ℝ) / m` on `[0, 1]` and any `x₀ ∈ [0, 1]`,
the `(k + 1)`-th nearest neighbor lies within distance `(k.1 + 1 : ℝ) / m` of `x₀`. -/
theorem knnOrderPerm_uniformGrid_dist_le {m : ℕ} (hm : 1 ≤ m) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (k : Fin m) :
    |((knnOrderPerm m x₀ (fun i : Fin m ↦ (i.1 + 1 : ℝ) / m) k).1 + 1 : ℝ) / m - x₀| ≤
      (k.1 + 1 : ℝ) / m := by
  let X : Fin m → ℝ := fun i ↦ (i.1 + 1 : ℝ) / m
  let σ := knnOrderPerm m x₀ X; let d_vec : Fin m → ℝ := fun i ↦ |X i - x₀|
  let a : ℕ := min (m - (k.1 + 1)) (Nat.floor (m * x₀))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_le_m : k.1 + 1 ≤ m := k.2
  have ha_add : ∀ i : Fin (k.1 + 1), a + i.1 < m := fun i ↦ by
    have := min_le_left (m - (k.1 + 1)) (Nat.floor (m * x₀)); have := i.2; omega
  have hmem_ball : ∀ i : Fin (k.1 + 1), d_vec ⟨a + i.1, ha_add i⟩ ≤ (k.1 + 1 : ℝ) / m :=
    fun i ↦ by
      dsimp only [d_vec, X]; rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
      constructor
      · have hlower : m * x₀ - ((a + i.1 : ℕ) + 1 : ℝ) ≤ (k.1 + 1 : ℝ) := by
          rcases le_or_gt (m - (k.1 + 1)) (Nat.floor (m * x₀)) with hmin | hmin
          · have h1 : (a : ℝ) = m - (k.1 + 1 : ℝ) := by
              rw [show a = m - (k.1 + 1) from min_eq_left hmin, Nat.cast_sub hk_le_m,
                Nat.cast_add, Nat.cast_one]
            have hx1 : m * x₀ ≤ m := mul_le_of_le_one_right hm_pos.le hx₀.2
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.1]
          · have ha_eq : a = Nat.floor (m * x₀) := min_eq_right hmin.le
            have hlt : m * x₀ < (a : ℝ) + 1 := by rw [ha_eq]; exact Nat.lt_floor_add_one _
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.1, Nat.cast_nonneg (α := ℝ) k.1]
        have hdiv := div_le_div_of_nonneg_right hlower hm_pos.le
        rw [sub_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
        push_cast at hdiv ⊢; linarith
      · have ha_le : (a : ℝ) ≤ m * x₀ :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hm_pos.le hx₀.1))
        have hi_le : (i.1 : ℝ) + 1 ≤ (k.1 + 1 : ℝ) := by exact_mod_cast i.2
        have hupper : ((a + i.1 : ℕ) + 1 : ℝ) ≤ (k.1 + 1 : ℝ) + m * x₀ := by push_cast; linarith
        have hdiv : ((a + i.1 : ℕ) + 1 : ℝ) / m ≤ ((k.1 + 1 : ℝ) + m * x₀) / m :=
          div_le_div_of_nonneg_right hupper hm_pos.le
        have hright : ((k.1 + 1 : ℝ) + m * x₀) / m = (k.1 + 1 : ℝ) / m + x₀ := by
          field_simp [hm_pos.ne']
        rw [hright] at hdiv
        push_cast at hdiv ⊢; exact hdiv
  let S : Finset (Fin m) :=
    Finset.univ.image (fun i : Fin (k.1 + 1) ↦ σ.symm ⟨a + i.1, ha_add i⟩)
  have hS_inj : Function.Injective (fun i : Fin (k.1 + 1) ↦ σ.symm ⟨a + i.1, ha_add i⟩) :=
    fun i₁ i₂ h ↦ Fin.ext (by
      have := congrArg Fin.val (σ.symm.injective h); dsimp at this; omega)
  have hS_sub : S ⊆ Finset.univ.filter (fun u : Fin m ↦ d_vec (σ u) ≤ (k.1 + 1 : ℝ) / m) := by
    intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    simp only [Finset.mem_filter, Finset.mem_univ, Equiv.apply_symm_apply, true_and]
    exact hmem_ball i
  have hcard_le : k.1 < (Finset.univ.filter (fun u : Fin m ↦
      d_vec (σ u) ≤ (k.1 + 1 : ℝ) / m)).card :=
    lt_of_lt_of_le (by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_self _) (Finset.card_le_card hS_sub)
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_dist_knnOrderPerm m x₀ X)).mp hcard_le

/-- Optimal bias-variance trade-off rate `O(m ^ (-2 * α / (2 * α + 1)))` for the ordered
uniform-grid kNN problem (`adaptable-config.tex:157-164`). -/
theorem knnOracleRate_le {m : ℕ} (hm : 1 ≤ m) {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (_hL : 0 < L) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) :
    (Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
      (fun r ↦ max
        ((L * |((knnOrderPerm m x₀ (fun i : Fin m ↦ (i.1 + 1 : ℝ) / m)
          (Fin.cast (Nat.sub_add_cancel hm) r)).1 + 1 : ℝ) / m - x₀| ^ α) ^ 2)
        ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ)))) ≤
      (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  let p : ℝ := 2 * α / (2 * α + 1)
  have hp_pos : 0 < p := by dsimp only [p]; positivity
  have hp_le1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one (by positivity)]; linarith
  let kReal : ℝ := (m : ℝ) ^ p
  have hkReal_ge1 : 1 ≤ kReal := Real.one_le_rpow hm1 hp_pos.le
  have hkReal_le_m : kReal ≤ m :=
    (Real.rpow_le_rpow_of_exponent_le hm1 hp_le1).trans_eq (Real.rpow_one _)
  let k : ℕ := Nat.ceil kReal
  have hk_ge1 : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hk_le_m : k ≤ m := Nat.ceil_le.mpr hkReal_le_m
  let r : Fin ((m - 1) + 1) := Fin.cast (Nat.sub_add_cancel hm).symm ⟨k - 1, by omega⟩
  refine (Finset.inf'_le _ (Finset.mem_univ r)).trans ?_
  have hr_val : (r.1 + 1 : ℝ) = k := by dsimp only [r]; simp only [Fin.val_cast]; norm_cast; omega
  have hsum_r : ∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ) = k := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_one, mul_one, Fin.card_Iic, Nat.cast_add,
      Nat.cast_one, hr_val]
  have hvar_le : (1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ)) ≤
      (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by
    rw [hsum_r, one_mul, one_pow, one_div]
    exact (inv_anti₀ (by positivity) (Nat.le_ceil kReal)).trans_eq
      (by rw [← Real.rpow_neg hm_pos.le p, neg_div])
  have hcast_r : Fin.cast (Nat.sub_add_cancel hm) r = ⟨k - 1, by omega⟩ := by ext; simp [r]
  have hdist' : |((knnOrderPerm m x₀ (fun i : Fin m ↦ (i.1 + 1 : ℝ) / m)
      (Fin.cast (Nat.sub_add_cancel hm) r)).1 + 1 : ℝ) / m - x₀| ≤ (k : ℝ) / m := by
    rw [hcast_r]
    simpa only [show ((k - 1 : ℕ) : ℝ) + 1 = k by norm_cast; omega] using
      knnOrderPerm_uniformGrid_dist_le hm hx₀ ⟨k - 1, by omega⟩
  have hrpow_le : (|((knnOrderPerm m x₀ (fun i : Fin m ↦ (i.1 + 1 : ℝ) / m)
      (Fin.cast (Nat.sub_add_cancel hm) r)).1 + 1 : ℝ) / m - x₀| ^ α) ^ 2 ≤
      ((k : ℝ) / m) ^ (2 * α) := by
    rw [← Real.rpow_natCast (_ ^ α) 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm α 2]
    exact Real.rpow_le_rpow (abs_nonneg _) hdist' (by positivity)
  have hk_le_2real : (k : ℝ) ≤ 2 * kReal := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ kReal)]
  have hkm_le : (k : ℝ) / m ≤ 2 * (m : ℝ) ^ (p - 1) := by
    calc (k : ℝ) / m ≤ (2 * kReal) / m := div_le_div_of_nonneg_right hk_le_2real hm_pos.le
      _ = 2 * ((m : ℝ) ^ p * (m : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; dsimp only [kReal]; ring
      _ = 2 * (m : ℝ) ^ (p - 1) := by rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
  have hpow2α : ((k : ℝ) / m) ^ (2 * α) ≤ 4 * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hkm_le (by positivity : 0 ≤ 2 * α)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hm_pos.le,
      show (p - 1) * (2 * α) = -(2 * α) / (2 * α + 1) by
        dsimp only [p]; field_simp [(by positivity : (0 : ℝ) < 2 * α + 1).ne']; ring] at h1
    have h2_le4 : (2 : ℝ) ^ (2 * α) ≤ (4 : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show 2 * α ≤ (2 : ℝ) by linarith)).trans_eq (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_right h2_le4 (by positivity))
  have hbias_le : (L * |((knnOrderPerm m x₀ (fun i : Fin m ↦ (i.1 + 1 : ℝ) / m)
      (Fin.cast (Nat.sub_add_cancel hm) r)).1 + 1 : ℝ) / m - x₀| ^ α) ^ 2 ≤
      4 * L ^ 2 * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by
    calc (L * _) ^ 2 = L ^ 2 * (_ ^ α) ^ 2 := by ring
      _ ≤ L ^ 2 * (4 * (m : ℝ) ^ (-(2 * α) / (2 * α + 1))) :=
          mul_le_mul_of_nonneg_left (hrpow_le.trans hpow2α) (sq_nonneg L)
      _ = _ := by ring
  have hm_nn : 0 ≤ (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by positivity
  exact max_le (hbias_le.trans (by nlinarith)) (hvar_le.trans (by nlinarith [sq_nonneg L]))

private lemma knn_aemeasurable {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : ℝ → ℝ} (x₀ : ℝ) {ε : Fin m → Ω → ℝ}
    (hε_mgf : ∀ i, HasSubgaussianMGF (ε i) 1 P) :
    let X : Fin m → ℝ := fun i ↦ (i.1 + 1 : ℝ) / m
    let Y : Ω → Fin m → ℝ := fun ω i ↦ f (X i) + ε i ω
    AEMeasurable (fun ω ↦ knnSortedVector m x₀ X (Y ω)) P := by
  intro X Y
  rw [aemeasurable_pi_iff]; intro k
  have hcomp : (fun ω ↦ knnSortedVector m x₀ X (Y ω) k) =
      fun ω ↦ (f (X (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) k))) +
          ε (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) k)) ω) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext ω j; simp [knnSortedVector_def, hm, Y]
  rw [hcomp]
  exact ((AEMeasurable.const_add (hε_mgf _).aemeasurable _).smul_const _)

private lemma knn_pushforward_setup {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hL : 0 < L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {ε : Fin m → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_mgf : ∀ i, HasSubgaussianMGF (ε i) 1 P)
    (hhold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| ^ α) :
    let X : Fin m → ℝ := fun i ↦ (i.1 + 1 : ℝ) / m
    let Y : Ω → Fin m → ℝ := fun ω i ↦ f (X i) + ε i ω
    let Q := P.map (fun ω ↦ knnSortedVector m x₀ X (Y ω))
    let b : Fin ((m - 1) + 1) → ℝ := fun r ↦
      L * |X (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) r)) - x₀| ^ α
    IsProbabilityMeasure Q ∧
    iIndepFun (fun k (z : Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin 1)) ↦ z k) Q ∧
    (∀ k, Integrable (fun z ↦ z k) Q) ∧
    (∀ k, Integrable (fun z ↦ ‖z k - ∫ z', z' k ∂Q‖ ^ 4) Q) ∧
    (∀ k, ∫ z, ‖z k - ∫ z', z' k ∂Q‖ ^ 4 ∂Q ≤
      32 * (1 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) ^ 2) ∧
    (∀ (k : Fin ((m - 1) + 1)) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun z ↦ ⟪a, z k - ∫ z', z' k ∂Q⟫_ℝ) 1
        (1 / Real.sqrt ((1 : ℕ) : ℝ)) Q) ∧
    0 ≤ b 0 ∧ Monotone b ∧
    (∀ k, ‖(∫ z', z' k ∂Q) - EuclideanSpace.single 0 (f x₀)‖ ≤ b k) := by
  intro X Y Q b
  let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  let σ := knnOrderPerm m x₀ X
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let g : Fin ((m - 1) + 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun k y ↦
    (f (X (σ (e k))) + y) • e₀
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ (measurable_const.add measurable_id).smul_const e₀
  have hX_mem : ∀ i : Fin m, X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by positivity, (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast i.2)⟩
  have hε_tail : ∀ i : Fin m, HasCenteredSubgaussianTail (ε i) 1 1 P := fun i ↦ by
    have h := (hε_mgf i).hasCenteredSubgaussianTail zero_lt_one
    simpa only [NNReal.coe_one, Real.sqrt_one] using h
  have hZ_eq : (fun ω ↦ knnSortedVector m x₀ X (Y ω)) = fun ω k ↦ g k (ε (σ (e k)) ω) := by
    ext ω k j; simp [knnSortedVector_def, hm, g, e, σ, Y, e₀]
  have hindep_Z := (hε_indep.precomp (σ.injective.comp e.injective)).comp g hg_meas
  have hZ_meas : ∀ k, AEMeasurable (fun ω ↦ g k (ε (σ (e k)) ω)) P := fun k ↦
    (hg_meas k).comp_aemeasurable (hε_mgf (σ (e k))).aemeasurable
  have hQ_pi : Q = Measure.pi fun k ↦ P.map (fun ω ↦ g k (ε (σ (e k)) ω)) := by
    dsimp only [Q]; rw [hZ_eq]; exact hindep_Z.map_fun_eq_pi_map hZ_meas
  have hmarg_prob : ∀ k, IsProbabilityMeasure (P.map (fun ω ↦ g k (ε (σ (e k)) ω))) := fun k ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hZ_meas k) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure Q := by rw [hQ_pi]; exact inferInstance
  have hQ_indep : iIndepFun (fun k (z : Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin 1)) ↦ z k) Q := by
    rw [hQ_pi]; exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hZ_int : ∀ k, Integrable (fun ω ↦ g k (ε (σ (e k)) ω)) P := fun k ↦
    ((integrable_const _).add (hε_mgf (σ (e k))).integrable).smul_const e₀
  have hQ_int : ∀ k, Integrable (fun z ↦ z k) Q := fun k ↦ by
    have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x) (Q.map (Function.eval k)) := by
      rw [hQ_pi, (measurePreserving_eval _ k).map_eq]
      exact (MeasureTheory.integrable_map_measure
        (continuous_id (X := EuclideanSpace ℝ (Fin 1))).aestronglyMeasurable
        (hZ_meas k)).mpr (hZ_int k)
    exact (h1.comp_aemeasurable (measurable_pi_apply k).aemeasurable).congr (by rfl)
  have hQ_mean : ∀ k, ∫ z, z k ∂Q = f (X (σ (e k))) • e₀ := fun k ↦ by
    have hmp := measurePreserving_eval (fun k ↦ P.map (fun ω ↦ g k (ε (σ (e k)) ω))) k
    have heq : ∫ z, z k ∂Q = ∫ x : EuclideanSpace ℝ (Fin 1), x ∂(Q.map (Function.eval k)) :=
      (integral_map (μ := Q) (φ := Function.eval k) (f := id)
        (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id).symm
    have heq2 : ∫ x : EuclideanSpace ℝ (Fin 1), x ∂P.map (fun ω ↦ g k (ε (σ (e k)) ω)) =
        ∫ ω, g k (ε (σ (e k)) ω) ∂P :=
      integral_map (μ := P) (φ := fun ω ↦ g k (ε (σ (e k)) ω)) (f := id)
        (hZ_meas k) aestronglyMeasurable_id
    rw [heq, hQ_pi, hmp.map_eq, heq2]
    change ∫ ω, (f (X (σ (e k))) + ε (σ (e k)) ω) • e₀ ∂P = _
    rw [integral_smul_const, integral_add (integrable_const _) (hε_mgf (σ (e k))).integrable,
      integral_const, probReal_univ, one_smul, (hε_tail (σ (e k))).integral_eq_zero, add_zero]
  have hQ_dir : ∀ k (u : EuclideanSpace ℝ (Fin 1)), ‖u‖ = 1 →
      (∫ z, ⟪u, z k - ∫ z', z' k ∂Q⟫_ℝ ∂Q = 0) ∧
        ∀ t > 0, Q.real {z | t < ⟪u, z k - ∫ z', z' k ∂Q⟫_ℝ} ≤
          (1 : ℝ) * Real.exp (-t ^ 2 / (2 * 1 ^ 2)) := by
    intro k u hu; constructor
    · have hcomm :=
        (innerSL ℝ u).integral_comp_comm ((hQ_int k).sub (integrable_const (∫ z', z' k ∂Q)))
      have hm0 : ∫ z, (z k - ∫ z', z' k ∂Q) ∂Q = 0 := by
        rw [integral_sub (hQ_int k) (integrable_const _), integral_const, probReal_univ, one_smul,
          sub_self]
      simpa [hm0] using hcomm
    · intro t ht
      have hm_sub : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) |
          t < ⟪u, x - f (X (σ (e k))) • e₀⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
      have hpre : {z : Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin 1) |
            t < ⟪u, z k - ∫ z', z' k ∂Q⟫_ℝ} =
          Function.eval k ⁻¹' {x | t < ⟪u, x - f (X (σ (e k))) • e₀⟫_ℝ} := by
        ext z; simp [hQ_mean k]
      rw [hpre, hQ_pi, (measurePreserving_eval _ k).measureReal_preimage hm_sub.nullMeasurableSet,
        Measure.real_def, Measure.map_apply_of_aemeasurable (hZ_meas k) hm_sub]
      have hpre_P : (fun ω ↦ g k (ε (σ (e k)) ω)) ⁻¹' {x | t < ⟪u, x - f (X (σ (e k))) • e₀⟫_ℝ} =
          {ω | t < u 0 * ε (σ (e k)) ω} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, g, ← sub_smul,
          add_sub_cancel_left, real_inner_smul_right, e₀, EuclideanSpace.inner_single_right,
          conj_trivial]; rw [one_mul, mul_comm]
      rw [hpre_P, ← Measure.real_def]
      have hu0_sq : |u 0| = 1 := by
        have hn := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_one] at hn
        have := congrArg Real.sqrt (show (u 0) ^ 2 = 1 ^ 2 by
          simpa [Real.norm_eq_abs, sq_abs] using hn.symm)
        simpa [Real.sqrt_sq_eq_abs] using this
      rcases eq_or_eq_neg_of_abs_eq hu0_sq with hu1 | hum1
      · simp only [hu1, one_mul]
        exact ((hε_tail (σ (e k))).measureReal_gt_le ht).trans_eq (by ring)
      · simp only [hum1, neg_mul, one_mul]
        exact ((hε_tail (σ (e k))).measureReal_neg_gt_le ht).trans_eq (by ring)
  have hQ_tail : ∀ (k : Fin ((m - 1) + 1)) (a : EuclideanSpace ℝ (Fin 1)), ‖a‖ = 1 →
      HasCenteredSubgaussianTail (fun z ↦ ⟪a, z k - ∫ z', z' k ∂Q⟫_ℝ) 1
        (1 / Real.sqrt ((1 : ℕ) : ℝ)) Q := fun k a ha ↦ by
    rw [Nat.cast_one, Real.sqrt_one, div_one]
    exact hasCenteredSubgaussianTail_inner_of_directional_tail
      ((continuous_apply k |>.sub continuous_const).aestronglyMeasurable) zero_lt_one zero_lt_one
      (hQ_dir k) ha
  have hQ_int4 : ∀ k, Integrable (fun z ↦ ‖z k - ∫ z', z' k ∂Q‖ ^ 4) Q := fun k ↦
    integrable_norm_pow_four_of_directional_tail
      ((continuous_apply k |>.sub continuous_const).aestronglyMeasurable)
      zero_lt_one zero_lt_one (hQ_dir k)
  have hQ_mom4 : ∀ k, ∫ z, ‖z k - ∫ z', z' k ∂Q‖ ^ 4 ∂Q ≤
      32 * (1 : ℝ) * ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℝ) ^ 2 / ((1 : ℕ) : ℝ)) ^ 2 := fun k ↦ by
    simpa only [Nat.cast_one, one_pow, div_one, mul_one] using
      integral_norm_pow_four_le_of_directional_tail
        ((continuous_apply k |>.sub continuous_const).aestronglyMeasurable)
        zero_lt_one zero_lt_one (hQ_dir k)
  refine ⟨inferInstance, hQ_indep, hQ_int, hQ_int4, hQ_mom4, hQ_tail, by dsimp [b]; positivity,
    fun r₁ r₂ hr ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (monotone_dist_knnOrderPerm m x₀ X (by simpa [e] using hr)) hα0.le) hL.le, fun k ↦ ?_⟩
  rw [hQ_mean k, show EuclideanSpace.single (0 : Fin 1) (f x₀) = f x₀ • e₀ by
      ext j; simp [e₀, PiLp.single_apply], ← sub_smul, norm_smul, Real.norm_eq_abs,
    show ‖e₀‖ = 1 by simp [e₀, PiLp.norm_single], mul_one]
  exact hhold (X (σ (e k))) (hX_mem _) x₀ hx₀

/-- **High-probability adaptive kNN rate bound (`adaptable-config.tex:139-166`)**:
for `2 ≤ m`, `0 < δ < 1`, `α ∈ (0, 1]`, `L > 0`, `x₀ ∈ [0, 1]`, uniform fixed design
`X i = (i + 1) / m`, `α`-Hölder function `f : [0, 1] → ℝ`, and independent zero-mean sub-Gaussian
noise `ε i` with variance proxy `1`, the squared pointwise error exceeds
`518412 * (4 * L ^ 2 + 1) * m ^ (-2 * α / (2 * α + 1)) * log (m / δ)` with probability at most
`ENNReal.ofReal δ`. -/
theorem knnIntersectionEstimator_highProb_le {m : ℕ} (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {α L δ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < L)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {ε : Fin m → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_mgf : ∀ i, HasSubgaussianMGF (ε i) 1 P)
    (hhold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| ^ α) :
    let X : Fin m → ℝ := fun i ↦ (i.1 + 1 : ℝ) / m
    let Y : Ω → Fin m → ℝ := fun ω i ↦ f (X i) + ε i ω
    P {ω | 518412 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) *
          Real.log ((m : ℝ) / δ) <
        (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2} ≤ ENNReal.ofReal δ := by
  intro X Y; have hm1 : 1 ≤ m := by omega
  obtain ⟨hQ_prob, hQ_indep, hQ_int, _, _, hQ_tail, hb0, hb_mono, hbias⟩ :=
    knn_pushforward_setup hm1 hα0 hL hx₀ hε_indep hε_mgf hhold
  let b : Fin ((m - 1) + 1) → ℝ := fun r ↦
    L * |X (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm1) r)) - x₀| ^ α
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
  have hQ_core := intersectionEstimator_highProb_le_core (d := 1) (m := m - 1) le_rfl
    (n := fun _ ↦ 1) (fun _ ↦ le_rfl) zero_lt_one zero_lt_one hδ0 hδ1
    (by
      rw [hm_cast, le_div_iff₀ hδ0]
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith)
    hQ_indep hQ_int (by simpa using hQ_tail) (EuclideanSpace.single 0 (f x₀)) hb0 hb_mono hbias
  have hrate := knnOracleRate_le hm1 hα0 hα1 hL hx₀
  let S : Set (Fin ((m - 1) + 1) → EuclideanSpace ℝ (Fin 1)) :=
    {z | 518412 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log ((m : ℝ) / δ) <
      ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z -
        EuclideanSpace.single 0 (f x₀)‖ ^ 2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    ((continuous_norm.pow 2).measurable.comp
      ((measurable_intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ).sub measurable_const))
  have hpre : {ω | 518412 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) *
        Real.log ((m : ℝ) / δ) < (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2} =
      (fun ω ↦ knnSortedVector m x₀ X (Y ω)) ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, knnIntersectionEstimator_def]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  have hS_sub : S ⊆ {z | 172804 * (1 + 2 * (1 : ℝ)) *
      ((Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
        (fun r ↦ max (b r ^ 2) ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ))))) *
      Real.log (((m - 1 : ℕ) + 1 : ℝ) / δ) <
      ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z -
        EuclideanSpace.single 0 (f x₀)‖ ^ 2} := fun z hz ↦ by
    have hm1_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hle : 172804 * (1 + 2 * (1 : ℝ)) *
        ((Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (b r ^ 2) ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ))))) *
        Real.log (((m - 1 : ℕ) + 1 : ℝ) / δ) ≤
        518412 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log ((m : ℝ) / δ) := by
      rw [show (172804 * (1 + 2 * (1 : ℝ)) : ℝ) = 518412 by norm_num, hm_cast]
      have hpos : (0 : ℝ) ≤ 518412 := by norm_num
      have hrate' : (Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
          (fun r ↦ max (b r ^ 2) ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ)))) ≤
          (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := hrate
      calc 518412 *
            ((Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
              (fun r ↦ max (b r ^ 2) ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ))))) *
            Real.log ((m : ℝ) / δ)
          ≤ 518412 * ((4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1))) *
              Real.log ((m : ℝ) / δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate' hpos) hlog_nn
        _ = 518412 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) *
              Real.log ((m : ℝ) / δ) := by ring
    exact hle.trans_lt (Set.mem_ofPred_eq.mp hz)
  rw [hpre, ← Measure.map_apply_of_aemeasurable (knn_aemeasurable hm1 x₀ hε_mgf) hS_meas]
  exact (measure_mono hS_sub).trans (by simpa only [Nat.cast_one] using hQ_core)

/-- **Expectation adaptive kNN MSE bound (`adaptable-config.tex:139-166`)**:
for `1 ≤ m` and `δ = 1 / (2 * (m + 1) ^ 8)` (independent of `α`, `L`, and `f`), the data-driven
estimator `knnIntersectionEstimator m x₀ X δ` satisfies
`∫ ω, (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2 ∂P ≤
21000000 * (L ^ 2 + 1) * m ^ (-2 * α / (2 * α + 1)) * log (m + 1)`. -/
theorem knnIntersectionEstimator_mse_le {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} {α L : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 < L)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    {ε : Fin m → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_mgf : ∀ i, HasSubgaussianMGF (ε i) 1 P)
    (hhold : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| ^ α) :
    let X : Fin m → ℝ := fun i ↦ (i.1 + 1 : ℝ) / m
    let Y : Ω → Fin m → ℝ := fun ω i ↦ f (X i) + ε i ω
    let δ : ℝ := 1 / (2 * (m + 1 : ℝ) ^ 8)
    ∫ ω, (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2 ∂P ≤
      21000000 * (L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) := by
  intro X Y δ
  obtain ⟨hQ_prob, hQ_indep, hQ_int, hQ_int4, hQ_mom4, hQ_tail, hb0, hb_mono, hbias⟩ :=
    knn_pushforward_setup hm hα0 hL hx₀ hε_indep hε_mgf hhold
  let Q := P.map (fun ω ↦ knnSortedVector m x₀ X (Y ω))
  let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (f x₀)
  let b : Fin ((m - 1) + 1) → ℝ := fun r ↦
    L * |X (knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) r)) - x₀| ^ α
  have hX_mem : ∀ i : Fin m, X i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦
    ⟨by positivity, (div_le_one (by exact_mod_cast hm)).mpr (by exact_mod_cast i.2)⟩
  have hbiasL : ∀ k, ‖(∫ z', z' k ∂Q) - θ₀‖ ≤ L := fun k ↦ (hbias k).trans (by
    dsimp only [b]
    let idx := knnOrderPerm m x₀ X (Fin.cast (Nat.sub_add_cancel hm) k)
    have hdist_le1 : |X idx - x₀| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(hX_mem idx).1, hx₀.2], by linarith [(hX_mem idx).2, hx₀.1]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow (abs_nonneg _) hdist_le1 hα0.le).trans_eq (Real.one_rpow α)) hL.le)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_add1_ge2 : (2 : ℝ) ≤ m + 1 := by linarith
  have h256 : (256 : ℝ) ≤ (m + 1 : ℝ) ^ 8 :=
    (by norm_num : (256 : ℝ) = 2 ^ 8).symm ▸ pow_le_pow_left₀ (by norm_num) hm_add1_ge2 8
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; rw [div_lt_one (by positivity)]; linarith
  have hm_cast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  have hlog2 : 2 ≤ (((m - 1 : ℕ) + 1 : ℝ) / δ) := by
    rw [hm_cast, le_div_iff₀ hδ0]; dsimp only [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨hint2_Q, hint4_Q, hmom4_Q⟩ := by
    simpa only [hm_cast, Nat.cast_one, one_pow, div_one, mul_one] using
      intersectionEstimator_moment_bound_core (d := 1) (m := m - 1) (n := fun _ ↦ 1)
        (fun _ ↦ le_rfl) (τ := 1) (Cτ := 1) (δ := δ) hQ_int hQ_int4 (by simpa using hQ_mom4)
        zero_lt_one θ₀ hL.le hbiasL
  have hint_map : ∫ ω, (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2 ∂P =
      ∫ z, ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 2 ∂Q := by
    have heq : (fun ω ↦ (knnIntersectionEstimator m x₀ X δ (Y ω) - f x₀) ^ 2) =
        (fun z ↦ ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 2) ∘
          (fun ω ↦ knnSortedVector m x₀ X (Y ω)) := by
      ext ω; simp only [Function.comp_apply, knnIntersectionEstimator_def, θ₀]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact (MeasureTheory.integral_map (knn_aemeasurable hm x₀ hε_mgf)
      hint2_Q.aestronglyMeasurable).symm
  rw [hint_map]
  have hQ_hp := intersectionEstimator_highProb_le_core (d := 1) (m := m - 1) le_rfl
    (n := fun _ ↦ 1) (fun _ ↦ le_rfl) zero_lt_one zero_lt_one hδ0 hδ1 hlog2
    hQ_indep hQ_int (by simpa using hQ_tail) θ₀ hb0 hb_mono hbias
  let Rmin := (Finset.univ : Finset (Fin ((m - 1) + 1))).inf' Finset.univ_nonempty
    (fun r ↦ max (b r ^ 2) ((1 : ℝ) * 1 ^ 2 / (∑ _j ∈ Finset.Iic r, ((1 : ℕ) : ℝ))))
  let K : ℝ := 172804 * 3 * Rmin * Real.log ((m : ℝ) / δ)
  have hK_nn : 0 ≤ K := by
    have hR_nn : 0 ≤ Rmin := (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun _ _ ↦
      le_max_of_le_left (sq_nonneg _)
    have hm_le_div : (1 : ℝ) ≤ (m : ℝ) / δ := (one_le_div hδ0).mpr (by linarith)
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / δ) := Real.log_nonneg hm_le_div
    dsimp only [K]; positivity
  have hsplit := split_good_bad_sq_integral
    (g := fun z ↦ ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖)
    (continuous_norm.measurable.comp
      ((measurable_intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ).sub measurable_const))
    hint2_Q hint4_Q hK_nn
  have hE_prob : Q.real {z | K < ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 2} ≤
      δ := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top Q _) hδ0.le).mp
    (by simpa only [K, Rmin, hm_cast, Nat.cast_one, show (1 + 2 * (1 : ℝ)) = 3 by norm_num]
      using hQ_hp)
  have hlog_le : Real.log ((m : ℝ) / δ) ≤ 10 * Real.log (m + 1 : ℝ) := by
    have hdiv : (m : ℝ) / δ ≤ (m + 1 : ℝ) ^ 10 := by
      have h1 : (m : ℝ) / δ = 2 * (m : ℝ) * (m + 1 : ℝ) ^ 8 := by
        dsimp only [δ]; rw [div_div_eq_mul_div, div_one]; ring
      rw [h1]; calc 2 * (m : ℝ) * (m + 1 : ℝ) ^ 8 ≤ (m + 1 : ℝ) * (m + 1 : ℝ) * (m + 1 : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) hm_pos.le
            (by linarith)) (by positivity)
        _ = (m + 1 : ℝ) ^ 10 := by ring
    exact (Real.log_le_log (by positivity) hdiv).trans_eq (by rw [Real.log_pow]; norm_num)
  have hlog_m1 := log_div_ge_half_of_two_le hm_add1_ge2
  have h4_le : ∫ z, ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 4 ∂Q ≤
      (m + 1 : ℝ) ^ 6 * (16 + 3 * L ^ 2) ^ 2 := by
    have hm56 := (pow_le_pow_left₀ hm_pos.le (by linarith : (m : ℝ) ≤ m + 1) 5).trans
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ m + 1) (by norm_num : 5 ≤ 6))
    exact hmom4_Q.trans
      (mul_le_mul hm56 (by nlinarith [sq_nonneg L]) (by positivity) (by positivity))
  have hsqrt_4 :
      Real.sqrt (∫ z, ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 4 ∂Q) ≤
      (m + 1 : ℝ) ^ 3 * (16 + 3 * L ^ 2) := (Real.sqrt_le_sqrt h4_le).trans_eq (by
    rw [Real.sqrt_mul (by positivity), show (m + 1 : ℝ) ^ 6 = ((m + 1 : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)])
  have hsqrt_δ : Real.sqrt δ ≤ 1 / (m + 1 : ℝ) ^ 4 := by
    have h1 : δ ≤ (1 / (m + 1 : ℝ) ^ 4) ^ 2 := by
      dsimp only [δ]; rw [div_pow, one_pow, show ((m + 1 : ℝ) ^ 4) ^ 2 = (m + 1 : ℝ) ^ 8 by ring]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by linarith [show (0 : ℝ) ≤ (m + 1 : ℝ) ^ 8 by positivity])
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hm_inv : (m + 1 : ℝ)⁻¹ ≤ (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by
    have hp_le1 : 2 * α / (2 * α + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hrpow_le := ((Real.rpow_le_rpow_of_exponent_le hm1 hp_le1).trans_eq
      (Real.rpow_one _)).trans (by linarith : (m : ℝ) ≤ m + 1)
    calc (m + 1 : ℝ)⁻¹ ≤ ((m : ℝ) ^ (2 * α / (2 * α + 1)))⁻¹ := inv_anti₀ (by positivity) hrpow_le
      _ = (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) := by rw [← Real.rpow_neg hm_pos.le, neg_div]
  have hcs_le : Real.sqrt (Q.real {z |
        K < ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 2}) *
      Real.sqrt (∫ z, ‖intersectionEstimator 1 (m - 1) (fun _ ↦ 1) 1 1 δ z - θ₀‖ ^ 4 ∂Q) ≤
      (32 + 6 * L ^ 2) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) := by
    calc Real.sqrt (Q.real _) * Real.sqrt _
        ≤ (1 / (m + 1 : ℝ) ^ 4) * ((m + 1 : ℝ) ^ 3 * (16 + 3 * L ^ 2)) :=
          mul_le_mul ((Real.sqrt_le_sqrt hE_prob).trans hsqrt_δ) hsqrt_4 (Real.sqrt_nonneg _)
            (by positivity)
      _ = (m + 1 : ℝ)⁻¹ * (16 + 3 * L ^ 2) := by
          field_simp [(by positivity : (0 : ℝ) < m + 1).ne']
      _ ≤ (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * (16 + 3 * L ^ 2) :=
          mul_le_mul_of_nonneg_right hm_inv (by positivity)
      _ ≤ ((m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * (16 + 3 * L ^ 2)) * (2 * Real.log (m + 1 : ℝ)) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
      _ = (32 + 6 * L ^ 2) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) := by ring
  have hK_le : K ≤ 5184120 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) *
      Real.log (m + 1 : ℝ) := by
    have hrate := knnOracleRate_le hm hα0 hα1 hL hx₀
    have hlog_nn : 0 ≤ Real.log ((m : ℝ) / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by rw [← hm_cast]; linarith))
    dsimp only [K]
    calc 172804 * 3 * Rmin * Real.log ((m : ℝ) / δ)
        ≤ 172804 * 3 * ((4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1))) *
            (10 * Real.log (m + 1 : ℝ)) := by gcongr
      _ = 5184120 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) *
            Real.log (m + 1 : ℝ) := by ring
  have hmr_nn : 0 ≤ (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) :=
    mul_nonneg (by positivity) (by linarith)
  have htot :
      5184120 * (4 * L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) +
      (32 + 6 * L ^ 2) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) ≤
      21000000 * (L ^ 2 + 1) * (m : ℝ) ^ (-(2 * α) / (2 * α + 1)) * Real.log (m + 1 : ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg L) hmr_nn]
  exact hsplit.trans ((add_le_add hK_le hcs_le).trans htot)

end AdaptiveKNN

/-! ### 3. Non-Vacuity Multivariate Gaussian Witness -/

section Witness

/-- **Intended-domain non-vacuity witness**: for `d = 2`, `m = 2`, `n = ![4, 4, 4]`, `τ = 1`,
`Cτ = 1`, ordered bias `h = ![1 / 4, 1 / 2] ∈ orderedBiasClass 2`, and the independent isotropic
multivariate Gaussian product `P` centered at `θ = ![0, (1/4) e₀, (1/2) e₀]`, all hypotheses of
`intersectionEstimator_highProb_le` and `intersectionEstimator_adaptationCost_le` are jointly
satisfied (`d * τ^2 / n 0 = 1 / 2 ≤ 1`, `P ∈ transferClass 2 2 h n 1 1`), yielding both the
high-probability oracle rate bound and the logarithmic adaptation cost bound. -/
theorem orderedBias_gaussian_witness :
    let h : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let n : Fin 3 → ℕ := ![4, 4, 4]
    let θ : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![0, (1 / 4 : ℝ) • EuclideanSpace.single 0 1, (1 / 2 : ℝ) • EuclideanSpace.single 0 1]
    let P := Measure.pi fun k : Fin 3 ↦ multivariateGaussian (θ k)
      (((1 : ℝ) ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    let N_total : ℝ := ∑ k : Fin 3, (n k : ℝ)
    let δ : ℝ := (2 : ℝ) * 1 ^ 2 / N_total
    h ∈ orderedBiasClass 2 ∧
    P ∈ transferClass 2 2 h n 1 1 ∧
    ((2 : ℝ) * (1 : ℝ) ^ 2 / (n 0 : ℝ) ≤ 1) ∧
    P {ω | 172804 * (1 + 2 * (1 : ℝ)) * oracleRate 2 2 h n 1 * Real.log ((2 + 1 : ℝ) / (1 / 2)) <
        ‖intersectionEstimator 2 2 n 1 1 (1 / 2) ω - targetMean P‖ ^ 2} ≤
      ENNReal.ofReal (1 / 2) ∧
    adaptationCost 2 2 (orderedBiasClass 2) n 1 1 (intersectionEstimator 2 2 n 1 1 δ) ≤
      ENNReal.ofReal (1400000 * (1 + 2 * (1 : ℝ)) *
        Real.log ((2 + 1 : ℝ) * N_total / ((2 : ℝ) * 1 ^ 2))) := by
  intro h n θ P N_total δ
  have hh : h ∈ orderedBiasClass 2 := by
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [h], fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all [h]
    norm_num
  have hθ : θ ∈ biasBall 2 2 h := fun k ↦ by
    fin_cases k <;> simp [θ, h, norm_smul, PiLp.norm_single]
  have hn : ∀ k : Fin 3, 1 ≤ n k := fun k ↦ by fin_cases k <;> decide
  have hP : P ∈ transferClass 2 2 h n 1 1 :=
    multivariateGaussian_pi_mem_transferClass hθ zero_lt_one (by norm_num) hn
  have hqual : (2 : ℝ) * (1 : ℝ) ^ 2 / (n 0 : ℝ) ≤ 1 := by norm_num [n]
  exact ⟨hh, hP, hqual,
    intersectionEstimator_highProb_le (by norm_num) (by norm_num) hh (by norm_num) (by norm_num) hP,
    intersectionEstimator_adaptationCost_le (by norm_num) (by norm_num) hn zero_lt_one
      zero_lt_one hqual⟩

end Witness

end Papers.arxiv_2605_09471

end
