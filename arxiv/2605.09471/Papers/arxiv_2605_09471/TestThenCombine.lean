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

public import Papers.arxiv_2605_09471.Setup
public import Papers.arxiv_2605_09471.OracleRate
public import Papers.arxiv_2605_09471.TestThenCombineDefs

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Elimination-Based Adaptive Transfer (Test-Then-Combine)

Formalizes the test-then-combine estimator and adaptation bounds in Section 4.3 of
`JMLR-sections/adaptable-config.tex`, building on the tradeoff
objective, configuration sets `configSetH`, `separatedTransferClass`, and directional-to-norm
concentration lemma in `Papers/arxiv_2605_09471/TestThenCombineDefs.lean`:

1. **Test-then-combine estimator**:
   `testThenCombineThreshold`, `testThenCombineSet`, `testThenCombineEstimator`, and
   `measurable_testThenCombineEstimator`.
2. **Note witnesses, repaired adaptation bounds, and
   Gaussian non-vacuity**: `testThenCombine_unscaled_threshold_counterexample`,
   `testThenCombine_missing_log_kappa_counterexample`, `testThenCombineCalibScale`,
   `testThenCombineCalibSep`, `testThenCombineCalibMSEConst`, `testThenCombine_recovery_prob_ge`,
   `testThenCombine_mse_le`, and `testThenCombine_gaussian_witness`.

## Source correspondence

- `JMLR-sections/adaptable-config.tex`:
  - Eq. (4.8): `testThenCombineThreshold`, `testThenCombineSet`,
    `testThenCombineEstimator`, `measurable_testThenCombineEstimator`.
  - Theorem 23:
    `testThenCombine_unscaled_threshold_counterexample`,
    `testThenCombine_missing_log_kappa_counterexample`, `testThenCombineCalibScale`,
    `testThenCombineCalibSep`, `testThenCombineCalibMSEConst`,
    `testThenCombine_recovery_prob_ge`, `testThenCombine_mse_le`.

## Formalization notes

See `Papers/arxiv_2605_09471/TestThenCombineDefs.lean` for notes on
Lemma 20 and `\mathcal{P}'`. In Eq. (4.8) and
Theorem 23 (`adaptable-config.tex:635,640-650`), the source omits
(a) the threshold multiplier `c₁(Cτ) ≥ 9` (`testThenCombine_unscaled_threshold_counterexample` at
`thr_scale = 1`, `d = 100`, `n = ![2, 2]`, `τ = 1 / 10`, satisfying `d * τ^2 / n₀ = 1 / 2 ≤ 1`) and
(b) the `√(log (n₀ ∨ n_k))` factor in the separation constant `κ`
(`testThenCombine_missing_log_kappa_counterexample` at `κ = 3 * √α` with `25 ≤ N`, satisfying
`h ∈ [0, 1]^1` and `d * τ^2 / n₀ ≤ 1`). In Theorem 23, `testThenCombine_mse_le` also carries the
standing target-noise assumption `d * τ^2 / n₀ ≤ 1` from `setup_v3.tex:69` explicitly as `hqual`
so that `log(m * N_total / (d * τ^2))` is well-calibrated for the lower bound on `α`. The repaired
theorems `testThenCombine_recovery_prob_ge` and `testThenCombine_mse_le` supply explicit calibrated
`testThenCombineCalibScale` and `testThenCombineCalibSep` and prove both results under standard
Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2605_09471

/-! ### 1. Test-Then-Combine Estimator and Measurability -/

section Estimator

/-- Pairwise testing threshold
`thr_scale * τ * √(d * α * log(n₀ ∨ n_k) / (n₀ ∧ n_k))`. -/
def testThenCombineThreshold (thr_scale : ℝ) (d n₀ n_k : ℕ) (τ α : ℝ) : ℝ :=
  thr_scale * τ * Real.sqrt ((d : ℝ) * α * Real.log (max (n₀ : ℝ) (n_k : ℝ)) /
    (min (n₀ : ℝ) (n_k : ℝ)))

/-- Definitional expansion of `testThenCombineThreshold`. -/
lemma testThenCombineThreshold_def (thr_scale : ℝ) (d n₀ n_k : ℕ) (τ : ℝ) :
    testThenCombineThreshold thr_scale d n₀ n_k τ = fun α ↦
      thr_scale * τ * Real.sqrt ((d : ℝ) * α * Real.log (max (n₀ : ℝ) (n_k : ℝ)) /
        (min (n₀ : ℝ) (n_k : ℝ))) := by rfl

/-- Pointwise evaluation of `testThenCombineThreshold`. -/
@[simp, grind =]
theorem testThenCombineThreshold_apply (thr_scale : ℝ) (d n₀ n_k : ℕ) (τ α : ℝ) :
    testThenCombineThreshold thr_scale d n₀ n_k τ α =
      thr_scale * τ * Real.sqrt ((d : ℝ) * α * Real.log (max (n₀ : ℝ) (n_k : ℝ)) /
        (min (n₀ : ℝ) (n_k : ℝ))) := by rfl

/-- Data-driven surviving domain set `\widehat S` (Eq. (4.8),
`adaptable-config.tex:635`). -/
def testThenCombineSet (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : Finset (Fin (m + 1)) :=
  insert 0 ((Finset.univ.filter fun k : Fin m ↦
    ‖ω k.succ - ω 0‖ ≤ testThenCombineThreshold thr_scale d (n 0) (n k.succ) τ α).image Fin.succ)

/-- Definitional expansion of `testThenCombineSet`. -/
lemma testThenCombineSet_def (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ) :
    testThenCombineSet thr_scale d m n τ α = fun ω ↦
      insert 0 ((Finset.univ.filter fun k : Fin m ↦
        ‖ω k.succ - ω 0‖ ≤ testThenCombineThreshold thr_scale d (n 0) (n k.succ) τ α).image
          Fin.succ) := by rfl

/-- Pointwise evaluation of `testThenCombineSet`. -/
@[simp, grind =]
theorem testThenCombineSet_apply (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    testThenCombineSet thr_scale d m n τ α ω =
      insert 0 ((Finset.univ.filter fun k : Fin m ↦
        ‖ω k.succ - ω 0‖ ≤ testThenCombineThreshold thr_scale d (n 0) (n k.succ) τ α).image
          Fin.succ) := by rfl

/-- Zero always belongs to `testThenCombineSet`, so it belongs to `sourceSubsets m`. -/
theorem testThenCombineSet_mem_sourceSubsets (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ)
    (τ α : ℝ) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    testThenCombineSet thr_scale d m n τ α ω ∈ sourceSubsets m := by
  rw [mem_sourceSubsets_iff, testThenCombineSet_apply]; exact Finset.mem_insert_self 0 _

/-- Membership characterization for `k.succ ∈ testThenCombineSet`. -/
theorem succ_mem_testThenCombineSet_iff (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ)
    (τ α : ℝ) (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    k.succ ∈ testThenCombineSet thr_scale d m n τ α ω ↔
      ‖ω k.succ - ω 0‖ ≤ testThenCombineThreshold thr_scale d (n 0) (n k.succ) τ α := by
  rw [testThenCombineSet_apply, Finset.mem_insert, Finset.mem_image]
  refine ⟨?_, fun hle ↦ Or.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩, rfl⟩⟩
  rintro (h0 | ⟨j, hj, hjk⟩)
  · exact absurd h0 (Fin.succ_ne_zero k)
  · obtain rfl := Fin.succ_injective _ hjk; exact (Finset.mem_filter.mp hj).2

/-- Elimination-based test-then-combine estimator `\widehat \theta_0`
(Eq. (4.8), `adaptable-config.tex:635`). -/
def testThenCombineEstimator (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  oracleSubsetWeightedEstimator n (testThenCombineSet thr_scale d m n τ α ω) ω

/-- Definitional expansion of `testThenCombineEstimator`. -/
lemma testThenCombineEstimator_def (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ) :
    testThenCombineEstimator thr_scale d m n τ α = fun ω ↦
      oracleSubsetWeightedEstimator n (testThenCombineSet thr_scale d m n τ α ω) ω := by rfl

/-- Pointwise evaluation of `testThenCombineEstimator`. -/
@[simp, grind =]
theorem testThenCombineEstimator_apply (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ) (τ α : ℝ)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    testThenCombineEstimator thr_scale d m n τ α ω =
      oracleSubsetWeightedEstimator n (testThenCombineSet thr_scale d m n τ α ω) ω := by rfl

private lemma measurableSet_testThenCombineSet_eq (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ)
    (τ α : ℝ) (J : Finset (Fin (m + 1))) :
    MeasurableSet {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
      testThenCombineSet thr_scale d m n τ α ω = J} := by
  let E : Fin m → Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) := fun k ↦
    {ω | ‖ω k.succ - ω 0‖ ≤ testThenCombineThreshold thr_scale d (n 0) (n k.succ) τ α}
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_Iic.preimage
    (continuous_norm.measurable.comp ((measurable_pi_apply k.succ).sub (measurable_pi_apply 0)))
  by_cases h0J : (0 : Fin (m + 1)) ∈ J
  · rw [show {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        testThenCombineSet thr_scale d m n τ α ω = J} =
        ⋂ k : Fin m, (if k.succ ∈ J then E k else (E k)ᶜ) by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Fin.forall_fin_succ,
        succ_mem_testThenCombineSet_iff]
      refine ⟨fun ⟨_, hω⟩ k ↦ ?_, fun hall ↦ ⟨by simp [h0J], fun k ↦ ?_⟩⟩
      · by_cases hkJ : k.succ ∈ J <;>
          [simpa [E, hkJ] using (hω k).mpr hkJ; simpa [E, hkJ] using mt (hω k).mp hkJ]
      · have hk := hall k; by_cases hkJ : k.succ ∈ J <;> simp only [E, hkJ, ↓reduceIte,
          Set.mem_compl_iff, Set.mem_ofPred_eq] at hk <;>
          [exact iff_of_true hk hkJ; exact iff_of_false hk hkJ]]
    exact MeasurableSet.iInter fun k ↦ by split_ifs <;> [exact hE_meas k; exact (hE_meas k).compl]
  · have hemp : {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        testThenCombineSet thr_scale d m n τ α ω = J} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω (hω : testThenCombineSet _ _ _ _ _ _ ω = J) ↦
        h0J (hω ▸ (mem_sourceSubsets_iff m _).mp
          (testThenCombineSet_mem_sourceSubsets _ _ _ _ _ _ ω))
    rw [hemp]; exact MeasurableSet.empty

/-- Measurability of `testThenCombineEstimator` via finite decomposition over `sourceSubsets m`.
-/
@[fun_prop]
theorem measurable_testThenCombineEstimator (thr_scale : ℝ) (d m : ℕ) (n : Fin (m + 1) → ℕ)
    (τ α : ℝ) :
    Measurable (testThenCombineEstimator thr_scale d m n τ α) := by
  intro s hs
  rw [show testThenCombineEstimator thr_scale d m n τ α ⁻¹' s = ⋃ J ∈ sourceSubsets m,
      {ω | testThenCombineSet thr_scale d m n τ α ω = J} ∩
        (oracleSubsetWeightedEstimator n J) ⁻¹' s by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      exists_prop, testThenCombineEstimator_apply]
    exact ⟨fun hω ↦ ⟨_, testThenCombineSet_mem_sourceSubsets _ _ _ _ _ _ _, rfl, hω⟩,
      fun ⟨_, _, rfl, hω⟩ ↦ hω⟩]
  exact Finset.measurableSet_biUnion (sourceSubsets m) fun J _ ↦
    (measurableSet_testThenCombineSet_eq thr_scale d m n τ α J).inter
      ((measurable_oracleSubsetWeightedEstimator n J) hs)

end Estimator

/-! ### 2. Discrepancy Witnesses, Repaired Adaptation Theorem, and Non-Vacuity -/

section AdaptationTheorem

private lemma integral_eval_pi_multivariateGaussian {d m : ℕ}
    (θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (S : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (k : Fin (m + 1)) :
    ∫ ω, ω k ∂(Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)) = θ k := by
  have h := (integral_map (μ := Measure.pi fun j ↦ multivariateGaussian (θ j) (S j))
    (φ := Function.eval k) (f := id) (measurable_pi_apply k).aemeasurable
    aestronglyMeasurable_id).symm
  change ∫ x, id (Function.eval k x) ∂(Measure.pi fun j ↦ multivariateGaussian (θ j) (S j)) = _
  rw [h, (measurePreserving_eval (fun j ↦ multivariateGaussian (θ j) (S j)) k).map_eq]
  exact integral_id_multivariateGaussian

private lemma pi_multivariateGaussian_mem_separatedTransferClass {d m : ℕ}
    {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ κ : ℝ}
    (hτ : 0 < τ) (hCτ : 1 / 2 ≤ Cτ) (hκ : 0 < κ) (hn : ∀ k, 1 ≤ n k)
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hin : ∀ k : Fin m, k.succ ∈ S → ‖θ k.succ - θ 0‖ ≤ h k)
    (hout : ∀ k : Fin m, k.succ ∉ S →
      κ * τ * max (Real.sqrt ((d : ℝ) / (n 0 : ℝ)))
        (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) < ‖θ k.succ - θ 0‖) :
    Measure.pi (fun k ↦ multivariateGaussian (θ k) ((τ ^ 2 / (n k : ℝ)) • 1)) ∈
      separatedTransferClass d m S h n τ Cτ κ := by
  have hball : θ ∈ biasBall d m (fun k ↦ if k.succ ∈ S then h k else ‖θ k.succ - θ 0‖) :=
    (mem_biasBall_iff _ _ _ _).mpr fun k ↦ by split_ifs with hk; exacts [hin k hk, le_rfl]
  obtain ⟨hprob, hτ', hCτ', hn', hindep, θ', _, hmean, htail⟩ :=
    (mem_transferClass_iff _ _ _ _ _ _ _).mp
      (multivariateGaussian_pi_mem_transferClass hball hτ hCτ hn)
  have hθ_eq : θ' = θ :=
    funext fun j ↦ (hmean j).symm.trans (integral_eval_pi_multivariateGaussian θ _ j)
  rw [hθ_eq] at hmean htail
  rw [mem_separatedTransferClass_iff]
  exact ⟨hprob, hτ', hCτ', hκ, hn', hindep, θ, hin, hout, hmean, htail⟩

private lemma separatedTransferClass_diff_inner_tail {d m : ℕ}
    {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ κ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ)
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ_mean : ∀ j, ∫ ω, ω j ∂P = θ j)
    (k : Fin m) {a : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ = 1) {s : ℝ} (hs : 0 < s) :
    P.real {ω | s < ⟪a, (ω k.succ - ω 0) - (θ k.succ - θ 0)⟫_ℝ} ≤
      2 * Cτ * Real.exp (-min (n 0 : ℝ) (n k.succ : ℝ) * s ^ 2 / (8 * τ ^ 2)) := by
  obtain ⟨_, hτ, hCτ, _, _, _, θ', _, _, hθ'mean, htail⟩ :=
    (mem_separatedTransferClass_iff _ _ _ _ _ _ _ _ _).mp hP
  have hθ_eq : θ' = θ := funext fun j ↦ (hθ'mean j).symm.trans (hθ_mean j)
  rw [← hθ_eq]
  have hsub : {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        s < ⟪a, (ω k.succ - ω 0) - (θ' k.succ - θ' 0)⟫_ℝ} ⊆
      {ω | s / 2 < ⟪a, ω k.succ - θ' k.succ⟫_ℝ} ∪ {ω | s / 2 < ⟪-a, ω 0 - θ' 0⟫_ℝ} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    rw [show (ω k.succ - ω 0) - (θ' k.succ - θ' 0) = (ω k.succ - θ' k.succ) - (ω 0 - θ' 0) by
      abel, inner_sub_right, sub_eq_add_neg, ← inner_neg_left] at hω
    by_contra hnot; simp only [not_or, not_lt] at hnot; linarith
  have hexp : ∀ j : Fin (m + 1), min (n 0 : ℝ) (n k.succ : ℝ) ≤ (n j : ℝ) →
      Real.exp (-(n j : ℝ) * (s / 2) ^ 2 / (2 * τ ^ 2)) ≤
        Real.exp (-min (n 0 : ℝ) (n k.succ : ℝ) * s ^ 2 / (8 * τ ^ 2)) := fun j hj ↦
    Real.exp_le_exp.mpr <| by
      rw [show -min (n 0 : ℝ) (n k.succ : ℝ) * s ^ 2 / (8 * τ ^ 2) =
        -min (n 0 : ℝ) (n k.succ : ℝ) * (s / 2) ^ 2 / (2 * τ ^ 2) by ring,
        neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (by positivity)
  linarith [(measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _),
    (htail k.succ a ha (s / 2) (half_pos hs)).trans
      (mul_le_mul_of_nonneg_left (hexp k.succ (min_le_right _ _)) hCτ.le),
    (htail 0 (-a) (by simpa [norm_neg] using ha) (s / 2) (half_pos hs)).trans
      (mul_le_mul_of_nonneg_left (hexp 0 (min_le_left _ _)) hCτ.le)]

private lemma separatedTransferClass_diff_norm_tail {d m : ℕ} (hd : 1 ≤ d)
    {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {n : Fin (m + 1) → ℕ} {τ Cτ κ : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ)
    {θ : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hθ_mean : ∀ j, ∫ ω, ω j ∂P = θ j)
    (k : Fin m) {t : ℝ}
    (ht : 2 * Real.sqrt (Real.log (max (2 * Cτ) 1) + 2 * Real.log 5) *
      (Real.sqrt 8 * τ / Real.sqrt (min (n 0 : ℝ) (n k.succ : ℝ))) * Real.sqrt d < t) :
    P.real {ω | t < ‖(ω k.succ - ω 0) - (θ k.succ - θ 0)‖} ≤
      Real.exp (-min (n 0 : ℝ) (n k.succ : ℝ) * t ^ 2 / (16 * τ ^ 2)) := by
  have _ := isProbabilityMeasure_of_mem_separatedTransferClass hP
  obtain ⟨_, hτ, hCτ, _, hn, _⟩ := (mem_separatedTransferClass_iff _ _ _ _ _ _ _ _ _).mp hP
  let nmin : ℝ := min (n 0 : ℝ) (n k.succ : ℝ); let β : ℝ := Real.sqrt 8 * τ / Real.sqrt nmin
  have hnmin_pos : 0 < nmin := lt_min (by exact_mod_cast hn 0) (by exact_mod_cast hn k.succ)
  have hβ2 : β ^ 2 = 8 * τ ^ 2 / nmin := by
    dsimp [β]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hnmin_pos.le]
  refine (norm_subgaussian_tail_of_directional_with_prefactor hd (by positivity : 0 < 2 * Cτ)
    (by positivity : 0 < β) (fun a ha s hs ↦
      (separatedTransferClass_diff_inner_tail hP hθ_mean k ha hs).trans_eq
        (by rw [hβ2]; dsimp [nmin]; congr 2; field_simp [hnmin_pos.ne', hτ.ne'])) ht).trans_eq ?_
  rw [hβ2]; dsimp [nmin]; field_simp [hnmin_pos.ne', hτ.ne']; ring

/-- **Note witness A**: with literal unscaled threshold (`thr_scale = 1`),
`α = 1`, `Cτ = 1`, `τ = 1 / 10`, `m = 1`, `d = 100`, `n = ![2, 2]` (so `d * τ^2 / n₀ = 1 / 2 ≤ 1`),
`S = Finset.univ`, `h = 0 ∈ [0, 1]^1`, and independent `N(0, (1/200) I)` coordinate means,
`100 * ‖ω 1 - ω 0‖^2 ~ χ²_100` has mean `100` and variance `200` while `100` times the squared
threshold is `50 * log 2 < 35`, so Chebyshev forces recovery probability below `1 - 1 / 2^100`. -/
theorem testThenCombine_unscaled_threshold_counterexample :
    let n : Fin 2 → ℕ := ![2, 2]
    let S : Finset (Fin 2) := Finset.univ
    let h : Fin 1 → ℝ := 0
    let τ : ℝ := 1 / 10
    let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 100)) :=
      Measure.pi fun _ ↦ multivariateGaussian 0
        ((1 / 200 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ))
    (∀ k : Fin 1, 0 ≤ h k ∧ h k ≤ 1) ∧
      ((100 : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1) ∧
      h ∈ configSetH 100 1 S n τ ∧
      P ∈ separatedTransferClass 100 1 S h n τ 1 3 ∧
      P.real {ω | testThenCombineSet 1 100 1 n τ 1 ω = S} <
        1 - (1 : ℝ) / (n 0 : ℝ) ^ ((1 : ℝ) * (100 : ℝ)) := by
  intro n S h τ P
  have hh_unit : ∀ k : Fin 1, 0 ≤ h k ∧ h k ≤ 1 := fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hqual : (100 : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1 := by norm_num [n, τ]
  have hh_mem : h ∈ configSetH 100 1 S n τ := by
    rw [mem_configSetH_iff, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)]
    exact ⟨{0}, 0, (mem_configSetH_T_iff _ _ _ _ _ _ _ _).mpr ⟨Finset.mem_singleton_self 0,
      ⟨Finset.subset_univ _, fun hs ↦ absurd (hs (Finset.mem_univ 1)) (by decide)⟩, le_rfl,
      by positivity, fun k ↦ ⟨le_rfl, fun hk ↦ absurd hk (by simp), fun _ ↦ rfl,
        fun hn ↦ absurd (Finset.mem_univ k.succ) hn⟩⟩⟩
  have hP_sep : P ∈ separatedTransferClass 100 1 S h n τ 1 3 := by
    rw [show P = Measure.pi fun k : Fin 2 ↦
        multivariateGaussian 0 ((τ ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin 100) (Fin 100) ℝ)) from
      congrArg Measure.pi (funext fun k ↦ by fin_cases k <;> norm_num [n, τ])]
    exact pi_multivariateGaussian_mem_separatedTransferClass (by norm_num [τ]) (by norm_num)
      (by norm_num) (fun k ↦ by fin_cases k <;> decide) (fun _ _ ↦ by simp [h])
      (fun k hk ↦ absurd (Finset.mem_univ k.succ) hk)
  let gcov : Matrix (Fin 100) (Fin 100) ℝ := (1 / 200 : ℝ) • 1
  have hgcov_psd : gcov.PosSemidef := Matrix.PosSemidef.one.smul (by norm_num)
  have hlaw_eval : ∀ k : Fin 2, HasLaw (fun ω ↦ ω k) (multivariateGaussian 0 gcov) P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, (measurePreserving_eval _ k).map_eq⟩
  have hlaw_neg0 : HasLaw (fun ω ↦ -ω 0) (multivariateGaussian 0 gcov) P :=
    ⟨(measurable_pi_apply 0).neg.aemeasurable, by
      rw [show (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 100) ↦ -ω 0) =
          (fun z ↦ (0 : EuclideanSpace ℝ (Fin 100)) + (-1 : ℝ) • z) ∘ (fun ω ↦ ω 0) by
          ext ω; simp,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hlaw_eval 0).aemeasurable,
        (hlaw_eval 0).map_eq,
        TauCeti.Probability.map_add_smul_multivariateGaussian 0 hgcov_psd 0 (-1)]
      simp [gcov]⟩
  have hlaw_diff : HasLaw (fun ω ↦ ω 1 - ω 0)
      (multivariateGaussian 0 ((1 / 100 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ))) P := by
    have hadd := (((iIndepFun_of_mem_separatedTransferClass hP_sep).indepFun
      (by decide : (1 : Fin 2) ≠ 0)).comp measurable_id measurable_neg).hasLaw_add
      (hlaw_eval 1) hlaw_neg0
    rwa [TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hgcov_psd hgcov_psd,
      add_zero, show gcov + gcov = (1 / 100 : ℝ) • 1 by
        dsimp [gcov]; rw [← add_smul]; norm_num] at hadd
  have hdiff_cov_psd : ((1 / 100 : ℝ) • (1 : Matrix (Fin 100) (Fin 100) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hlaw_scaled : HasLaw (fun ω ↦ (10 : ℝ) • (ω 1 - ω 0))
      (multivariateGaussian 0 (1 : Matrix (Fin 100) (Fin 100) ℝ)) P :=
    ⟨((measurable_pi_apply 1).sub (measurable_pi_apply 0)).const_smul (10 : ℝ) |>.aemeasurable, by
      rw [show (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 100) ↦ (10 : ℝ) • (ω 1 - ω 0)) =
          (fun z ↦ (0 : EuclideanSpace ℝ (Fin 100)) + (10 : ℝ) • z) ∘ (fun ω ↦ ω 1 - ω 0) by
          ext ω; simp,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hlaw_diff.aemeasurable,
        hlaw_diff.map_eq,
        TauCeti.Probability.map_add_smul_multivariateGaussian 0 hdiff_cov_psd 0 10]
      simp only [zero_add, smul_smul]; norm_num⟩
  have hlaw_sq : HasLaw (fun ω ↦ 100 * ‖ω 1 - ω 0‖ ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 100) P :=
    ⟨(((measurable_pi_apply 1).sub (measurable_pi_apply 0)).norm.pow_const 2).const_mul 100
        |>.aemeasurable, by
      rw [show (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 100) ↦ 100 * ‖ω 1 - ω 0‖ ^ 2) =
          (fun x : EuclideanSpace ℝ (Fin 100) ↦ ∑ i : Fin 100, (x i) ^ 2) ∘
            (fun ω ↦ (10 : ℝ) • (ω 1 - ω 0)) by
          ext ω; rw [Function.comp_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp only [PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring,
        ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hlaw_scaled.aemeasurable,
        hlaw_scaled.map_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
        Measure.map_map (by fun_prop) (by fun_prop),
        show ((fun x : EuclideanSpace ℝ (Fin 100) ↦ ∑ i : Fin 100, (x i) ^ 2) ∘
          (WithLp.toLp 2 : (Fin 100 → ℝ) → EuclideanSpace ℝ (Fin 100))) =
          fun y : Fin 100 → ℝ ↦ ∑ i : Fin 100, y i ^ 2 from rfl]
      simp only [WithLp.ofLp_zero, Pi.zero_apply]
      rw [TauCeti.Probability.map_sum_sq_pi_gaussianReal (v := (1 : ℝ≥0))]
      simp only [NNReal.coe_one, one_mul, Measure.map_id', Fintype.card_fin, Nat.cast_ofNat]⟩
  have hthr_lt : 100 * testThenCombineThreshold 1 100 2 2 τ 1 ^ 2 < 35 := by
    rw [testThenCombineThreshold_apply, one_mul, mul_pow, max_self, min_self,
      Real.sq_sqrt (by positivity), show τ = 1 / 10 from rfl]
    linarith [Real.log_two_lt_d9]
  have hsub_cheb : {ω | testThenCombineSet 1 100 1 n τ 1 ω = S} ⊆
      {ω | (65 : ℝ) ≤ |100 * ‖ω 1 - ω 0‖ ^ 2 - 100|} := fun ω hω ↦ by
    have h1 := (succ_mem_testThenCombineSet_iff 1 100 1 n τ 1 ω 0).mp (hω ▸ Finset.mem_univ 1)
    simp only [n, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (by norm_num : (0 : ℝ) ≤ 100)
    rw [Set.mem_ofPred_eq, le_abs]; right; linarith
  have hP_le : P.real {ω | testThenCombineSet 1 100 1 n τ 1 ω = S} ≤ (200 : ℝ) / 65 ^ 2 := by
    have _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (k := 100) (by norm_num)
    have hcheb := meas_ge_le_variance_div_sq (μ := TauCeti.Probability.chiSquaredMeasure 100)
      (by rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by norm_num)]
          exact TauCeti.Probability.memLp_id_gammaMeasure (by norm_num) (by norm_num) :
        MemLp (id : ℝ → ℝ) 2 _) (c := (65 : ℝ)) (by norm_num)
    rw [show (∫ x : ℝ, id x ∂TauCeti.Probability.chiSquaredMeasure 100) =
          ∫ x : ℝ, x ∂TauCeti.Probability.chiSquaredMeasure 100 from rfl,
      TauCeti.Probability.integral_id_chiSquaredMeasure (by norm_num),
      TauCeti.Probability.variance_id_chiSquaredMeasure (by norm_num)] at hcheb
    refine (measureReal_mono hsub_cheb (measure_ne_top P _)).trans ?_
    rw [show {ω : Fin 2 → EuclideanSpace ℝ (Fin 100) | (65 : ℝ) ≤ |100 * ‖ω 1 - ω 0‖ ^ 2 - 100|} =
        (fun ω ↦ 100 * ‖ω 1 - ω 0‖ ^ 2) ⁻¹' {x : ℝ | (65 : ℝ) ≤ |x - 100|} from rfl,
      measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw_sq.aemeasurable
        (measurableSet_le measurable_const (by fun_prop)), hlaw_sq.map_eq]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb).trans_eq (by norm_num)
  have hpow100 : (1 : ℝ) / (n 0 : ℝ) ^ ((1 : ℝ) * (100 : ℝ)) ≤ 1 / 2 := by
    rw [show (n 0 : ℝ) = 2 by norm_num [n], one_mul,
      show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact div_le_div_of_nonneg_left zero_le_one zero_lt_two
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 1 ≤ 100))
  exact ⟨hh_unit, hqual, hh_mem, hP_sep, hP_le.trans_lt (by norm_num at *; linarith)⟩

/-- **Note witness B (Theorem 23,
`adaptable-config.tex:640-650`)**: for every `thr_scale > 0`, using literal separation
`κ = 3 * √α` (at `α = 1, d = 1, m = 1, τ = 1, Cτ = 1`) without the `√(log(n₀ ∨ n_k))` factor
fails at `S = {0}` when `n = ![N, N]` is large (`25 ≤ N`, ensuring `h ∈ [0, 1]^1` and
`d * τ^2 / n₀ ≤ 1`). -/
theorem testThenCombine_missing_log_kappa_counterexample :
    ∀ thr_scale : ℝ, 0 < thr_scale →
      ∃ N : ℕ, 25 ≤ N ∧
        let n : Fin 2 → ℕ := ![N, N]
        let S : Finset (Fin 2) := {0}
        let h : Fin 1 → ℝ := fun _ ↦ 5 / Real.sqrt N
        (∀ k : Fin 1, 0 ≤ h k ∧ h k ≤ 1) ∧
          ((1 : ℝ) * (1 : ℝ) ^ 2 / (n 0 : ℝ) ≤ 1) ∧
          h ∈ configSetH 1 1 S n 1 ∧
          ∃ P ∈ separatedTransferClass 1 1 S h n 1 1 3,
            P.real {ω | testThenCombineSet thr_scale 1 1 n 1 1 ω = S} <
              1 - (1 : ℝ) / (n 0 : ℝ) ^ ((1 : ℝ) * (1 : ℝ)) := by
  intro thr_scale hts
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp ((8 / thr_scale) ^ 2))
  let N : ℕ := max 25 M; have hN25 : 25 ≤ N := le_max_left 25 M
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hthr_ge8 : 8 ≤ thr_scale * Real.sqrt (Real.log N) := by
    have hlogN : (8 / thr_scale) ^ 2 ≤ Real.log N := by
      rw [← Real.log_exp ((8 / thr_scale) ^ 2)]
      exact (Real.log_lt_log (Real.exp_pos _)
        (hM.trans_le (by exact_mod_cast le_max_right 25 M))).le
    have hsqrt : 8 / thr_scale ≤ Real.sqrt (Real.log N) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / thr_scale)]; exact Real.sqrt_le_sqrt hlogN
    exact (show (8 : ℝ) = thr_scale * (8 / thr_scale) by field_simp [hts.ne']).trans_le
      (mul_le_mul_of_nonneg_left hsqrt hts.le)
  refine ⟨N, hN25, ?_⟩; intro n S h
  have hh_unit : ∀ k : Fin 1, 0 ≤ h k ∧ h k ≤ 1 := fun _ ↦ by
    refine ⟨by positivity, (div_le_one (Real.sqrt_pos.mpr hN_pos)).mpr ?_⟩
    exact ((Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)).symm.trans (by norm_num) :
      (5 : ℝ) = Real.sqrt 25) ▸ Real.sqrt_le_sqrt (by exact_mod_cast hN25)
  have hqual : (1 : ℝ) * (1 : ℝ) ^ 2 / (n 0 : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (by simp [n]; omega : 0 < n 0))]
    exact_mod_cast (by simp [n]; omega : 1 ≤ n 0)
  have hh_mem : h ∈ configSetH 1 1 S n 1 := by
    rw [mem_configSetH_iff, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
    intro _; simp only [h, n, Matrix.cons_val_zero, Nat.cast_one, one_mul,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    exact div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr hN_pos)
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then 0 else (4 / Real.sqrt N) • e₀
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    Measure.pi fun k ↦ multivariateGaussian (θ k)
      ((1 ^ 2 / (n k : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
  have hP_sep : P ∈ separatedTransferClass 1 1 S h n 1 1 3 :=
    pi_multivariateGaussian_mem_separatedTransferClass zero_lt_one (by norm_num) (by norm_num)
      (fun k ↦ by fin_cases k <;> simp [n] <;> omega) (fun k hkS ↦ absurd hkS (by simp [S]))
      (fun k _ ↦ by
        have hn0 : (n 0 : ℝ) = N := by simp [n]
        have hns : (n k.succ : ℝ) = N := by fin_cases k; simp [n]
        simp only [θ, Fin.succ_ne_zero, ↓reduceIte, sub_zero, norm_smul, he₀, mul_one,
          Real.norm_of_nonneg (by positivity : 0 ≤ 4 / Real.sqrt N), hn0, hns, max_self,
          Nat.cast_one, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
        exact div_lt_div_of_pos_right (by norm_num) (Real.sqrt_pos.mpr hN_pos))
  have h_diff_tail : ∀ a : EuclideanSpace ℝ (Fin 1), ‖a‖ = 1 → ∀ t > 0,
      P.real {ω | t < ⟪a, (ω 1 - ω 0) - (θ 1 - θ 0)⟫_ℝ} ≤
        2 * Real.exp (-t ^ 2 / (2 * (2 / Real.sqrt N) ^ 2)) := fun a ha t ht ↦ by
    refine (separatedTransferClass_diff_inner_tail hP_sep
      (integral_eval_pi_multivariateGaussian θ _) 0 ha ht).trans_eq ?_
    simp only [Fin.succ_zero_eq_one, n, Matrix.cons_val_zero, Matrix.cons_val_one, min_self]
    rw [mul_one]; congr 2; rw [div_pow, Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']; norm_num
  have hP_norm := measureReal_norm_gt_le_euclideanSpace_one h_diff_tail
    (t := 4 / Real.sqrt N) (by positivity)
  have hsub_ev : {ω | testThenCombineSet thr_scale 1 1 n 1 1 ω = S} ⊆
      {ω | 4 / Real.sqrt N < ‖(ω 1 - ω 0) - (θ 1 - θ 0)‖} := fun ω hω ↦ by
    have h1_not : (0 : Fin 1).succ ∉ testThenCombineSet thr_scale 1 1 n 1 1 ω := by
      rw [hω]; simp [S]
    rw [succ_mem_testThenCombineSet_iff, not_le] at h1_not
    simp only [n, Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h1_not
    have hthr_ge : 8 / Real.sqrt N ≤ testThenCombineThreshold thr_scale 1 N N 1 1 := by
      simp only [testThenCombineThreshold_apply, Nat.cast_one, one_mul, mul_one, max_self, min_self]
      rw [Real.sqrt_div (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N) : (1 : ℝ) ≤ N)),
        ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hthr_ge8 (Real.sqrt_nonneg _)
    have hnorm_θ : ‖θ 1 - θ 0‖ = 4 / Real.sqrt N := by
      simp [θ, norm_smul, he₀, Real.norm_of_nonneg (by positivity : 0 ≤ 4 / Real.sqrt N)]
    have htri := norm_add_le ((ω 1 - ω 0) - (θ 1 - θ 0)) (θ 1 - θ 0)
    rw [sub_add_cancel] at htri; rw [Set.mem_ofPred_eq]
    linarith [show 4 / Real.sqrt N + 4 / Real.sqrt N = 8 / Real.sqrt N by ring]
  have h4exp_lt : 4 * Real.exp (-2) < 2 / 3 := by
    have he2 : (6 : ℝ) < Real.exp 2 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos 2) (by norm_num)]; linarith
  have h23_le : (2 / 3 : ℝ) ≤ 1 - (1 : ℝ) / (n 0 : ℝ) ^ ((1 : ℝ) * (1 : ℝ)) := by
    have hn0_ge : (3 : ℝ) ≤ n 0 := by
      exact_mod_cast (by simpa [n] using (by omega : 3 ≤ N) : 3 ≤ n 0)
    simp only [one_mul, Real.rpow_one]
    linarith [div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3) hn0_ge]
  refine ⟨hh_unit, hqual, hh_mem, P, hP_sep, ((measureReal_mono hsub_ev (measure_ne_top P _)).trans
    hP_norm).trans_lt ?_⟩
  rw [show 2 * 2 * Real.exp (-(4 / Real.sqrt N) ^ 2 / (2 * (2 / Real.sqrt N) ^ 2)) =
      4 * Real.exp (-2) by rw [show (2 : ℝ) * 2 = 4 by norm_num]; congr 2; rw [div_pow, div_pow,
        Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne']; norm_num]
  exact h4exp_lt.trans_le h23_le

/-- Calibrated threshold multiplier `c₁(Cτ)` absorbing the sub-Gaussian prefactor `2 * Cτ`
and the volumetric union-bound constant `2 * log 5`. -/
def testThenCombineCalibScale (Cτ : ℝ) : ℝ :=
  max 9 (17 * Real.sqrt (Real.log (max (2 * Cτ) 1) + 2 * Real.log 5))

/-- Definitional expansion of `testThenCombineCalibScale`. -/
lemma testThenCombineCalibScale_def (Cτ : ℝ) :
    testThenCombineCalibScale Cτ =
      max 9 (17 * Real.sqrt (Real.log (max (2 * Cτ) 1) + 2 * Real.log 5)) := by rfl

/-- Pointwise evaluation of `testThenCombineCalibScale`. -/
@[simp, grind =]
theorem testThenCombineCalibScale_apply (Cτ : ℝ) :
    testThenCombineCalibScale Cτ =
      max 9 (17 * Real.sqrt (Real.log (max (2 * Cτ) 1) + 2 * Real.log 5)) := by rfl

/-- Calibrated separation multiplier `κ(m, n, Cτ, α)` including `√(α * log(max_k n_k))`. -/
def testThenCombineCalibSep (m : ℕ) (n : Fin (m + 1) → ℕ) (Cτ α : ℝ) : ℝ :=
  2 * testThenCombineCalibScale Cτ *
    Real.sqrt (α * Real.log ((Finset.univ.sup' Finset.univ_nonempty n : ℕ) : ℝ))

/-- Definitional expansion of `testThenCombineCalibSep`. -/
lemma testThenCombineCalibSep_def (m : ℕ) (n : Fin (m + 1) → ℕ) (Cτ α : ℝ) :
    testThenCombineCalibSep m n Cτ α =
      2 * testThenCombineCalibScale Cτ *
        Real.sqrt (α * Real.log ((Finset.univ.sup' Finset.univ_nonempty n : ℕ) : ℝ)) := by rfl

/-- Pointwise evaluation of `testThenCombineCalibSep`. -/
@[simp, grind =]
theorem testThenCombineCalibSep_apply (m : ℕ) (n : Fin (m + 1) → ℕ) (Cτ α : ℝ) :
    testThenCombineCalibSep m n Cτ α =
      2 * testThenCombineCalibScale Cτ *
        Real.sqrt (α * Real.log ((Finset.univ.sup' Finset.univ_nonempty n : ℕ) : ℝ)) := by rfl

private lemma prob_testThenCombineSet_ne_le {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (hn0 : 2 ≤ n 0) {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {τ Cτ κ α : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hα : 1 ≤ α) (hh : h ∈ configSetH d m S n τ)
    (hκ : testThenCombineCalibSep m n Cτ α ≤ κ)
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) :
    P.real {ω | testThenCombineSet (testThenCombineCalibScale Cτ) d m n τ α ω ≠ S} ≤
      (m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ)) := by
  have _ := isProbabilityMeasure_of_mem_separatedTransferClass hP
  obtain ⟨_, hτ, hCτ, _, hn, _, θ, hθin, hθout, hθmean, _⟩ :=
    (mem_separatedTransferClass_iff _ _ _ _ _ _ _ _ _).mp hP
  have h0S : (0 : Fin (m + 1)) ∈ S :=
    (mem_sourceSubsets_iff m S).mp (mem_configSetH_implies_oracleOptimal hd hn hτ hh).1
  let c₁ := testThenCombineCalibScale Cτ; have hc₁_9 : (9 : ℝ) ≤ c₁ := le_max_left _ _
  have hc₁_17 : 17 * Real.sqrt (Real.log (max (2 * Cτ) 1) + 2 * Real.log 5) ≤ c₁ :=
    le_max_right _ _
  have hc₁_nn : 0 ≤ c₁ := (by norm_num : (0 : ℝ) ≤ 9).trans hc₁_9
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hn0_ge2 : (2 : ℝ) ≤ n 0 := by exact_mod_cast hn0
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hk_term : ∀ k : Fin m,
      P.real {ω | (1 / 2 : ℝ) * testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α <
        ‖(ω k.succ - ω 0) - (θ k.succ - θ 0)‖} ≤ 1 / (n 0 : ℝ) ^ (α * (d : ℝ)) := by
    intro k; let thr := testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α
    let nmin : ℝ := min (n 0 : ℝ) (n k.succ : ℝ); let nmax : ℝ := max (n 0 : ℝ) (n k.succ : ℝ)
    have hnmin_pos : 0 < nmin := lt_min (by exact_mod_cast hn 0) (by exact_mod_cast hn k.succ)
    have hlog_ge : 1 / 2 < Real.log nmax :=
      hlog2.trans_le (Real.log_le_log zero_lt_two (hn0_ge2.trans (le_max_left _ _)))
    let L := Real.log (max (2 * Cτ) 1) + 2 * Real.log 5
    have hL_pos : 0 < L := by linarith [Real.log_nonneg (le_max_right (2 * Cτ) 1)]
    have hRhs : ((1 / 2 : ℝ) * thr) ^ 2 =
        c₁ ^ 2 / 4 * (α * Real.log nmax) * (τ ^ 2 * (d : ℝ) / nmin) := by
      dsimp only [thr]; rw [testThenCombineThreshold_apply, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (div_nonneg (by positivity) hnmin_pos.le)]; ring
    have ht_lt : 2 * Real.sqrt L * (Real.sqrt 8 * τ / Real.sqrt nmin) * Real.sqrt d <
        (1 / 2 : ℝ) * thr := by
      have h289 : 289 * L ≤ c₁ ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hc₁_17 2
        rw [mul_pow, Real.sq_sqrt hL_pos.le] at hsq; linarith
      have hcoef : 32 * L < c₁ ^ 2 / 4 * (α * Real.log nmax) := by
        nlinarith [mul_lt_mul_of_pos_left (by nlinarith : 1 / 2 < α * Real.log nmax)
          (by positivity : 0 < c₁ ^ 2 / 4)]
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by norm_num) (by
        dsimp only [thr]; rw [testThenCombineThreshold_apply]; positivity)) ?_
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt hL_pos.le,
        Real.sq_sqrt (by norm_num), Real.sq_sqrt hnmin_pos.le, Real.sq_sqrt hd_pos.le,
        show (2 : ℝ) ^ 2 * L * (8 * τ ^ 2 / nmin) * (d : ℝ) =
          32 * L * (τ ^ 2 * (d : ℝ) / nmin) by ring, hRhs]
      exact mul_lt_mul_of_pos_right hcoef (by positivity)
    have hexp_le : -nmin * ((1 / 2 : ℝ) * thr) ^ 2 / (16 * τ ^ 2) ≤
        -(α * (d : ℝ)) * Real.log nmax := by
      rw [hRhs, show -nmin * (c₁ ^ 2 / 4 * (α * Real.log nmax) * (τ ^ 2 * (d : ℝ) / nmin)) /
          (16 * τ ^ 2) = -(c₁ ^ 2 / 64) * (α * (d : ℝ) * Real.log nmax) by
          field_simp [hnmin_pos.ne', hτ.ne']; ring]
      nlinarith [show (81 : ℝ) ≤ c₁ ^ 2 by nlinarith,
        show 0 ≤ α * (d : ℝ) * Real.log nmax by positivity]
    have hpow_le : Real.exp (-(α * (d : ℝ)) * Real.log nmax) ≤ 1 / (n 0 : ℝ) ^ (α * (d : ℝ)) := by
      rw [show -(α * (d : ℝ)) * Real.log nmax = Real.log nmax * -(α * (d : ℝ)) by ring,
        ← Real.rpow_def_of_pos (by positivity : 0 < nmax), Real.rpow_neg (by positivity), one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (le_max_left _ _) (by positivity))
    exact (separatedTransferClass_diff_norm_tail hd hP hθmean k ht_lt).trans
      ((Real.exp_le_exp.mpr hexp_le).trans hpow_le)
  have hsub : {ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d) |
        testThenCombineSet c₁ d m n τ α ω ≠ S} ⊆
      ⋃ k : Fin m, {ω | (1 / 2 : ℝ) * testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α <
        ‖(ω k.succ - ω 0) - (θ k.succ - θ 0)‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq] at hω ⊢
    by_contra hnone; push Not at hnone; apply hω; ext j; cases j using Fin.cases with
    | zero => simp [h0S, testThenCombineSet_apply]
    | succ k =>
        have hk_norm := hnone k; rw [succ_mem_testThenCombineSet_iff]
        have hthr_nn : 0 ≤ testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α := by
          rw [testThenCombineThreshold_apply]; positivity
        let nmin : ℝ := min (n 0 : ℝ) (n k.succ : ℝ)
        let nmax : ℝ := max (n 0 : ℝ) (n k.succ : ℝ)
        have hnmin_pos : 0 < nmin := lt_min (by exact_mod_cast hn 0) (by exact_mod_cast hn k.succ)
        have hlog_ge : 1 / 2 < Real.log nmax :=
          hlog2.trans_le (Real.log_le_log zero_lt_two (hn0_ge2.trans (le_max_left _ _)))
        by_cases hkS : k.succ ∈ S
        · refine iff_of_true ?_ hkS
          have htri := norm_add_le ((ω k.succ - ω 0) - (θ k.succ - θ 0)) (θ k.succ - θ 0)
          rw [sub_add_cancel] at htri
          have hθ_le :=
            (hθin k hkS).trans (oracleRate_mem_configSetH_le_two_mul_targetVar hn hτ hh hkS)
          have h2_le : τ * Real.sqrt ((d : ℝ) / (n 0 : ℝ)) ≤
              (1 / 2 : ℝ) * testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α := by
            refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) hthr_nn)
            have hα_log : 1 / 2 ≤ α * Real.log (max (n 0 : ℝ) (n k.succ : ℝ)) := by nlinarith
            have hcoef : (1 : ℝ) ≤ c₁ ^ 2 / 4 * (α * Real.log nmax) := by
              nlinarith [show (81 : ℝ) ≤ c₁ ^ 2 by nlinarith]
            have hdiv := div_le_div_of_nonneg_left hd_pos.le hnmin_pos (min_le_left (n 0 : ℝ) _)
            rw [mul_pow, Real.sq_sqrt (by positivity), testThenCombineThreshold_apply, mul_pow,
              mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
            have hmul := (mul_le_mul_of_nonneg_left hdiv (sq_nonneg τ)).trans
              (le_mul_of_one_le_left (by positivity) hcoef)
            linarith [show (1 / 2 : ℝ) ^ 2 * ((c₁ * τ) ^ 2 * ((d : ℝ) * α * Real.log nmax /
                nmin)) = (c₁ ^ 2 / 4 * (α * Real.log nmax)) * (τ ^ 2 * ((d : ℝ) / nmin)) by ring]
          linarith
        · refine iff_of_false (not_le.mpr ?_) hkS
          have htri := norm_add_le ((θ k.succ - θ 0) - (ω k.succ - ω 0)) (ω k.succ - ω 0)
          rw [sub_add_cancel, norm_sub_rev (θ k.succ - θ 0)] at htri
          have hnmax_le : nmax ≤ ((Finset.univ.sup' Finset.univ_nonempty n : ℕ) : ℝ) := max_le
            (by exact_mod_cast Finset.le_sup' n (Finset.mem_univ 0))
            (by exact_mod_cast Finset.le_sup' n (Finset.mem_univ k.succ))
          have hsqrt_min : Real.sqrt ((d : ℝ) / nmin) ≤
              max (Real.sqrt ((d : ℝ) / (n 0 : ℝ))) (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) := by
            rcases le_total (n 0 : ℝ) (n k.succ : ℝ) with hle | hle
            · simp only [nmin, min_eq_left hle, le_max_iff, le_rfl, true_or]
            · simp only [nmin, min_eq_right hle, le_max_iff, le_rfl, or_true]
          have hlog_le := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by positivity) hnmax_le) (by linarith : 0 ≤ α))
          have h2thr_le : 2 * testThenCombineThreshold c₁ d (n 0) (n k.succ) τ α ≤ κ * τ *
              max (Real.sqrt ((d : ℝ) / (n 0 : ℝ))) (Real.sqrt ((d : ℝ) / (n k.succ : ℝ))) := by
            rw [testThenCombineThreshold_apply, show (d : ℝ) * α * Real.log nmax / nmin =
                (α * Real.log nmax) * ((d : ℝ) / nmin) by ring,
              Real.sqrt_mul (mul_nonneg (by linarith : 0 ≤ α) (by linarith)),
              show 2 * (c₁ * τ * (Real.sqrt (α * Real.log nmax) * Real.sqrt ((d : ℝ) / nmin))) =
                (2 * c₁ * Real.sqrt (α * Real.log nmax)) * τ * Real.sqrt ((d : ℝ) / nmin) by ring]
            have hleft : 2 * c₁ * Real.sqrt (α * Real.log nmax) ≤ κ :=
              (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans
                ((testThenCombineCalibSep_apply m n Cτ α).symm ▸ hκ)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hleft hτ.le) hsqrt_min
              (Real.sqrt_nonneg _) (by positivity)
          linarith [hθout k hkS]
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_iUnion_fintype_le (μ := P) _).trans
      ((Finset.sum_le_sum fun k _ ↦ hk_term k).trans_eq (by simp [div_eq_mul_inv])))

/-- **Repaired high-probability identification (Theorem 23,
`adaptable-config.tex:640-644`)**: for `1 ≤ d`, `2 ≤ n₀`, `1 ≤ α`, `h ∈ configSetH d m S n τ`,
and `P ∈ separatedTransferClass d m S h n τ Cτ κ` with `testThenCombineCalibSep m n Cτ α ≤ κ`,
`P {testThenCombineSet (testThenCombineCalibScale Cτ) ... ω = S} ≥ 1 - m / n₀ ^ (α * d)`. -/
theorem testThenCombine_recovery_prob_ge {d m : ℕ} (hd : 1 ≤ d) {n : Fin (m + 1) → ℕ}
    (hn0 : 2 ≤ n 0) {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {τ Cτ κ α : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hα : 1 ≤ α) (hh : h ∈ configSetH d m S n τ)
    (hκ : testThenCombineCalibSep m n Cτ α ≤ κ)
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) :
    1 - (m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ)) ≤
      P.real {ω | testThenCombineSet (testThenCombineCalibScale Cτ) d m n τ α ω = S} := by
  have _ := isProbabilityMeasure_of_mem_separatedTransferClass hP
  have hcomp := measureReal_add_measureReal_compl (μ := P)
    (measurableSet_testThenCombineSet_eq (testThenCombineCalibScale Cτ) d m n τ α S)
  rw [probReal_univ] at hcomp
  have hne := prob_testThenCombineSet_ne_le hd hn0 hα hh hκ hP
  linarith [show P.real {ω | testThenCombineSet (testThenCombineCalibScale Cτ) d m n τ α ω = S}ᶜ =
    P.real {ω | testThenCombineSet (testThenCombineCalibScale Cτ) d m n τ α ω ≠ S} from rfl]

/-- Calibrated universal risk constant `C(Cτ)` for `testThenCombine_mse_le`. -/
def testThenCombineCalibMSEConst (Cτ : ℝ) : ℝ :=
  2 * max (4 * Cτ) 1 + 24 * (testThenCombineCalibScale Cτ) ^ 2 + 2 * Real.sqrt (32 * Cτ)

/-- Definitional expansion of `testThenCombineCalibMSEConst`. -/
lemma testThenCombineCalibMSEConst_def (Cτ : ℝ) :
    testThenCombineCalibMSEConst Cτ =
      2 * max (4 * Cτ) 1 + 24 * (testThenCombineCalibScale Cτ) ^ 2 +
        2 * Real.sqrt (32 * Cτ) := by rfl

/-- Pointwise evaluation of `testThenCombineCalibMSEConst`. -/
@[simp, grind =]
theorem testThenCombineCalibMSEConst_apply (Cτ : ℝ) :
    testThenCombineCalibMSEConst Cτ =
      2 * max (4 * Cτ) 1 + 24 * (testThenCombineCalibScale Cτ) ^ 2 +
        2 * Real.sqrt (32 * Cτ) := by rfl

private lemma norm_testThenCombineEstimator_sub_target_sq_le {c₁ : ℝ}
    {d m : ℕ} {n : Fin (m + 1) → ℕ} (hn : ∀ k, 1 ≤ n k) {τ α : ℝ} (hα : 0 ≤ α)
    (ω : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    ‖testThenCombineEstimator c₁ d m n τ α ω - ω 0‖ ^ 2 ≤
      (m : ℝ) * c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) * α *
        Real.log (∑ k : Fin (m + 1), (n k : ℝ)) := by
  let J := testThenCombineSet c₁ d m n τ α ω; let N_J : ℝ := ∑ k ∈ J, (n k : ℝ)
  have h0J : (0 : Fin (m + 1)) ∈ J :=
    (mem_sourceSubsets_iff m J).mp (testThenCombineSet_mem_sourceSubsets c₁ d m n τ α ω)
  have hNJ_pos : 0 < N_J := lt_of_lt_of_le (by exact_mod_cast hn 0)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0J)
  have hn0_pos : (0 : ℝ) < n 0 := by exact_mod_cast hn 0
  let J' := Finset.univ.filter fun j : Fin m ↦ j.succ ∈ J
  have hJ_eq : J = insert 0 (J'.image Fin.succ) := by
    ext k; cases k using Fin.cases with | zero => simp [h0J] | succ j => simp [J']
  have hdiff_eq : testThenCombineEstimator c₁ d m n τ α ω - ω 0 =
      ∑ k ∈ J, (N_J⁻¹ * (n k : ℝ)) • (ω k - ω 0) := by
    have hsum0 : ∑ k ∈ J, (N_J⁻¹ * (n k : ℝ)) • ω 0 = ω 0 := by
      rw [← Finset.sum_smul, ← Finset.mul_sum, inv_mul_cancel₀ hNJ_pos.ne', one_smul]
    rw [testThenCombineEstimator_apply, oracleSubsetWeightedEstimator_def, Finset.smul_sum]
    simp_rw [smul_smul]; change (∑ k ∈ J, (N_J⁻¹ * (n k : ℝ)) • ω k) - ω 0 = _
    nth_rw 1 [← hsum0]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  let u : Fin m → ℝ := fun j ↦ Real.sqrt ((n j.succ : ℝ) / N_J)
  let v : Fin m → ℝ := fun j ↦
    Real.sqrt ((n j.succ : ℝ) / N_J) * testThenCombineThreshold c₁ d (n 0) (n j.succ) τ α
  have hnorm_le : ‖testThenCombineEstimator c₁ d m n τ α ω - ω 0‖ ≤ ∑ j ∈ J', u j * v j :=
    (hdiff_eq ▸ norm_sum_le J _).trans <| by
      rw [show ∑ k ∈ J, ‖(N_J⁻¹ * (n k : ℝ)) • (ω k - ω 0)‖ =
          ∑ k ∈ J, ((n k : ℝ) / N_J) * ‖ω k - ω 0‖ from Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div],
        hJ_eq, Finset.sum_insert (by simp), sub_self, norm_zero, mul_zero, zero_add,
        Finset.sum_image (fun _ _ _ _ hab ↦ Fin.succ_injective m hab)]
      exact Finset.sum_le_sum fun j hj ↦ by
        rw [show u j * v j = ((n j.succ : ℝ) / N_J) *
          testThenCombineThreshold c₁ d (n 0) (n j.succ) τ α by
          dsimp only [u, v]; rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]]
        exact mul_le_mul_of_nonneg_left
          ((succ_mem_testThenCombineSet_iff _ _ _ _ _ _ _ _).mp (Finset.mem_filter.mp hj).2)
          (by positivity)
  have hu_le : ∑ j ∈ J', u j ^ 2 ≤ 1 := by
    rw [show ∑ j ∈ J', u j ^ 2 = (∑ j ∈ J', (n j.succ : ℝ)) / N_J by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (by positivity)]
    refine (div_le_one hNJ_pos).mpr ?_
    dsimp only [N_J]; rw [hJ_eq, Finset.sum_insert (by simp),
      Finset.sum_image (fun _ _ _ _ hab ↦ Fin.succ_injective m hab)]
    linarith [Nat.cast_nonneg (α := ℝ) (n 0)]
  have hv_le : ∀ j ∈ J', v j ^ 2 ≤
      c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) * α * Real.log (∑ k : Fin (m + 1), (n k : ℝ)) := by
    intro j hj; have hjJ : j.succ ∈ J := (Finset.mem_filter.mp hj).2
    have hnj_pos : (0 : ℝ) < n j.succ := by exact_mod_cast hn j.succ
    have hlog_le : Real.log (max (n 0 : ℝ) (n j.succ : ℝ)) ≤
        Real.log (∑ k : Fin (m + 1), (n k : ℝ)) := Real.log_le_log
      (lt_of_lt_of_le hn0_pos (le_max_left _ _))
      (max_le (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ 0))
        (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j.succ)))
    have hfrac_le : ((n j.succ : ℝ) / N_J) / min (n 0 : ℝ) (n j.succ : ℝ) ≤ 1 / (n 0 : ℝ) := by
      rcases le_total (n 0 : ℝ) (n j.succ : ℝ) with hle | hle
      · rw [min_eq_left hle]; exact div_le_div_of_nonneg_right ((div_le_one hNJ_pos).mpr
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hjJ)) hn0_pos.le
      · rw [min_eq_right hle, show ((n j.succ : ℝ) / N_J) / (n j.succ : ℝ) = 1 / N_J by
          field_simp [hnj_pos.ne', hNJ_pos.ne']]
        exact div_le_div_of_nonneg_left zero_le_one hn0_pos
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0J)
    have hlog_nn : 0 ≤ Real.log (max (n 0 : ℝ) (n j.succ : ℝ)) :=
      Real.log_nonneg ((by exact_mod_cast hn 0 : (1 : ℝ) ≤ n 0).trans (le_max_left _ _))
    dsimp only [v]; rw [mul_pow, Real.sq_sqrt (by positivity), testThenCombineThreshold_apply,
      mul_pow, mul_pow, Real.sq_sqrt (by positivity), show ((n j.succ : ℝ) / N_J) *
        (c₁ ^ 2 * τ ^ 2 * ((d : ℝ) * α * Real.log (max (n 0 : ℝ) (n j.succ : ℝ)) /
          min (n 0 : ℝ) (n j.succ : ℝ))) = c₁ ^ 2 * (d : ℝ) * τ ^ 2 * α *
        (((n j.succ : ℝ) / N_J) / min (n 0 : ℝ) (n j.succ : ℝ)) *
          Real.log (max (n 0 : ℝ) (n j.succ : ℝ)) by ring]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le (by positivity)) hlog_le hlog_nn
      (by positivity)).trans_eq (by ring)
  have hsum_v : ∑ j ∈ J', v j ^ 2 ≤ (m : ℝ) * c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) * α *
      Real.log (∑ k : Fin (m + 1), (n k : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (∑ k : Fin (m + 1), (n k : ℝ)) := Real.log_nonneg
      ((by exact_mod_cast hn 0 : (1 : ℝ) ≤ n 0).trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ 0)))
    refine (Finset.sum_le_sum hv_le).trans ?_; rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (J'.card : ℝ) ≤ m := by
      exact_mod_cast (Finset.card_le_univ J').trans_eq (Fintype.card_fin m)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq J' u v).trans ((mul_le_mul hu_le hsum_v
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_le_one).trans_eq (one_mul _)))

private lemma integral_indicator_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℝ}
    (hg_nn : ∀ ω, 0 ≤ g ω) (hg_meas : AEMeasurable g P) (hg2 : Integrable (fun ω ↦ g ω ^ 2) P) :
    ∫ ω, E.indicator g ω ∂P ≤ Real.sqrt (P.real E) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  classical
  let f : Ω → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hf_mem : MemLp f (ENNReal.ofReal 2) P := by
    rw [h2]; exact (memLp_const (1 : ℝ)).mono'
      (AEStronglyMeasurable.indicator aestronglyMeasurable_const hE) (ae_of_all _ fun ω ↦ by
        dsimp only [f]; rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
  have hg_mem : MemLp g (ENNReal.ofReal 2) P := by
    rw [h2]; exact (memLp_two_iff_integrable_sq_norm hg_meas.aestronglyMeasurable).mpr
      (by convert hg2 using 2 with ω; rw [Real.norm_of_nonneg (hg_nn ω)])
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩)
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
    (ae_of_all _ hg_nn) hf_mem hg_mem
  have hf2 : ∫ ω, f ω ^ (2 : ℝ) ∂P = P.real E := by
    rw [show (fun ω ↦ f ω ^ (2 : ℝ)) = f from funext fun ω ↦ by
      by_cases hω : ω ∈ E <;> simp [f, hω]]; exact integral_indicator_one hE
  rw [hf2, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    show (fun ω ↦ g ω ^ (2 : ℝ)) = fun ω ↦ g ω ^ 2 from funext fun ω ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]] at hhold
  rwa [show (fun ω ↦ E.indicator g ω) = fun ω ↦ f ω * g ω from
    funext fun ω ↦ by by_cases hω : ω ∈ E <;> simp [f, hω]]

/-- **Repaired MSE adaptation bound (Theorem 23,
`adaptable-config.tex:645-649`)**: under `1 ≤ d`, `1 ≤ m`, `2 ≤ n₀`, `h ∈ configSetH d m S n τ`,
`d * τ² / n₀ ≤ 1`, `α ≥ max (4 * log(m * N_total / (d * τ²)) / (d * log n₀)) 1`,
`testThenCombineCalibSep m n Cτ α ≤ κ`, and `P ∈ separatedTransferClass d m S h n τ Cτ κ`,
`transferRiskReal (testThenCombineEstimator (testThenCombineCalibScale Cτ) d m n τ α)
(targetMean P) P ≤ testThenCombineCalibMSEConst Cτ * oracleRate d m h n τ`. -/
theorem testThenCombine_mse_le {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {n : Fin (m + 1) → ℕ}
    (hn0 : 2 ≤ n 0) {S : Finset (Fin (m + 1))} {h : Fin m → ℝ} {τ Cτ κ α : ℝ}
    {P : Measure (Fin (m + 1) → EuclideanSpace ℝ (Fin d))}
    (hh : h ∈ configSetH d m S n τ) (hqual : (d : ℝ) * τ ^ 2 / (n 0 : ℝ) ≤ 1)
    (hα : max (4 * Real.log ((m : ℝ) * (∑ k : Fin (m + 1), (n k : ℝ)) / ((d : ℝ) * τ ^ 2)) /
        ((d : ℝ) * Real.log (n 0 : ℝ))) 1 ≤ α)
    (hκ : testThenCombineCalibSep m n Cτ α ≤ κ)
    (hP : P ∈ separatedTransferClass d m S h n τ Cτ κ) :
    transferRiskReal (testThenCombineEstimator (testThenCombineCalibScale Cτ) d m n τ α)
        (targetMean P) P ≤
      testThenCombineCalibMSEConst Cτ * oracleRate d m h n τ := by
  have _ := isProbabilityMeasure_of_mem_separatedTransferClass hP
  obtain ⟨_, hτ, hCτ, _, hn, _⟩ := (mem_separatedTransferClass_iff _ _ _ _ _ _ _ _ _).mp hP
  have hP_tc := mem_transferClass_effective_of_mem_separatedTransferClass hP
  have hopt := mem_configSetH_implies_oracleOptimal hd hn hτ hh
  let c₁ := testThenCombineCalibScale Cτ; let est := testThenCombineEstimator c₁ d m n τ α
  let θ₀ := targetMean P; let N_tot : ℝ := ∑ k : Fin (m + 1), (n k : ℝ)
  let E_bad : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :=
    {ω | testThenCombineSet c₁ d m n τ α ω ≠ S}
  have hE_meas : MeasurableSet E_bad := (measurableSet_testThenCombineSet_eq c₁ d m n τ α S).compl
  have hα_ge1 : 1 ≤ α := (le_max_right _ _).trans hα
  have hα_pos : 0 < α := zero_lt_one.trans_le hα_ge1
  let A : ℝ := 2 * (m : ℝ) * c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) * α * Real.log N_tot
  have hint_est : Integrable (fun ω ↦ ‖est ω - θ₀‖ ^ 2) P :=
    (integrable_finsetSum _ fun J _ ↦ by
      simpa only [θ₀] using integrable_norm_sub_sq_oracleSubsetWeightedEstimator hP_tc J).mono'
      (by fun_prop) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum
          (fun J _ ↦ sq_nonneg (‖oracleSubsetWeightedEstimator n J ω - θ₀‖))
          (testThenCombineSet_mem_sourceSubsets c₁ d m n τ α ω))
  have hpt : ∀ ω, ‖est ω - θ₀‖ ^ 2 ≤ ‖oracleSubsetWeightedEstimator n S ω - θ₀‖ ^ 2 +
      (A * E_bad.indicator (fun _ ↦ (1 : ℝ)) ω +
        2 * E_bad.indicator (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) ω) := fun ω ↦ by
    by_cases hω : testThenCombineSet c₁ d m n τ α ω = S
    · simp only [est, testThenCombineEstimator_apply, hω,
        Set.indicator_of_notMem (fun (h : ω ∈ E_bad) ↦ h hω), mul_zero, add_zero, le_rfl]
    · have hmem : ω ∈ E_bad := hω; simp only [Set.indicator_of_mem hmem, mul_one]
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        ((sub_add_sub_cancel (est ω) (ω 0) θ₀).symm ▸ norm_add_le (est ω - ω 0) (ω 0 - θ₀)) 2
      have hsq_tri : ‖est ω - θ₀‖ ^ 2 ≤ 2 * ‖est ω - ω 0‖ ^ 2 + 2 * ‖ω 0 - θ₀‖ ^ 2 := by
        nlinarith [sq_nonneg (‖est ω - ω 0‖ - ‖ω 0 - θ₀‖)]
      have hdiff_le := norm_testThenCombineEstimator_sub_target_sq_le (c₁ := c₁) (τ := τ)
        hn hα_pos.le ω
      dsimp only [A, N_tot]; linarith [sq_nonneg ‖oracleSubsetWeightedEstimator n S ω - θ₀‖]
  have hint_S : Integrable (fun ω ↦ ‖oracleSubsetWeightedEstimator n S ω - θ₀‖ ^ 2) P :=
    integrable_norm_sub_sq_oracleSubsetWeightedEstimator hP_tc S
  have hint_1 := ((integrable_const (μ := P) (1 : ℝ)).indicator hE_meas).const_mul A
  have hint_0 : Integrable (fun ω ↦ 2 * E_bad.indicator (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) ω) P := by
    simpa only [θ₀, targetMean_def] using
      ((integrable_norm_sub_sq_of_mem_transferClass hP_tc 0).indicator hE_meas).const_mul 2
  have hsum : ∫ ω, (‖oracleSubsetWeightedEstimator n S ω - θ₀‖ ^ 2 +
      ((fun ω ↦ A * E_bad.indicator (fun _ ↦ (1 : ℝ)) ω) +
        (fun ω ↦ 2 * E_bad.indicator (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) ω)) ω) ∂P =
      ∫ ω, ‖oracleSubsetWeightedEstimator n S ω - θ₀‖ ^ 2 ∂P +
        (A * P.real E_bad + 2 * ∫ ω, E_bad.indicator (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) ω ∂P) := by
    have hind1 : ∫ ω, E_bad.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real E_bad :=
      integral_indicator_one hE_meas
    rw [integral_add hint_S (hint_1.add hint_0)]; dsimp only [Pi.add_apply]
    rw [integral_add hint_1 hint_0, integral_const_mul, integral_const_mul, hind1]
  have hmono := (integral_mono hint_est (hint_S.add (hint_1.add hint_0)) hpt).trans_eq hsum
  have hT0 : transferRiskReal (oracleSubsetWeightedEstimator n S) θ₀ P ≤
      2 * max (4 * Cτ) 1 * oracleRate d m h n τ := by
    obtain ⟨Sstar, hSstar, hSstar_eq⟩ := exists_oracleOptimalSubset d m h n τ
    have hrate := (oracleRateTerm_le_two_mul_tradeoffObj d m h n τ S).trans
      (mul_le_mul_of_nonneg_left ((hopt.2.2.1.1 Sstar hSstar).trans
        ((tradeoffObj_le_oracleRateTerm d m h n τ Sstar).trans_eq hSstar_eq)) zero_le_two)
    exact (oracleSubsetWeightedEstimator_transferRiskReal_le_of_mem_separatedTransferClass hP
      hopt.1).trans ((mul_le_mul_of_nonneg_left hrate
      (zero_le_one.trans (le_max_right _ _))).trans_eq (by ring))
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans_le hm_ge1
  have hn0_pos : (0 : ℝ) < n 0 := by positivity
  have hNtot_ge : (n 0 : ℝ) ≤ N_tot :=
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ 0)
  have hNtot_pos : 0 < N_tot := hn0_pos.trans_le hNtot_ge
  have hdt_le : (d : ℝ) * τ ^ 2 ≤ (n 0 : ℝ) := (div_le_one hn0_pos).mp hqual
  let R : ℝ := (m : ℝ) * N_tot / ((d : ℝ) * τ ^ 2); let E : ℝ := α * (d : ℝ) * Real.log (n 0 : ℝ)
  have hm_le_R : (m : ℝ) ≤ R := by
    dsimp only [R]; rw [le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hdt_le.trans hNtot_ge) hm_pos.le
  have hN_le_R : N_tot / (n 0 : ℝ) ≤ R :=
    (div_le_div_of_nonneg_left hNtot_pos.le (by positivity) hdt_le).trans
      ((le_mul_of_one_le_left (by positivity) hm_ge1).trans_eq (by dsimp [R]; ring))
  have hlogn0_gt : 1 / 2 < Real.log (n 0 : ℝ) := (lt_trans (by norm_num)
    Real.log_two_gt_d9).trans_le (Real.log_le_log zero_lt_two (by exact_mod_cast hn0))
  have hR_pos : 0 < R := hm_pos.trans_le hm_le_R
  have h4logR_le : 4 * Real.log R ≤ E := by
    have h1 := (div_le_iff₀ (mul_pos hd_pos (by linarith only [hlogn0_gt]))).mp
      ((le_max_left _ _).trans hα)
    linarith only [h1, show α * ((d : ℝ) * Real.log (n 0 : ℝ)) = E by ring]
  have hRpow : ∀ (k : ℕ) (c : ℝ), (k : ℝ) * Real.log R ≤ c → R ^ k ≤ Real.exp c := fun k c hk ↦ by
    rw [← Real.exp_log hR_pos, ← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr hk
  have hn0_exp : (n 0 : ℝ) ^ (α * (d : ℝ)) = Real.exp E := by
    rw [Real.rpow_def_of_pos hn0_pos]; congr 1; ring
  have hP_bad := prob_testThenCombineSet_ne_le hd hn0 hα_ge1 hh hκ hP
  have hpool : (d : ℝ) * τ ^ 2 / N_tot ≤ oracleRate d m h n τ :=
    oracleRate_ge_allPooled d m h hn τ
  have hc₁_nn : 0 ≤ c₁ := (by norm_num : (0 : ℝ) ≤ 9).trans (le_max_left _ _)
  have hlogN_nn : 0 ≤ Real.log N_tot :=
    Real.log_nonneg ((by exact_mod_cast hn 0 : (1 : ℝ) ≤ n 0).trans hNtot_ge)
  have hT1 : A * P.real E_bad ≤ 24 * c₁ ^ 2 * oracleRate d m h n τ := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hα_logn0 : α * Real.log (n 0 : ℝ) ≤ 4 * Real.exp ((1 / 4 : ℝ) * E) := by
      have hE_le : α * Real.log (n 0 : ℝ) ≤ E := by
        dsimp only [E]; nlinarith only [mul_nonneg hα_pos.le (by linarith only [hlogn0_gt] :
          0 ≤ Real.log (n 0 : ℝ)), hd1]
      linarith only [hE_le, Real.add_one_le_exp ((1 / 4 : ℝ) * E)]
    have hα_le : α ≤ 8 * Real.exp ((1 / 4 : ℝ) * E) := by
      nlinarith only [hα_logn0, hlogn0_gt, hα_pos]
    have hlogN : Real.log N_tot ≤ Real.log (n 0 : ℝ) + R := by
      rw [show N_tot = (n 0 : ℝ) * (N_tot / (n 0 : ℝ)) by field_simp [hn0_pos.ne'],
        Real.log_mul hn0_pos.ne' (div_pos hNtot_pos hn0_pos).ne']
      linarith only [Real.log_le_sub_one_of_pos (div_pos hNtot_pos hn0_pos), hN_le_R]
    have hm2N_le : (m : ℝ) ^ 2 * (N_tot / (n 0 : ℝ)) ≤ R ^ 2 := by
      have hmN : (m : ℝ) * N_tot / (n 0 : ℝ) ≤ R :=
        div_le_div_of_nonneg_left (mul_nonneg hm_pos.le hNtot_pos.le) (by positivity) hdt_le
      nlinarith only [hmN, hm_pos, hm_le_R, show (m : ℝ) ^ 2 * (N_tot / (n 0 : ℝ)) =
        (m : ℝ) * ((m : ℝ) * N_tot / (n 0 : ℝ)) by ring]
    have hnum_le : (m : ℝ) ^ 2 * (N_tot / (n 0 : ℝ)) * (α * Real.log N_tot) ≤
        12 * (n 0 : ℝ) ^ (α * (d : ℝ)) := by
      have hR3 : R ^ 3 ≤ Real.exp ((3 / 4 : ℝ) * E) :=
        hRpow 3 _ (by push_cast; linarith only [h4logR_le])
      have hR23 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ (hm_ge1.trans hm_le_R) (by norm_num)
      have h1 : (m : ℝ) ^ 2 * (N_tot / (n 0 : ℝ)) * (α * Real.log N_tot) ≤
          R ^ 2 * (α * Real.log (n 0 : ℝ)) + R ^ 3 * α :=
        (mul_le_mul hm2N_le (mul_le_mul_of_nonneg_left hlogN hα_pos.le) (by positivity)
          (by positivity)).trans_eq (by ring)
      have h2 : R ^ 2 * (α * Real.log (n 0 : ℝ)) + R ^ 3 * α ≤
          12 * R ^ 3 * Real.exp ((1 / 4 : ℝ) * E) := by
        linarith only [mul_le_mul hR23 hα_logn0 (by positivity) (by positivity),
          mul_le_mul_of_nonneg_left hα_le (by positivity : 0 ≤ R ^ 3)]
      have h3 : 12 * R ^ 3 * Real.exp ((1 / 4 : ℝ) * E) ≤ 12 * (n 0 : ℝ) ^ (α * (d : ℝ)) := by
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR3 (by norm_num))
          (Real.exp_nonneg _)).trans_eq ?_
        rw [mul_assoc, ← Real.exp_add, hn0_exp]; ring_nf
      exact h1.trans (h2.trans h3)
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hAP : A * P.real E_bad ≤ 24 * c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / N_tot) := by
      refine (mul_le_mul_of_nonneg_left hP_bad hA_nn).trans ?_
      rw [show A * ((m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ))) = 2 * c₁ ^ 2 * ((d : ℝ) * τ ^ 2 / N_tot) *
          ((m : ℝ) ^ 2 * (N_tot / (n 0 : ℝ)) * (α * Real.log N_tot) / (n 0 : ℝ) ^ (α * (d : ℝ)))
          by dsimp only [A]; field_simp [hn0_pos.ne', hNtot_pos.ne',
            (Real.rpow_pos_of_pos hn0_pos _).ne']]
      exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.rpow_pos_of_pos hn0_pos _)).mpr
        hnum_le) (by positivity)).trans_eq (by ring)
    exact (hAP.trans (mul_le_mul_of_nonneg_left hpool (by positivity))).trans_eq (by ring)
  have hT2 : 2 * ∫ ω, E_bad.indicator (fun ω ↦ ‖ω 0 - θ₀‖ ^ 2) ω ∂P ≤
      2 * Real.sqrt (32 * Cτ) * oracleRate d m h n τ := by
    have hg4 : Integrable (fun ω ↦ (‖ω 0 - θ₀‖ ^ 2) ^ 2) P := by
      simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 from rfl, θ₀, targetMean_def] using
        integrable_norm_sub_pow_four_of_mem_transferClass hP_tc 0
    have hcs := (integral_indicator_sq_le hE_meas (fun ω ↦ sq_nonneg ‖ω 0 - θ₀‖)
      (((measurable_pi_apply 0).sub measurable_const).norm.pow_const 2).aemeasurable hg4).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 from rfl, θ₀, targetMean_def] using
          integral_norm_sub_pow_four_le_of_mem_separatedTransferClass hP 0)) (Real.sqrt_nonneg _))
    have hmN2_le : (m : ℝ) * (N_tot / (n 0 : ℝ)) ^ 2 ≤ (n 0 : ℝ) ^ (α * (d : ℝ)) := by
      rw [hn0_exp]
      have hR14 : R * R ^ 2 ≤ R ^ 4 :=
        (show R * R ^ 2 = R ^ 3 by ring) ▸ pow_le_pow_right₀ (hm_ge1.trans hm_le_R) (by norm_num)
      exact (mul_le_mul hm_le_R (pow_le_pow_left₀ (by positivity) hN_le_R 2) (by positivity)
        (by positivity)).trans (hR14.trans (hRpow 4 E (by push_cast; exact h4logR_le)))
    have hprod_le : Real.sqrt (P.real E_bad) *
        Real.sqrt (32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2) ≤
        Real.sqrt (32 * Cτ) * ((d : ℝ) * τ ^ 2 / N_tot) := by
      rw [show 32 * Cτ * (d : ℝ) ^ 2 * (τ ^ 2 / (n 0 : ℝ)) ^ 2 =
          (32 * Cτ) * ((d : ℝ) * τ ^ 2 / (n 0 : ℝ)) ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hratio : Real.sqrt ((m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ))) * (N_tot / (n 0 : ℝ)) ≤ 1 := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ N_tot / (n 0 : ℝ)),
          ← Real.sqrt_mul (by positivity), div_mul_eq_mul_div]
        exact (Real.sqrt_le_sqrt ((div_le_one (Real.rpow_pos_of_pos hn0_pos _)).mpr
          hmN2_le)).trans_eq Real.sqrt_one
      refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hP_bad) (by positivity)).trans ?_
      rw [show Real.sqrt ((m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ))) * (Real.sqrt (32 * Cτ) *
          ((d : ℝ) * τ ^ 2 / (n 0 : ℝ))) = Real.sqrt (32 * Cτ) * ((d : ℝ) * τ ^ 2 / N_tot) *
          (Real.sqrt ((m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ))) * (N_tot / (n 0 : ℝ))) by
          field_simp [hNtot_pos.ne', hn0_pos.ne']]
      exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (mul_one _)
    exact (mul_le_mul_of_nonneg_left ((hcs.trans hprod_le).trans
      (mul_le_mul_of_nonneg_left hpool (Real.sqrt_nonneg _))) zero_le_two).trans_eq (by ring)
  rw [transferRiskReal_def, testThenCombineCalibMSEConst_apply]
  rw [transferRiskReal_def] at hT0; dsimp only [c₁] at hT1
  change ∫ ω, ‖est ω - θ₀‖ ^ 2 ∂P ≤ _; linarith only [hmono, hT0, hT1, hT2]

/-- Joint intended-domain non-vacuity witness at `d = 4, m = 2, S = {0, 1}, n = 100, τ = 1,
Cτ = 1`: exhibits a concrete `h ∈ configSetH`, separated independent Gaussian law
`P ∈ separatedTransferClass`, and `α = 2` satisfying both `testThenCombine_recovery_prob_ge`
and `testThenCombine_mse_le`. -/
theorem testThenCombine_gaussian_witness :
    let d : ℕ := 4
    let m : ℕ := 2
    let S : Finset (Fin 3) := {0, 1}
    let n : Fin 3 → ℕ := fun _ ↦ 100
    let τ : ℝ := 1
    let Cτ : ℝ := 1
    let h : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 10 else 1 / 2
    let α : ℝ := 2
    let κ : ℝ := testThenCombineCalibSep m n Cτ α
    let θ : Fin 3 → EuclideanSpace ℝ (Fin d) :=
      fun k ↦ if k = 2 then ((κ + 1) / 5) • EuclideanSpace.single 0 1 else 0
    let P : Measure (Fin 3 → EuclideanSpace ℝ (Fin d)) :=
      Measure.pi fun k ↦ multivariateGaussian (θ k) ((1 / 100 : ℝ) • 1)
    h ∈ configSetH d m S n τ ∧
      P ∈ separatedTransferClass d m S h n τ Cτ κ ∧
      1 - (m : ℝ) / (n 0 : ℝ) ^ (α * (d : ℝ)) ≤
        P.real {ω | testThenCombineSet (testThenCombineCalibScale Cτ) d m n τ α ω = S} ∧
      transferRiskReal (testThenCombineEstimator (testThenCombineCalibScale Cτ) d m n τ α)
          (targetMean P) P ≤
        testThenCombineCalibMSEConst Cτ * oracleRate d m h n τ := by
  intro d m S n τ Cτ h α κ θ P
  have h1S : (1 : Fin 3) ∈ S := by decide
  have hh_mem : h ∈ configSetH d m S n τ := by
    rw [mem_configSetH_iff, ite_eq_right_iff.mpr fun h0 ↦ absurd (h0 ▸ h1S) (by decide)]
    refine ⟨{0}, 1 / 10, (mem_configSetH_T_iff _ _ _ _ _ _ _ _).mpr
      ⟨by simp, ⟨by decide, fun hs ↦ absurd (hs h1S) (by decide)⟩,
        by norm_num, ?_, fun k ↦ ?_⟩⟩
    · rw [show (d : ℝ) / ∑ k ∈ ({0} : Finset (Fin 3)), (n k : ℝ) = (1 / 5) ^ 2 by
        norm_num [d, n], Real.sqrt_sq (by norm_num)]; norm_num [τ]
    · fin_cases k
      · exact ⟨by simp [h], fun hk ↦ absurd hk (by decide), fun _ ↦ by simp [h],
          fun hk ↦ absurd h1S hk⟩
      · refine ⟨by simp [h], fun hk ↦ absurd hk (by decide),
          fun hk ↦ absurd (Finset.mem_sdiff.mp hk).1 (by decide), fun _ ↦ ?_⟩
        rw [show ∑ j ∈ S, (n j : ℝ) = 200 by
          dsimp [S]; rw [Finset.sum_pair (by decide)]; norm_num [n]]
        dsimp [h, d, τ]; rw [one_mul]
        exact max_lt (by norm_num) ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have hκ_pos : 0 < κ := by
    have hlog100 := Real.log_pos (by norm_num : (1 : ℝ) < 100)
    have hc₁_pos : 0 < testThenCombineCalibScale Cτ :=
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    dsimp only [κ]; rw [testThenCombineCalibSep_apply, show Finset.univ.sup'
      Finset.univ_nonempty n = 100 from le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' n (Finset.mem_univ 0))]; positivity
  have hP_sep : P ∈ separatedTransferClass d m S h n τ Cτ κ := by
    rw [show P = Measure.pi fun k ↦ multivariateGaussian (θ k) ((τ ^ 2 / (n k : ℝ)) • 1) from
      congrArg Measure.pi (funext fun k ↦ by simp [τ, n])]
    refine pi_multivariateGaussian_mem_separatedTransferClass (by norm_num [τ])
      (by norm_num [Cτ]) hκ_pos (fun k ↦ by simp [n]) (fun k hkS ↦ ?_) (fun k hkS ↦ ?_)
    · fin_cases k
      · change ‖θ 1 - θ 0‖ ≤ h 0; simp [θ, h]
      · exact absurd hkS (by decide)
    · fin_cases k
      · exact absurd h1S hkS
      · change _ < ‖θ 2 - θ 0‖
        have hnorm : ‖θ 2 - θ 0‖ = (κ + 1) / 5 := by
          rw [show θ 2 - θ 0 = ((κ + 1) / 5) • EuclideanSpace.single 0 1 by simp [θ], norm_smul,
            Real.norm_of_nonneg (by linarith)]; simp
        have hsqrt : Real.sqrt ((4 : ℝ) / 100) = 1 / 5 := by
          rw [show (4 : ℝ) / 100 = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        simp only [d, τ, n, Nat.cast_ofNat, hnorm, hsqrt, max_self, mul_one]; linarith
  have hα : max (4 * Real.log ((m : ℝ) * (∑ k : Fin (m + 1), (n k : ℝ)) / ((d : ℝ) * τ ^ 2)) /
      ((d : ℝ) * Real.log (n 0 : ℝ))) 1 ≤ α := by
    refine max_le ?_ (by norm_num [α])
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 100)
    have h150 : Real.log 150 ≤ 2 * Real.log 100 := by
      rw [show (2 : ℝ) * Real.log 100 = ((2 : ℕ) : ℝ) * Real.log 100 by norm_num, ← Real.log_pow]
      exact Real.log_le_log (by norm_num) (by norm_num)
    rw [show (m : ℝ) * (∑ k : Fin (m + 1), (n k : ℝ)) / ((d : ℝ) * τ ^ 2) = 150 by
      norm_num [m, d, τ, n], show (n 0 : ℝ) = 100 by norm_num [n],
      show (d : ℝ) = 4 by norm_num [d], div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hh_mem, hP_sep, testThenCombine_recovery_prob_ge (by norm_num [d]) (by norm_num [n])
      (by norm_num [α]) hh_mem le_rfl hP_sep,
    testThenCombine_mse_le (by norm_num [d]) (by norm_num [m]) (by norm_num [n]) hh_mem
      (by norm_num [d, τ, n]) hα le_rfl hP_sep⟩

end AdaptationTheorem

end Papers.arxiv_2605_09471

end
