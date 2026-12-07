module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry,
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20409.ProblemBounds

import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Topology.Instances.Matrix

/-!
# Markov Conditional Expectations and Weighted Geometric Poisson MSE Bounds

This module formalizes the Markovian martingale-difference identities and the weighted geometric
Poisson-equation noise bounds (Lemma 2) from Appendix E of Djamel
Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic
Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`):

- **Measurability and integrability along the natural filtration**:
  `Papers.arxiv_2609_20409.measurable_comp_prod`,
  `Papers.arxiv_2609_20409.continuous_avgField`,
  `Papers.arxiv_2609_20409.measurable_eval_succ`,
  `Papers.arxiv_2609_20409.integrable_eval_succ_succ`, and
  `Papers.arxiv_2609_20409.norm_kernel_drift_le`.
- **Martingale-difference vanishing identities**:
  `Papers.arxiv_2609_20409.poisson_mds_vec_integral_zero` and
  `Papers.arxiv_2609_20409.poisson_mds_inner_integral_zero`.
- **Lemma 2**:
  `Papers.arxiv_2609_20409.lemma_poisson_mse_fast` and
  `Papers.arxiv_2609_20409.lemma_poisson_mse_slow`.

## Source correspondence

- Appendix E, Lemma 2 (`Sections/Appendix_Sections/lemmas.tex:41, 74-78`):
  `poisson_mds_vec_integral_zero`, `poisson_mds_inner_integral_zero`,
  `lemma_poisson_mse_fast`, `lemma_poisson_mse_slow`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 3. Markov Conditional Expectation and Poisson MSE Bounds -/

section PoissonMSE

/-- Joint measurability of `ω ↦ F (x ω) (y ω)` for continuous `F` on product Euclidean space. -/
theorem measurable_comp_prod {ι_x ι_y E Ω : Type*} [Finite ι_x] [Finite ι_y]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} {x : Ω → EuclideanSpace ℝ ι_x} {y : Ω → EuclideanSpace ℝ ι_y}
    (F : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → E)
    (hF : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ F p.1 p.2))
    (hx : Measurable[m] x) (hy : Measurable[m] y) :
    Measurable[m] (fun ω ↦ F (x ω) (y ω)) := by
  rcases nonempty_fintype ι_x with ⟨_⟩; rcases nonempty_fintype ι_y with ⟨_⟩
  exact Measurable.comp (mβ := inferInstance) hF.measurable (hx.prodMk hy)

private lemma measurable_kernel_eval_stepSigmaAlgebra {ι_x ι_y Ξ Ω : Type*}
    [Finite Ξ] [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hK_meas : ∀ ξ₀ ξ',
      Measurable (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2 ξ₀ ξ'))
    (j : ℕ) (ξ' : Ξ) :
    Measurable[stepSigmaAlgebra x y ξ (j + 1)]
      (fun ω ↦ K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ') := by
  rcases nonempty_fintype Ξ with ⟨_⟩
  let ℱ := stepSigmaAlgebra x y ξ (j + 1)
  have hsum : (fun ω ↦ K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ') =
      fun ω ↦ ∑ ξ₀ : Ξ, Set.indicator {ω' | ξ (j + 1) ω' = ξ₀} (fun _ ↦ (1 : ℝ)) ω *
        K (x (j + 1) ω) (y (j + 1) ω) ξ₀ ξ' := by
    ext ω; rw [Finset.sum_eq_single (ξ (j + 1) ω)] <;> simp +contextual [Ne.symm]
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun ξ₀ _ ↦ ?_
  have hind : Measurable[ℱ] (Set.indicator {ω' | ξ (j + 1) ω' = ξ₀} (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator ((measurable_noise_succ_stepSigmaAlgebra x y ξ j)
      (measurableSet_singleton ξ₀))
  exact hind.mul ((hK_meas ξ₀ ξ').comp ((measurable_fast_stepSigmaAlgebra x y ξ (j + 1)).prodMk
    (measurable_slow_stepSigmaAlgebra x y ξ (j + 1))))

/-- Continuity of the stationary averaged field `(x, y) ↦ ∑ ξ', π_{(x,y)}(ξ') • φ(x, y, ξ')`. -/
theorem continuous_avgField {ι_x ι_y ι_d Ξ : Type*} [Finite ι_d] [Fintype Ξ]
    [DecidableEq Ξ] {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x y, (K x y).IsUnichain}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    (hK_cont : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2))
    (hφ_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ φ p.1 p.2 ξ')) :
    Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      ∑ ξ' : Ξ, (hK p.1 p.2).stationary ξ' • φ p.1 p.2 ξ') := by
  rcases nonempty_fintype ι_d with ⟨_⟩
  refine continuous_sum_univ fun ξ' ↦ ?_
  have hstat : Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
      (hK p.1 p.2).stationary ξ') := by
    have hst : (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦
        (hK p.1 p.2).stationary ξ') = fun p ↦ ∑ a : Ξ, shiftedInv K p.1 p.2 a ξ' := by
      ext p
      have hm := congrFun (congrFun (hK p.1 p.2).ones_mul_one_sub_add_ones_inv ξ') ξ'
      simpa [Matrix.IsUnichain.stationaryMatrix_apply, Matrix.mul_apply, shiftedInv_def] using
        hm.symm
    rw [hst]
    exact continuous_sum_univ fun a ↦
      (continuous_apply ξ').comp ((continuous_apply a).comp (continuous_shiftedInv hK hK_cont))
  exact hstat.smul (hφ_cont ξ')

/-- Measurability of `ω ↦ φ (x j ω) (y j ω) (ξ (j + 1) ω)` on a finite noise space `Ξ`. -/
theorem measurable_eval_succ {ι_x ι_y ι_d Ξ Ω : Type*} [Finite ι_d] [Finite Ξ]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hφ_meas : ∀ ξ',
      Measurable (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ φ p.1 p.2 ξ'))
    (j : ℕ) : Measurable (fun ω ↦ φ (x j ω) (y j ω) (ξ (j + 1) ω)) := by
  rcases nonempty_fintype ι_d with ⟨_⟩; rcases nonempty_fintype Ξ with ⟨_⟩
  have hd : (fun ω ↦ φ (x j ω) (y j ω) (ξ (j + 1) ω)) =
      fun ω ↦ ∑ ξ' : Ξ, Set.indicator {ω' | ξ (j + 1) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω •
        φ (x j ω) (y j ω) ξ' := by
    ext ω; rw [Finset.sum_eq_single (ξ (j + 1) ω)] <;> simp +contextual [Ne.symm]
  rw [hd]
  refine Finset.measurable_sum Finset.univ fun ξ' _ ↦ ?_
  have h1 : Measurable (fun ω ↦ Set.indicator {ω' | ξ (j + 1) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω) :=
    measurable_const.indicator ((hξ (j + 1)) (measurableSet_singleton ξ'))
  have h2 : Measurable (fun ω ↦ φ (x j ω) (y j ω) ξ') :=
    (hφ_meas ξ').comp ((hx j).prodMk (hy j))
  exact h1.smul h2

/-- Integrability of `ω ↦ v ω (ξ (j + 2) ω)` under a finite measure when `v` is uniformly
almost-surely bounded and `ℱ_{j+1}`-measurable. -/
theorem integrable_eval_succ_succ {ι_x ι_y ι_d Ξ Ω : Type*}
    [Fintype ι_d] [Finite Ξ]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (j : ℕ)
    (hv_meas : ∀ ξ' : Ξ, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (fun ω ↦ v ω ξ'))
    {C : ℝ} (hC : ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ C) :
    Integrable (fun ω ↦ v ω (ξ (j + 2) ω)) μ := by
  rcases nonempty_fintype Ξ with ⟨_⟩
  have hC0 : 0 ≤ max 0 C := le_max_left 0 C
  have hdecomp : (fun ω ↦ v ω (ξ (j + 2) ω)) =
      fun ω ↦ ∑ ξ' : Ξ, Set.indicator {ω' | ξ (j + 2) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω • v ω ξ' := by
    ext ω; rw [Finset.sum_eq_single (ξ (j + 2) ω)] <;> simp +contextual [Ne.symm]
  rw [hdecomp]
  refine integrable_finsetSum Finset.univ fun ξ' _ ↦ Integrable.mono' (integrable_const (max 0 C))
    (((integrable_const (1 : ℝ)).indicator
      ((hξ (j + 2)) (measurableSet_singleton ξ'))).aestronglyMeasurable.smul
      ((hv_meas ξ').mono (stepSigmaAlgebra_le hx hy hξ (j + 1)) le_rfl).aestronglyMeasurable) ?_
  filter_upwards [hC ξ'] with ω hω
  rw [norm_smul, Real.norm_eq_abs]
  by_cases hmem : ξ (j + 2) ω = ξ'
  · simp [hmem, hω.trans (le_max_right 0 C)]
  · simp [hmem, hC0]

section CondExpMDS

variable {ι_x ι_y ι_d Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype ι_d] [Fintype Ξ]
  [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
  {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
  {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ} {L_K : ℝ}

private lemma condExp_eval_succ_succ
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (j : ℕ)
    (hv_meas : ∀ ξ' : Ξ, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (fun ω ↦ v ω ξ'))
    {C : ℝ} (hC : ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ C) :
    μ[fun ω ↦ v ω (ξ (j + 2) ω) | stepSigmaAlgebra x y ξ (j + 1)] =ᵐ[μ]
      fun ω ↦ ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ' := by
  let ℱ := stepSigmaAlgebra x y ξ (j + 1)
  have hm : ℱ ≤ mΩ := stepSigmaAlgebra_le hx hy hξ (j + 1)
  have hC0 : 0 ≤ max 0 C := le_max_left 0 C
  let B : EuclideanSpace ℝ ι_d →L[ℝ] ℝ →L[ℝ] EuclideanSpace ℝ ι_d :=
    (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have hind_meas (ξ' : Ξ) : @MeasurableSet Ω mΩ {ω | ξ (j + 2) ω = ξ'} :=
    (hξ (j + 2)) (measurableSet_singleton ξ')
  have hterm_int (ξ' : Ξ) :
      Integrable (fun ω ↦
        Set.indicator {ω' | ξ (j + 2) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω • v ω ξ') μ := by
    refine Integrable.mono' (integrable_const (max 0 C))
      (((integrable_const (1 : ℝ)).indicator (hind_meas ξ')).aestronglyMeasurable.smul
        ((hv_meas ξ').mono hm le_rfl).aestronglyMeasurable) ?_
    filter_upwards [hC ξ'] with ω hω
    rw [norm_smul, Real.norm_eq_abs]
    by_cases hmem : ξ (j + 2) ω = ξ'
    · simp [hmem, hω.trans (le_max_right 0 C)]
    · simp [hmem, hC0]
  have hdecomp : (fun ω ↦ v ω (ξ (j + 2) ω)) =
      ∑ ξ' : Ξ, fun ω ↦ Set.indicator {ω' | ξ (j + 2) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω • v ω ξ' := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (ξ (j + 2) ω)] <;> simp +contextual [Ne.symm]
  rw [hdecomp]
  refine (condExp_finsetSum (fun ξ' _ ↦ hterm_int ξ') ℱ).trans ?_
  have hterm_ae (ξ' : Ξ) :
      (μ[fun ω ↦ Set.indicator {ω' | ξ (j + 2) ω' = ξ'} (fun _ ↦ (1 : ℝ)) ω • v ω ξ' | ℱ])
        =ᵐ[μ] fun ω ↦ K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ' := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound B hm
      (hv_meas ξ').stronglyMeasurable ((integrable_const (1 : ℝ)).indicator (hind_meas ξ'))
      (max 0 C) (by filter_upwards [hC ξ'] with ω hω; exact hω.trans (le_max_right 0 C))
    have hmark : μ[Set.indicator {ω | ξ (j + 2) ω = ξ'} (fun _ ↦ (1 : ℝ)) | ℱ] =ᵐ[μ]
        fun ω ↦ K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' :=
      hA2.2.2.2 (j + 1) (Nat.le_add_left 1 j) ξ'
    filter_upwards [hpull, hmark] with ω hω1 hω2
    change (μ[fun ω' ↦ B (v ω' ξ')
      (Set.indicator {ω'' | ξ (j + 2) ω'' = ξ'} (fun _ ↦ (1 : ℝ)) ω') | ℱ]) ω = _
    rw [hω1]; simp [B, hω2]
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null fun ξ' ↦ ae_iff.mp (hterm_ae ξ'))
  simp only [Set.mem_ofPred_eq, Finset.sum_apply, Set.mem_iUnion] at hω ⊢
  by_contra hall; push Not at hall
  exact hω (Finset.sum_congr rfl fun ξ' _ ↦ hall ξ')

private lemma expected_next_step_meas_and_bdd
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (j : ℕ)
    (hv_meas : ∀ ξ' : Ξ, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (fun ω ↦ v ω ξ'))
    {C : ℝ} (hC : ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ C) :
    let E_next : Ω → EuclideanSpace ℝ ι_d :=
      fun ω ↦ ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ'
    Measurable[stepSigmaAlgebra x y ξ (j + 1)] E_next ∧
      (∀ᵐ ω ∂μ, ‖E_next ω‖ ≤ max 0 C) ∧ Integrable E_next μ := by
  dsimp only
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hmeas : Measurable[stepSigmaAlgebra x y ξ (j + 1)]
      (fun ω ↦ ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ') :=
    Finset.measurable_sum Finset.univ fun ξ' _ ↦
      (measurable_kernel_eval_stepSigmaAlgebra
        (fun ξ₀ ξ₁ ↦ ((continuous_apply ξ₁).comp ((continuous_apply ξ₀).comp hK_cont)).measurable)
        j ξ').smul (hv_meas ξ')
  have hbdd : ∀ᵐ ω ∂μ,
      ‖∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ'‖ ≤ max 0 C := by
    filter_upwards [ae_all_iff.mpr hC] with ω hω
    have hst := (hA2.2.1 (x (j + 1) ω) (y (j + 1) ω)).isStochasticMatrix
    exact norm_sum_probDist_smul_le (isProbDist_iff.mpr ⟨hst.nonneg _, hst.row_sum _⟩)
      fun ξ' ↦ (hω ξ').trans (le_max_right 0 C)
  exact ⟨hmeas, hbdd, Integrable.mono' (integrable_const (max 0 C))
    (hmeas.mono (stepSigmaAlgebra_le hx hy hξ (j + 1)) le_rfl).aestronglyMeasurable hbdd⟩

/-- Martingale-difference vector expectation vanishing for one-step Markovian transitions at
`stepSigmaAlgebra x y ξ (j + 1)`. -/
theorem poisson_mds_vec_integral_zero
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (j : ℕ)
    (hv_meas : ∀ ξ' : Ξ, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (fun ω ↦ v ω ξ'))
    (hv_bdd : ∃ C : ℝ, ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ C) :
    ∫ ω, (v ω (ξ (j + 2) ω) -
      ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ') ∂μ = 0 := by
  obtain ⟨C, hC⟩ := hv_bdd
  have hm := stepSigmaAlgebra_le hx hy hξ (j + 1)
  rw [integral_sub (integrable_eval_succ_succ hx hy hξ j hv_meas hC)
    (expected_next_step_meas_and_bdd hx hy hξ hA2 j hv_meas hC).2.2,
    ← integral_condExp hm, integral_congr_ae (condExp_eval_succ_succ hx hy hξ hA2 j hv_meas hC),
    sub_self]

/-- Martingale-difference inner-product expectation vanishing for one-step Markovian transitions
at `stepSigmaAlgebra x y ξ (j + 1)`. -/
theorem poisson_mds_inner_integral_zero
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    {u : Ω → EuclideanSpace ℝ ι_d} {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (j : ℕ)
    (hu_meas : Measurable[stepSigmaAlgebra x y ξ (j + 1)] u)
    (hu_bdd : ∃ C_u : ℝ, ∀ᵐ ω ∂μ, ‖u ω‖ ≤ C_u)
    (hv_meas : ∀ ξ' : Ξ, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (fun ω ↦ v ω ξ'))
    (hv_bdd : ∃ C_v : ℝ, ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ C_v) :
    ∫ ω, ⟪u ω, v ω (ξ (j + 2) ω) -
      ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ'⟫_ℝ ∂μ = 0 := by
  obtain ⟨C_u, hCu⟩ := hu_bdd; obtain ⟨C_v, hCv⟩ := hv_bdd
  let ℱ := stepSigmaAlgebra x y ξ (j + 1)
  have hm : ℱ ≤ mΩ := stepSigmaAlgebra_le hx hy hξ (j + 1)
  have hv_int := integrable_eval_succ_succ hx hy hξ j hv_meas hCv
  obtain ⟨_, hE_bdd, hE_int⟩ := expected_next_step_meas_and_bdd hx hy hξ hA2 j hv_meas hCv
  let Cu' := max 0 C_u
  have hCu' : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ Cu' := by
    filter_upwards [hCu] with ω hω; exact hω.trans (le_max_right 0 C_u)
  have h1_int : Integrable (fun ω ↦ ⟪u ω, v ω (ξ (j + 2) ω)⟫_ℝ) μ := by
    refine Integrable.mono' (integrable_const (Cu' * max 0 C_v))
      ((hu_meas.mono hm le_rfl).aestronglyMeasurable.inner hv_int.aestronglyMeasurable) ?_
    filter_upwards [hCu', ae_all_iff.mpr hCv] with ω h1 h2
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 ((h2 _).trans (le_max_right 0 C_v))
      (norm_nonneg _) (le_max_left 0 C_u))
  have h2_int : Integrable
      (fun ω ↦ ⟪u ω, ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ'⟫_ℝ) μ := by
    refine Integrable.mono' (integrable_const (Cu' * max 0 C_v))
      ((hu_meas.mono hm le_rfl).aestronglyMeasurable.inner hE_int.aestronglyMeasurable) ?_
    filter_upwards [hCu', hE_bdd] with ω h1 h2
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (le_max_left 0 C_u))
  have hce : (μ[fun ω ↦ ⟪u ω, v ω (ξ (j + 2) ω)⟫_ℝ | ℱ]) =ᵐ[μ]
      fun ω ↦ ⟪u ω, ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' • v ω ξ'⟫_ℝ := by
    have hpull := condExp_stronglyMeasurable_bilin_of_bound (innerSL ℝ) hm
      hu_meas.stronglyMeasurable hv_int Cu' hCu'
    filter_upwards [hpull, condExp_eval_succ_succ hx hy hξ hA2 j hv_meas hCv] with ω h1 h2
    change (μ[fun ω' ↦ innerSL ℝ (u ω') (v ω' (ξ (j + 2) ω')) | ℱ]) ω = _
    rw [h1, innerSL_apply_apply ℝ, h2]
  simp_rw [inner_sub_right]
  rw [integral_sub h1_int h2_int, ← integral_condExp hm, integral_congr_ae hce, sub_self]

end CondExpMDS

private lemma sum_range_succ_shift (b : ℕ → ℝ) (q : ℝ) (k : ℕ) :
    ∑ x ∈ Finset.range (k + 1), q ^ (k + 1 - x) * b x =
      q * ∑ x ∈ Finset.range (k + 1), q ^ (k - x) * b x := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx ↦ by
    rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)), pow_succ', mul_assoc]

private lemma mul_geom_sum_range_succ_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) ≤ 1 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · have hsum : (∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j)) * r = 1 - (1 - r) ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        have hs := sum_range_succ_shift (fun _ ↦ (1 : ℝ)) (1 - r) k
        simp only [mul_one] at hs; rw [hs]; linear_combination (1 - r) * ih
    have hpow : 0 ≤ (1 - r) ^ (k + 1) := pow_nonneg (by linarith) _
    linarith [mul_comm r (∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j))]

private lemma weighted_telescoping_sum_bound {a : ℕ → ℝ} {r M_ξ : ℝ} (k : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hM : 0 ≤ M_ξ) (ha : ∀ m ≤ k + 1, |a m| ≤ M_ξ) :
    |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j)| ≤
      M_ξ * ((3 - r) / (1 - r)) := by
  have hq_pos : 0 < 1 - r := by linarith
  have hid : (1 - r) * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j) =
      a (k + 1) - (1 - r) ^ (k + 1) * a 0 -
        r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1) := by
    induction k with
    | zero => simp; ring
    | succ k ih =>
      have hk := ih fun m hm ↦ ha m (Nat.le_succ_of_le hm)
      rw [Finset.sum_range_succ,
        Finset.sum_range_succ (f := fun j ↦ (1 - r) ^ (k + 1 - j) * a (j + 1)),
        sum_range_succ_shift (fun x ↦ a (x + 1) - a x) (1 - r) k,
        sum_range_succ_shift (fun x ↦ a (x + 1)) (1 - r) k]
      simp only [Nat.sub_self, pow_zero, one_mul, pow_succ]; linear_combination (1 - r) * hk
  have h1 : |a (k + 1)| ≤ M_ξ := ha (k + 1) le_rfl
  have h2 : |(1 - r) ^ (k + 1) * a 0| ≤ (1 - r) * M_ξ := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _), pow_succ']
    calc (1 - r) * (1 - r) ^ k * |a 0|
        ≤ (1 - r) * 1 * M_ξ := mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_one₀ hq_pos.le (by linarith)) hq_pos.le) (ha 0 (Nat.zero_le _)) (abs_nonneg _)
          (mul_nonneg hq_pos.le zero_le_one)
      _ = (1 - r) * M_ξ := by ring
  have hsum_le : |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)| ≤
      M_ξ * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) := by
    calc |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)|
        ≤ ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * M_ξ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hq_pos.le _)]
            exact mul_le_mul_of_nonneg_left (ha (j + 1) (Nat.succ_le_succ
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) (pow_nonneg hq_pos.le _))
      _ = M_ξ * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) := by rw [← Finset.sum_mul, mul_comm]
  have h3 : |r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)| ≤ M_ξ := by
    rw [abs_mul, abs_of_nonneg hr0]
    calc r * |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)|
        ≤ M_ξ * (r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j)) := by nlinarith
      _ ≤ M_ξ * 1 := mul_le_mul_of_nonneg_left (mul_geom_sum_range_succ_le hr0 hr1 k) hM
      _ = M_ξ := mul_one _
  have hprod : (1 - r) * |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j)| ≤
      M_ξ * (3 - r) := by
    calc (1 - r) * |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j)|
        = |(1 - r) * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j)| := by
          rw [abs_mul, abs_of_pos hq_pos]
      _ = |a (k + 1) - (1 - r) ^ (k + 1) * a 0 -
            r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)| := by rw [hid]
      _ ≤ M_ξ * (3 - r) := by
          linarith [abs_sub (a (k + 1) - (1 - r) ^ (k + 1) * a 0)
            (r * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * a (j + 1)),
            abs_sub (a (k + 1)) ((1 - r) ^ (k + 1) * a 0)]
  rw [mul_div_assoc', le_div_iff₀' hq_pos]; exact hprod

private lemma weighted_mds_reduction {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T MDS : ℕ → Ω → ℝ} {q R : ℝ} {k : ℕ}
    (hT : ∀ j, Integrable (T j) μ) (hMDS : ∀ j, Integrable (MDS j) μ)
    (hMDS0 : ∀ j, ∫ ω, MDS j ω ∂μ = 0)
    (hbound : ∀ᵐ ω ∂μ, |∑ j ∈ Finset.range (k + 1), q ^ (k - j) * (T j ω - MDS j ω)| ≤ R) :
    |∫ ω, ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * T j ω ∂μ| ≤ R := by
  have heq : (∫ ω, ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * T j ω ∂μ) =
      ∫ ω, ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * (T j ω - MDS j ω) ∂μ := by
    rw [integral_finsetSum (Finset.range (k + 1)) (f := fun j ω ↦ q ^ (k - j) * T j ω)
        (fun j _ ↦ (hT j).const_mul _),
      integral_finsetSum (Finset.range (k + 1)) (f := fun j ω ↦ q ^ (k - j) * (T j ω - MDS j ω))
        (fun j _ ↦ ((hT j).sub (hMDS j)).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, integral_sub (hT j) (hMDS j), hMDS0 j, sub_zero]
  rw [heq]
  have hint :
      Integrable (fun ω ↦ |∑ j ∈ Finset.range (k + 1), q ^ (k - j) * (T j ω - MDS j ω)|) μ :=
    (integrable_finsetSum _ fun j _ ↦ ((hT j).sub (hMDS j)).const_mul _).abs
  calc |∫ ω, ∑ j ∈ Finset.range (k + 1), q ^ (k - j) * (T j ω - MDS j ω) ∂μ|
      ≤ ∫ ω, |∑ j ∈ Finset.range (k + 1), q ^ (k - j) * (T j ω - MDS j ω)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _, R ∂μ := integral_mono_ae hint (integrable_const R) hbound
    _ = R := by simp [MeasureTheory.integral_const, probReal_univ]

/-- Kernel-drift bound `‖∑ ξ', K(x₂,y₂)(ξ₀,ξ') v(ξ') - ∑ ξ', K(x₁,y₁)(ξ₀,ξ') v(ξ')‖`. -/
theorem norm_kernel_drift_le {ι_x ι_y ι_d Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype ι_d] [Fintype Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ} {L_K M_v : ℝ}
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (x₁ x₂ : EuclideanSpace ℝ ι_x) (y₁ y₂ : EuclideanSpace ℝ ι_y) (ξ₀ : Ξ)
    {v : Ξ → EuclideanSpace ℝ ι_d} (hv : ∀ ξ', ‖v ξ'‖ ≤ M_v) :
    ‖(∑ ξ' : Ξ, K x₂ y₂ ξ₀ ξ' • v ξ') - (∑ ξ' : Ξ, K x₁ y₁ ξ₀ ξ' • v ξ')‖ ≤
      (Fintype.card Ξ : ℝ) * L_K * (‖x₂ - x₁‖ + ‖y₂ - y₁‖) * M_v := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ ξ' : Ξ, (K x₂ y₂ ξ₀ ξ' • v ξ' - K x₁ y₁ ξ₀ ξ' • v ξ')‖
      ≤ ∑ ξ' : Ξ, (L_K * (‖x₂ - x₁‖ + ‖y₂ - y₁‖)) * M_v := (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun ξ' _ ↦ by
          rw [← sub_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hK_lip x₂ x₁ y₂ y₁ ξ₀ ξ') (hv ξ') (norm_nonneg _)
            ((abs_nonneg _).trans (hK_lip x₂ x₁ y₂ y₁ ξ₀ ξ')))
    _ = (Fintype.card Ξ : ℝ) * L_K * (‖x₂ - x₁‖ + ‖y₂ - y₁‖) * M_v := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma single_step_poisson_decomp {ι_x ι_y ι_d Ξ : Type*} [Fintype ι_x] [Fintype ι_y]
    [Fintype ι_d] [Fintype Ξ] [DecidableEq Ξ]
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {L_K M_𝒮 M_ξ L_vφ U_bound D_step step_bound : ℝ}
    (hK_lip : ∀ x₁ x₂ y₁ y₂ ξ₁ ξ₂,
      |K x₁ y₁ ξ₁ ξ₂ - K x₂ y₂ ξ₁ ξ₂| ≤ L_K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hLK : 0 ≤ L_K) (hM𝒮 : 0 ≤ M_𝒮) (hLvφ : 0 ≤ L_vφ) (hU : 0 ≤ U_bound) (hD : 0 ≤ D_step)
    (x₀ x₁ : EuclideanSpace ℝ ι_x) (y₀ y₁ : EuclideanSpace ℝ ι_y)
    (u₀ u₁ : EuclideanSpace ℝ ι_d) (ξ₁ ξ₂ : Ξ)
    (hu_M𝒮 : ‖u₀‖ ≤ M_𝒮) (hu_U : ‖u₀‖ ≤ U_bound) (hdu : ‖u₀ - u₁‖ ≤ D_step)
    (hxy : ‖x₁ - x₀‖ + ‖y₁ - y₀‖ ≤ step_bound)
    (hv₀ : ∀ ξ', ‖poissonPotential K φ x₀ y₀ ξ'‖ ≤ M_ξ)
    (hv₁ : ‖poissonPotential K φ x₁ y₁ ξ₂‖ ≤ M_ξ)
    (hvlip : ‖poissonPotential K φ x₁ y₁ ξ₂ - poissonPotential K φ x₀ y₀ ξ₂‖ ≤
      L_vφ * (‖x₁ - x₀‖ + ‖y₁ - y₀‖)) :
    |⟪u₀, φ x₀ y₀ ξ₁ - ∑ ξ', (hK x₀ y₀).stationary ξ' • φ x₀ y₀ ξ'⟫_ℝ -
        ⟪u₀, poissonPotential K φ x₀ y₀ ξ₂ -
          ∑ ξ', K x₁ y₁ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ +
        (⟪u₁, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ - ⟪u₀, poissonPotential K φ x₀ y₀ ξ₁⟫_ℝ)| ≤
      L_vφ * U_bound * step_bound + D_step * M_ξ +
        (Fintype.card Ξ : ℝ) * M_𝒮 * L_K * step_bound * M_ξ := by
  have hMξ : 0 ≤ M_ξ := (norm_nonneg _).trans hv₁
  rw [← poissonPotential_eq hK φ x₀ y₀ ξ₁]
  have hid : ⟪u₀, poissonPotential K φ x₀ y₀ ξ₁ -
        ∑ ξ', K x₀ y₀ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ -
      ⟪u₀, poissonPotential K φ x₀ y₀ ξ₂ -
        ∑ ξ', K x₁ y₁ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ +
      (⟪u₁, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ - ⟪u₀, poissonPotential K φ x₀ y₀ ξ₁⟫_ℝ) =
      ⟪u₀, poissonPotential K φ x₁ y₁ ξ₂ - poissonPotential K φ x₀ y₀ ξ₂⟫_ℝ +
      ⟪u₁ - u₀, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ +
      ⟪u₀, (∑ ξ', K x₁ y₁ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ') -
        ∑ ξ', K x₀ y₀ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; abel
  rw [hid]
  have h1 : |⟪u₀, poissonPotential K φ x₁ y₁ ξ₂ - poissonPotential K φ x₀ y₀ ξ₂⟫_ℝ| ≤
      L_vφ * U_bound * step_bound :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hu_U
      (hvlip.trans (mul_le_mul_of_nonneg_left hxy hLvφ)) (norm_nonneg _) hU).trans_eq (by ring))
  have h2 : |⟪u₁ - u₀, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ| ≤ D_step * M_ξ :=
    (abs_real_inner_le_norm _ _).trans (by
      rw [norm_sub_rev]; exact mul_le_mul hdu hv₁ (norm_nonneg _) hD)
  have h3 : |⟪u₀, (∑ ξ', K x₁ y₁ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ') -
      ∑ ξ', K x₀ y₀ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ| ≤
      (Fintype.card Ξ : ℝ) * M_𝒮 * L_K * step_bound * M_ξ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hu_M𝒮
      ((norm_kernel_drift_le hK_lip x₀ x₁ y₀ y₁ ξ₁ hv₀).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxy (mul_nonneg (Nat.cast_nonneg _) hLK)) hMξ))
      (norm_nonneg _) hM𝒮).trans_eq (by ring))
  linarith [abs_add_le (⟪u₀, poissonPotential K φ x₁ y₁ ξ₂ - poissonPotential K φ x₀ y₀ ξ₂⟫_ℝ +
      ⟪u₁ - u₀, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ)
    ⟪u₀, (∑ ξ', K x₁ y₁ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ') -
      ∑ ξ', K x₀ y₀ ξ₁ ξ' • poissonPotential K φ x₀ y₀ ξ'⟫_ℝ,
    abs_add_le ⟪u₀, poissonPotential K φ x₁ y₁ ξ₂ - poissonPotential K φ x₀ y₀ ξ₂⟫_ℝ
      ⟪u₁ - u₀, poissonPotential K φ x₁ y₁ ξ₂⟫_ℝ]

private lemma poisson_weighted_sum_bound_core {ι_x ι_y ι_d Ξ Ω : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype ι_d] [Fintype Ξ] [DecidableEq Ξ]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace Ξ]
    [MeasurableSingletonClass Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {L_K r M_ξ L_vφ U_bound D_step step_bound : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hφ_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ φ p.1 p.2 ξ'))
    {u u_meas : ℕ → Ω → EuclideanSpace ℝ ι_d}
    (hu_meas : ∀ j, Measurable[stepSigmaAlgebra x y ξ (j + 1)] (u_meas j))
    (hu_ae : ∀ j, ∀ᵐ ω ∂μ, u_meas j ω = u j ω)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hMξ : 0 ≤ M_ξ) (hLvφ : 0 ≤ L_vφ)
    (hU : 0 ≤ U_bound) (hD : 0 ≤ D_step)
    (h_traj : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      ‖u m ω‖ ≤ boundJointRadius 𝒳 𝒴 ∧ ‖u m ω‖ ≤ U_bound ∧
      ‖u m ω - u (m + 1) ω‖ ≤ D_step ∧
      ‖x (m + 1) ω - x m ω‖ + ‖y (m + 1) ω - y m ω‖ ≤ step_bound ∧
      (∀ ξ', ‖poissonPotential K φ (x m ω) (y m ω) ξ'‖ ≤ M_ξ) ∧
      ‖φ (x m ω) (y m ω) (ξ (m + 1) ω) -
        ∑ ξ', (hK (x m ω) (y m ω)).stationary ξ' • φ (x m ω) (y m ω) ξ'‖ ≤ M_ξ ∧
      |⟪u m ω, poissonPotential K φ (x m ω) (y m ω) (ξ (m + 1) ω)⟫_ℝ| ≤ M_ξ ∧
      (∀ ξ', ‖poissonPotential K φ (x (m + 1) ω) (y (m + 1) ω) ξ' -
        poissonPotential K φ (x m ω) (y m ω) ξ'‖ ≤
          L_vφ * (‖x (m + 1) ω - x m ω‖ + ‖y (m + 1) ω - y m ω‖)))
    (k : ℕ) :
    |∫ ω, ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) *
        ⟪u j ω, φ (x j ω) (y j ω) (ξ (j + 1) ω) -
          ∑ ξ', (hK (x j ω) (y j ω)).stationary ξ' • φ (x j ω) (y j ω) ξ'⟫_ℝ ∂μ| ≤
      M_ξ * ((3 - r) / (1 - r)) +
        (L_vφ * U_bound * step_bound + D_step * M_ξ +
          (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K * step_bound * M_ξ) *
          (∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j)) := by
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  let T : ℕ → Ω → ℝ := fun j ω ↦ ⟪u j ω, φ (x j ω) (y j ω) (ξ (j + 1) ω) -
    ∑ ξ', (hK (x j ω) (y j ω)).stationary ξ' • φ (x j ω) (y j ω) ξ'⟫_ℝ
  let MDS : ℕ → Ω → ℝ := fun j ω ↦ ⟪u_meas j ω, poissonPotential K φ (x j ω) (y j ω) (ξ (j + 2) ω) -
    ∑ ξ' : Ξ, K (x (j + 1) ω) (y (j + 1) ω) (ξ (j + 1) ω) ξ' •
      poissonPotential K φ (x j ω) (y j ω) ξ'⟫_ℝ
  have hv_meas (j : ℕ) (ξ' : Ξ) : Measurable[stepSigmaAlgebra x y ξ (j + 1)]
      (fun ω ↦ poissonPotential K φ (x j ω) (y j ω) ξ') :=
    measurable_comp_prod (fun x' y' ↦ poissonPotential K φ x' y' ξ')
      (continuous_poissonPotential hA2.2.1 hK_cont hφ_cont ξ')
      ((measurable_fast_stepSigmaAlgebra x y ξ j).mono
        (stepSigmaAlgebra_mono x y ξ (Nat.le_succ j)) le_rfl)
      ((measurable_slow_stepSigmaAlgebra x y ξ j).mono
        (stepSigmaAlgebra_mono x y ξ (Nat.le_succ j)) le_rfl)
  have hv_bdd (j : ℕ) (ξ' : Ξ) : ∀ᵐ ω ∂μ, ‖poissonPotential K φ (x j ω) (y j ω) ξ'‖ ≤ M_ξ := by
    filter_upwards [h_traj] with ω hω; exact (hω j).2.2.2.2.1 ξ'
  have hu_bdd (j : ℕ) : ∀ᵐ ω ∂μ, ‖u_meas j ω‖ ≤ boundJointRadius 𝒳 𝒴 := by
    filter_upwards [h_traj, hu_ae j] with ω hω h1; rw [h1]; exact (hω j).1
  have hT_int (j : ℕ) : Integrable (T j) μ := by
    have hm := stepSigmaAlgebra_le hx hy hξ (j + 1)
    have hφ_m : Measurable (fun ω ↦ φ (x j ω) (y j ω) (ξ (j + 1) ω)) :=
      measurable_eval_succ hx hy hξ (fun ξ' ↦ (hφ_cont ξ').measurable) j
    have havg_m : Measurable (fun ω ↦
        ∑ ξ', (hK (x j ω) (y j ω)).stationary ξ' • φ (x j ω) (y j ω) ξ') :=
      measurable_comp_prod (fun x' y' ↦ ∑ ξ', (hK x' y').stationary ξ' • φ x' y' ξ')
        (continuous_avgField hK_cont hφ_cont) (hx j) (hy j)
    have hu_asm : AEStronglyMeasurable (u j) μ :=
      ((hu_meas j).mono hm le_rfl).aestronglyMeasurable.congr (hu_ae j)
    refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 * M_ξ))
      (hu_asm.inner (hφ_m.sub havg_m).aestronglyMeasurable) ?_
    filter_upwards [h_traj] with ω hω
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hω j).1 (hω j).2.2.2.2.2.1
      (norm_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴))
  have hMDS_int (j : ℕ) : Integrable (MDS j) μ := by
    have hm := stepSigmaAlgebra_le hx hy hξ (j + 1)
    have hv_i := integrable_eval_succ_succ hx hy hξ j (hv_meas j) (hv_bdd j)
    obtain ⟨_, hE_b, hE_i⟩ :=
      expected_next_step_meas_and_bdd hx hy hξ hA2 j (hv_meas j) (hv_bdd j)
    refine Integrable.mono' (integrable_const (boundJointRadius 𝒳 𝒴 * (M_ξ + max 0 M_ξ)))
      (((hu_meas j).mono hm le_rfl).aestronglyMeasurable.inner
        (hv_i.sub hE_i).aestronglyMeasurable) ?_
    filter_upwards [hu_bdd j, h_traj, hE_b] with ω h1 hω h3
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h1
      ((norm_sub_le _ _).trans (add_le_add ((hω j).2.2.2.2.1 _) h3))
      (norm_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴))
  have hMDS0 (j : ℕ) : ∫ ω, MDS j ω ∂μ = 0 :=
    poisson_mds_inner_integral_zero hx hy hξ hA2 j (hu_meas j)
      ⟨boundJointRadius 𝒳 𝒴, hu_bdd j⟩ (hv_meas j) ⟨M_ξ, hv_bdd j⟩
  let C_step := L_vφ * U_bound * step_bound + D_step * M_ξ +
    (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K * step_bound * M_ξ
  refine weighted_mds_reduction hT_int hMDS_int hMDS0 ?_
  filter_upwards [h_traj, ae_all_iff.mpr hu_ae] with ω hω hu_eq
  let a : ℕ → ℝ := fun m ↦ ⟪u m ω, poissonPotential K φ (x m ω) (y m ω) (ξ (m + 1) ω)⟫_ℝ
  let rem : ℕ → ℝ := fun j ↦ (T j ω - MDS j ω) + (a (j + 1) - a j)
  have hrem_le (j : ℕ) : |rem j| ≤ C_step := by
    dsimp only [rem, T, MDS, a, C_step]; rw [hu_eq j]
    exact single_step_poisson_decomp (hK := hK) (φ := φ) hA2.2.2.1 hA2.1
      (boundJointRadius_nonneg 𝒳 𝒴) hLvφ hU hD (x j ω) (x (j + 1) ω) (y j ω) (y (j + 1) ω)
      (u j ω) (u (j + 1) ω) (ξ (j + 1) ω) (ξ (j + 2) ω)
      (hω j).1 (hω j).2.1 (hω j).2.2.1 (hω j).2.2.2.1
      (hω j).2.2.2.2.1 ((hω (j + 1)).2.2.2.2.1 _) ((hω j).2.2.2.2.2.2.2 _)
  have hsum_split : ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (T j ω - MDS j ω) =
      -(∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j)) +
        ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * rem j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [rem]; ring
  have htel : |-(∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * (a (j + 1) - a j))| ≤
      M_ξ * ((3 - r) / (1 - r)) := by
    rw [abs_neg]; exact weighted_telescoping_sum_bound k hr0 hr1 hMξ fun m _ ↦ (hω m).2.2.2.2.2.2.1
  have hrem_sum : |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * rem j| ≤
      C_step * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) := by
    calc |∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * rem j|
        ≤ ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) * C_step :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
            exact mul_le_mul_of_nonneg_left (hrem_le j) (pow_nonneg (by linarith) _))
      _ = C_step * ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j) := by
          rw [← Finset.sum_mul, mul_comm]
  rw [hsum_split]; exact (abs_add_le _ _).trans (add_le_add htel hrem_sum)

private lemma mul_geom_bound_step {k : ℕ} {η μ_c M_ξ r S C_step X rhs : ℝ}
    (hη : 0 ≤ η) (hμc : 0 < μ_c) (hημ : η * μ_c < 1) (hC0 : 0 ≤ C_step)
    (hr_eq : r = η * μ_c) (hS_eq : S = ∑ j ∈ Finset.range (k + 1), (1 - r) ^ (k - j))
    (hcore : |X| ≤ M_ξ * ((3 - r) / (1 - r)) + C_step * S)
    (hrhs : η * (M_ξ * ((3 - r) / (1 - r))) + C_step * (1 / μ_c) = rhs) : |η * X| ≤ rhs := by
  have hS_le : η * S ≤ 1 / μ_c := by
    rw [le_div_iff₀ hμc, hS_eq, hr_eq]
    linarith [mul_geom_sum_range_succ_le (mul_nonneg hη hμc.le) hημ k,
      show (η * μ_c) * ∑ j ∈ Finset.range (k + 1), (1 - η * μ_c) ^ (k - j) =
        (η * ∑ j ∈ Finset.range (k + 1), (1 - η * μ_c) ^ (k - j)) * μ_c by ring]
  rw [abs_mul, abs_of_nonneg hη]
  calc η * |X|
      ≤ η * (M_ξ * ((3 - r) / (1 - r)) + C_step * S) := mul_le_mul_of_nonneg_left hcore hη
    _ = η * (M_ξ * ((3 - r) / (1 - r))) + C_step * (η * S) := by ring
    _ ≤ η * (M_ξ * ((3 - r) / (1 - r))) + C_step * (1 / μ_c) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hS_le hC0) _
    _ = rhs := hrhs

private lemma step_const_nonneg {L_v U S D M_ξ c M_𝒮 L_K : ℝ}
    (hLv : 0 ≤ L_v) (hU : 0 ≤ U) (hS : 0 ≤ S) (hD : 0 ≤ D)
    (hMξ : 0 ≤ M_ξ) (hc : 0 ≤ c) (hM𝒮 : 0 ≤ M_𝒮) (hLK : 0 ≤ L_K) :
    0 ≤ L_v * U * S + D * M_ξ + c * M_𝒮 * L_K * S * M_ξ := by positivity

section LemmaPoissonMSE

variable {ι_x ι_y Ξ Ω : Type*} [Fintype ι_x] [Fintype ι_y] [Fintype Ξ] [DecidableEq Ξ]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [MeasurableSpace Ξ]
  {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
  {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
  {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
  {hK : ∀ x' y', (K x' y').IsUnichain}
  {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
  {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
  {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {L_K L_f μ_f α β : ℝ}

/-- Fast-iterate weighted geometric Poisson MSE bound (Lemma 2,
first inequality). -/
theorem lemma_poisson_mse_fast [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hg_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ'))
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαμ : α * μ_f < 1) (k : ℕ) :
    |α * ∫ ω, ∑ j ∈ Finset.range (k + 1), (1 - α * μ_f) ^ (k - j) *
        ⟪x j ω - h (y j ω),
          f (x j ω) (y j ω) (ξ (j + 1) ω) - avgFastField f K hK (x j ω) (y j ω)⟫_ℝ ∂μ| ≤
      α * (boundXi f g K 𝒳 𝒴 L_f * ((3 - α * μ_f) / (1 - α * μ_f) +
          (boundF f 𝒳 𝒴 L_f * (1 + (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K)) / μ_f) +
        (lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundF f 𝒳 𝒴 L_f *
          (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴))) / μ_f) +
      β * ((boundXi f g K 𝒳 𝒴 L_f * boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴) +
        lipPoissonFast K 𝒳 𝒴 f L_K L_f * boundG g 𝒳 𝒴 *
          (boundJointRadius 𝒳 𝒴 + boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)) +
        (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K * boundXi f g K 𝒳 𝒴 L_f *
          boundG g 𝒳 𝒴) / μ_f) := by
  classical
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hf_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ f p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun x y ↦ f x y ξ') fun a b c d ↦ hA3.2.2.1 a b c d ξ'
  have hh_cont : ContinuousOn h 𝒴 := continuousOn_of_lipschitzOn fun y₁ hy₁ y₂ hy₂ ↦ by
    simpa only [dist_eq_norm] using equilibrium_lipschitz hA1 hA2 hA3 y₁ hy₁ y₂ hy₂
  let h_ext := 𝒴.piecewise h 0
  have hh_ext_meas : Measurable h_ext :=
    hh_cont.measurable_piecewise continuousOn_const hA1.2.1.isClosed.measurableSet
  have h_ae : ∀ᵐ ω ∂μ, ∀ m : ℕ, x m ω ∈ 𝒳 ∧ y m ω ∈ 𝒴 :=
    ae_all_iff.mpr fun m ↦ (hA1.2.2 m).1.and (hA1.2.2 m).2
  let M_h := boundH 𝒳 (lipH K 𝒳 𝒴 f L_K L_f μ_f) (boundG g 𝒳 𝒴)
  have hMh_nn : 0 ≤ M_h := boundH_nonneg 𝒳 _ _
  have hcore := poisson_weighted_sum_bound_core (μ := μ) (𝒳 := 𝒳) (𝒴 := 𝒴) (hK := hK) (φ := f)
    (u := fun j ω ↦ x j ω - h (y j ω)) (u_meas := fun j ω ↦ x j ω - h_ext (y j ω))
    (r := α * μ_f) (M_ξ := boundXi f g K 𝒳 𝒴 L_f) (L_vφ := lipPoissonFast K 𝒳 𝒴 f L_K L_f)
    (U_bound := boundJointRadius 𝒳 𝒴 + M_h)
    (D_step := α * boundF f 𝒳 𝒴 L_f + β * M_h)
    (step_bound := α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) hx hy hξ hA2 hf_cont
    (fun j ↦ ((measurable_fast_stepSigmaAlgebra x y ξ j).sub
      (hh_ext_meas.comp (measurable_slow_stepSigmaAlgebra x y ξ j))).mono
      (stepSigmaAlgebra_mono x y ξ (Nat.le_succ j)) le_rfl)
    (fun j ↦ by
      filter_upwards [h_ae] with ω hω
      exact congrArg (x j ω - ·) (Set.piecewise_eq_of_mem _ _ _ (hω j).2))
    (mul_nonneg hα hA3.2.1.le) hαμ (boundXi_nonneg f g K 𝒳 𝒴 L_f)
    (lipPoissonFast_nonneg K 𝒳 𝒴 f hA2.1 hA3.1)
    (add_nonneg (boundJointRadius_nonneg 𝒳 𝒴) hMh_nn)
    (add_nonneg (mul_nonneg hα (boundF_nonneg f 𝒳 𝒴 hA3.1)) (mul_nonneg hβ hMh_nn)) ?_ k
  · simp_rw [← avgFastField_def] at hcore
    have hC0 : 0 ≤ lipPoissonFast K 𝒳 𝒴 f L_K L_f * (boundJointRadius 𝒳 𝒴 + M_h) *
        (α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) +
        (α * boundF f 𝒳 𝒴 L_f + β * M_h) * boundXi f g K 𝒳 𝒴 L_f +
        (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K *
          (α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) * boundXi f g K 𝒳 𝒴 L_f :=
      step_const_nonneg (lipPoissonFast_nonneg K 𝒳 𝒴 f hA2.1 hA3.1)
        (add_nonneg (boundJointRadius_nonneg 𝒳 𝒴) hMh_nn)
        (add_nonneg (mul_nonneg hα (boundF_nonneg f 𝒳 𝒴 hA3.1))
          (mul_nonneg hβ (boundG_nonneg g 𝒳 𝒴)))
        (add_nonneg (mul_nonneg hα (boundF_nonneg f 𝒳 𝒴 hA3.1)) (mul_nonneg hβ hMh_nn))
        (boundXi_nonneg f g K 𝒳 𝒴 L_f) (Nat.cast_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴) hA2.1
    refine mul_geom_bound_step hα hA3.2.1 hαμ hC0 rfl rfl hcore ?_
    have hμ_ne : μ_f ≠ 0 := hA3.2.1.ne'; dsimp only [M_h]; field_simp [hμ_ne]; ring
  · filter_upwards [h_ae] with ω hω m
    obtain ⟨hxm, hym⟩ := hω m; obtain ⟨hxm1, hym1⟩ := hω (m + 1)
    have h_uM𝒮 := norm_sub_le_boundJointRadius_left (𝒴 := 𝒴) hA1.1 hxm (hA3.2.2.2.2 _ hym).1
    obtain ⟨hdx, hdy⟩ :=
      step_xy_norm_le_aux hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hg_cont hRec hα hβ hxm hym
    have hdh : ‖h (y (m + 1) ω) - h (y m ω)‖ ≤ β * M_h := by
      calc ‖h (y (m + 1) ω) - h (y m ω)‖
          ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * ‖y (m + 1) ω - y m ω‖ :=
            equilibrium_lipschitz hA1 hA2 hA3 _ hym1 _ hym
        _ ≤ lipH K 𝒳 𝒴 f L_K L_f μ_f * (β * boundG g 𝒳 𝒴) :=
            mul_le_mul_of_nonneg_left hdy (lipH_nonneg K 𝒳 𝒴 f hA2.1 hA3.1 hA3.2.1)
        _ = β * (lipH K 𝒳 𝒴 f L_K L_f μ_f * boundG g 𝒳 𝒴) := by ring
        _ ≤ β * M_h := mul_le_mul_of_nonneg_left (mul_le_boundH _ _ _) hβ
    have hdu : ‖(x m ω - h (y m ω)) - (x (m + 1) ω - h (y (m + 1) ω))‖ ≤
        α * boundF f 𝒳 𝒴 L_f + β * M_h := by
      have hid : (x m ω - h (y m ω)) - (x (m + 1) ω - h (y (m + 1) ω)) =
          α • f (x m ω) (y m ω) (ξ (m + 1) ω) + (h (y (m + 1) ω) - h (y m ω)) := by
        rw [((isTTSARecursion_iff.mp hRec) m ω).1]; abel
      rw [hid]; refine (norm_add_le _ _).trans (add_le_add ?_ hdh)
      rw [norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (norm_f_le_boundF hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxm hym _) hα
    refine ⟨h_uM𝒮, h_uM𝒮.trans (le_add_of_nonneg_right hMh_nn), hdu,
      add_le_add hdx hdy, fun ξ' ↦ norm_poissonPotential_fast_le_boundXi hA1.1 hA1.2.1 hA2.2.1
        hK_cont hA3.1 hA3.2.2.1 hxm hym ξ', ?_,
      (abs_real_inner_le_norm _ _).trans (norm_sub_mul_norm_poissonPotential_fast_le_boundXi hA1.1
        hA1.2.1 hA2.2.1 hK_cont hA3.1 hA3.2.2.1 hxm hym (hA3.2.2.2.2 _ hym).1 _),
      fun ξ' ↦ poissonPotential_fast_lipschitz hA1.1 hA1.2.1 hA2.2.1 hA3.1 hA2.2.2.1 hA3.2.2.1
        hxm1 hxm hym1 hym ξ'⟩
    simpa only [← avgFastField_def] using
      norm_f_sub_avgFastField_le_boundXi g hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hxm hym _

/-- Slow-iterate weighted geometric Poisson MSE bound (Lemma 2,
second inequality). -/
theorem lemma_poisson_mse_slow [IsProbabilityMeasure μ] [MeasurableSingletonClass Ξ]
    {yStar : EuclideanSpace ℝ ι_y} {L_g μ_g : ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y)
    (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hβμ : β * μ_g < 1) (k : ℕ) :
    |β * ∫ ω, ∑ j ∈ Finset.range (k + 1), (1 - β * μ_g) ^ (k - j) *
        ⟪y j ω - yStar,
          g (x j ω) (y j ω) (ξ (j + 1) ω) - avgSlowField g K hK (x j ω) (y j ω)⟫_ℝ ∂μ| ≤
      β * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
            boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
          boundJointRadius 𝒳 𝒴 * boundG g 𝒳 𝒴) / μ_g +
        boundXi f g K 𝒳 𝒴 L_f * ((3 - β * μ_g) / (1 - β * μ_g) + boundG g 𝒳 𝒴 / μ_g)) +
      α * (((lipPoissonSlow K 𝒳 𝒴 g L_K L_g +
            boundXi f g K 𝒳 𝒴 L_f * L_K * (Fintype.card Ξ : ℝ)) *
          boundJointRadius 𝒳 𝒴 * boundF f 𝒳 𝒴 L_f) / μ_g) := by
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hg_cont : ∀ ξ',
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ g p.1 p.2 ξ') :=
    fun ξ' ↦ continuous_of_lipschitz_prod (fun x y ↦ g x y ξ') fun a b c d ↦ hA4.2.2.1 a b c d ξ'
  have h_ae : ∀ᵐ ω ∂μ, ∀ m : ℕ, x m ω ∈ 𝒳 ∧ y m ω ∈ 𝒴 :=
    ae_all_iff.mpr fun m ↦ (hA1.2.2 m).1.and (hA1.2.2 m).2
  have hcore := poisson_weighted_sum_bound_core (μ := μ) (𝒳 := 𝒳) (𝒴 := 𝒴) (hK := hK) (φ := g)
    (u := fun j ω ↦ y j ω - yStar) (u_meas := fun j ω ↦ y j ω - yStar)
    (r := β * μ_g) (M_ξ := boundXi f g K 𝒳 𝒴 L_f) (L_vφ := lipPoissonSlow K 𝒳 𝒴 g L_K L_g)
    (U_bound := boundJointRadius 𝒳 𝒴) (D_step := β * boundG g 𝒳 𝒴)
    (step_bound := α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) hx hy hξ hA2 hg_cont
    (fun j ↦ ((measurable_slow_stepSigmaAlgebra x y ξ j).sub measurable_const).mono
      (stepSigmaAlgebra_mono x y ξ (Nat.le_succ j)) le_rfl)
    (fun _ ↦ EventuallyEq.rfl) (mul_nonneg hβ hA4.2.1.le) hβμ (boundXi_nonneg f g K 𝒳 𝒴 L_f)
    (lipPoissonSlow_nonneg K 𝒳 𝒴 g hA2.1 hA4.1) (boundJointRadius_nonneg 𝒳 𝒴)
    (mul_nonneg hβ (boundG_nonneg g 𝒳 𝒴)) ?_ k
  · simp_rw [← avgSlowField_def] at hcore
    have hC0 : 0 ≤ lipPoissonSlow K 𝒳 𝒴 g L_K L_g * boundJointRadius 𝒳 𝒴 *
        (α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) + (β * boundG g 𝒳 𝒴) * boundXi f g K 𝒳 𝒴 L_f +
        (Fintype.card Ξ : ℝ) * boundJointRadius 𝒳 𝒴 * L_K *
          (α * boundF f 𝒳 𝒴 L_f + β * boundG g 𝒳 𝒴) * boundXi f g K 𝒳 𝒴 L_f :=
      step_const_nonneg (lipPoissonSlow_nonneg K 𝒳 𝒴 g hA2.1 hA4.1)
        (boundJointRadius_nonneg 𝒳 𝒴)
        (add_nonneg (mul_nonneg hα (boundF_nonneg f 𝒳 𝒴 hA3.1))
          (mul_nonneg hβ (boundG_nonneg g 𝒳 𝒴)))
        (mul_nonneg hβ (boundG_nonneg g 𝒳 𝒴)) (boundXi_nonneg f g K 𝒳 𝒴 L_f)
        (Nat.cast_nonneg _) (boundJointRadius_nonneg 𝒳 𝒴) hA2.1
    refine mul_geom_bound_step hβ hA4.2.1 hβμ hC0 rfl rfl hcore ?_
    have hμ_ne : μ_g ≠ 0 := hA4.2.1.ne'; field_simp [hμ_ne]; ring
  · filter_upwards [h_ae] with ω hω m
    obtain ⟨hxm, hym⟩ := hω m; obtain ⟨hxm1, hym1⟩ := hω (m + 1)
    have h_uM𝒮 := norm_sub_le_boundJointRadius_right (𝒳 := 𝒳) hA1.2.1 hym hA4.2.2.2.1
    obtain ⟨hdx, hdy⟩ :=
      step_xy_norm_le_aux hA1.1 hA1.2.1 hA3.1 hA3.2.2.1 hg_cont hRec hα hβ hxm hym
    have hdu : ‖(y m ω - yStar) - (y (m + 1) ω - yStar)‖ ≤ β * boundG g 𝒳 𝒴 := by
      have hid : (y m ω - yStar) - (y (m + 1) ω - yStar) = β • g (x m ω) (y m ω) (ξ (m + 1) ω) := by
        rw [((isTTSARecursion_iff.mp hRec) m ω).2]; abel
      rw [hid, norm_smul, Real.norm_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left (norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxm hym _) hβ
    refine ⟨h_uM𝒮, h_uM𝒮, hdu, add_le_add hdx hdy,
      fun ξ' ↦ norm_poissonPotential_slow_le_boundXi f L_f hA1.1 hA1.2.1 hA2.2.1 hK_cont hg_cont
        hxm hym ξ', ?_,
      (abs_real_inner_le_norm _ _).trans (norm_sub_mul_norm_poissonPotential_slow_le_boundXi f L_f
        hA1.1 hA1.2.1 hA2.2.1 hK_cont hg_cont hxm hym hA4.2.2.2.1 _),
      fun ξ' ↦ poissonPotential_slow_lipschitz hA1.1 hA1.2.1 hA2.2.1 hA2.2.2.1 hA4.2.2.1
        hxm1 hxm hym1 hym ξ'⟩
    calc ‖g (x m ω) (y m ω) (ξ (m + 1) ω) -
            ∑ ξ', (hK (x m ω) (y m ω)).stationary ξ' • g (x m ω) (y m ω) ξ'‖
        ≤ ‖g (x m ω) (y m ω) (ξ (m + 1) ω)‖ +
            ‖∑ ξ', (hK (x m ω) (y m ω)).stationary ξ' • g (x m ω) (y m ω) ξ'‖ := norm_sub_le _ _
      _ ≤ boundG g 𝒳 𝒴 + boundG g 𝒳 𝒴 :=
          add_le_add (norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxm hym _)
            (norm_sum_probDist_smul_le (hA2.2.1 (x m ω) (y m ω)).isProbDist_stationary
              (norm_g_le_boundG hA1.1 hA1.2.1 hg_cont hxm hym))
      _ = 2 * boundG g 𝒳 𝒴 := by ring
      _ ≤ boundXi f g K 𝒳 𝒴 L_f := two_mul_boundG_le_boundXi f g K 𝒳 𝒴 L_f

end LemmaPoissonMSE

end PoissonMSE

end Papers.arxiv_2609_20409
