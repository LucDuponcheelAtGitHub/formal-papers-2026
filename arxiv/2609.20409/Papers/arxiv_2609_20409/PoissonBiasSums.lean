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

import Papers.arxiv_2609_20409.PoissonMarkov
import Papers.arxiv_2609_20409.RiccatiSylvester
import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix-Weighted Poisson Bias Sum Helper

This module formalizes the generic matrix-weighted Poisson telescoping sum bound used in Lemma 7
from Appendix E of Djamel Rassem Lamouri, Dorian Baudry, and
Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_20409.sum_range_succ_exp_neg_le_bias`: geometric exponential sum bound.
- `Papers.arxiv_2609_20409.poisson_bias_weighted_matrix_sum_bound`: generic matrix-weighted
  Poisson sum bound for `∑_{s=0}^k ((A ^ (k - s)) * W) 𝔼[φ_s - φ̄_s]`.

## Source correspondence

- Appendix E, Lemma 7 (`Sections/Appendix_Sections/lemmas.tex:608-782`):
  `sum_range_succ_exp_neg_le_bias`, `poisson_bias_weighted_matrix_sum_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2609_20409

section BiasPoissonSums

open scoped Matrix.Norms.L2Operator

/-- Geometric sum upper bound `∑_{s=0}^k exp(-u s) ≤ 1 + 1 / u` for `u > 0`. -/
theorem sum_range_succ_exp_neg_le_bias {u : ℝ} (hu : 0 < u) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), Real.exp (-u * (s : ℝ)) ≤ 1 + 1 / u := by
  let q : ℝ := Real.exp (-u); have hq_pos : 0 < q := Real.exp_pos (-u)
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hpow : (∑ s ∈ Finset.range (k + 1), Real.exp (-u * (s : ℝ))) =
      ∑ s ∈ Finset.range (k + 1), q ^ s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm, ← Real.exp_nat_mul]
  rw [hpow, geom_sum_eq hq_lt.ne]
  have hgeom : (q ^ (k + 1) - 1) / (q - 1) ≤ 1 / (1 - q) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq_pos.le _)) h1q_pos.le
  have hsplit : 1 / (1 - q) = 1 + q / (1 - q) := by field_simp [h1q_pos.ne']; ring
  have hstep : q / (1 - q) ≤ 1 / u := by
    have hexp_mul : Real.exp u * q = 1 := by
      dsimp only [q]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [← mul_div_mul_left q (1 - q) (Real.exp_pos u).ne', mul_sub, mul_one, hexp_mul]
    exact one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])
  linarith

section WeightedHelper

private lemma integrable_kernel_sum {ι_x ι_y ι_d Ξ Ω : Type*} [Fintype ι_d] [Fintype Ξ]
    [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ] {x : ℕ → Ω → EuclideanSpace ℝ ι_x}
    {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    (hx : ∀ m, Measurable (x m)) (hy : ∀ m, Measurable (y m)) (hξ : ∀ m, Measurable (ξ m))
    (hK_unichain : ∀ x' y', (K x' y').IsUnichain)
    (hK_meas : ∀ ξ₀ ξ',
      Measurable (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2 ξ₀ ξ'))
    {v : Ω → Ξ → EuclideanSpace ℝ ι_d} (hv_meas : ∀ ξ' : Ξ, Measurable (fun ω ↦ v ω ξ'))
    {M : ℝ} (hM : ∀ ξ' : Ξ, ∀ᵐ ω ∂μ, ‖v ω ξ'‖ ≤ M) (j_xy j_ξ : ℕ) :
    Integrable (fun ω ↦ ∑ ξ' : Ξ, K (x j_xy ω) (y j_xy ω) (ξ j_ξ ω) ξ' • v ω ξ') μ := by
  have hk_meas (ξ' : Ξ) : Measurable (fun ω ↦ K (x j_xy ω) (y j_xy ω) (ξ j_ξ ω) ξ') := by
    have hsum : (fun ω ↦ K (x j_xy ω) (y j_xy ω) (ξ j_ξ ω) ξ') = fun ω ↦ ∑ ξ₀ : Ξ,
        Set.indicator {ω' | ξ j_ξ ω' = ξ₀} (fun _ ↦ (1 : ℝ)) ω * K (x j_xy ω) (y j_xy ω) ξ₀ ξ' := by
      ext ω; rw [Finset.sum_eq_single (ξ j_ξ ω)] <;> simp +contextual [Ne.symm]
    rw [hsum]; exact Finset.measurable_sum Finset.univ fun ξ₀ _ ↦
      (measurable_const.indicator ((hξ j_ξ) (measurableSet_singleton ξ₀))).mul
        ((hK_meas ξ₀ ξ').comp ((hx j_xy).prodMk (hy j_xy)))
  refine Integrable.mono' (integrable_const (max 0 M)) (Finset.measurable_sum Finset.univ fun ξ' _ ↦
    (hk_meas ξ').smul (hv_meas ξ')).aestronglyMeasurable ?_
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  have hst := (hK_unichain (x j_xy ω) (y j_xy ω)).isStochasticMatrix
  exact norm_sum_probDist_smul_le (isProbDist_iff.mpr ⟨hst.nonneg _, hst.row_sum _⟩)
    fun ξ' ↦ (hω ξ').trans (le_max_right 0 M)

private lemma matrix_telescoping_sum_id {ι_d ι_out : Type*}
    [Fintype ι_d] [DecidableEq ι_d] [Fintype ι_out] [DecidableEq ι_out]
    {A J : Matrix ι_out ι_out ℝ} {W : Matrix ι_out ι_d ℝ} {η : ℝ}
    (hA_eq : A = 1 - η • J) (hA_unit : IsUnit A) (a : ℕ → EuclideanSpace ℝ ι_d) (k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), ((A ^ (k - s)) * W).toEuclideanLin (a s - a (s + 1)) =
      ((A ^ k) * W).toEuclideanLin (a 0) - (A⁻¹ * W).toEuclideanLin (a (k + 1)) +
      η • ∑ s ∈ Finset.range (k + 1),
        (((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1)) := by
  have hA_inv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have hpow_inv (m : ℕ) : A ^ (m + 1) * A⁻¹ = A ^ m := by
    rw [pow_succ, Matrix.mul_assoc, hA_inv, Matrix.mul_one]
  let G : ℕ → EuclideanSpace ℝ ι_out := fun s ↦ ((A ^ (k + 1 - s) * A⁻¹) * W).toEuclideanLin (a s)
  have hstep : ∀ s ∈ Finset.range (k + 1),
      ((A ^ (k - s)) * W).toEuclideanLin (a s - a (s + 1)) =
        (G s - G (s + 1)) + η • (((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1)) := by
    intro s hs; have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hGs : G s = ((A ^ (k - s)) * W).toEuclideanLin (a s) := by
      dsimp only [G]; rw [Nat.sub_add_comm hsk, hpow_inv]
    have hGs1 : G (s + 1) = (((A ^ (k - s)) * A⁻¹) * W).toEuclideanLin (a (s + 1)) := by
      dsimp only [G]; rw [Nat.succ_sub_succ_eq_sub]
    have hηJ : η • J = 1 - A := by rw [hA_eq]; abel
    have hmat : A ^ (k - s) * A⁻¹ - A ^ (k - s) = η • ((A ^ (k - s)) * J * A⁻¹) := by
      calc A ^ (k - s) * A⁻¹ - A ^ (k - s)
          = A ^ (k - s) * A⁻¹ - A ^ (k - s) * (A * A⁻¹) := by rw [hA_inv, Matrix.mul_one]
        _ = A ^ (k - s) * (1 - A) * A⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = η • ((A ^ (k - s)) * J * A⁻¹) := by
            rw [← hηJ]; simp only [Matrix.mul_smul, Matrix.smul_mul]
    have hW : η • (((A ^ (k - s)) * J * A⁻¹) * W) = (A ^ (k - s) * A⁻¹) * W - (A ^ (k - s)) * W :=
      by rw [← Matrix.smul_mul, ← hmat, Matrix.sub_mul]
    have hrem : η • (((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1)) =
        (((A ^ (k - s)) * A⁻¹) * W).toEuclideanLin (a (s + 1)) -
          ((A ^ (k - s)) * W).toEuclideanLin (a (s + 1)) := by
      rw [← LinearMap.smul_apply, ← map_smul Matrix.toEuclideanLin, hW,
        map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
    rw [map_sub, hGs, hGs1, hrem]; abel
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_range_sub' G (k + 1)]
  have hG0 : G 0 = ((A ^ k) * W).toEuclideanLin (a 0) := by
    dsimp only [G]; rw [Nat.sub_zero, hpow_inv]
  have hGk1 : G (k + 1) = (A⁻¹ * W).toEuclideanLin (a (k + 1)) := by
    dsimp only [G]; rw [Nat.sub_self, pow_zero, Matrix.one_mul]
  rw [hG0, hGk1]

private lemma norm_sum_weighted_integral_le {ι_d ι_out Ω : Type*}
    [Fintype ι_d] [DecidableEq ι_d] [Fintype ι_out] [DecidableEq ι_out]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {A : Matrix ι_out ι_out ℝ} {W : Matrix ι_out ι_d ℝ}
    {r η κ M_W C : ℝ} (hW_norm : ‖W‖ ≤ M_W) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hA_pow : ∀ m : ℕ, ‖A ^ m‖ ≤ κ * Real.exp (-r * η * (m : ℝ)))
    (hexp_sum : ∀ k, ∑ s ∈ Finset.range (k + 1), Real.exp (-r * η * ((k - s : ℕ) : ℝ)) ≤
      1 + 1 / (r * η)) {d : ℕ → Ω → EuclideanSpace ℝ ι_d} (hd : ∀ s, ∫ ω, ‖d s ω‖ ∂μ ≤ C)
    (k : ℕ) :
    ‖∑ s ∈ Finset.range (k + 1), ((A ^ (k - s)) * W).toEuclideanLin (∫ ω, d s ω ∂μ)‖ ≤
      M_W * C * κ * (1 + 1 / (r * η)) := by
  have hMW_nn : 0 ≤ M_W := (norm_nonneg _).trans hW_norm
  have hterm (s : ℕ) : ‖((A ^ (k - s)) * W).toEuclideanLin (∫ ω, d s ω ∂μ)‖ ≤
      Real.exp (-r * η * ((k - s : ℕ) : ℝ)) * (M_W * C * κ) := by
    have hAW := (Matrix.l2_opNorm_mul (A ^ (k - s)) W).trans
      (mul_le_mul (hA_pow (k - s)) hW_norm (norm_nonneg _) (by positivity))
    have hi := (norm_integral_le_integral_norm (d s)).trans (hd s)
    exact (Matrix.l2_opNorm_mulVec _ _).trans ((mul_le_mul hAW hi (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hterm s)).trans
    (((Finset.sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (hexp_sum k)
      (by positivity))).trans_eq (by ring))

/-- Generic matrix-weighted Poisson bias bound for `∑_{s=0}^k ((A ^ (k - s)) * W) 𝔼[φ_s - φ̄_s]`. -/
theorem poisson_bias_weighted_matrix_sum_bound {ι_x ι_y ι_d ι_out Ξ Ω : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype ι_d] [DecidableEq ι_d]
    [Fintype ι_out] [DecidableEq ι_out] [Fintype Ξ] [DecidableEq Ξ]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {φ : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_d}
    {A J : Matrix ι_out ι_out ℝ} {W : Matrix ι_out ι_d ℝ}
    {L_K η r κ C_A C_J M_W L_vφ M_ξ α β M_f M_g : ℝ}
    (hx : ∀ m, Measurable (x m)) (hy : ∀ m, Measurable (y m)) (hξ : ∀ m, Measurable (ξ m))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hφ_cont :
      ∀ ξ', Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ φ p.1 p.2 ξ'))
    (hA_eq : A = 1 - η • J) (hA_unit : IsUnit A)
    (hA_inv : ‖A⁻¹‖ ≤ C_A) (hJ_norm : ‖J‖ ≤ C_J) (hW_norm : ‖W‖ ≤ M_W)
    (hη : 0 < η) (hr : 0 < r) (hκ : 0 ≤ κ)
    (hA_pow : ∀ m : ℕ, ‖A ^ m‖ ≤ κ * Real.exp (-r * η * (m : ℝ)))
    (hLvφ : 0 ≤ L_vφ) (hMξ : 0 ≤ M_ξ) (hstep_nn : 0 ≤ α * M_f + β * M_g)
    (hv_lip : ∀ x₁ ∈ 𝒳, ∀ x₂ ∈ 𝒳, ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ∀ ξ',
      ‖poissonPotential K φ x₁ y₁ ξ' - poissonPotential K φ x₂ y₂ ξ'‖ ≤
        L_vφ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hv_bdd : ∀ x' ∈ 𝒳, ∀ y' ∈ 𝒴, ∀ ξ', ‖poissonPotential K φ x' y' ξ'‖ ≤ M_ξ)
    (hstep : ∀ᵐ ω ∂μ, ∀ m : ℕ,
      ‖x (m + 1) ω - x m ω‖ + ‖y (m + 1) ω - y m ω‖ ≤ α * M_f + β * M_g) (k : ℕ) :
    ‖∑ s ∈ Finset.range (k + 1), ((A ^ (k - s)) * W).toEuclideanLin
        (∫ ω, (φ (x s ω) (y s ω) (ξ (s + 1) ω) -
          ∑ ξ', (hK (x s ω) (y s ω)).stationary ξ' • φ (x s ω) (y s ω) ξ') ∂μ)‖ ≤
      M_W * ((L_vφ + (Fintype.card Ξ : ℝ) * L_K * M_ξ) * (α * M_f + β * M_g) *
          κ * (1 + 1 / (r * η)) +
        M_ξ * (κ + C_A + η * C_J * C_A * κ * (1 + 1 / (r * η)))) := by
  have hCA_nn : 0 ≤ C_A := (norm_nonneg _).trans hA_inv
  have hCJ_nn : 0 ≤ C_J := (norm_nonneg _).trans hJ_norm
  have hMW_nn : 0 ≤ M_W := (norm_nonneg _).trans hW_norm
  have hK_cont := continuous_kernel_of_lipschitz hA2.2.2.1
  have hK_meas (ξ₀ ξ' : Ξ) :
      Measurable (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ K p.1 p.2 ξ₀ ξ') :=
    ((continuous_apply ξ').comp ((continuous_apply ξ₀).comp hK_cont)).measurable
  have h_ae : ∀ᵐ ω ∂μ, ∀ m : ℕ, x m ω ∈ 𝒳 ∧ y m ω ∈ 𝒴 :=
    ae_all_iff.mpr fun m ↦ (hA1.2.2 m).1.and (hA1.2.2 m).2
  let v := poissonPotential K φ
  let a : ℕ → Ω → EuclideanSpace ℝ ι_d := fun m ω ↦ v (x m ω) (y m ω) (ξ (m + 1) ω)
  let b : ℕ → Ω → EuclideanSpace ℝ ι_d := fun s ω ↦ v (x s ω) (y s ω) (ξ (s + 2) ω)
  let E_next : ℕ → Ω → EuclideanSpace ℝ ι_d :=
    fun s ω ↦ ∑ ξ' : Ξ, K (x (s + 1) ω) (y (s + 1) ω) (ξ (s + 1) ω) ξ' • v (x s ω) (y s ω) ξ'
  let E_curr : ℕ → Ω → EuclideanSpace ℝ ι_d :=
    fun s ω ↦ ∑ ξ' : Ξ, K (x s ω) (y s ω) (ξ (s + 1) ω) ξ' • v (x s ω) (y s ω) ξ'
  have hv_cont (ξ' : Ξ) :
      Continuous (fun p : EuclideanSpace ℝ ι_x × EuclideanSpace ℝ ι_y ↦ v p.1 p.2 ξ') :=
    continuous_poissonPotential hA2.2.1 hK_cont hφ_cont ξ'
  have hv_meas_filt (s : ℕ) (ξ' : Ξ) :
      Measurable[stepSigmaAlgebra x y ξ (s + 1)] (fun ω ↦ v (x s ω) (y s ω) ξ') :=
    measurable_comp_prod (fun x' y' ↦ v x' y' ξ') (hv_cont ξ')
      ((measurable_fast_stepSigmaAlgebra x y ξ s).mono
        (stepSigmaAlgebra_mono x y ξ (Nat.le_succ s)) le_rfl)
      ((measurable_slow_stepSigmaAlgebra x y ξ s).mono
        (stepSigmaAlgebra_mono x y ξ (Nat.le_succ s)) le_rfl)
  have hv_meas (s : ℕ) (ξ' : Ξ) : Measurable (fun ω ↦ v (x s ω) (y s ω) ξ') :=
    (hv_meas_filt s ξ').mono (stepSigmaAlgebra_le hx hy hξ (s + 1)) le_rfl
  have hv_ae_bdd (s : ℕ) (ξ' : Ξ) : ∀ᵐ ω ∂μ, ‖v (x s ω) (y s ω) ξ'‖ ≤ M_ξ := by
    filter_upwards [h_ae] with ω hω; exact hv_bdd (x s ω) (hω s).1 (y s ω) (hω s).2 ξ'
  have ha_int (m : ℕ) : Integrable (a m) μ := by
    refine Integrable.mono' (integrable_const M_ξ)
      (measurable_eval_succ hx hy hξ (fun ξ' ↦ (hv_cont ξ').measurable) m).aestronglyMeasurable ?_
    filter_upwards [h_ae] with ω hω; exact hv_bdd (x m ω) (hω m).1 (y m ω) (hω m).2 _
  have hb_int (s : ℕ) : Integrable (b s) μ :=
    integrable_eval_succ_succ hx hy hξ s (hv_meas_filt s) (hv_ae_bdd s)
  have hEn_int (s : ℕ) : Integrable (E_next s) μ :=
    integrable_kernel_sum hx hy hξ hA2.2.1 hK_meas (hv_meas s) (hv_ae_bdd s) (s + 1) (s + 1)
  have hEc_int (s : ℕ) : Integrable (E_curr s) μ :=
    integrable_kernel_sum hx hy hξ hA2.2.1 hK_meas (hv_meas s) (hv_ae_bdd s) s (s + 1)
  have h_decomp (s : ℕ) :
      (∫ ω, (φ (x s ω) (y s ω) (ξ (s + 1) ω) -
          ∑ ξ', (hK (x s ω) (y s ω)).stationary ξ' • φ (x s ω) (y s ω) ξ') ∂μ) =
        (∫ ω, (a (s + 1) ω - b s ω) ∂μ) + (∫ ω, (a s ω - a (s + 1) ω) ∂μ) +
          (∫ ω, (E_next s ω - E_curr s ω) ∂μ) := by
    let d1 : Ω → EuclideanSpace ℝ ι_d := fun ω ↦ b s ω - E_next s ω
    let d2 : Ω → EuclideanSpace ℝ ι_d := fun ω ↦ a (s + 1) ω - b s ω
    let d3 : Ω → EuclideanSpace ℝ ι_d := fun ω ↦ a s ω - a (s + 1) ω
    let d4 : Ω → EuclideanSpace ℝ ι_d := fun ω ↦ E_next s ω - E_curr s ω
    have hpw : (fun ω ↦ φ (x s ω) (y s ω) (ξ (s + 1) ω) -
        ∑ ξ', (hK (x s ω) (y s ω)).stationary ξ' • φ (x s ω) (y s ω) ξ') =
        fun ω ↦ ((d1 ω + d2 ω) + d3 ω) + d4 ω := by
      ext ω : 1; dsimp only [d1, d2, d3, d4, a, b, E_next, E_curr, v]
      rw [← poissonPotential_eq hK φ (x s ω) (y s ω) (ξ (s + 1) ω)]; abel
    have hT1 := poisson_mds_vec_integral_zero hx hy hξ hA2 s (hv_meas_filt s) ⟨M_ξ, hv_ae_bdd s⟩
    have h1 := (hb_int s).sub (hEn_int s); have h2 := (ha_int (s + 1)).sub (hb_int s)
    have h3 := (ha_int s).sub (ha_int (s + 1)); have h4 := (hEn_int s).sub (hEc_int s)
    have hi12 : ∫ ω, (d1 ω + d2 ω) ∂μ = ∫ ω, d1 ω ∂μ + ∫ ω, d2 ω ∂μ := integral_add h1 h2
    have hi123 : ∫ ω, (d1 ω + d2 ω + d3 ω) ∂μ =
        ∫ ω, (d1 ω + d2 ω) ∂μ + ∫ ω, d3 ω ∂μ := integral_add (h1.add h2) h3
    have hi1234 : ∫ ω, (d1 ω + d2 ω + d3 ω + d4 ω) ∂μ =
        ∫ ω, (d1 ω + d2 ω + d3 ω) ∂μ + ∫ ω, d4 ω ∂μ := integral_add ((h1.add h2).add h3) h4
    rw [hpw, hi1234, hi123, hi12, hT1, zero_add]
  let F (s : ℕ) := ((A ^ (k - s)) * W).toEuclideanLin
  have hsum_split :
      (∑ s ∈ Finset.range (k + 1), F s (∫ ω, (φ (x s ω) (y s ω) (ξ (s + 1) ω) -
          ∑ ξ', (hK (x s ω) (y s ω)).stationary ξ' • φ (x s ω) (y s ω) ξ') ∂μ)) =
        (∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a (s + 1) ω - b s ω) ∂μ)) +
        (∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a s ω - a (s + 1) ω) ∂μ)) +
        (∑ s ∈ Finset.range (k + 1), F s (∫ ω, (E_next s ω - E_curr s ω) ∂μ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [h_decomp s, map_add, map_add]
  have hexp_sum (m : ℕ) :
      ∑ s ∈ Finset.range (m + 1), Real.exp (-r * η * ((m - s : ℕ) : ℝ)) ≤ 1 + 1 / (r * η) := by
    have heq : (∑ s ∈ Finset.range (m + 1), Real.exp (-r * η * ((m - s : ℕ) : ℝ))) =
        ∑ s ∈ Finset.range (m + 1), Real.exp (-r * η * (s : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun s ↦ Real.exp (-r * η * (s : ℝ))) (m + 1)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
    rw [heq]; simpa only [neg_mul] using sum_range_succ_exp_neg_le_bias (mul_pos hr hη) m
  have hT2_int (s : ℕ) : ∫ ω, ‖a (s + 1) ω - b s ω‖ ∂μ ≤ L_vφ * (α * M_f + β * M_g) := by
    have hae : ∀ᵐ ω ∂μ, ‖a (s + 1) ω - b s ω‖ ≤ L_vφ * (α * M_f + β * M_g) := by
      filter_upwards [h_ae, hstep] with ω hω hst
      exact (hv_lip (x (s + 1) ω) (hω (s + 1)).1 (x s ω) (hω s).1 (y (s + 1) ω) (hω (s + 1)).2
        (y s ω) (hω s).2 (ξ (s + 2) ω)).trans (mul_le_mul_of_nonneg_left (hst s) hLvφ)
    exact (integral_mono_ae ((ha_int (s + 1)).sub (hb_int s)).norm (integrable_const _)
      hae).trans_eq (by simp [MeasureTheory.integral_const, probReal_univ])
  have hT2_bound := norm_sum_weighted_integral_le hW_norm hκ (mul_nonneg hLvφ hstep_nn) hA_pow
    hexp_sum hT2_int k
  have hLK := hA2.1
  have hT4_int (s : ℕ) : ∫ ω, ‖E_next s ω - E_curr s ω‖ ∂μ ≤
      (Fintype.card Ξ : ℝ) * L_K * M_ξ * (α * M_f + β * M_g) := by
    have hae : ∀ᵐ ω ∂μ, ‖E_next s ω - E_curr s ω‖ ≤
        (Fintype.card Ξ : ℝ) * L_K * M_ξ * (α * M_f + β * M_g) := by
      filter_upwards [h_ae, hstep] with ω hω hst
      have hdr := norm_kernel_drift_le hA2.2.2.1 (x s ω) (x (s + 1) ω) (y s ω) (y (s + 1) ω)
        (ξ (s + 1) ω) fun ξ' ↦ hv_bdd (x s ω) (hω s).1 (y s ω) (hω s).2 ξ'
      exact hdr.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hst s)
        (by positivity)) hMξ).trans_eq (by ring))
    exact (integral_mono_ae ((hEn_int s).sub (hEc_int s)).norm (integrable_const _) hae).trans_eq
      (by simp [MeasureTheory.integral_const, probReal_univ])
  have hT4_bound :=
    norm_sum_weighted_integral_le hW_norm hκ (by positivity) hA_pow hexp_sum hT4_int k
  have hT3_bound : ‖∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a s ω - a (s + 1) ω) ∂μ)‖ ≤
      M_W * M_ξ * (κ + C_A + η * C_J * C_A * κ * (1 + 1 / (r * η))) := by
    let clm (s : ℕ) : EuclideanSpace ℝ ι_d →L[ℝ] EuclideanSpace ℝ ι_out :=
      LinearMap.toContinuousLinearMap (F s)
    have hclm_eq (s : ℕ) (v : EuclideanSpace ℝ ι_d) : F s v = clm s v := rfl
    have had (s : ℕ) : Integrable (fun ω ↦ a s ω - a (s + 1) ω) μ := (ha_int s).sub (ha_int (s + 1))
    have hcomm : (∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a s ω - a (s + 1) ω) ∂μ)) =
        ∫ ω, (∑ s ∈ Finset.range (k + 1), F s (a s ω - a (s + 1) ω)) ∂μ := by
      simp_rw [hclm_eq]
      refine (Finset.sum_congr rfl fun s _ ↦ ((clm s).integral_comp_comm (had s)).symm).trans ?_
      exact (integral_finsetSum _ fun s _ ↦ (clm s).integrable_comp (had s)).symm
    have hae : ∀ᵐ ω ∂μ, ‖∑ s ∈ Finset.range (k + 1), F s (a s ω - a (s + 1) ω)‖ ≤
        M_W * M_ξ * (κ + C_A + η * C_J * C_A * κ * (1 + 1 / (r * η))) := by
      filter_upwards [h_ae] with ω hω
      have h_a_bdd (m : ℕ) : ‖a m ω‖ ≤ M_ξ := hv_bdd (x m ω) (hω m).1 (y m ω) (hω m).2 _
      change ‖∑ s ∈ Finset.range (k + 1),
          ((A ^ (k - s)) * W).toEuclideanLin (a s ω - a (s + 1) ω)‖ ≤ _
      rw [matrix_telescoping_sum_id hA_eq hA_unit (fun m ↦ a m ω) k]
      have h1 : ‖((A ^ k) * W).toEuclideanLin (a 0 ω)‖ ≤ κ * M_W * M_ξ := by
        have hexp1 : Real.exp (-r * η * (k : ℝ)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [mul_pos hr hη])
        have hAW := (Matrix.l2_opNorm_mul (A ^ k) W).trans (mul_le_mul ((hA_pow k).trans
          (mul_le_of_le_one_right hκ hexp1)) hW_norm (norm_nonneg _) hκ)
        exact (Matrix.l2_opNorm_mulVec _ _).trans
          (mul_le_mul hAW (h_a_bdd 0) (norm_nonneg _) (mul_nonneg hκ hMW_nn))
      have h2 : ‖(A⁻¹ * W).toEuclideanLin (a (k + 1) ω)‖ ≤ C_A * M_W * M_ξ :=
        (Matrix.l2_opNorm_mulVec _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hA_inv hW_norm (norm_nonneg _) hCA_nn)) (h_a_bdd (k + 1)) (norm_nonneg _)
          (mul_nonneg hCA_nn hMW_nn))
      have h3 : ‖η • ∑ s ∈ Finset.range (k + 1),
            (((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1) ω)‖ ≤
          M_W * M_ξ * (η * C_J * C_A * κ * (1 + 1 / (r * η))) := by
        rw [norm_smul, Real.norm_of_nonneg hη.le]
        have hterm (s : ℕ) : ‖(((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1) ω)‖ ≤
            Real.exp (-r * η * ((k - s : ℕ) : ℝ)) * (κ * C_J * C_A * M_W * M_ξ) := by
          have h12 := (Matrix.l2_opNorm_mul (A ^ (k - s)) J).trans
            (mul_le_mul (hA_pow _) hJ_norm (norm_nonneg _) (by positivity))
          have h123 := (Matrix.l2_opNorm_mul _ A⁻¹).trans
            (mul_le_mul h12 hA_inv (norm_nonneg _) (by positivity))
          have hm := (Matrix.l2_opNorm_mul _ W).trans
            (mul_le_mul h123 hW_norm (norm_nonneg _) (by positivity))
          exact (Matrix.l2_opNorm_mulVec _ _).trans
            ((mul_le_mul hm (h_a_bdd _) (norm_nonneg _) (by positivity)).trans_eq (by ring))
        have hsum : ‖∑ s ∈ Finset.range (k + 1),
              (((A ^ (k - s)) * J * A⁻¹) * W).toEuclideanLin (a (s + 1) ω)‖ ≤
            (∑ s ∈ Finset.range (k + 1), Real.exp (-r * η * ((k - s : ℕ) : ℝ))) *
              (κ * C_J * C_A * M_W * M_ξ) :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hterm s)).trans_eq
            (Finset.sum_mul _ _ _).symm
        exact (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right (hexp_sum k)
          (by positivity))) hη.le).trans_eq (by ring)
      exact ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)).trans
        ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))
    have hint_sum : Integrable (fun ω ↦ ∑ s ∈ Finset.range (k + 1), F s (a s ω - a (s + 1) ω)) μ :=
      integrable_finsetSum _ fun s _ ↦ (clm s).integrable_comp (had s)
    rw [hcomm]; exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hint_sum.norm (integrable_const _) hae).trans_eq
        (by simp [MeasureTheory.integral_const, probReal_univ]))
  change ‖∑ s ∈ Finset.range (k + 1), F s _‖ ≤ _; rw [hsum_split]
  have hsum_tri : ‖_‖ ≤
      ‖∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a (s + 1) ω - b s ω) ∂μ)‖ +
        ‖∑ s ∈ Finset.range (k + 1), F s (∫ ω, (a s ω - a (s + 1) ω) ∂μ)‖ +
        ‖∑ s ∈ Finset.range (k + 1), F s (∫ ω, (E_next s ω - E_curr s ω) ∂μ)‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith [hsum_tri, hT2_bound, hT3_bound, hT4_bound]

end WeightedHelper

end BiasPoissonSums

end Papers.arxiv_2609_20409
