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

public import Papers.arxiv_2609_20409.BiasConstants
public import Papers.arxiv_2609_20409.BiasRecursion
public import Papers.arxiv_2609_20409.MSEDecayExamples

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Contraction, Remainder, Transient, and One-Step Bias Bounds

This module formalizes the intermediate matrix-power contraction bounds, weighted Taylor remainder
sums, transient MSE exponential bounds, and one-step Sylvester-transformed bias inequalities used
in the proof of Theorem 3 from Appendix D of Djamel Rassem Lamouri, Dorian
Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under
Constant Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_20409.fast_matrix_pow_norm_le`
- `Papers.arxiv_2609_20409.slow_matrix_pow_norm_le`
- `Papers.arxiv_2609_20409.weighted_rem_sum_le`
- `Papers.arxiv_2609_20409.norm_unrolled_sub_sub_le`
- `Papers.arxiv_2609_20409.transient_mse_sum_le`
- `Papers.arxiv_2609_20409.fast_sylvester_bias_succ_le`
- `Papers.arxiv_2609_20409.slow_sylvester_bias_succ_le`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_20409

section BiasBounds

/-- Exponential operator-norm decay bound for powers of the perturbed fast linear operator
`I - α J_{xx} - β U J_{yx}`. -/
theorem fast_matrix_pow_norm_le {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    {J_xx : Matrix ι_x ι_x ℝ} (hJxx : (-J_xx).IsHurwitzStable)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    {μ_f α β : ℝ} {U : Matrix ι_x ι_y ℝ} (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy μ_f) (hβ_pos : 0 < β)
    (hω_lt : β / α < biasOmegaStar J_xx J_xy J_yx J_yy)
    (hU : U ∈ Metric.closedBall (riccatiInit J_xx J_xy) (biasRadiusU J_xx J_xy J_yx J_yy))
    (ℓ : ℕ) :
    ‖(1 - α • J_xx - β • (U * J_yx)) ^ ℓ‖ ≤
      Real.sqrt (condNumber (lyapunovSolution J_xx)) *
        Real.exp (-biasFastDecayRate J_xx * α * (ℓ : ℝ)) := by
  set L := lyapunovSolution J_xx
  set R_U := biasRadiusU J_xx J_xy J_yx J_yy; set U₀ := riccatiInit J_xx J_xy
  set eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
  have hL := posDef_lyapunovSolution hJxx
  have hLyap := transpose_mul_lyapunovSolution_add_mul hJxx
  have hRU_pos := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta
  have hU_norm := l2_opNorm_le_of_mem_riccatiBall hU
  have hα_at : α ≤ fastAlphaStar L J_xx J_yx R_U U₀ eps4 := by
    have hlt := hα_lt; rw [biasAlphaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
  have hω_e0 : β / α ≤ riccatiEps0 J_xx J_xy J_yx J_yy R_U := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
  have hω_e1 : β / α ≤ riccatiEps1 J_xx J_xy J_yx J_yy R_U := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hlt).2).2).1.le
  have hω_e5 : β / α ≤ fastEps5 L J_xx J_yx R_U U₀ (biasMJ J_yx)
      (fastAlphaStar L J_xx J_yx R_U U₀ eps4) := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
      (lt_min_iff.mp hlt).2).2).2).2).2.le
  have hcon := lyapunov_fast_contraction hL hLyap (l2_opNorm_le_biasMJ J_yx) hRU_pos hU_norm
    hα_pos hα_at hβ_pos.le ((div_le_iff₀ hα_pos).mp (le_min hω_e0 hω_e1))
    ((div_le_iff₀ hα_pos).mp hω_e5)
  have hpow := (lyapunovMatrixNorm_pow_le hL (1 - α • J_xx - β • (U * J_yx)) ℓ).trans
    (pow_le_pow_left₀ (lyapunovMatrixNorm_nonneg L _) hcon ℓ)
  have hexp_pow : Real.exp (-(8 * ‖L‖)⁻¹ * α) ^ ℓ =
      Real.exp (-biasFastDecayRate J_xx * α * (ℓ : ℝ)) := by
    rw [← Real.exp_nat_mul, biasFastDecayRate_def]
    congr 1; ring
  exact (l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm hL _).trans
    ((mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)).trans_eq (by rw [hexp_pow]))

/-- Exponential operator-norm decay bound for powers of the perturbed slow linear operator
`I - β (J_{yy} - J_{yx} U)`. -/
theorem slow_matrix_pow_norm_le {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    {μ_g β : ℝ} {U : Matrix ι_x ι_y ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy μ_g)
    (hU : U ∈ Metric.closedBall (riccatiInit J_xx J_xy) (biasRadiusU J_xx J_xy J_yx J_yy))
    (ℓ : ℕ) :
    ‖(1 - β • (J_yy - J_yx * U)) ^ ℓ‖ ≤
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
        Real.exp (-biasSlowDecayRate J_xx J_xy J_yx J_yy * β * (ℓ : ℝ)) := by
  set Delta := J_yy - J_yx * J_xx⁻¹ * J_xy; set G := lyapunovSolution Delta
  set R_U := biasRadiusU J_xx J_xy J_yx J_yy
  have hG := posDef_lyapunovSolution hDelta
  have hLyap := transpose_mul_lyapunovSolution_add_mul hDelta
  have hRU_pos := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta
  have hcal : 4 * ‖G‖ * Real.sqrt (condNumber G) * biasMJ J_yx * R_U ≤ 1 :=
    (biasRadiusU_cal_eq_one J_xx J_xy J_yx J_yy hDelta).le
  have hβ_sb : β ≤ slowBetaStar G Delta (biasMJ J_yx) R_U := by
    have hlt := hβ_lt; rw [biasBetaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
  have hU_dist : ‖U - riccatiInit J_xx J_xy‖ ≤ R_U := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hU
  have hAy_rw : 1 - β • (J_yy - J_yx * U) =
      1 - β • (Delta - J_yx * (U - riccatiInit J_xx J_xy)) := by
    rw [schur_sub_eq J_xx J_xy J_yx J_yy U]
  have hcon := lyapunov_slow_contraction hG hLyap (l2_opNorm_le_biasMJ J_yx) hRU_pos hcal
    hU_dist hβ_pos hβ_sb
  rw [← hAy_rw] at hcon
  have hpow := (lyapunovMatrixNorm_pow_le hG (1 - β • (J_yy - J_yx * U)) ℓ).trans
    (pow_le_pow_left₀ (lyapunovMatrixNorm_nonneg G _) hcon ℓ)
  have hexp_pow : Real.exp (-(8 * ‖G‖)⁻¹ * β) ^ ℓ =
      Real.exp (-biasSlowDecayRate J_xx J_xy J_yx J_yy * β * (ℓ : ℝ)) := by
    rw [← Real.exp_nat_mul, biasSlowDecayRate_def]
    congr 1; ring
  exact (l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm hG _).trans
    ((mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)).trans_eq (by rw [hexp_pow]))

/-- Generic norm bound for exponentially weighted matrix-vector sums of expected Taylor
remainders. -/
theorem weighted_rem_sum_le {ι_x ι_y ι₁ ι₂ Ω : Type*}
    [Fintype ι_x] [Fintype ι_y] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [MeasurableSpace Ω] {μ : Measure Ω}
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (A : Matrix ι₂ ι₂ ℝ) (W : Matrix ι₂ ι₁ ℝ)
    (R : ℕ → Ω → EuclideanSpace ℝ ι₁)
    {η κ q γ M_W C_R : ℝ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (hMW : 0 ≤ M_W)
    (hA : ∀ ℓ : ℕ, ‖A ^ ℓ‖ ≤ κ * Real.exp (-q * γ * (ℓ : ℝ)))
    (hW : ‖W‖ ≤ M_W)
    (hR : ∀ j : ℕ, ∫ ω, ‖R j ω‖ ∂μ ≤ C_R * (mseX μ h x y j + mseY μ yStar y j))
    (m : ℕ) :
    η * ‖∑ j ∈ Finset.range (m + 1), (A ^ (m - j) * W).toEuclideanLin (∫ ω, R j ω ∂μ)‖ ≤
      η * (κ * M_W * C_R) *
        ∑ j ∈ Finset.range (m + 1),
          Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
  have hsum :
      ‖∑ j ∈ Finset.range (m + 1), (A ^ (m - j) * W).toEuclideanLin (∫ ω, R j ω ∂μ)‖ ≤
        (κ * M_W * C_R) *
          ∑ j ∈ Finset.range (m + 1),
            Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hlin := (A ^ (m - j) * W).l2_opNorm_mulVec (∫ ω, R j ω ∂μ)
    have hmat : ‖A ^ (m - j) * W‖ ≤ κ * Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * M_W :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hA (m - j)) hW (norm_nonneg _)
        (mul_nonneg hκ (Real.exp_pos _).le))
    have hint : ‖∫ ω, R j ω ∂μ‖ ≤ C_R * (mseY μ yStar y j + mseX μ h x y j) := by
      rw [add_comm]
      exact (norm_integral_le_integral_norm _).trans (hR j)
    calc ‖(A ^ (m - j) * W).toEuclideanLin (∫ ω, R j ω ∂μ)‖
        ≤ ‖A ^ (m - j) * W‖ * ‖∫ ω, R j ω ∂μ‖ := hlin
      _ ≤ (κ * Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * M_W) *
            (C_R * (mseY μ yStar y j + mseX μ h x y j)) :=
          mul_le_mul hmat hint (norm_nonneg _) (by positivity)
      _ = (κ * M_W * C_R) *
            (Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j)) := by
          ring
  calc η * ‖∑ j ∈ Finset.range (m + 1), (A ^ (m - j) * W).toEuclideanLin (∫ ω, R j ω ∂μ)‖
      ≤ η * ((κ * M_W * C_R) *
          ∑ j ∈ Finset.range (m + 1),
            Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j)) :=
        mul_le_mul_of_nonneg_left hsum hη
    _ = η * (κ * M_W * C_R) *
          ∑ j ∈ Finset.range (m + 1),
            Real.exp (-q * γ * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
        ring

/-- Triangle-inequality decomposition for an unrolled two-term additive perturbation recursion. -/
theorem norm_unrolled_sub_sub_le {E₁ E₂ E : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v₀ : E) (α β : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (T₁ : ℕ → E₁ →ₗ[ℝ] E) (T₂ : ℕ → E₂ →ₗ[ℝ] E)
    (r₁ m₁ : ℕ → E₁) (r₂ m₂ : ℕ → E₂) (n : ℕ) :
    ‖v₀ - α • ∑ j ∈ Finset.range n, T₁ j (r₁ j + m₁ j) -
        β • ∑ j ∈ Finset.range n, T₂ j (r₂ j + m₂ j)‖ ≤
      ‖v₀‖ + α * ‖∑ j ∈ Finset.range n, T₁ j (r₁ j)‖ +
        β * ‖∑ j ∈ Finset.range n, T₂ j (r₂ j)‖ +
        (α * ‖∑ j ∈ Finset.range n, T₁ j (m₁ j)‖ +
          β * ‖∑ j ∈ Finset.range n, T₂ j (m₂ j)‖) := by
  have hsp1 : ∑ j ∈ Finset.range n, T₁ j (r₁ j + m₁ j) =
      (∑ j ∈ Finset.range n, T₁ j (r₁ j)) + ∑ j ∈ Finset.range n, T₁ j (m₁ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _
  have hsp2 : ∑ j ∈ Finset.range n, T₂ j (r₂ j + m₂ j) =
      (∑ j ∈ Finset.range n, T₂ j (r₂ j)) + ∑ j ∈ Finset.range n, T₂ j (m₂ j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _
  rw [hsp1, hsp2]
  have h1 := norm_sub_le
    (v₀ - α • ((∑ j ∈ Finset.range n, T₁ j (r₁ j)) + ∑ j ∈ Finset.range n, T₁ j (m₁ j)))
    (β • ((∑ j ∈ Finset.range n, T₂ j (r₂ j)) + ∑ j ∈ Finset.range n, T₂ j (m₂ j)))
  have h2 := norm_sub_le v₀
    (α • ((∑ j ∈ Finset.range n, T₁ j (r₁ j)) + ∑ j ∈ Finset.range n, T₁ j (m₁ j)))
  rw [norm_smul, Real.norm_of_nonneg hα] at h2
  rw [norm_smul, Real.norm_of_nonneg hβ] at h1
  have h3 := norm_add_le (∑ j ∈ Finset.range n, T₁ j (r₁ j)) (∑ j ∈ Finset.range n, T₁ j (m₁ j))
  have h4 := norm_add_le (∑ j ∈ Finset.range n, T₂ j (r₂ j)) (∑ j ∈ Finset.range n, T₂ j (m₂ j))
  nlinarith

/-- Combined transient exponential bound for the fast and slow MSE decay sums with coefficients
`biasTransientA` and `biasTransientB`. -/
theorem transient_mse_sum_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    [Fintype Ξ] [DecidableEq Ξ] [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    {L_K L_f μ_f L_g μ_g M_2f M_2g α β : ℝ}
    {J_xx : Matrix ι_x ι_x ℝ} (hJxx : (-J_xx).IsHurwitzStable)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    (hμf : 0 < μ_f) (hμg : 0 < μ_g) (hM2f : 0 ≤ M_2f)
    (hα_pos : 0 < α) (hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy μ_f)
    (hβ_pos : 0 < β) (hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy μ_g)
    (hβα : β ≤ α) (m : ℕ) :
    let L_R := taylorLipConst M_2f M_2g
    let d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
    let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
    let R_X := sylvesterRadius J_xx J_yx
    let M_I' := 1 + R_X * M_U
    let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
    let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
    let c := biasFastDecayRate J_xx
    let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
    let c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
    let C_x1 := 2 * scondL * L_R * d_1
    let C_x3 := 2 * scondL * M_U * L_R * d_1
    let C_y1 := 2 * R_X * scondG * L_R * d_1
    let C_y3 := 2 * M_I' * scondG * L_R * d_1
    let D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
    (α + β) * (C_x1 + C_x3) *
        (mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m) +
      β * (C_y1 + C_y3) *
        (mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m) ≤
      biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
          Real.exp (-β * c_hat * (m : ℝ)) * mseX μ h x y 0 +
        biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
          Real.exp (-β * c_hat * (m : ℝ)) * mseY μ yStar y 0 := by
  dsimp only
  set L_R := taylorLipConst M_2f M_2g
  set d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  set M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  set R_X := sylvesterRadius J_xx J_yx
  set M_I' := 1 + R_X * M_U
  set scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
  set scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
  set c := biasFastDecayRate J_xx
  set d := biasSlowDecayRate J_xx J_xy J_yx J_yy
  set c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
  set C_x1 := 2 * scondL * L_R * d_1
  set C_x3 := 2 * scondL * M_U * L_R * d_1
  set C_y1 := 2 * R_X * scondG * L_R * d_1
  set C_y3 := 2 * M_I' * scondG * L_R * d_1
  set D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
  set α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
  set β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  have hc_pos : 0 < c := biasFastDecayRate_pos hJxx
  have hd_pos : 0 < d := biasSlowDecayRate_pos J_xx J_xy J_yx J_yy hDelta
  have hchat_pos : 0 < c_hat := biasTransientDecayRate_pos hμf hμg hJxx J_xy J_yx J_yy hDelta
  have hαμ0 : 0 < α * μ_f := mul_pos hα_pos hμf
  have hαμ1 : α * μ_f ≤ 1 := by
    have hlt := hα_lt; dsimp only [α_star] at hlt; rw [biasAlphaStar_def] at hlt
    exact ((lt_div_iff₀ hμf).mp (lt_of_lt_of_le hlt (min_le_left _ _))).le
  have hβμ0 : 0 < β * μ_g := mul_pos hβ_pos hμg
  have hβμ1 : β * μ_g ≤ 1 := by
    have hlt := hβ_lt; dsimp only [β_star] at hlt; rw [biasBetaStar_def] at hlt
    exact ((lt_div_iff₀ hμg).mp (lt_of_lt_of_le hlt (min_le_left _ _))).le
  have hD1_nn : 0 ≤ D_1 := mseConstD1_nonneg K 𝒳 𝒴 g L_K L_g hμg
  set δ := β * c_hat
  have hδ_pos : 0 < δ := mul_pos hβ_pos hchat_pos
  have h4chat : 4 * c_hat = min (min c d) (min μ_f μ_g) := by
    dsimp only [c_hat]; rw [biasTransientDecayRate_def]; ring
  have h4c : 4 * c_hat ≤ c := h4chat ▸ (min_le_left _ _).trans (min_le_left _ _)
  have h4d : 4 * c_hat ≤ d := h4chat ▸ (min_le_left _ _).trans (min_le_right _ _)
  have h4μf : 4 * c_hat ≤ μ_f := h4chat ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h4μg : 4 * c_hat ≤ μ_g := h4chat ▸ (min_le_right _ _).trans (min_le_right _ _)
  have h2δ_ca : 2 * δ ≤ c * α := by
    calc 2 * δ = β * (2 * c_hat) := by dsimp only [δ]; ring
      _ ≤ α * c := mul_le_mul hβα (by linarith) (by positivity) hα_pos.le
      _ = c * α := by ring
  have h2δ_db : 2 * δ ≤ d * β := by
    calc 2 * δ = β * (2 * c_hat) := by dsimp only [δ]; ring
      _ ≤ β * d := mul_le_mul_of_nonneg_left (by linarith) hβ_pos.le
      _ = d * β := by ring
  have h4δ_min : 4 * δ ≤ min (α * μ_f) (β * μ_g) := by
    refine le_min ?_ ?_
    · calc 4 * δ = β * (4 * c_hat) := by dsimp only [δ]; ring
        _ ≤ α * μ_f := mul_le_mul hβα h4μf (by positivity) hα_pos.le
    · calc 4 * δ = β * (4 * c_hat) := by dsimp only [δ]; ring
        _ ≤ β * μ_g := mul_le_mul_of_nonneg_left h4μg hβ_pos.le
  have h2δ_αμ : 2 * δ ≤ α * μ_f := by linarith [h4δ_min.trans (min_le_left _ _)]
  have hu_c := mseDecayU_le_exp h μ x y hαμ0 hαμ1 hc_pos hα_pos hδ_pos.le h2δ_ca h2δ_αμ m
  have hw_c := mseDecayW_le_exp h yStar μ x y hD1_nn hβ_pos.le hαμ0 hαμ1 hβμ0 hβμ1
    hc_pos hα_pos hδ_pos h2δ_ca h4δ_min m
  have hu_d := mseDecayU_le_exp h μ x y hαμ0 hαμ1 hd_pos hβ_pos hδ_pos.le h2δ_db h2δ_αμ m
  have hw_d := mseDecayW_le_exp h yStar μ x y hD1_nn hβ_pos.le hαμ0 hαμ1 hβμ0 hβμ1
    hd_pos hβ_pos hδ_pos h2δ_db h4δ_min m
  have hcancel : D_1 * β * (2 * δ * Real.exp 1)⁻¹ = D_1 / (2 * c_hat * Real.exp 1) := by
    dsimp only [δ]; rw [div_eq_mul_inv]
    have h1 : 2 * (β * c_hat) * Real.exp 1 = β * (2 * c_hat * Real.exp 1) := by ring
    rw [h1, mul_inv, ← mul_assoc, mul_assoc D_1 β β⁻¹, mul_inv_cancel₀ hβ_pos.ne', mul_one]
  set E_0 := mseY μ yStar y 0 + (1 + D_1 / (2 * c_hat * Real.exp 1)) * mseX μ h x y 0
  have hE0_nn : 0 ≤ E_0 :=
    add_nonneg (mseY_nonneg μ yStar y 0) (mul_nonneg (by positivity) (mseX_nonneg μ h x y 0))
  have huw_c : mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m ≤
      (1 + 2 / (c * α)) * Real.exp (-δ * (m : ℝ)) * E_0 := by
    rw [hcancel] at hw_c; dsimp only [E_0]; linarith
  have huw_d : mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m ≤
      (1 + 2 / (d * β)) * Real.exp (-δ * (m : ℝ)) * E_0 := by
    rw [hcancel] at hw_d; dsimp only [E_0]; linarith
  have hLR := taylorLipConst_nonneg hM2f M_2g
  have hd1 := biasTrackingFactor_nonneg (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  have hMU : 0 ≤ M_U := add_nonneg (biasRadiusU_nonneg J_xx J_xy J_yx J_yy) (norm_nonneg _)
  have hRX := sylvesterRadius_nonneg J_xx J_yx
  have hCx_nn : 0 ≤ C_x1 + C_x3 := by positivity
  have hCy_nn : 0 ≤ C_y1 + C_y3 := by positivity
  have hfac_c : (α + β) * (1 + 2 / (c * α)) ≤ 2 * α_star + 4 / c := by
    have h1 : (α + β) * (2 / (c * α)) ≤ 4 / c := by
      have hle : (α + β) * (2 / (c * α)) ≤ (2 * α) * (2 / (c * α)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have heq : (2 * α) * (2 / (c * α)) = 4 / c := by
        have hαne : α ≠ 0 := hα_pos.ne'
        have hcne : c ≠ 0 := hc_pos.ne'
        field_simp; ring
      exact hle.trans_eq heq
    linarith
  have hfac_d : β * (1 + 2 / (d * β)) ≤ β_star + 2 / d := by
    have heq : β * (2 / (d * β)) = 2 / d := by
      have hβne : β ≠ 0 := hβ_pos.ne'
      have hdne : d ≠ 0 := hd_pos.ne'
      field_simp
    linarith [show β * (1 + 2 / (d * β)) = β + β * (2 / (d * β)) by ring]
  have hterm_c : (α + β) * (C_x1 + C_x3) *
      (mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m) ≤
      ((C_x1 + C_x3) * (2 * α_star + 4 / c)) * (Real.exp (-δ * (m : ℝ)) * E_0) := by
    calc (α + β) * (C_x1 + C_x3) *
          (mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m)
        ≤ (α + β) * (C_x1 + C_x3) * ((1 + 2 / (c * α)) * Real.exp (-δ * (m : ℝ)) * E_0) :=
          mul_le_mul_of_nonneg_left huw_c (by positivity)
      _ = (C_x1 + C_x3) * ((α + β) * (1 + 2 / (c * α))) * (Real.exp (-δ * (m : ℝ)) * E_0) := by
          ring
      _ ≤ (C_x1 + C_x3) * (2 * α_star + 4 / c) * (Real.exp (-δ * (m : ℝ)) * E_0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_c hCx_nn) (by positivity)
  have hterm_d : β * (C_y1 + C_y3) *
      (mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m) ≤
      ((C_y1 + C_y3) * (β_star + 2 / d)) * (Real.exp (-δ * (m : ℝ)) * E_0) := by
    calc β * (C_y1 + C_y3) *
          (mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m)
        ≤ β * (C_y1 + C_y3) * ((1 + 2 / (d * β)) * Real.exp (-δ * (m : ℝ)) * E_0) :=
          mul_le_mul_of_nonneg_left huw_d (by positivity)
      _ = (C_y1 + C_y3) * (β * (1 + 2 / (d * β))) * (Real.exp (-δ * (m : ℝ)) * E_0) := by ring
      _ ≤ (C_y1 + C_y3) * (β_star + 2 / d) * (Real.exp (-δ * (m : ℝ)) * E_0) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_d hCy_nn) (by positivity)
  calc (α + β) * (C_x1 + C_x3) *
          (mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m) +
        β * (C_y1 + C_y3) *
          (mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m)
      ≤ ((C_x1 + C_x3) * (2 * α_star + 4 / c) + (C_y1 + C_y3) * (β_star + 2 / d)) *
          (Real.exp (-δ * (m : ℝ)) * E_0) := by linarith
    _ = biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
            Real.exp (-β * c_hat * (m : ℝ)) * mseX μ h x y 0 +
          biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
            Real.exp (-β * c_hat * (m : ℝ)) * mseY μ yStar y 0 := by
        rw [biasTransientA_def, biasTransientB_def]
        dsimp only [δ, E_0, C_x1, C_x3, C_y1, C_y3, L_R, d_1, M_U, R_X, M_I', scondL, scondG,
          c, d, c_hat, D_1, α_star, β_star]
        rw [show -(β * biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy) * (m : ℝ) =
          -β * biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy * (m : ℝ) by ring]
        ring

private lemma fast_sylvester_bias_unrolled_norm_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ)
    (U : Matrix ι_x ι_y ℝ) (A_x : Matrix ι_x ι_x ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (m : ℕ)
    (hunroll : sylvesterBiasFast U μ h yStar x y (m + 1) =
      (A_x ^ (m + 1)).toEuclideanLin (sylvesterBiasFast U μ h yStar x y 0) -
      α • ∑ j ∈ Finset.range (m + 1),
        (A_x ^ (m - j)).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) -
      β • ∑ j ∈ Finset.range (m + 1),
        ((A_x ^ (m - j)) * U).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)) :
    ‖sylvesterBiasFast U μ h yStar x y (m + 1)‖ ≤
      ‖(A_x ^ (m + 1)).toEuclideanLin (sylvesterBiasFast U μ h yStar x y 0)‖ +
        α * ‖∑ j ∈ Finset.range (m + 1),
          (A_x ^ (m - j)).toEuclideanLin
            (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ +
        β * ‖∑ j ∈ Finset.range (m + 1),
          ((A_x ^ (m - j)) * U).toEuclideanLin
            (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ +
        (α * ‖∑ j ∈ Finset.range (m + 1),
            (A_x ^ (m - j)).toEuclideanLin
              (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)‖ +
          β * ‖∑ j ∈ Finset.range (m + 1),
            ((A_x ^ (m - j)) * U).toEuclideanLin
              (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)‖) := by
  rw [hunroll]
  exact norm_unrolled_sub_sub_le
    ((A_x ^ (m + 1)).toEuclideanLin (sylvesterBiasFast U μ h yStar x y 0)) α β hα hβ
    (fun j ↦ (A_x ^ (m - j)).toEuclideanLin)
    (fun j ↦ ((A_x ^ (m - j)) * U).toEuclideanLin)
    (fun j ↦ ∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)
    (fun j ↦ ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)
    (fun j ↦ ∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)
    (fun j ↦ ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ) (m + 1)

private lemma slow_sylvester_bias_unrolled_norm_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (f_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (g_bar : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_y)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y) (ξ : ℕ → Ω → Ξ)
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) (A_y : Matrix ι_y ι_y ℝ) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (m : ℕ)
    (hunroll : sylvesterBiasSlow U X μ h yStar x y (m + 1) =
      (A_y ^ (m + 1)).toEuclideanLin (sylvesterBiasSlow U X μ h yStar x y 0) -
      α • ∑ j ∈ Finset.range (m + 1),
        ((A_y ^ (m - j)) * X).toEuclideanLin
          ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) -
      β • ∑ j ∈ Finset.range (m + 1),
        ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
          ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
            ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)) :
    ‖sylvesterBiasSlow U X μ h yStar x y (m + 1)‖ ≤
      ‖(A_y ^ (m + 1)).toEuclideanLin (sylvesterBiasSlow U X μ h yStar x y 0)‖ +
        α * ‖∑ j ∈ Finset.range (m + 1),
          ((A_y ^ (m - j)) * X).toEuclideanLin
            (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ +
        β * ‖∑ j ∈ Finset.range (m + 1),
          ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
            (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ +
        (α * ‖∑ j ∈ Finset.range (m + 1),
            ((A_y ^ (m - j)) * X).toEuclideanLin
              (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ)‖ +
          β * ‖∑ j ∈ Finset.range (m + 1),
            ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
              (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ)‖) := by
  rw [hunroll]
  have hsp1 : ∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
      ((∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
        ∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) =
      (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
        (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)) +
      ∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
        (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _
  have hsp2 : ∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
      ((∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ) +
        ∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ) =
      (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
        (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)) +
      ∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
        (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ map_add _ _ _
  rw [hsp1, hsp2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hβ]
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hα]
  have h3 := mul_le_mul_of_nonneg_left (norm_add_le
    (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
      (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ))
    (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
      (∫ ω, (f (x j ω) (y j ω) (ξ (j + 1) ω) - f_bar (x j ω) (y j ω)) ∂μ))) hα
  have h4 := mul_le_mul_of_nonneg_left (norm_add_le
    (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
      (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ))
    (∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
      (∫ ω, (g (x j ω) (y j ω) (ξ (j + 1) ω) - g_bar (x j ω) (y j ω)) ∂μ))) hβ
  exact (add_le_add
    (add_le_add_right h3 _) h4).trans_eq (by ring)

private lemma combine_fast_succ_bounds
    {lhs t₀ r₁ r₂ p₁ p₂ B₀ B_lin B_lin' B_rem₁ B_rem₂ Q_a Q_b Q_ab : ℝ}
    (htri : lhs ≤ t₀ + r₁ + r₂ + (p₁ + p₂))
    (hinit : t₀ ≤ B₀)
    (hrem : r₁ + r₂ ≤ B_rem₁ + B_rem₂)
    (hpoiss : p₁ + p₂ ≤ B_lin + Q_a + Q_b + Q_ab)
    (hlin : B_lin ≤ B_lin') :
    lhs ≤ B₀ + B_lin' + B_rem₁ + B_rem₂ + Q_a + Q_b + Q_ab := by
  linarith

private lemma fast_poiss_rearrange {a1 b1 a3 b2 a4 b4 : ℝ} :
    a1 + b1 + a3 + b2 + a4 + b4 = (a1 + b1 + b4) + a3 + b2 + a4 := by
  ring

private lemma combine_slow_succ_bounds
    {lhs t₀ r₁ r₂ p₁ p₂ B₀ B_lin B_lin' B_rem₁ B_rem₂ Q_ab Q_b : ℝ}
    (htri : lhs ≤ t₀ + r₁ + r₂ + (p₁ + p₂))
    (hinit : t₀ ≤ B₀)
    (hrem : r₁ + r₂ ≤ B_rem₁ + B_rem₂)
    (hpoiss : p₁ + p₂ ≤ B_lin + Q_ab + Q_b)
    (hlin : B_lin ≤ B_lin') :
    lhs ≤ B₀ + B_lin' + B_rem₁ + B_rem₂ + Q_ab + Q_b := by
  linarith

private lemma sum_mul_one_toEuclideanLin {ι_x : Type*} [Fintype ι_x] [DecidableEq ι_x]
    (A_x : Matrix ι_x ι_x ℝ) (v : ℕ → EuclideanSpace ℝ ι_x) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), (A_x ^ (m - j) * (1 : Matrix ι_x ι_x ℝ)).toEuclideanLin (v j) =
      ∑ j ∈ Finset.range (m + 1), (A_x ^ (m - j)).toEuclideanLin (v j) := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_one]

private lemma fast_rem_step
    {r₁ r₂ α β α_star β_star ω_star c C_x1 C_x3 F_x2 M_inf S_c U_c : ℝ}
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hc_pos : 0 < c)
    (hα_lt : α < α_star) (hβ_lt : β < β_star) (hω_lt : β / α < ω_star)
    (hCx1_nn : 0 ≤ C_x1) (hCx3_nn : 0 ≤ C_x3) (hMinf_nn : 0 ≤ M_inf) (hUc_nn : 0 ≤ U_c)
    (hFx2_def : F_x2 = C_x1 * (α_star + c⁻¹) + C_x3 * (β_star + ω_star * c⁻¹))
    (hRf : r₁ ≤ α * C_x1 * S_c)
    (hRg : r₂ ≤ β * C_x3 * S_c)
    (hSc : S_c ≤ (1 + 1 / (c * α)) * M_inf + U_c) :
    r₁ + r₂ ≤ F_x2 * M_inf + (α + β) * (C_x1 + C_x3) * U_c := by
  have hα_fac : α * (1 + 1 / (c * α)) ≤ α_star + c⁻¹ := by
    have heq : α * (1 + 1 / (c * α)) = α + c⁻¹ := by
      rw [mul_add, mul_one, one_div, mul_inv, ← mul_assoc, mul_comm α c⁻¹, mul_assoc c⁻¹ α α⁻¹,
        mul_inv_cancel₀ hα_pos.ne', mul_one]
    exact heq.trans_le (add_le_add_left hα_lt.le c⁻¹)
  have hβ_fac : β * (1 + 1 / (c * α)) ≤ β_star + ω_star * c⁻¹ := by
    have heq : β * (1 + 1 / (c * α)) = β + (β / α) * c⁻¹ := by
      rw [mul_add, mul_one, one_div, mul_inv, div_eq_mul_inv]
      ring
    have hω_le : (β / α) * c⁻¹ ≤ ω_star * c⁻¹ :=
      mul_le_mul_of_nonneg_right hω_lt.le (inv_nonneg.mpr hc_pos.le)
    exact heq.trans_le (add_le_add hβ_lt.le hω_le)
  have h1 : α * C_x1 * S_c ≤ C_x1 * (α_star + c⁻¹) * M_inf + α * C_x1 * U_c := by
    calc α * C_x1 * S_c
        ≤ α * C_x1 * ((1 + 1 / (c * α)) * M_inf + U_c) :=
          mul_le_mul_of_nonneg_left hSc (by positivity)
      _ = C_x1 * (α * (1 + 1 / (c * α))) * M_inf + α * C_x1 * U_c := by ring
      _ ≤ C_x1 * (α_star + c⁻¹) * M_inf + α * C_x1 * U_c :=
          add_le_add_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_fac hCx1_nn) hMinf_nn) _
  have h2 : β * C_x3 * S_c ≤ C_x3 * (β_star + ω_star * c⁻¹) * M_inf + β * C_x3 * U_c := by
    calc β * C_x3 * S_c
        ≤ β * C_x3 * ((1 + 1 / (c * α)) * M_inf + U_c) :=
          mul_le_mul_of_nonneg_left hSc (by positivity)
      _ = C_x3 * (β * (1 + 1 / (c * α))) * M_inf + β * C_x3 * U_c := by ring
      _ ≤ C_x3 * (β_star + ω_star * c⁻¹) * M_inf + β * C_x3 * U_c :=
          add_le_add_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_fac hCx3_nn) hMinf_nn) _
  have htrans_le : α * C_x1 * U_c + β * C_x3 * U_c ≤ (α + β) * (C_x1 + C_x3) * U_c := by
    have hnonneg : 0 ≤ α * C_x3 + β * C_x1 :=
      add_nonneg (mul_nonneg hα_pos.le hCx3_nn) (mul_nonneg hβ_pos.le hCx1_nn)
    have hcoeff : α * C_x1 + β * C_x3 ≤ (α + β) * (C_x1 + C_x3) :=
      (le_add_of_nonneg_right hnonneg).trans_eq (by ring)
    calc α * C_x1 * U_c + β * C_x3 * U_c
        = (α * C_x1 + β * C_x3) * U_c := by ring
      _ ≤ ((α + β) * (C_x1 + C_x3)) * U_c := mul_le_mul_of_nonneg_right hcoeff hUc_nn
  calc r₁ + r₂
      ≤ (C_x1 * (α_star + c⁻¹) * M_inf + α * C_x1 * U_c) +
          (C_x3 * (β_star + ω_star * c⁻¹) * M_inf + β * C_x3 * U_c) :=
        add_le_add (hRf.trans h1) (hRg.trans h2)
    _ = F_x2 * M_inf + (α * C_x1 * U_c + β * C_x3 * U_c) := by rw [hFx2_def]; ring
    _ ≤ F_x2 * M_inf + (α + β) * (C_x1 + C_x3) * U_c :=
        add_le_add_right htrans_le (F_x2 * M_inf)

private lemma fast_poiss_step
    {α β ω_star A1 A2 B1 B4 : ℝ} (F_x1 : ℝ)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hω_lt : β / α < ω_star) (hB4_nn : 0 ≤ B4)
    (hFx1_def : F_x1 = max A1 (A2 + B1 + ω_star * B4)) :
    α * A1 + β * (A2 + B1) + (β ^ 2 / α) * B4 ≤ F_x1 * (α + β) := by
  have hω_B4 : (β ^ 2 / α) * B4 ≤ β * (ω_star * B4) := by
    have heq : (β ^ 2 / α) * B4 = β * ((β / α) * B4) := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hω_lt.le hB4_nn) hβ_pos.le
  have hFx1_a : A1 ≤ F_x1 := hFx1_def ▸ le_max_left _ _
  have hFx1_b : A2 + B1 + ω_star * B4 ≤ F_x1 := hFx1_def ▸ le_max_right _ _
  calc α * A1 + β * (A2 + B1) + (β ^ 2 / α) * B4
      ≤ α * A1 + β * (A2 + B1 + ω_star * B4) :=
        (add_le_add_right hω_B4 _).trans_eq (by ring)
    _ ≤ α * F_x1 + β * F_x1 :=
        add_le_add (mul_le_mul_of_nonneg_left hFx1_a hα_pos.le)
          (mul_le_mul_of_nonneg_left hFx1_b hβ_pos.le)
    _ = F_x1 * (α + β) := by ring

/-- One-step norm bound at step `m + 1` for the fast Sylvester-transformed bias block `s^x`. -/
theorem fast_sylvester_bias_succ_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {L_K L_f μ_f L_g μ_g M_2f M_2g α β : ℝ}
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_f)
    (hβ_pos : 0 < β)
    (hβ_lt : β < biasBetaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_g)
    (hω_lt : β / α < biasOmegaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar))
    (hU : U ∈ Metric.closedBall
      (riccatiInit (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar))
      (biasRadiusU (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
        (jacobianYY (avgSlowField g K hK) (h yStar) yStar)))
    (hU_sol : IsRiccatiSolution (β / α)
      (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) U)
    (hX : X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ)
      ((β / α) * sylvesterRadius (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar)))
    (hX_sol : IsSylvesterSolution (β / α)
      (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) U X)
    (m : ℕ) :
    let f_bar := avgFastField f K hK
    let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar
    let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar
    let J_yy := jacobianYY g_bar (h yStar) yStar
    let L_R := taylorLipConst M_2f M_2g
    let d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
    let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
    let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
    let c := biasFastDecayRate J_xx
    let α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
    let β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
    let ω_star := biasOmegaStar J_xx J_xy J_yx J_yy
    let C_x1 := 2 * scondL * L_R * d_1
    let C_x3 := 2 * scondL * M_U * L_R * d_1
    let F_x1 := max (biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
      (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx + biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
        ω_star * biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
    let F_x2 := C_x1 * (α_star + c⁻¹) + C_x3 * (β_star + ω_star * c⁻¹)
    let D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
    ‖sylvesterBiasFast U μ h yStar x y (m + 1)‖ ≤
      Real.exp (-((m + 1 : ℕ) : ℝ) * c * α) * scondL * ‖sylvesterBiasFast U μ h yStar x y 0‖ +
        F_x1 * (α + β) +
        F_x2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
          mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
        (α + β) * (C_x1 + C_x3) *
          (mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m) +
        α ^ 2 * biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        β ^ 2 * biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
        α * β * (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
          biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) := by
  dsimp only
  set f_bar := avgFastField f K hK
  set g_bar := avgSlowField g K hK
  set J_xx := jacobianXX f_bar (h yStar) yStar
  set J_xy := jacobianXY f_bar (h yStar) yStar
  set J_yx := jacobianYX g_bar (h yStar) yStar
  set J_yy := jacobianYY g_bar (h yStar) yStar
  set L_R := taylorLipConst M_2f M_2g
  set d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  set M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  set scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
  set c := biasFastDecayRate J_xx
  set α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
  set β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  set ω_star := biasOmegaStar J_xx J_xy J_yx J_yy
  set C_x1 := 2 * scondL * L_R * d_1
  set C_x3 := 2 * scondL * M_U * L_R * d_1
  set F_x1 := max (biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
    (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx + biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
      ω_star * biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
  set F_x2 := C_x1 * (α_star + c⁻¹) + C_x3 * (β_star + ω_star * c⁻¹)
  set D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
  have hM2f : 0 ≤ M_2f := hB1.1
  have hJxx : (-J_xx).IsHurwitzStable := hB1.2.2.2.2.2.2.1
  have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
    simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
  have hc_pos : 0 < c := biasFastDecayRate_pos hJxx
  have hμf : 0 < μ_f := hA3.2.1
  have hμg : 0 < μ_g := hA4.2.1
  have hαμ : α * μ_f < 1 := by
    have hlt := hα_lt; dsimp only [α_star] at hlt; rw [biasAlphaStar_def] at hlt
    exact (lt_div_iff₀ hμf).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have hβμ : β * μ_g < 1 := by
    have hlt := hβ_lt; dsimp only [β_star] at hlt; rw [biasBetaStar_def] at hlt
    exact (lt_div_iff₀ hμg).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have hβα : β ≤ α := by
    have hlt := hω_lt; dsimp only [ω_star] at hlt; rw [biasOmegaStar_def] at hlt
    exact ((div_lt_one hα_pos).mp (lt_of_lt_of_le hlt (min_le_left _ _))).le
  have hEx_nn := mseXInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hα_pos.le hβ_pos.le hαμ
  have hEy_nn := mseYInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hA4.1 hμg hα_pos.le hβ_pos.le hαμ hβμ
  set M_inf := mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β
  have hMinf_nn : 0 ≤ M_inf := add_nonneg hEx_nn hEy_nn
  have hscondL_nn : 0 ≤ scondL := Real.sqrt_nonneg _
  have hLR := taylorLipConst_nonneg hM2f M_2g
  have hd1 := biasTrackingFactor_nonneg (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  have hMU : 0 ≤ M_U := add_nonneg (biasRadiusU_nonneg J_xx J_xy J_yx J_yy) (norm_nonneg _)
  have hCx1_nn : 0 ≤ C_x1 := by positivity
  have hCx3_nn : 0 ≤ C_x3 := by positivity
  have htri := fast_sylvester_bias_unrolled_norm_le μ f g f_bar g_bar h yStar x y ξ U
    (1 - α • J_xx - β • (U * J_yx)) hα_pos.le hβ_pos.le m
    (sylvester_fast_bias_unrolled hx hy hξ hA1 hA3 hA4 hB1 hRec hα_pos.ne' hU_sol hX_sol m)
  set A_x := 1 - α • J_xx - β • (U * J_yx)
  have hApow : ∀ ℓ : ℕ, ‖A_x ^ ℓ‖ ≤ scondL * Real.exp (-c * α * (ℓ : ℝ)) := fun ℓ ↦
    fast_matrix_pow_norm_le hJxx J_xy J_yx J_yy hDelta hα_pos hα_lt hβ_pos hω_lt hU ℓ
  have hinit : ‖(A_x ^ (m + 1)).toEuclideanLin (sylvesterBiasFast U μ h yStar x y 0)‖ ≤
      Real.exp (-((m + 1 : ℕ) : ℝ) * c * α) * scondL *
        ‖sylvesterBiasFast U μ h yStar x y 0‖ := by
    calc ‖(A_x ^ (m + 1)).toEuclideanLin (sylvesterBiasFast U μ h yStar x y 0)‖
        ≤ ‖A_x ^ (m + 1)‖ * ‖sylvesterBiasFast U μ h yStar x y 0‖ :=
          (A_x ^ (m + 1)).l2_opNorm_mulVec _
      _ ≤ (scondL * Real.exp (-c * α * ((m + 1 : ℕ) : ℝ))) *
            ‖sylvesterBiasFast U μ h yStar x y 0‖ :=
          mul_le_mul_of_nonneg_right (hApow (m + 1)) (norm_nonneg _)
      _ = Real.exp (-((m + 1 : ℕ) : ℝ) * c * α) * scondL *
            ‖sylvesterBiasFast U μ h yStar x y 0‖ := by
          rw [show -c * α * ((m + 1 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) * c * α by ring]
          ring
  have hRf_sum :
      α * ‖∑ j ∈ Finset.range (m + 1), (A_x ^ (m - j)).toEuclideanLin
          (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ ≤
        α * C_x1 * ∑ j ∈ Finset.range (m + 1),
          Real.exp (-c * α * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
    have h1 := weighted_rem_sum_le h yStar x y A_x (1 : Matrix ι_x ι_x ℝ)
      (fun j ω ↦ taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar))
      hα_pos.le hscondL_nn zero_le_one hApow Matrix.l2_opNorm_one_le
      (fun j ↦ integral_norm_taylorRemFast_le hx hy hA1 hA2 hA3 hA4 hB1 j) m
    rw [sum_mul_one_toEuclideanLin] at h1
    refine h1.trans_eq ?_
    dsimp only [C_x1, L_R, d_1]
    ring
  have hRg_sum :
      β * ‖∑ j ∈ Finset.range (m + 1), ((A_x ^ (m - j)) * U).toEuclideanLin
          (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ ≤
        β * C_x3 * ∑ j ∈ Finset.range (m + 1),
          Real.exp (-c * α * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
    have h1 := weighted_rem_sum_le h yStar x y A_x U
      (fun j ω ↦ taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar))
      hβ_pos.le hscondL_nn hMU hApow (l2_opNorm_le_of_mem_riccatiBall hU)
      (fun j ↦ integral_norm_taylorRemSlow_le hx hy hA1 hA2 hA3 hA4 hB1 j) m
    refine h1.trans_eq ?_
    dsimp only [C_x3, L_R, d_1, M_U]
    ring
  have hexp_sum := lemma_exp_sum_mse hx hy hξ hA1 hA2 hA3 hA4 hRec hα_pos hβ_pos.le hβα
    hαμ hβμ hc_pos hα_pos m
  set S_c := ∑ j ∈ Finset.range (m + 1),
    Real.exp (-c * α * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j)
  set U_c := mseDecayU h μ x y α μ_f c α m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g c α m
  have hUc_nn : 0 ≤ U_c := add_nonneg
    (mseDecayU_nonneg h μ x y hαμ.le c α m)
    (mseDecayW_nonneg h yStar μ x y (mseConstD1_nonneg K 𝒳 𝒴 g L_K L_g hμg)
      hβ_pos.le hαμ.le hβμ.le c α m)
  have hSc : S_c ≤ (1 + 1 / (c * α)) * M_inf + U_c := hexp_sum.trans_eq (add_assoc _ _ _)
  have hpoiss := (lemma_bias_poisson hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec hα_pos hα_lt
    hβ_pos hβ_lt hω_lt hU hX m).1
  have hB4_nn : 0 ≤ biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy :=
    biasB4_nonneg f g K 𝒳 𝒴 J_xx J_xy J_yx J_yy L_f hA2.1 hA4.1
  have hrem_both := fast_rem_step hα_pos hβ_pos hc_pos hα_lt hβ_lt hω_lt
    hCx1_nn hCx3_nn hMinf_nn hUc_nn rfl hRf_sum hRg_sum hSc
  have hpoiss_lin := fast_poiss_step F_x1 hα_pos hβ_pos hω_lt hB4_nn rfl
  exact combine_fast_succ_bounds htri hinit hrem_both (hpoiss.trans_eq fast_poiss_rearrange)
    hpoiss_lin

/-- One-step norm bound at step `m + 1` for the slow Sylvester-transformed bias block `s^y`. -/
theorem slow_sylvester_bias_succ_le {ι_x ι_y Ξ Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y]
    [Fintype Ξ] [DecidableEq Ξ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
    {𝒳 : Set (EuclideanSpace ℝ ι_x)} {𝒴 : Set (EuclideanSpace ℝ ι_y)}
    {x : ℕ → Ω → EuclideanSpace ℝ ι_x} {y : ℕ → Ω → EuclideanSpace ℝ ι_y} {ξ : ℕ → Ω → Ξ}
    {K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ}
    {hK : ∀ x' y', (K x' y').IsUnichain}
    {f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x}
    {g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y}
    {h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x} {yStar : EuclideanSpace ℝ ι_y}
    {L_K L_f μ_f L_g μ_g M_2f M_2g α β : ℝ}
    {U : Matrix ι_x ι_y ℝ} {X : Matrix ι_y ι_x ℝ}
    (hx : ∀ k, Measurable (x k)) (hy : ∀ k, Measurable (y k)) (hξ : ∀ k, Measurable (ξ k))
    (hA1 : AssumptionA1 μ 𝒳 𝒴 x y) (hA2 : AssumptionA2 μ x y ξ K L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g)
    (hRec : IsTTSARecursion f g α β x y ξ)
    (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_f)
    (hβ_pos : 0 < β)
    (hβ_lt : β < biasBetaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) μ_g)
    (hω_lt : β / α < biasOmegaStar (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar))
    (hU : U ∈ Metric.closedBall
      (riccatiInit (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar))
      (biasRadiusU (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianXY (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
        (jacobianYY (avgSlowField g K hK) (h yStar) yStar)))
    (hU_sol : IsRiccatiSolution (β / α)
      (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianXY (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) U)
    (hX : X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ)
      ((β / α) * sylvesterRadius (jacobianXX (avgFastField f K hK) (h yStar) yStar)
        (jacobianYX (avgSlowField g K hK) (h yStar) yStar)))
    (hX_sol : IsSylvesterSolution (β / α)
      (jacobianXX (avgFastField f K hK) (h yStar) yStar)
      (jacobianYX (avgSlowField g K hK) (h yStar) yStar)
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar) U X)
    (m : ℕ) :
    let f_bar := avgFastField f K hK
    let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar
    let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar
    let J_yy := jacobianYY g_bar (h yStar) yStar
    let L_R := taylorLipConst M_2f M_2g
    let d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
    let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
    let R_X := sylvesterRadius J_xx J_yx
    let M_I' := 1 + R_X * M_U
    let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
    let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
    let β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
    let C_y1 := 2 * R_X * scondG * L_R * d_1
    let C_y3 := 2 * M_I' * scondG * L_R * d_1
    let F_y1 := max
      (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
      (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
    let F_y2 := (C_y1 + C_y3) * (β_star + d⁻¹)
    let D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
    ‖sylvesterBiasSlow U X μ h yStar x y (m + 1)‖ ≤
      Real.exp (-((m + 1 : ℕ) : ℝ) * d * β) * scondG *
          ‖sylvesterBiasSlow U X μ h yStar x y 0‖ +
        F_y1 * (α + β) +
        F_y2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
          mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
        β * (C_y1 + C_y3) *
          (mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m) +
        α * β * (biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
        β ^ 2 * (biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) := by
  dsimp only
  set f_bar := avgFastField f K hK
  set g_bar := avgSlowField g K hK
  set J_xx := jacobianXX f_bar (h yStar) yStar
  set J_xy := jacobianXY f_bar (h yStar) yStar
  set J_yx := jacobianYX g_bar (h yStar) yStar
  set J_yy := jacobianYY g_bar (h yStar) yStar
  set L_R := taylorLipConst M_2f M_2g
  set d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  set M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  set R_X := sylvesterRadius J_xx J_yx
  set M_I' := 1 + R_X * M_U
  set scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
  set d := biasSlowDecayRate J_xx J_xy J_yx J_yy
  set β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  set C_y1 := 2 * R_X * scondG * L_R * d_1
  set C_y3 := 2 * M_I' * scondG * L_R * d_1
  set F_y1 := max
    (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
    (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
  set F_y2 := (C_y1 + C_y3) * (β_star + d⁻¹)
  set D_1 := mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g
  have hM2f : 0 ≤ M_2f := hB1.1
  have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
    simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
  have hd_pos : 0 < d := biasSlowDecayRate_pos J_xx J_xy J_yx J_yy hDelta
  have hμf : 0 < μ_f := hA3.2.1
  have hμg : 0 < μ_g := hA4.2.1
  have hαμ : α * μ_f < 1 := by
    have hlt := hα_lt; rw [biasAlphaStar_def] at hlt
    exact (lt_div_iff₀ hμf).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have hβμ : β * μ_g < 1 := by
    have hlt := hβ_lt; dsimp only [β_star] at hlt; rw [biasBetaStar_def] at hlt
    exact (lt_div_iff₀ hμg).mp (lt_of_lt_of_le hlt (min_le_left _ _))
  have hω1 : β / α ≤ 1 := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp hlt).1.le
  have hβα : β ≤ α := (div_le_one hα_pos).mp hω1
  have hEx_nn := mseXInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hα_pos.le hβ_pos.le hαμ
  have hEy_nn := mseYInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hA4.1 hμg hα_pos.le hβ_pos.le hαμ hβμ
  set M_inf := mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β
  have hMinf_nn : 0 ≤ M_inf := add_nonneg hEx_nn hEy_nn
  have hscondG_nn : 0 ≤ scondG := Real.sqrt_nonneg _
  have hLR := taylorLipConst_nonneg hM2f M_2g
  have hd1 := biasTrackingFactor_nonneg (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  have hMU : 0 ≤ M_U := add_nonneg (biasRadiusU_nonneg J_xx J_xy J_yx J_yy) (norm_nonneg _)
  have hRX : 0 ≤ R_X := sylvesterRadius_nonneg J_xx J_yx
  have hMI_nn : 0 ≤ M_I' := by positivity
  have hCy1_nn : 0 ≤ C_y1 := by positivity
  have hCy3_nn : 0 ≤ C_y3 := by positivity
  have htri := slow_sylvester_bias_unrolled_norm_le μ f g f_bar g_bar h yStar x y ξ U X
    (1 - β • (J_yy - J_yx * U)) hα_pos.le hβ_pos.le m
    (sylvester_slow_bias_unrolled hx hy hξ hA1 hA3 hA4 hB1 hRec hα_pos.ne' hU_sol hX_sol m)
  set A_y := 1 - β • (J_yy - J_yx * U)
  have hApow : ∀ ℓ : ℕ, ‖A_y ^ ℓ‖ ≤ scondG * Real.exp (-d * β * (ℓ : ℝ)) := fun ℓ ↦
    slow_matrix_pow_norm_le J_xx J_xy J_yx J_yy hDelta hβ_pos hβ_lt hU ℓ
  have hinit : ‖(A_y ^ (m + 1)).toEuclideanLin (sylvesterBiasSlow U X μ h yStar x y 0)‖ ≤
      Real.exp (-((m + 1 : ℕ) : ℝ) * d * β) * scondG *
        ‖sylvesterBiasSlow U X μ h yStar x y 0‖ := by
    calc ‖(A_y ^ (m + 1)).toEuclideanLin (sylvesterBiasSlow U X μ h yStar x y 0)‖
        ≤ ‖A_y ^ (m + 1)‖ * ‖sylvesterBiasSlow U X μ h yStar x y 0‖ :=
          (A_y ^ (m + 1)).l2_opNorm_mulVec _
      _ ≤ (scondG * Real.exp (-d * β * ((m + 1 : ℕ) : ℝ))) *
            ‖sylvesterBiasSlow U X μ h yStar x y 0‖ :=
          mul_le_mul_of_nonneg_right (hApow (m + 1)) (norm_nonneg _)
      _ = Real.exp (-((m + 1 : ℕ) : ℝ) * d * β) * scondG *
            ‖sylvesterBiasSlow U X μ h yStar x y 0‖ := by
          rw [show -d * β * ((m + 1 : ℕ) : ℝ) = -((m + 1 : ℕ) : ℝ) * d * β by ring]
          ring
  have hX_ball : ‖X‖ ≤ (β / α) * R_X := l2_opNorm_le_of_mem_sylvesterBall hX
  have hX_le_RX : ‖X‖ ≤ R_X := hX_ball.trans (mul_le_of_le_one_left hRX hω1)
  have hXU1_le : ‖X * U + 1‖ ≤ M_I' := by
    have hU_norm : ‖U‖ ≤ M_U := l2_opNorm_le_of_mem_riccatiBall hU
    calc ‖X * U + 1‖
        ≤ ‖X * U‖ + ‖(1 : Matrix ι_y ι_y ℝ)‖ := norm_add_le _ _
      _ ≤ ‖X‖ * ‖U‖ + 1 := add_le_add (Matrix.l2_opNorm_mul X U) Matrix.l2_opNorm_one_le
      _ ≤ R_X * M_U + 1 :=
          add_le_add_left (mul_le_mul hX_le_RX hU_norm (norm_nonneg U) hRX) 1
      _ = M_I' := by dsimp only [M_I']; ring
  have hRf_sum :
      α * ‖∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * X).toEuclideanLin
          (∫ ω, taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ ≤
        β * C_y1 * ∑ j ∈ Finset.range (m + 1),
          Real.exp (-d * β * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
    have h1 := weighted_rem_sum_le h yStar x y A_y X
      (fun j ω ↦ taylorRemFast f_bar h yStar (x j ω - h yStar) (y j ω - yStar))
      hα_pos.le hscondG_nn (mul_nonneg (div_nonneg hβ_pos.le hα_pos.le) hRX) hApow hX_ball
      (fun j ↦ integral_norm_taylorRemFast_le hx hy hA1 hA2 hA3 hA4 hB1 j) m
    refine h1.trans_eq ?_
    have hαne : α ≠ 0 := hα_pos.ne'
    dsimp only [C_y1, L_R, d_1]
    field_simp
  have hRg_sum :
      β * ‖∑ j ∈ Finset.range (m + 1), ((A_y ^ (m - j)) * (X * U + 1)).toEuclideanLin
          (∫ ω, taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar) ∂μ)‖ ≤
        β * C_y3 * ∑ j ∈ Finset.range (m + 1),
          Real.exp (-d * β * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j) := by
    have h1 := weighted_rem_sum_le h yStar x y A_y (X * U + 1)
      (fun j ω ↦ taylorRemSlow g_bar h yStar (x j ω - h yStar) (y j ω - yStar))
      hβ_pos.le hscondG_nn hMI_nn hApow hXU1_le
      (fun j ↦ integral_norm_taylorRemSlow_le hx hy hA1 hA2 hA3 hA4 hB1 j) m
    refine h1.trans_eq ?_
    dsimp only [C_y3, L_R, d_1]
    ring
  have hexp_sum := lemma_exp_sum_mse hx hy hξ hA1 hA2 hA3 hA4 hRec hα_pos hβ_pos.le hβα
    hαμ hβμ hd_pos hβ_pos m
  set S_d := ∑ j ∈ Finset.range (m + 1),
    Real.exp (-d * β * ((m - j : ℕ) : ℝ)) * (mseY μ yStar y j + mseX μ h x y j)
  set U_d := mseDecayU h μ x y α μ_f d β m + mseDecayW h yStar μ x y D_1 α μ_f β μ_g d β m
  have hrem_both : β * C_y1 * S_d + β * C_y3 * S_d ≤
      F_y2 * M_inf + β * (C_y1 + C_y3) * U_d := by
    have hSd : S_d ≤ (1 + 1 / (d * β)) * M_inf + U_d := hexp_sum.trans_eq (add_assoc _ _ _)
    have hβ_fac : β * (1 + 1 / (d * β)) ≤ β_star + d⁻¹ := by
      have heq : β * (1 + 1 / (d * β)) = β + d⁻¹ := by
        have hβne : β ≠ 0 := hβ_pos.ne'
        have hdne : d ≠ 0 := hd_pos.ne'
        field_simp
      linarith [hβ_lt]
    calc β * C_y1 * S_d + β * C_y3 * S_d
        = β * (C_y1 + C_y3) * S_d := by ring
      _ ≤ β * (C_y1 + C_y3) * ((1 + 1 / (d * β)) * M_inf + U_d) :=
          mul_le_mul_of_nonneg_left hSd (by positivity)
      _ = (C_y1 + C_y3) * (β * (1 + 1 / (d * β))) * M_inf + β * (C_y1 + C_y3) * U_d := by ring
      _ ≤ (C_y1 + C_y3) * (β_star + d⁻¹) * M_inf + β * (C_y1 + C_y3) * U_d :=
          add_le_add_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hβ_fac (add_nonneg hCy1_nn hCy3_nn)) hMinf_nn) _
  have hpoiss := (lemma_bias_poisson hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec hα_pos hα_lt
    hβ_pos hβ_lt hω_lt hU hX m).2
  have hpoiss_lin :
      α * (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
        β * (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) ≤
      F_y1 * (α + β) := by
    have hFy1_a : biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy ≤ F_y1 := le_max_left _ _
    have hFy1_b : biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy ≤ F_y1 := le_max_right _ _
    calc α * (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
          β * (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
        ≤ α * F_y1 + β * F_y1 :=
          add_le_add (mul_le_mul_of_nonneg_left hFy1_a hα_pos.le)
            (mul_le_mul_of_nonneg_left hFy1_b hβ_pos.le)
      _ = F_y1 * (α + β) := by ring
  exact combine_slow_succ_bounds htri hinit ((add_le_add hRf_sum hRg_sum).trans hrem_both)
    (hpoiss.trans_eq (by ring)) hpoiss_lin

end BiasBounds

end Papers.arxiv_2609_20409
