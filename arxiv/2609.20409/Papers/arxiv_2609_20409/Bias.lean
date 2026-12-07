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

import Papers.arxiv_2609_20409.BiasBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Non-Asymptotic Two-Time-Scale Bias Bound and Timescale-Separation Corollary

This module formalizes the non-asymptotic bias bounds (Theorem 3, Eq. (7),
`Sections/bias.tex:21-39`)
and timescale-separation corollary (`Sections/bias.tex:291`) from Section 5 and Appendix D of Djamel
Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic
Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- **Main bias theorems and timescale-separation corollary**:
  `Papers.arxiv_2609_20409.thm_bias_of_solutions`,
  `Papers.arxiv_2609_20409.thm_bias`,
  `Papers.arxiv_2609_20409.thm_bias_original_coords`,
  `Papers.arxiv_2609_20409.corollary_bias_timescale_sep`.

## Source correspondence

- Section 5 (`Sections/bias.tex:21-39`, Eq. (7)) and
  Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:880-1419`):
  `thm_bias_of_solutions`, `thm_bias`, `thm_bias_original_coords`.
- Section 5 (`Sections/bias.tex:291`): `corollary_bias_timescale_sep`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_20409

section TheoremBias

private lemma combine_bias_succ_sum
    {sx sy Ex Ey Lx Ly Tx Ty Ax Bx Ay By Rx1 Rx2 Rx3 Ry1 Ry2 B_f1 B_f2 B_rem : ℝ}
    (hfast : sx ≤ Ex + Lx + Bx + Tx + Rx1 + Rx2 + Rx3)
    (hslow : sy ≤ Ey + Ly + By + Ty + Ry1 + Ry2)
    (htrans : Tx + Ty ≤ Ax + Ay)
    (hF1 : Lx + Ly ≤ B_f1)
    (hF2 : Bx + By ≤ B_f2)
    (hRem : Rx1 + Rx2 + Rx3 + (Ry1 + Ry2) ≤ B_rem) :
    sx + sy ≤ Ex + Ey + Ax + Ay + B_f1 + B_f2 + B_rem := by
  linarith

private lemma original_coords_step_combine
    {s1 s2 E1 E1' E2 E2' T1 T2 F1 F2 Fr : ℝ}
    (hk2 : s1 + s2 ≤ E1 + E2 + T1 + T2 + F1 + F2 + Fr)
    (htx : E1 ≤ E1') (hty : E2 ≤ E2') :
    s1 + s2 ≤ E1' + E2' + T1 + T2 + F1 + F2 + Fr := by
  linarith

private lemma norm_sylvesterBiasFast_zero_le {ι_x ι_y Ω : Type*}
    [Fintype ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (U : Matrix ι_x ι_y ℝ) {M_U : ℝ} (hU_norm : ‖U‖ ≤ M_U) :
    ‖sylvesterBiasFast U μ h yStar x y 0‖ ≤
      ‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖ := by
  rw [sylvesterBiasFast_def]
  calc ‖biasX μ h yStar x 0 + U.toEuclideanLin (biasY μ yStar y 0)‖
      ≤ ‖biasX μ h yStar x 0‖ + ‖U.toEuclideanLin (biasY μ yStar y 0)‖ := norm_add_le _ _
    _ ≤ ‖biasX μ h yStar x 0‖ + ‖U‖ * ‖biasY μ yStar y 0‖ :=
        add_le_add_right (U.l2_opNorm_mulVec (biasY μ yStar y 0)) _
    _ ≤ ‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)) _

private lemma norm_mul_add_one_le {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x]
    [Fintype ι_y] [DecidableEq ι_y] (X : Matrix ι_y ι_x ℝ) (U : Matrix ι_x ι_y ℝ)
    {R_X M_U : ℝ} (hRX_nn : 0 ≤ R_X) (hX : ‖X‖ ≤ R_X) (hU : ‖U‖ ≤ M_U) :
    ‖X * U + 1‖ ≤ 1 + R_X * M_U := by
  have h1 := norm_add_le (X * U) (1 : Matrix ι_y ι_y ℝ)
  have h2 := Matrix.l2_opNorm_mul X U
  have h3 : ‖(1 : Matrix ι_y ι_y ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have h4 := mul_le_mul hX hU (norm_nonneg U) hRX_nn
  linarith

private lemma norm_add_toEuclideanLin_le {ι_x ι_y : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    (A : Matrix ι_y ι_x ℝ) (B : Matrix ι_y ι_y ℝ)
    (vx : EuclideanSpace ℝ ι_x) (vy : EuclideanSpace ℝ ι_y)
    {M_A M_B : ℝ} (hA : ‖A‖ ≤ M_A) (hB : ‖B‖ ≤ M_B) :
    ‖A.toEuclideanLin vx + B.toEuclideanLin vy‖ ≤ M_A * ‖vx‖ + M_B * ‖vy‖ := by
  have h1 : ‖A.toEuclideanLin vx‖ ≤ ‖A‖ * ‖vx‖ := A.l2_opNorm_mulVec vx
  have h2 : ‖B.toEuclideanLin vy‖ ≤ ‖B‖ * ‖vy‖ := B.l2_opNorm_mulVec vy
  calc ‖A.toEuclideanLin vx + B.toEuclideanLin vy‖
      ≤ ‖A.toEuclideanLin vx‖ + ‖B.toEuclideanLin vy‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖vx‖ + ‖B‖ * ‖vy‖ := add_le_add h1 h2
    _ ≤ M_A * ‖vx‖ + M_B * ‖vy‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

private lemma norm_sylvesterBiasSlow_zero_le {ι_x ι_y Ω : Type*}
    [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]
    [MeasurableSpace Ω] (μ : Measure Ω)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x) (yStar : EuclideanSpace ℝ ι_y)
    (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
    (U : Matrix ι_x ι_y ℝ) (X : Matrix ι_y ι_x ℝ) {M_U R_X : ℝ}
    (hRX_nn : 0 ≤ R_X) (hU_norm : ‖U‖ ≤ M_U) (hX_norm : ‖X‖ ≤ R_X) :
    ‖sylvesterBiasSlow U X μ h yStar x y 0‖ ≤
      R_X * ‖biasX μ h yStar x 0‖ + (1 + R_X * M_U) * ‖biasY μ yStar y 0‖ := by
  rw [sylvesterBiasSlow_def]
  have hXU1 := norm_mul_add_one_le X U hRX_nn hX_norm hU_norm
  exact norm_add_toEuclideanLin_le X (X * U + 1) _ _ hX_norm hXU1

/-- **Theorem 3 (Transformed-Coordinate Form)** (Eq. (7), `Sections/bias.tex:21-39`):
given Riccati and Sylvester solutions `U` and `X` in the calibrated balls at step-size ratio
`β / α`, bounds both the original-coordinate bias `max ‖Bias^x_k‖ ‖Bias^y_k‖` and the transformed
bias sum `‖s^x_k‖ + ‖s^y_k‖` for all `k : ℕ`, with the repaired slow transient decay rate
`exp (-β * c_hat * (k - 1))` on `MSE^x_0` (Erratum 3). -/
theorem thm_bias_of_solutions {ι_x ι_y Ξ Ω : Type*}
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
    (k : ℕ) :
    let f_bar := avgFastField f K hK
    let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar
    let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar
    let J_yy := jacobianYY g_bar (h yStar) yStar
    let c := biasFastDecayRate J_xx
    let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
    let c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
    let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
    let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
    let a := biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let b := biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_1 := biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    let F_2 := biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_rem := biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    max ‖biasX μ h yStar x k‖ ‖biasY μ yStar y k‖ ≤
      ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ *
        (‖sylvesterBiasFast U μ h yStar x y k‖ + ‖sylvesterBiasSlow U X μ h yStar x y k‖) ∧
    ‖sylvesterBiasFast U μ h yStar x y k‖ + ‖sylvesterBiasSlow U X μ h yStar x y k‖ ≤
      Real.exp (-(k : ℝ) * c * α) * scondL * ‖sylvesterBiasFast U μ h yStar x y 0‖ +
        Real.exp (-(k : ℝ) * d * β) * scondG * ‖sylvesterBiasSlow U X μ h yStar x y 0‖ +
        a * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0 +
        b * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0 +
        F_1 * (α + β) +
        F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
        F_rem * (α + β) ^ 2 := by
  extract_lets f_bar g_bar J_xx J_xy J_yx J_yy c d c_hat scondL scondG a b F_1 F_2 F_rem
  refine ⟨?_, ?_⟩
  · have hs_eq : blockVec (sylvesterBiasFast U μ h yStar x y k)
        (sylvesterBiasSlow U X μ h yStar x y k) =
        (sylvesterTransformMatrix X * riccatiTransformMatrix U).toEuclideanLin
          (blockVec (biasX μ h yStar x k) (biasY μ yStar y k)) := by
      rw [← sylvesterBiasVec_eq_blockVec, sylvesterBiasVec_def, jointBiasVec_def]
    exact max_norm_le_l2_opNorm_inv_mul_add_transformed U X _ _ _ _ hs_eq
  · have hM2f : 0 ≤ M_2f := hB1.1
    have hJxx : (-J_xx).IsHurwitzStable := hB1.2.2.2.2.2.2.1
    have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
      simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
    have hμf : 0 < μ_f := hA3.2.1
    have hμg : 0 < μ_g := hA4.2.1
    have hαμ : α * μ_f < 1 := by
      have hlt := hα_lt; rw [biasAlphaStar_def] at hlt
      exact (lt_div_iff₀ hμf).mp (lt_of_lt_of_le hlt (min_le_left _ _))
    have hβμ : β * μ_g < 1 := by
      have hlt := hβ_lt; rw [biasBetaStar_def] at hlt
      exact (lt_div_iff₀ hμg).mp (lt_of_lt_of_le hlt (min_le_left _ _))
    have hEx_nn := mseXInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hα_pos.le hβ_pos.le hαμ
    have hEy_nn :=
      mseYInf_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 hμf hA4.1 hμg hα_pos.le hβ_pos.le hαμ hβμ
    cases k with
    | zero =>
      have hK_L : 1 ≤ scondL := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (one_le_condNumber (posDef_lyapunovSolution hJxx))
      have hK_G : 1 ≤ scondG := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (one_le_condNumber (posDef_lyapunovSolution hDelta))
      have hs0x : ‖sylvesterBiasFast U μ h yStar x y 0‖ ≤
          Real.exp (-(0 : ℕ) * c * α) * scondL * ‖sylvesterBiasFast U μ h yStar x y 0‖ := by
        rw [Nat.cast_zero, neg_zero, zero_mul, zero_mul, Real.exp_zero, one_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hK_L
      have hs0y : ‖sylvesterBiasSlow U X μ h yStar x y 0‖ ≤
          Real.exp (-(0 : ℕ) * d * β) * scondG *
            ‖sylvesterBiasSlow U X μ h yStar x y 0‖ := by
        rw [Nat.cast_zero, neg_zero, zero_mul, zero_mul, Real.exp_zero, one_mul]
        exact le_mul_of_one_le_left (norm_nonneg _) hK_G
      have ha_nn : 0 ≤ a :=
        biasTransientA_nonneg f g K 𝒳 𝒴 L_K L_f hμf.le L_g hμg hM2f M_2g J_xx J_xy J_yx J_yy
      have hb_nn : 0 ≤ b :=
        biasTransientB_nonneg f K 𝒳 𝒴 L_K L_f hμf.le hμg.le hM2f M_2g J_xx J_xy J_yx J_yy
      have hF1_nn : 0 ≤ F_1 := biasF1_nonneg f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
      have hF2_nn : 0 ≤ F_2 := biasF2_nonneg f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
      have hFrem_nn : 0 ≤ F_rem :=
        biasRemConst_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 L_g J_xx J_xy J_yx J_yy
      have hrem_nn : 0 ≤
          a * Real.exp (-β * c_hat * ((0 : ℕ) - 1)) * mseX μ h x y 0 +
            b * Real.exp (-β * c_hat * ((0 : ℕ) - 1)) * mseY μ yStar y 0 +
            F_1 * (α + β) +
            F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
              mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
            F_rem * (α + β) ^ 2 := by
        have h1 : 0 ≤ a * Real.exp (-β * c_hat * ((0 : ℕ) - 1)) * mseX μ h x y 0 :=
          mul_nonneg (mul_nonneg ha_nn (Real.exp_pos _).le) (mseX_nonneg μ h x y 0)
        have h2 : 0 ≤ b * Real.exp (-β * c_hat * ((0 : ℕ) - 1)) * mseY μ yStar y 0 :=
          mul_nonneg (mul_nonneg hb_nn (Real.exp_pos _).le) (mseY_nonneg μ yStar y 0)
        have h3 : 0 ≤ F_1 * (α + β) := mul_nonneg hF1_nn (by positivity)
        have h4 : 0 ≤ F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) :=
          mul_nonneg hF2_nn (add_nonneg hEx_nn hEy_nn)
        have h5 : 0 ≤ F_rem * (α + β) ^ 2 := mul_nonneg hFrem_nn (sq_nonneg _)
        linarith
      linarith
    | succ m =>
      have hβα : β ≤ α := by
        have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
        exact ((div_lt_one hα_pos).mp (lt_of_lt_of_le hlt (min_le_left _ _))).le
      have hfast := fast_sylvester_bias_succ_le hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec
        hα_pos hα_lt hβ_pos hβ_lt hω_lt hU hU_sol hX hX_sol m
      have hslow := slow_sylvester_bias_succ_le hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec
        hα_pos hα_lt hβ_pos hβ_lt hω_lt hU hU_sol hX hX_sol m
      have htrans := transient_mse_sum_le (L_K := L_K) (L_f := L_f) (L_g := L_g) (M_2g := M_2g)
        μ f g K 𝒳 𝒴 h yStar x y hJxx J_xy J_yx J_yy hDelta hμf hμg hM2f hα_pos hα_lt
        hβ_pos hβ_lt hβα m
      dsimp only at hfast hslow htrans
      set F_x1 := max (biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
        (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx + biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
          biasOmegaStar J_xx J_xy J_yx J_yy * biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
      set F_y1 := max
        (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
        (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
          biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
      have hF1_sum : F_x1 * (α + β) + F_y1 * (α + β) ≤ F_1 * (α + β) := by
        have hle : F_x1 + F_y1 ≤ F_1 := by dsimp only [F_1]; rw [biasF1_def]; exact le_max_right 1 _
        calc F_x1 * (α + β) + F_y1 * (α + β) = (F_x1 + F_y1) * (α + β) := by ring
          _ ≤ F_1 * (α + β) := mul_le_mul_of_nonneg_right hle (by positivity)
      set L_R := taylorLipConst M_2f M_2g
      set d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
      set M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
      set R_X := sylvesterRadius J_xx J_yx
      set M_I' := 1 + R_X * M_U
      set C_x1 := 2 * scondL * L_R * d_1
      set C_x3 := 2 * scondL * M_U * L_R * d_1
      set C_y1 := 2 * R_X * scondG * L_R * d_1
      set C_y3 := 2 * M_I' * scondG * L_R * d_1
      set F_x2 := C_x1 * (biasAlphaStar J_xx J_xy J_yx J_yy μ_f + c⁻¹) +
        C_x3 * (biasBetaStar J_xx J_xy J_yx J_yy μ_g +
          biasOmegaStar J_xx J_xy J_yx J_yy * c⁻¹)
      set F_y2 := (C_y1 + C_y3) * (biasBetaStar J_xx J_xy J_yx J_yy μ_g + d⁻¹)
      set M_inf := mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
        mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β
      have hF2_sum : F_x2 * M_inf + F_y2 * M_inf ≤ F_2 * M_inf := by
        have hle : F_x2 + F_y2 ≤ F_2 := by
          dsimp only [F_2, F_x2, F_y2, C_x1, C_x3, C_y1, C_y3, L_R, d_1, M_U, R_X, M_I',
            scondL, scondG, c, d]
          rw [biasF2_def]
          exact le_max_right 1 _
        calc F_x2 * M_inf + F_y2 * M_inf = (F_x2 + F_y2) * M_inf := by ring
          _ ≤ F_2 * M_inf := mul_le_mul_of_nonneg_right hle (add_nonneg hEx_nn hEy_nn)
      have hRem_sum :
          α ^ 2 * biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            β ^ 2 * biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            α * β * (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
              biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
            (α * β * (biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
              β ^ 2 * (biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)) ≤
          F_rem * (α + β) ^ 2 := by
        have h1 : biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy ≤ F_rem := by
          dsimp only [F_rem]; rw [biasRemConst_def]; exact le_max_left _ _
        have h2 : biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy ≤ F_rem := by
          dsimp only [F_rem]; rw [biasRemConst_def]
          exact (le_max_left _ _).trans (le_max_right _ _)
        have h3 : biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
            biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy ≤ F_rem := by
          dsimp only [F_rem]; rw [biasRemConst_def]
          exact (le_max_right _ _).trans (le_max_right _ _)
        have hFrem_nn : 0 ≤ F_rem :=
          biasRemConst_nonneg f g K 𝒳 𝒴 hA2.1 hA3.1 L_g J_xx J_xy J_yx J_yy
        have hsq : α ^ 2 + β ^ 2 + α * β ≤ (α + β) ^ 2 := by
          have hαβ : 0 ≤ α * β := mul_nonneg hα_pos.le hβ_pos.le
          linarith [show (α + β) ^ 2 = α ^ 2 + β ^ 2 + α * β + α * β by ring]
        calc α ^ 2 * biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
              β ^ 2 * biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
              α * β * (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
                biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
              (α * β * (biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                  biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
                β ^ 2 * (biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                  biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy))
            = α ^ 2 * biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                β ^ 2 * (biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
                  biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                  biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
                α * β * (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
                  biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
                  biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
                  biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) := by ring
          _ ≤ α ^ 2 * F_rem + β ^ 2 * F_rem + α * β * F_rem :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg α))
                (mul_le_mul_of_nonneg_left h2 (sq_nonneg β)))
                (mul_le_mul_of_nonneg_left h3 (mul_nonneg hα_pos.le hβ_pos.le))
          _ = F_rem * (α ^ 2 + β ^ 2 + α * β) := by ring
          _ ≤ F_rem * (α + β) ^ 2 := mul_le_mul_of_nonneg_left hsq hFrem_nn
      have hcast_sub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hcast_sub]
      exact combine_bias_succ_sum hfast hslow htrans hF1_sum hF2_sum hRem_sum

/-- **Theorem 3** (Eq. (7), `Sections/bias.tex:21-39`): under assumptions `A.1`--`A.4`
and `B.1`, for `0 < α < α^*`, `0 < β < β^*`, and `β / α < ω^*`, there exist Riccati and Sylvester
matrices `U` and `X` in the calibrated balls such that the non-asymptotic bias bound holds for all
`k : ℕ` (with the repaired slow transient decay rate `exp (-β * c_hat * (k - 1))` on `MSE^x_0`,
Erratum 3). -/
theorem thm_bias {ι_x ι_y Ξ Ω : Type*}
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
      (jacobianYY (avgSlowField g K hK) (h yStar) yStar)) :
    let f_bar := avgFastField f K hK; let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar
    let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar
    let J_yy := jacobianYY g_bar (h yStar) yStar
    let R_U := biasRadiusU J_xx J_xy J_yx J_yy; let R_X := sylvesterRadius J_xx J_yx
    let c := biasFastDecayRate J_xx; let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
    let c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
    let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
    let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
    let a :=
      biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let b := biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_1 := biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    let F_2 :=
      biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_rem := biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    ∃ U ∈ Metric.closedBall (riccatiInit J_xx J_xy) R_U,
      ∃ X ∈ Metric.closedBall (0 : Matrix ι_y ι_x ℝ) ((β / α) * R_X),
        IsRiccatiSolution (β / α) J_xx J_xy J_yx J_yy U ∧
        IsSylvesterSolution (β / α) J_xx J_yx J_yy U X ∧
        ∀ k : ℕ,
          max ‖biasX μ h yStar x k‖ ‖biasY μ yStar y k‖ ≤
            ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ *
              (‖sylvesterBiasFast U μ h yStar x y k‖ + ‖sylvesterBiasSlow U X μ h yStar x y k‖) ∧
          ‖sylvesterBiasFast U μ h yStar x y k‖ + ‖sylvesterBiasSlow U X μ h yStar x y k‖ ≤
            Real.exp (-(k : ℝ) * c * α) * scondL * ‖sylvesterBiasFast U μ h yStar x y 0‖ +
              Real.exp (-(k : ℝ) * d * β) * scondG * ‖sylvesterBiasSlow U X μ h yStar x y 0‖ +
              a * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0 +
              b * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0 +
              F_1 * (α + β) +
              F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
                mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
              F_rem * (α + β) ^ 2 := by
  extract_lets f_bar g_bar J_xx J_xy J_yx J_yy R_U
  have hJxx_u : IsUnit J_xx := isUnit_of_neg_isHurwitzStable hB1.2.2.2.2.2.2.1
  have hRU : 0 ≤ R_U := biasRadiusU_nonneg J_xx J_xy J_yx J_yy
  have hε_nn : 0 ≤ β / α := div_nonneg hβ_pos.le hα_pos.le
  have hω_exp := hω_lt
  rw [biasOmegaStar_def] at hω_exp
  have he0 : β / α < riccatiEps0 J_xx J_xy J_yx J_yy R_U :=
    (lt_min_iff.mp (lt_min_iff.mp hω_exp).2).1
  have he1 : β / α < riccatiEps1 J_xx J_xy J_yx J_yy R_U :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hω_exp).2).2).1
  have he2 : β / α < sylvesterEps2 J_xx J_xy J_yx J_yy R_U :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hω_exp).2).2).2).1
  have he3 : β / α < sylvesterEps3 J_xx J_xy J_yx J_yy R_U :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
      (lt_min_iff.mp hω_exp).2).2).2).2).1
  obtain ⟨U, hU_mem, hU_sol, _⟩ :=
    uniform_bound_riccati hJxx_u J_xy J_yx J_yy hRU hε_nn (lt_min he0 he1)
  have hU_norm : ‖U‖ ≤ R_U + ‖riccatiInit J_xx J_xy‖ := l2_opNorm_le_of_mem_riccatiBall hU_mem
  obtain ⟨X, hX_mem, hX_sol, _⟩ :=
    uniform_bound_sylvester hJxx_u J_xy J_yx J_yy hU_norm hε_nn (lt_min he2 he3)
  exact ⟨U, hU_mem, X, hX_mem, hU_sol, hX_sol, fun k ↦
    thm_bias_of_solutions hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec hα_pos hα_lt hβ_pos hβ_lt
      hω_lt hU_mem hU_sol hX_mem hX_sol k⟩

/-- **Theorem 3 (Explicit Original-Coordinate Form)**:
explicit non-asymptotic bound on `max ‖Bias^x_k‖ ‖Bias^y_k‖` in original coordinates with
all constants depending solely on the problem data. -/
theorem thm_bias_original_coords {ι_x ι_y Ξ Ω : Type*}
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
    (k : ℕ) :
    let f_bar := avgFastField f K hK
    let g_bar := avgSlowField g K hK
    let J_xx := jacobianXX f_bar (h yStar) yStar
    let J_xy := jacobianXY f_bar (h yStar) yStar
    let J_yx := jacobianYX g_bar (h yStar) yStar
    let J_yy := jacobianYY g_bar (h yStar) yStar
    let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
    let R_X := sylvesterRadius J_xx J_yx
    let M_inv := 2 + M_U + R_X + M_U * R_X
    let c := biasFastDecayRate J_xx
    let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
    let c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
    let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
    let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
    let a := biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let b := biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_1 := biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    let F_2 := biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
    let F_rem := biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
    max ‖biasX μ h yStar x k‖ ‖biasY μ yStar y k‖ ≤
      M_inv *
        (Real.exp (-(k : ℝ) * c * α) * scondL *
            (‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖) +
          Real.exp (-(k : ℝ) * d * β) * scondG *
            (R_X * ‖biasX μ h yStar x 0‖ + (1 + R_X * M_U) * ‖biasY μ yStar y 0‖) +
          a * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0 +
          b * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0 +
          F_1 * (α + β) +
          F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
          F_rem * (α + β) ^ 2) := by
  extract_lets f_bar g_bar J_xx J_xy J_yx J_yy M_U R_X M_inv c d c_hat scondL scondG
  obtain ⟨U, hU_mem, X, hX_mem, _, _, hbound⟩ := thm_bias hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec
    hα_pos hα_lt hβ_pos hβ_lt hω_lt
  obtain ⟨hk1, hk2⟩ := hbound k
  have hU_norm : ‖U‖ ≤ M_U := l2_opNorm_le_of_mem_riccatiBall hU_mem
  have hω1 : β / α ≤ 1 := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp hlt).1.le
  have hRX_nn : 0 ≤ R_X := sylvesterRadius_nonneg J_xx J_yx
  have hX_norm : ‖X‖ ≤ R_X :=
    (l2_opNorm_le_of_mem_sylvesterBall hX_mem).trans (mul_le_of_le_one_left hRX_nn hω1)
  have hMU_nn : 0 ≤ M_U := (norm_nonneg U).trans hU_norm
  have hMinv_le : ‖riccatiTransformInvMatrix U * sylvesterTransformInvMatrix X‖ ≤ M_inv := by
    refine (l2_opNorm_riccatiTransformInv_mul_sylvesterTransformInv_le U X).trans ?_
    dsimp only [M_inv]
    exact add_le_add (add_le_add (add_le_add_right hU_norm 2) hX_norm)
      (mul_le_mul hU_norm hX_norm (norm_nonneg X) hMU_nn)
  have hs0x := norm_sylvesterBiasFast_zero_le μ h yStar x y U hU_norm
  have hs0y := norm_sylvesterBiasSlow_zero_le μ h yStar x y U X hRX_nn hU_norm hX_norm
  have hs0_bound :
      ‖sylvesterBiasFast U μ h yStar x y k‖ + ‖sylvesterBiasSlow U X μ h yStar x y k‖ ≤
        Real.exp (-(k : ℝ) * c * α) * scondL *
            (‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖) +
          Real.exp (-(k : ℝ) * d * β) * scondG *
            (R_X * ‖biasX μ h yStar x 0‖ + (1 + R_X * M_U) * ‖biasY μ yStar y 0‖) +
          biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
            Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0 +
          biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
            Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0 +
          biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy * (α + β) +
          biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
            (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
              mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
          biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy * (α + β) ^ 2 := by
    have htx : Real.exp (-(k : ℝ) * c * α) * scondL * ‖sylvesterBiasFast U μ h yStar x y 0‖ ≤
        Real.exp (-(k : ℝ) * c * α) * scondL *
          (‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖) :=
      mul_le_mul_of_nonneg_left hs0x (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    have hty : Real.exp (-(k : ℝ) * d * β) * scondG * ‖sylvesterBiasSlow U X μ h yStar x y 0‖ ≤
        Real.exp (-(k : ℝ) * d * β) * scondG *
          (R_X * ‖biasX μ h yStar x 0‖ + (1 + R_X * M_U) * ‖biasY μ yStar y 0‖) :=
      mul_le_mul_of_nonneg_left hs0y (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    exact original_coords_step_combine hk2 htx hty
  exact hk1.trans (mul_le_mul hMinv_le hs0_bound (by positivity)
    ((norm_nonneg _).trans hMinv_le))

private lemma limsup_le_of_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (huv : ∀ k, u k ≤ v k) (hv : Tendsto v atTop (nhds L)) :
    Filter.limsup u atTop ≤ L := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) atTop u :=
    Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      (Filter.Eventually.of_forall hu_nn).frequently
  exact (Filter.limsup_le_limsup (Filter.Eventually.of_forall huv) hcob
    hv.isBoundedUnder_le).trans_eq hv.limsup_eq

private lemma timescale_sep_step_bounds {α β ω : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hω0 : 0 < ω) (hαω : α < ω ^ 2) (hβα : β ≤ α ^ (3 / 2 : ℝ)) :
    β ≤ α ∧ β / α < ω := by
  have hdiv : β / α ≤ α ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hα0]
    calc β ≤ α ^ (3 / 2 : ℝ) := hβα
      _ = α ^ ((1 / 2 : ℝ) + 1) := by norm_num
      _ = α ^ (1 / 2 : ℝ) * α ^ (1 : ℝ) := Real.rpow_add hα0 (1 / 2) 1
      _ = α ^ (1 / 2 : ℝ) * α := by rw [Real.rpow_one]
  have hrpow_le_one : α ^ (1 / 2 : ℝ) ≤ 1 :=
    Real.rpow_le_one hα0.le hα1.le (by norm_num)
  have hβ_le : β ≤ α := by
    calc β = (β / α) * α := (div_mul_cancel₀ β hα0.ne').symm
      _ ≤ α ^ (1 / 2 : ℝ) * α := mul_le_mul_of_nonneg_right hdiv hα0.le
      _ ≤ 1 * α := mul_le_mul_of_nonneg_right hrpow_le_one hα0.le
      _ = α := one_mul α
  have hsqrt_sq : (α ^ (1 / 2 : ℝ)) ^ 2 = α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    norm_num
  have hsqrt_lt : α ^ (1 / 2 : ℝ) < ω := by
    by_contra hle
    push Not at hle
    have hsq := pow_le_pow_left₀ hω0.le hle 2
    linarith
  exact ⟨hβ_le, hdiv.trans_lt hsqrt_lt⟩

section CorollaryBody

universe uΩ

/-- **Timescale-Separation Bias Corollary** (`Sections/bias.tex:291`): under assumptions
`A.1`--`A.4` and `B.1`, there exist universal constants `C > 0` and `α₀ > 0` (depending only on
the problem parameters) such that for all `0 < α < α₀` and `0 < β ≤ α ^ (3 / 2 : ℝ)`, the
asymptotic bias satisfies `limsup_{k → ∞} max ‖Bias^x_k‖ ‖Bias^y_k‖ ≤ C * α`. -/
theorem corollary_bias_timescale_sep
    {ι_x ι_y Ξ : Type*} [Fintype ι_x] [DecidableEq ι_x] [Nonempty ι_x]
    [Fintype ι_y] [DecidableEq ι_y] [Nonempty ι_y] [Fintype Ξ] [DecidableEq Ξ]
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (hK : ∀ x' y', (K x' y').IsUnichain)
    (h : EuclideanSpace ℝ ι_y → EuclideanSpace ℝ ι_x)
    (yStar : EuclideanSpace ℝ ι_y)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ)
    (hLK : 0 ≤ L_K)
    (hA3 : AssumptionA3 f (avgFastField f K hK) 𝒳 𝒴 h L_f μ_f)
    (hA4 : AssumptionA4 g (avgSlowField g K hK) 𝒴 h yStar L_g μ_g)
    (hB1 : AssumptionB1 (avgFastField f K hK) (avgSlowField g K hK) h yStar M_2f M_2g) :
    ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
      ∀ {Ω : Type uΩ} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        [MeasurableSpace Ξ] [MeasurableSingletonClass Ξ]
        (x : ℕ → Ω → EuclideanSpace ℝ ι_x) (y : ℕ → Ω → EuclideanSpace ℝ ι_y)
        (ξ : ℕ → Ω → Ξ),
        (∀ k, Measurable (x k)) → (∀ k, Measurable (y k)) → (∀ k, Measurable (ξ k)) →
        AssumptionA1 μ 𝒳 𝒴 x y → AssumptionA2 μ x y ξ K L_K →
        ∀ {α β : ℝ}, 0 < α → α < α₀ → 0 < β → β ≤ α ^ (3 / 2 : ℝ) →
          IsTTSARecursion f g α β x y ξ →
          Filter.limsup (fun k ↦ max ‖biasX μ h yStar x k‖ ‖biasY μ yStar y k‖) Filter.atTop ≤
            C * α := by
  have hLf : 0 ≤ L_f := hA3.1
  have hμf : 0 < μ_f := hA3.2.1
  have hLg : 0 ≤ L_g := hA4.1
  have hμg : 0 < μ_g := hA4.2.1
  have hJxx : (-jacobianXX (avgFastField f K hK) (h yStar) yStar).IsHurwitzStable :=
    hB1.2.2.2.2.2.2.1
  set f_bar := avgFastField f K hK
  set g_bar := avgSlowField g K hK
  set J_xx := jacobianXX f_bar (h yStar) yStar
  set J_xy := jacobianXY f_bar (h yStar) yStar
  set J_yx := jacobianYX g_bar (h yStar) yStar
  set J_yy := jacobianYY g_bar (h yStar) yStar
  have hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable := by
    simpa only [schurComplementDelta_def] using hB1.2.2.2.2.2.2.2
  set M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  set R_X := sylvesterRadius J_xx J_yx
  set M_inv := 2 + M_U + R_X + M_U * R_X
  set c := biasFastDecayRate J_xx
  set d := biasSlowDecayRate J_xx J_xy J_yx J_yy
  set c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
  set scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
  set scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
  set a := biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy
  set b := biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
  set F_1 := biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
  set F_2 := biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
  set F_rem := biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
  set Cx := 2 * mseConstB1 f g K 𝒳 𝒴 L_f + mseConstB2 f g K 𝒳 𝒴 L_K L_f μ_f +
    mseConstB3 f g K 𝒳 𝒴 L_K L_f μ_f + mseConstB4 f g K 𝒳 𝒴 L_K L_f μ_f
  set Cy := mseConstD2 K 𝒳 𝒴 g L_K L_g μ_g * Cx + 2 * mseConstD3 f g K 𝒳 𝒴 L_f +
    mseConstD4 f g K 𝒳 𝒴 L_K L_f L_g μ_g + mseConstD5 f g K 𝒳 𝒴 L_K L_f L_g μ_g
  set C := max 1 (M_inv * (2 * F_1 + F_2 * (Cx + Cy) + 4 * F_rem))
  set α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
  set β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  set ω_star := biasOmegaStar J_xx J_xy J_yx J_yy
  set α₀ := min α_star (min β_star (min (ω_star ^ 2)
    (min (1 / (2 * μ_f)) (min (1 / (2 * μ_g)) 1))))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hα_star : 0 < α_star := biasAlphaStar_pos hJxx J_xy J_yx J_yy hμf
  have hβ_star : 0 < β_star := biasBetaStar_pos J_xx J_xy J_yx J_yy hDelta hμg
  have hω_star : 0 < ω_star := biasOmegaStar_pos hJxx J_xy J_yx J_yy hDelta
  have hα₀ : 0 < α₀ := lt_min hα_star (lt_min hβ_star (lt_min (sq_pos_of_pos hω_star)
    (lt_min (one_div_pos.mpr (mul_pos two_pos hμf))
      (lt_min (one_div_pos.mpr (mul_pos two_pos hμg)) zero_lt_one))))
  have hc_pos : 0 < c := biasFastDecayRate_pos hJxx
  have hd_pos : 0 < d := biasSlowDecayRate_pos J_xx J_xy J_yx J_yy hDelta
  have hchat_pos : 0 < c_hat := biasTransientDecayRate_pos hμf hμg hJxx J_xy J_yx J_yy hDelta
  have hMU : 0 ≤ M_U := add_nonneg (biasRadiusU_nonneg J_xx J_xy J_yx J_yy) (norm_nonneg _)
  have hRX : 0 ≤ R_X := sylvesterRadius_nonneg J_xx J_yx
  have hMinv_nn : 0 ≤ M_inv := by dsimp only [M_inv]; positivity
  have hF1_nn : 0 ≤ F_1 := biasF1_nonneg f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy
  have hF2_nn : 0 ≤ F_2 := biasF2_nonneg f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy
  have hFrem_nn : 0 ≤ F_rem := biasRemConst_nonneg f g K 𝒳 𝒴 hLK hLf L_g J_xx J_xy J_yx J_yy
  refine ⟨C, α₀, hC, hα₀, fun {Ω} _ μ _ _ _ x y ξ hx hy hξ hA1 hA2 {α β} hα0 hα hβ0 hβα hRec ↦
    ?_⟩
  have hα_lt : α < α_star := lt_of_lt_of_le hα (min_le_left _ _)
  have hα_bstar : α < β_star :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans (min_le_left _ _))
  have hα_ωsq : α < ω_star ^ 2 :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hαf : α < 1 / (2 * μ_f) :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hαg : α < 1 / (2 * μ_g) :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hα1 : α < 1 :=
    lt_of_lt_of_le hα ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))))
  obtain ⟨hβ_le, hω_lt⟩ := timescale_sep_step_bounds hα0 hα1 hω_star hα_ωsq hβα
  have hβ_lt : β < β_star := lt_of_le_of_lt hβ_le hα_bstar
  have hEx := mseXInf_le_of_timescale_sep f g K 𝒳 𝒴 hLK hLf hμf hα0 hαf hα1 hβ0.le hβα
  have hEy := mseYInf_le_of_timescale_sep f g K 𝒳 𝒴 hLK hLf hμf hLg hμg
    hα0 (lt_min hαf (lt_min hαg hα1)) hβ0.le hβα
  set A_stat := F_1 * (α + β) +
    F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β + mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) +
    F_rem * (α + β) ^ 2
  have hAstat_le : M_inv * A_stat ≤ C * α := by
    have h1 : F_1 * (α + β) ≤ (2 * F_1) * α := by
      calc F_1 * (α + β) ≤ F_1 * (2 * α) := mul_le_mul_of_nonneg_left (by linarith) hF1_nn
        _ = (2 * F_1) * α := by ring
    have h2 : F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
        mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β) ≤ (F_2 * (Cx + Cy)) * α := by
      calc F_2 * (mseXInf f g K 𝒳 𝒴 L_K L_f μ_f α β +
            mseYInf f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g α β)
          ≤ F_2 * (Cx * α + Cy * α) := mul_le_mul_of_nonneg_left (add_le_add hEx hEy) hF2_nn
        _ = (F_2 * (Cx + Cy)) * α := by ring
    have h3 : F_rem * (α + β) ^ 2 ≤ (4 * F_rem) * α := by
      have h1' : α + β ≤ 2 * α := by linarith
      have h2' : (α + β) ^ 2 ≤ (2 * α) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg hα0.le hβ0.le) h1' 2
      have h3' : α ^ 2 ≤ α := by
        calc α ^ 2 = α * α := sq α
          _ ≤ 1 * α := mul_le_mul_of_nonneg_right hα1.le hα0.le
          _ = α := one_mul α
      have hsq : (α + β) ^ 2 ≤ 4 * α := by
        linarith [show (2 * α) ^ 2 = 4 * α ^ 2 by ring]
      calc F_rem * (α + β) ^ 2 ≤ F_rem * (4 * α) := mul_le_mul_of_nonneg_left hsq hFrem_nn
        _ = (4 * F_rem) * α := by ring
    have hsum : A_stat ≤ (2 * F_1 + F_2 * (Cx + Cy) + 4 * F_rem) * α := by
      dsimp only [A_stat]; linarith
    have hC_ge : M_inv * (2 * F_1 + F_2 * (Cx + Cy) + 4 * F_rem) ≤ C := le_max_right 1 _
    calc M_inv * A_stat
        ≤ M_inv * ((2 * F_1 + F_2 * (Cx + Cy) + 4 * F_rem) * α) :=
          mul_le_mul_of_nonneg_left hsum hMinv_nn
      _ = (M_inv * (2 * F_1 + F_2 * (Cx + Cy) + 4 * F_rem)) * α := by ring
      _ ≤ C * α := mul_le_mul_of_nonneg_right hC_ge hα0.le
  set K_x := scondL * (‖biasX μ h yStar x 0‖ + M_U * ‖biasY μ yStar y 0‖)
  set K_y := scondG * (R_X * ‖biasX μ h yStar x 0‖ + (1 + R_X * M_U) * ‖biasY μ yStar y 0‖)
  have htend_x : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * c * α) * K_x) atTop (nhds 0) := by
    have hca : 0 < c * α := mul_pos hc_pos hα0
    have ht : Tendsto (fun k : ℕ ↦ Real.exp (-(c * α) * (k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hca))
    have ht' : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * c * α)) atTop (nhds 0) :=
      ht.congr fun k ↦ by congr 1; ring
    simpa only [zero_mul] using ht'.mul_const K_x
  have htend_y : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * d * β) * K_y) atTop (nhds 0) := by
    have hdb : 0 < d * β := mul_pos hd_pos hβ0
    have ht : Tendsto (fun k : ℕ ↦ Real.exp (-(d * β) * (k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hdb))
    have ht' : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * d * β)) atTop (nhds 0) :=
      ht.congr fun k ↦ by congr 1; ring
    simpa only [zero_mul] using ht'.mul_const K_y
  have htend_exp_chat :
      Tendsto (fun k : ℕ ↦ Real.exp (-β * c_hat * ((k : ℝ) - 1))) atTop (nhds 0) := by
    have hbc : 0 < β * c_hat := mul_pos hβ0 hchat_pos
    have ht : Tendsto (fun k : ℕ ↦ Real.exp (-(β * c_hat) * (k : ℝ))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hbc))
    have ht' : Tendsto (fun k : ℕ ↦ Real.exp (-(β * c_hat) * (k : ℝ)) * Real.exp (β * c_hat))
        atTop (nhds 0) := by
      simpa only [zero_mul] using ht.mul_const (Real.exp (β * c_hat))
    refine ht'.congr fun k ↦ ?_
    rw [← Real.exp_add]
    congr 1; ring
  have htend_a :
      Tendsto (fun k : ℕ ↦ a * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0)
        atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using (htend_exp_chat.const_mul a).mul_const (mseX μ h x y 0)
  have htend_b :
      Tendsto (fun k : ℕ ↦ b * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0)
        atTop (nhds 0) := by
    simpa only [mul_zero, zero_mul] using
      (htend_exp_chat.const_mul b).mul_const (mseY μ yStar y 0)
  have htend_v : Tendsto
      (fun k : ℕ ↦ M_inv *
        (Real.exp (-(k : ℝ) * c * α) * K_x + Real.exp (-(k : ℝ) * d * β) * K_y +
          a * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseX μ h x y 0 +
          b * Real.exp (-β * c_hat * ((k : ℝ) - 1)) * mseY μ yStar y 0 + A_stat))
      atTop (nhds (M_inv * A_stat)) := by
    have hsum := (((htend_x.add htend_y).add htend_a).add htend_b).add_const A_stat
    simpa only [zero_add] using hsum.const_mul M_inv
  refine (limsup_le_of_le_tendsto (fun k ↦ le_max_of_le_left (norm_nonneg _))
    (fun k ↦ ?_) htend_v).trans hAstat_le
  have hk := thm_bias_original_coords hx hy hξ hA1 hA2 hA3 hA4 hB1 hRec
    hα0 hα_lt hβ0 hβ_lt hω_lt k
  dsimp only at hk
  refine hk.trans_eq ?_
  dsimp only [M_inv, K_x, K_y, A_stat, M_U, R_X, c, d, c_hat, scondL, scondG,
    a, b, F_1, F_2, F_rem, f_bar, g_bar, J_xx, J_xy, J_yx, J_yy]
  ring

end CorollaryBody

end TheoremBias

end Papers.arxiv_2609_20409
