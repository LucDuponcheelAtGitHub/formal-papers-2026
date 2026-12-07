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

public import Papers.arxiv_2609_20409.BiasRecursion
public import Papers.arxiv_2609_20409.MSE
public import Papers.arxiv_2609_20409.PoissonBiasConstants

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exponential Bias Decay Rates and Problem-Dependent Bias Constants

This module formalizes the exponential decay rates and explicit problem-dependent bias constants
from Section 5 and Appendix D of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast,
*"The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes"*
(`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- **Decay rates**:
  `Papers.arxiv_2609_20409.biasFastDecayRate`,
  `Papers.arxiv_2609_20409.biasSlowDecayRate`,
  `Papers.arxiv_2609_20409.biasTransientDecayRate`.
- **Explicit bias constants**:
  `Papers.arxiv_2609_20409.biasF1`,
  `Papers.arxiv_2609_20409.biasF2`,
  `Papers.arxiv_2609_20409.biasRemConst`,
  `Papers.arxiv_2609_20409.biasTransientB`,
  `Papers.arxiv_2609_20409.biasTransientA`.

## Source correspondence

- Section 5 (`Sections/bias.tex:21-39`, Eq. (7)):
  `biasFastDecayRate`, `biasSlowDecayRate`, `biasTransientDecayRate`.
- Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:880-1419`):
  `biasF1`, `biasF2`, `biasRemConst`, `biasTransientB`, `biasTransientA`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Exponential Bias Decay Rates -/

section DecayRates

variable {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]

/-- Fast-mode exponential decay rate `c = (8 ‖L‖)⁻¹` (Eq. (7), `Sections/bias.tex:30`). -/
def biasFastDecayRate (J_xx : Matrix ι_x ι_x ℝ) : ℝ :=
  (8 * ‖lyapunovSolution J_xx‖)⁻¹

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasFastDecayRate`. -/
theorem biasFastDecayRate_def (J_xx : Matrix ι_x ι_x ℝ) :
    biasFastDecayRate J_xx = (8 * ‖lyapunovSolution J_xx‖)⁻¹ := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasFastDecayRate`. -/
theorem biasFastDecayRate_nonneg (J_xx : Matrix ι_x ι_x ℝ) :
    0 ≤ biasFastDecayRate J_xx := by
  rw [biasFastDecayRate_def]
  positivity

/-- Strict positivity of `Papers.arxiv_2609_20409.biasFastDecayRate` when `-J_{xx}` is Hurwitz
stable on a nonempty fast index type. -/
theorem biasFastDecayRate_pos [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ}
    (hJxx : (-J_xx).IsHurwitzStable) :
    0 < biasFastDecayRate J_xx := by
  rw [biasFastDecayRate_def]
  have hL_pos := l2_opNorm_pos_of_posDef (posDef_lyapunovSolution hJxx)
  positivity

/-- Slow-mode exponential decay rate `d = (8 ‖G‖)⁻¹` (Eq. (7), `Sections/bias.tex:30`). -/
def biasSlowDecayRate (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖)⁻¹

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasSlowDecayRate`. -/
theorem biasSlowDecayRate_def (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasSlowDecayRate J_xx J_xy J_yx J_yy =
      (8 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖)⁻¹ := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasSlowDecayRate`. -/
theorem biasSlowDecayRate_nonneg (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasSlowDecayRate J_xx J_xy J_yx J_yy := by
  rw [biasSlowDecayRate_def]
  positivity

/-- Strict positivity of `Papers.arxiv_2609_20409.biasSlowDecayRate` when `-Δ` is Hurwitz
stable on a nonempty slow index type. -/
theorem biasSlowDecayRate_pos [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) :
    0 < biasSlowDecayRate J_xx J_xy J_yx J_yy := by
  rw [biasSlowDecayRate_def]
  have hG_pos := l2_opNorm_pos_of_posDef (posDef_lyapunovSolution hDelta)
  positivity

/-- Combined transient MSE decay rate `c_hat = (1 / 4) min (min c d) (min μ_f μ_g)`. -/
def biasTransientDecayRate (μ_f μ_g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  (1 / 4) * min (min (biasFastDecayRate J_xx) (biasSlowDecayRate J_xx J_xy J_yx J_yy))
    (min μ_f μ_g)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasTransientDecayRate`. -/
theorem biasTransientDecayRate_def (μ_f μ_g : ℝ) (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy =
      (1 / 4) * min (min (biasFastDecayRate J_xx) (biasSlowDecayRate J_xx J_xy J_yx J_yy))
        (min μ_f μ_g) := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasTransientDecayRate` for `0 ≤ μ_f, μ_g`. -/
theorem biasTransientDecayRate_nonneg {μ_f μ_g : ℝ} (hμf : 0 ≤ μ_f) (hμg : 0 ≤ μ_g)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy := by
  rw [biasTransientDecayRate_def]
  have hc := biasFastDecayRate_nonneg J_xx
  have hd := biasSlowDecayRate_nonneg J_xx J_xy J_yx J_yy
  positivity

/-- Strict positivity of `Papers.arxiv_2609_20409.biasTransientDecayRate` under `0 < μ_f, μ_g`
and Hurwitz stability of `-J_{xx}` and `-Δ`. -/
theorem biasTransientDecayRate_pos [Nonempty ι_x] [Nonempty ι_y] {μ_f μ_g : ℝ}
    (hμf : 0 < μ_f) (hμg : 0 < μ_g) {J_xx : Matrix ι_x ι_x ℝ} (hJxx : (-J_xx).IsHurwitzStable)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) :
    0 < biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy := by
  rw [biasTransientDecayRate_def]
  have hc := biasFastDecayRate_pos hJxx
  have hd := biasSlowDecayRate_pos J_xx J_xy J_yx J_yy hDelta
  have hmin : 0 < min (min (biasFastDecayRate J_xx) (biasSlowDecayRate J_xx J_xy J_yx J_yy))
      (min μ_f μ_g) := lt_min (lt_min hc hd) (lt_min hμf hμg)
  positivity

end DecayRates

/-! ### 2. Explicit Problem-Dependent Bias Constants -/

section BiasConstants

variable {ι_x ι_y Ξ : Type*} [Fintype ι_x] [DecidableEq ι_x]
  [Fintype ι_y] [DecidableEq ι_y] [Fintype Ξ] [DecidableEq Ξ]

private lemma biasAlphaStar_nonneg (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) {μ_f : ℝ} (hμf : 0 ≤ μ_f) :
    0 ≤ biasAlphaStar J_xx J_xy J_yx J_yy μ_f := by
  rw [biasAlphaStar_def]
  have h1 : 0 ≤ 1 / μ_f := one_div_nonneg.mpr hμf
  have hL_nn : 0 ≤ ‖lyapunovSolution J_xx‖ := norm_nonneg _
  have hJ_nn : 0 ≤ lyapunovMatrixNorm (lyapunovSolution J_xx) J_xx :=
    lyapunovMatrixNorm_nonneg _ _
  have hK_nn : 0 ≤ condNumber (lyapunovSolution J_xx) := condNumber_nonneg _
  have hRU_nn : 0 ≤ biasRadiusU J_xx J_xy J_yx J_yy := biasRadiusU_nonneg J_xx J_xy J_yx J_yy
  have h2 : 0 ≤ fastAlphaStar (lyapunovSolution J_xx) J_xx J_yx
      (biasRadiusU J_xx J_xy J_yx J_yy) (riccatiInit J_xx J_xy)
      (min (riccatiEps0 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
        (riccatiEps1 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))) := by
    rw [fastAlphaStar_def]; positivity
  exact le_min h1 (le_min h2 (by positivity))

private lemma biasBetaStar_nonneg (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) {μ_g : ℝ} (hμg : 0 ≤ μ_g) :
    0 ≤ biasBetaStar J_xx J_xy J_yx J_yy μ_g := by
  rw [biasBetaStar_def]
  have h1 : 0 ≤ 1 / μ_g := one_div_nonneg.mpr hμg
  have hG_nn : 0 ≤ ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖ := norm_nonneg _
  have hD_nn : 0 ≤ lyapunovMatrixNorm (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))
      (J_yy - J_yx * J_xx⁻¹ * J_xy) := lyapunovMatrixNorm_nonneg _ _
  have hK_nn : 0 ≤ condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)) :=
    condNumber_nonneg _
  have hMJ_nn : 0 ≤ biasMJ J_yx := (biasMJ_pos J_yx).le
  have hRU_nn : 0 ≤ biasRadiusU J_xx J_xy J_yx J_yy := biasRadiusU_nonneg J_xx J_xy J_yx J_yy
  have h2 : 0 ≤ slowBetaStar (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))
      (J_yy - J_yx * J_xx⁻¹ * J_xy) (biasMJ J_yx) (biasRadiusU J_xx J_xy J_yx J_yy) := by
    rw [slowBetaStar_def]; positivity
  exact le_min h1 (le_min h2 (by positivity))

/-- Combined first-order Markovian bias constant `F_1 = max 1 (F_x^{(1)} + F_y^{(1)})`
(Eq. (7), `Sections/bias.tex:30`). -/
def biasF1 (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let F_x1 := max (biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
    (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx + biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
      biasOmegaStar J_xx J_xy J_yx J_yy * biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
  let F_y1 := max
    (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
    (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
      biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
  max 1 (F_x1 + F_y1)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasF1`. -/
theorem biasF1_def (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
      max 1 (max (biasA1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
          (biasA2 f g K 𝒳 𝒴 L_K L_f J_xx +
            biasB1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            biasOmegaStar J_xx J_xy J_yx J_yy *
              biasB4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy) +
        max (biasC2 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD4 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
          (biasC1 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)) := by rfl

/-- Strict positivity of `Papers.arxiv_2609_20409.biasF1`. -/
theorem biasF1_pos (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 < biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasF1_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasF1`. -/
theorem biasF1_nonneg (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasF1 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy :=
  (biasF1_pos f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy).le

/-- Combined steady-state MSE coupling constant `F_2 = max 1 (F_x^{(2)} + F_y^{(2)})`
(Eq. (7), `Sections/bias.tex:30`). -/
def biasF2 (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let L_R := taylorLipConst M_2f M_2g
  let d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  let R_X := sylvesterRadius J_xx J_yx
  let M_I' := 1 + R_X * M_U
  let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
  let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
  let c := biasFastDecayRate J_xx
  let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
  let α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
  let β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  let ω_star := biasOmegaStar J_xx J_xy J_yx J_yy
  let C_x1 := 2 * scondL * L_R * d_1
  let C_x3 := 2 * scondL * M_U * L_R * d_1
  let C_y1 := 2 * R_X * scondG * L_R * d_1
  let C_y3 := 2 * M_I' * scondG * L_R * d_1
  max 1 (C_x1 * (α_star + c⁻¹) + C_x3 * (β_star + ω_star * c⁻¹) +
    (C_y1 + C_y3) * (β_star + d⁻¹))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasF2`. -/
theorem biasF2_def (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy =
      max 1
        ((2 * Real.sqrt (condNumber (lyapunovSolution J_xx)) *
              taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)) *
            (biasAlphaStar J_xx J_xy J_yx J_yy μ_f + (biasFastDecayRate J_xx)⁻¹) +
          (2 * Real.sqrt (condNumber (lyapunovSolution J_xx)) *
              (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
              taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)) *
            (biasBetaStar J_xx J_xy J_yx J_yy μ_g +
              biasOmegaStar J_xx J_xy J_yx J_yy * (biasFastDecayRate J_xx)⁻¹) +
          (2 * sylvesterRadius J_xx J_yx *
              Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
              taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) +
            2 * (1 + sylvesterRadius J_xx J_yx *
                (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖)) *
              Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
              taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)) *
            (biasBetaStar J_xx J_xy J_yx J_yy μ_g +
              (biasSlowDecayRate J_xx J_xy J_yx J_yy)⁻¹)) := by rfl

/-- Strict positivity of `Papers.arxiv_2609_20409.biasF2`. -/
theorem biasF2_pos (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 < biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy := by
  rw [biasF2_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left 1 _)

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasF2`. -/
theorem biasF2_nonneg (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasF2 f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy :=
  (biasF2_pos f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy).le

/-- Combined higher-order step-size remainder constant `F_{\mathrm{rem}}` for `(α + β)^2`
(Eq. (7), `Sections/bias.tex:30`). -/
def biasRemConst (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  max (biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
    (max (biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
        biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
      (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
        biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
        biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
        biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasRemConst`. -/
theorem biasRemConst_def
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y)) (L_K L_f L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy =
      max (biasA3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy)
        (max (biasB2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            biasC3 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD2 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)
          (biasA4 f g K 𝒳 𝒴 L_K L_f J_xx +
            biasB3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy +
            biasC4 f g K 𝒳 𝒴 L_K L_f J_xx J_xy J_yx J_yy +
            biasD3 f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy)) := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasRemConst` when `0 ≤ L_K` and `0 ≤ L_f`. -/
theorem biasRemConst_nonneg
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    {L_K L_f : ℝ} (hLK : 0 ≤ L_K) (hLf : 0 ≤ L_f) (L_g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasRemConst f g K 𝒳 𝒴 L_K L_f L_g J_xx J_xy J_yx J_yy := by
  rw [biasRemConst_def]
  exact le_max_of_le_left (biasA3_nonneg f g K 𝒳 𝒴 J_xx J_xy J_yx J_yy hLK hLf)

/-- Problem-dependent transient initial slow-MSE coefficient `b` in Eq. (7)
(`Sections/bias.tex:30`). -/
def biasTransientB
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let L_R := taylorLipConst M_2f M_2g
  let d_1 := biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  let M_U := biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖
  let R_X := sylvesterRadius J_xx J_yx
  let M_I' := 1 + R_X * M_U
  let scondL := Real.sqrt (condNumber (lyapunovSolution J_xx))
  let scondG := Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)))
  let c := biasFastDecayRate J_xx
  let d := biasSlowDecayRate J_xx J_xy J_yx J_yy
  let α_star := biasAlphaStar J_xx J_xy J_yx J_yy μ_f
  let β_star := biasBetaStar J_xx J_xy J_yx J_yy μ_g
  let C_x1 := 2 * scondL * L_R * d_1
  let C_x3 := 2 * scondL * M_U * L_R * d_1
  let C_y1 := 2 * R_X * scondG * L_R * d_1
  let C_y3 := 2 * M_I' * scondG * L_R * d_1
  (C_x1 + C_x3) * (2 * α_star + 4 / c) + (C_y1 + C_y3) * (β_star + 2 / d)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasTransientB`. -/
theorem biasTransientB_def
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy =
      (2 * Real.sqrt (condNumber (lyapunovSolution J_xx)) *
            taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) +
          2 * Real.sqrt (condNumber (lyapunovSolution J_xx)) *
            (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) *
            taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)) *
        (2 * biasAlphaStar J_xx J_xy J_yx J_yy μ_f + 4 / biasFastDecayRate J_xx) +
      (2 * sylvesterRadius J_xx J_yx *
            Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
            taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f) +
          2 * (1 + sylvesterRadius J_xx J_yx *
              (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖)) *
            Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
            taylorLipConst M_2f M_2g * biasTrackingFactor (lipH K 𝒳 𝒴 f L_K L_f μ_f)) *
        (biasBetaStar J_xx J_xy J_yx J_yy μ_g +
          2 / biasSlowDecayRate J_xx J_xy J_yx J_yy) := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasTransientB`. -/
theorem biasTransientB_nonneg
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f : ℝ) {μ_f μ_g M_2f : ℝ} (hμf : 0 ≤ μ_f) (hμg : 0 ≤ μ_g) (hM2f : 0 ≤ M_2f)
    (M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy := by
  rw [biasTransientB_def]
  have hLR := taylorLipConst_nonneg hM2f M_2g
  have hd1 := biasTrackingFactor_nonneg (lipH K 𝒳 𝒴 f L_K L_f μ_f)
  have hMU : 0 ≤ biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖ :=
    add_nonneg (biasRadiusU_nonneg J_xx J_xy J_yx J_yy) (norm_nonneg _)
  have hRX := sylvesterRadius_nonneg J_xx J_yx
  have hα := biasAlphaStar_nonneg J_xx J_xy J_yx J_yy hμf
  have hβ := biasBetaStar_nonneg J_xx J_xy J_yx J_yy hμg
  have hc := biasFastDecayRate_nonneg J_xx
  have hd := biasSlowDecayRate_nonneg J_xx J_xy J_yx J_yy
  positivity

/-- Problem-dependent transient initial fast-MSE coefficient `a` in Eq. (7)
(`Sections/bias.tex:30`). -/
def biasTransientA
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let c_hat := biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy
  biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
    (1 + mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g / (2 * c_hat * Real.exp 1))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasTransientA`. -/
theorem biasTransientA_def
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f μ_f L_g μ_g M_2f M_2g : ℝ) (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy =
      biasTransientB f K 𝒳 𝒴 L_K L_f μ_f μ_g M_2f M_2g J_xx J_xy J_yx J_yy *
        (1 + mseConstD1 K 𝒳 𝒴 g L_K L_g μ_g /
          (2 * biasTransientDecayRate μ_f μ_g J_xx J_xy J_yx J_yy * Real.exp 1)) := by rfl

/-- Nonnegativity of `Papers.arxiv_2609_20409.biasTransientA`. -/
theorem biasTransientA_nonneg
    (f : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_x)
    (g : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Ξ → EuclideanSpace ℝ ι_y)
    (K : EuclideanSpace ℝ ι_x → EuclideanSpace ℝ ι_y → Matrix Ξ Ξ ℝ)
    (𝒳 : Set (EuclideanSpace ℝ ι_x)) (𝒴 : Set (EuclideanSpace ℝ ι_y))
    (L_K L_f : ℝ) {μ_f : ℝ} (hμf : 0 ≤ μ_f) (L_g : ℝ) {μ_g M_2f : ℝ}
    (hμg : 0 < μ_g) (hM2f : 0 ≤ M_2f) (M_2g : ℝ)
    (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasTransientA f g K 𝒳 𝒴 L_K L_f μ_f L_g μ_g M_2f M_2g J_xx J_xy J_yx J_yy := by
  rw [biasTransientA_def]
  have hB := biasTransientB_nonneg f K 𝒳 𝒴 L_K L_f hμf hμg.le hM2f M_2g J_xx J_xy J_yx J_yy
  have hD1 := mseConstD1_nonneg K 𝒳 𝒴 g L_K L_g hμg
  have hchat := biasTransientDecayRate_nonneg hμf hμg.le J_xx J_xy J_yx J_yy
  positivity

end BiasConstants

end Papers.arxiv_2609_20409
