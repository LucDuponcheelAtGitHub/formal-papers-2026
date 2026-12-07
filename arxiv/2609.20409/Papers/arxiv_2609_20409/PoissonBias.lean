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

public import Papers.arxiv_2609_20409.LyapunovContraction
public import Papers.arxiv_2609_20409.RiccatiSylvester

import Papers.arxiv_2609_20409.PoissonMarkov
import PaperLib.Probability.MarkovChain.FundamentalMatrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Lyapunov Thresholds and Uniform Neumann Resolvent Bounds

This module formalizes the bias step-size thresholds and uniform Neumann resolvent bounds from
Appendix A and Appendix E of Djamel Rassem Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of
Nonlinear Two-Time-scale Stochastic Approximation under Constant Step-Sizes"*
(`arXiv:2609.20409v1`), under standard Lean axioms.

## Main declarations

- **Universal Lyapunov bounds and step-size thresholds**:
  `Papers.arxiv_2609_20409.l2_opNorm_inv_le_two_mul_lyapunovMatrixNorm`,
  `Papers.arxiv_2609_20409.l2_opNorm_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm_sq`,
  `Papers.arxiv_2609_20409.fastAlphaStar_le_l2_opNorm`,
  `Papers.arxiv_2609_20409.slowBetaStar_le_l2_opNorm`, `Papers.arxiv_2609_20409.biasMJ`,
  `Papers.arxiv_2609_20409.biasRadiusU`, `Papers.arxiv_2609_20409.biasAlphaStar`,
  `Papers.arxiv_2609_20409.biasBetaStar`, `Papers.arxiv_2609_20409.biasOmegaStar`.
- **Uniform Neumann resolvent bounds**:
  `Papers.arxiv_2609_20409.l2_opNorm_fast_perturbed_step_le`,
  `Papers.arxiv_2609_20409.isUnit_one_sub_fast_perturbed`,
  `Papers.arxiv_2609_20409.l2_opNorm_inv_one_sub_fast_perturbed_le`,
  `Papers.arxiv_2609_20409.l2_opNorm_slow_perturbed_step_le`,
  `Papers.arxiv_2609_20409.isUnit_one_sub_slow_perturbed`,
  `Papers.arxiv_2609_20409.l2_opNorm_inv_one_sub_slow_perturbed_le`.

## Source correspondence

- Appendix A (Eqs. (8)--(10), `Sections/appendix.tex:43, 56, 70`):
  `biasMJ`, `biasRadiusU`, `biasAlphaStar`, `biasBetaStar`, `biasOmegaStar`.
- Appendix E, Lemma 7 (`Sections/Appendix_Sections/lemmas.tex:598, 642, 733`):
  `l2_opNorm_fast_perturbed_step_le`, `l2_opNorm_inv_one_sub_fast_perturbed_le`,
  `l2_opNorm_slow_perturbed_step_le`, `l2_opNorm_inv_one_sub_slow_perturbed_le`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2609_20409

/-! ### 1. Universal Lyapunov Bounds and Bias Step-Size Thresholds -/

section BiasThresholds

open scoped Matrix.Norms.L2Operator

section RpowAndLyapunovBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma rpow_half_mul_self {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (1 / 2) L = L := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hL.isHermitian]

private lemma rpow_half_mul_neg_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (-(1 / 2)) L = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef, add_neg_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hL]

private lemma rpow_neg_half_mul_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (1 / 2) L = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef, neg_add_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hL]

private lemma rpow_neg_half_mul_self {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (-(1 / 2)) L = L⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc L * (Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (-(1 / 2)) L)
      = Matrix.posSemidefRpow (1 / 2) L * (Matrix.posSemidefRpow (1 / 2) L *
          Matrix.posSemidefRpow (-(1 / 2)) L) * Matrix.posSemidefRpow (-(1 / 2)) L := by
          conv_lhs => arg 1; rw [← rpow_half_mul_self hL]
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rpow_half_mul_neg_half hL, Matrix.mul_one, rpow_half_mul_neg_half hL]

private lemma l2_opNorm_pos_of_isUnit [Nonempty ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    0 < ‖A‖ := by
  by_contra hle
  have h0 : ‖A‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg A)
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  have h1 : (1 : ℝ) ≤ ‖A * A⁻¹‖ := by rw [hmul]; exact one_le_l2_opNorm_one
  linarith [h1.trans (Matrix.l2_opNorm_mul A A⁻¹), show ‖A‖ * ‖A⁻¹‖ = 0 by rw [h0, zero_mul]]

/-- Universal inverse bound `‖L⁻¹‖ ≤ 2 * lyapunovMatrixNorm L J` when `Jᵀ L + L J = 1` and
`L.PosDef`. -/
theorem l2_opNorm_inv_le_two_mul_lyapunovMatrixNorm {J L : Matrix ι ι ℝ}
    (hL : L.PosDef) (hLyap : Jᵀ * L + L * J = 1) : ‖L⁻¹‖ ≤ 2 * lyapunovMatrixNorm L J := by
  let L_s := Matrix.posSemidefRpow (1 / 2) L; let L_is := Matrix.posSemidefRpow (-(1 / 2)) L
  let M : Matrix ι ι ℝ := L_s * J * L_is
  have hLs : L_sᵀ = L_s := (Matrix.isSymm_posSemidefRpow (1 / 2) L).eq
  have hLis : L_isᵀ = L_is := (Matrix.isSymm_posSemidefRpow (-(1 / 2)) L).eq
  have h1 : Mᵀ = L_is * Jᵀ * L * L_is := by
    dsimp only [M]; rw [Matrix.transpose_mul, Matrix.transpose_mul, hLs, hLis, ← Matrix.mul_assoc]
    calc L_is * Jᵀ * L_s = L_is * Jᵀ * (L_s * (L_s * L_is)) := by
          rw [rpow_half_mul_neg_half hL, Matrix.mul_one]
      _ = L_is * Jᵀ * L * L_is := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc L_s L_s, rpow_half_mul_self hL]
  have h2 : M = L_is * L * J * L_is := by
    calc L_s * J * L_is = ((L_is * L_s) * L_s) * J * L_is := by
          rw [rpow_neg_half_mul_half hL, Matrix.one_mul]
      _ = L_is * L * J * L_is := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc L_s L_s, rpow_half_mul_self hL]
  have hMT_add_M : Mᵀ + M = L⁻¹ := by
    rw [h1, h2]
    calc L_is * Jᵀ * L * L_is + L_is * L * J * L_is = L_is * (Jᵀ * L + L * J) * L_is := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = L⁻¹ := by rw [hLyap, Matrix.mul_one, rpow_neg_half_mul_self hL]
  have hMT_norm : ‖Mᵀ‖ = ‖M‖ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose, norm_star]
  rw [lyapunovMatrixNorm_eq_norm_rpow hL, ← hMT_add_M]
  exact (norm_add_le Mᵀ M).trans_eq (by rw [hMT_norm]; ring)

/-- Universal operator-norm bound `‖J‖ ≤ 2 * ‖L‖ * lyapunovMatrixNorm L J ^ 2` when
`Jᵀ L + L J = 1` and `L.PosDef`. -/
theorem l2_opNorm_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm_sq [Nonempty ι]
    {J L : Matrix ι ι ℝ} (hL : L.PosDef) (hLyap : Jᵀ * L + L * J = 1) :
    ‖J‖ ≤ 2 * ‖L‖ * lyapunovMatrixNorm L J ^ 2 := by
  have h1 := one_le_condNumber hL
  have hsqrt : Real.sqrt (condNumber L) ≤ condNumber L :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (zero_le_one.trans h1))
  have hcond : condNumber L ≤ 2 * ‖L‖ * lyapunovMatrixNorm L J := by
    rw [condNumber_def]
    exact (mul_le_mul_of_nonneg_left (l2_opNorm_inv_le_two_mul_lyapunovMatrixNorm hL hLyap)
      (norm_nonneg _)).trans_eq (by ring)
  exact (l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm hL J).trans
    ((mul_le_mul_of_nonneg_right (hsqrt.trans hcond) (lyapunovMatrixNorm_nonneg L J)).trans_eq
      (by ring))

end RpowAndLyapunovBounds

section ThresholdDefs

variable {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]

/-- Upper bound `fastAlphaStar L J_xx J_yx R_U U₀ eps4 ≤ ‖L‖`. -/
theorem fastAlphaStar_le_l2_opNorm [Nonempty ι_x] {L J_xx : Matrix ι_x ι_x ℝ}
    (hL : L.PosDef) (hLyap : J_xxᵀ * L + L * J_xx = 1)
    (J_yx : Matrix ι_y ι_x ℝ) (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (eps4 : ℝ) :
    fastAlphaStar L J_xx J_yx R_U U₀ eps4 ≤ ‖L‖ := by
  have hL_pos := l2_opNorm_pos_of_posDef hL
  have hJ_pos := lyapunovMatrixNorm_pos_of_lyapunov hL hLyap
  have hsq : 1 ≤ (2 * ‖L‖ * lyapunovMatrixNorm L J_xx) ^ 2 := by
    have := one_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm hL hLyap; nlinarith
  have hden0_pos : 0 < 4 * ‖L‖ * lyapunovMatrixNorm L J_xx ^ 2 := by positivity
  have hK := condNumber_nonneg L
  have hrem_nn : 0 ≤ eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 := by positivity
  have hden_le : 4 * ‖L‖ * lyapunovMatrixNorm L J_xx ^ 2 ≤ 4 * ‖L‖ *
      (lyapunovMatrixNorm L J_xx ^ 2 + eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2) :=
    by linarith [mul_nonneg (mul_nonneg zero_le_four hL_pos.le) hrem_nn]
  rw [fastAlphaStar_def, div_le_iff₀ (lt_of_lt_of_le hden0_pos hden_le)]
  exact hsq.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hden_le hL_pos.le))

/-- Upper bound `slowBetaStar G Delta M_J R_U ≤ ‖G‖` for `0 ≤ M_J` and `0 ≤ R_U`. -/
theorem slowBetaStar_le_l2_opNorm [Nonempty ι_y] {G Delta : Matrix ι_y ι_y ℝ}
    (hG : G.PosDef) (hLyap : Deltaᵀ * G + G * Delta = 1)
    {M_J R_U : ℝ} (hMJ : 0 ≤ M_J) (hRU : 0 ≤ R_U) : slowBetaStar G Delta M_J R_U ≤ ‖G‖ := by
  have hG_pos := l2_opNorm_pos_of_posDef hG
  have hD_pos := lyapunovMatrixNorm_pos_of_lyapunov hG hLyap
  have hsq : 1 ≤ (2 * ‖G‖ * lyapunovMatrixNorm G Delta) ^ 2 := by
    have := one_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm hG hLyap; nlinarith
  have hden0_pos : 0 < 4 * ‖G‖ * lyapunovMatrixNorm G Delta ^ 2 := by positivity
  have hK := condNumber_nonneg G
  have hrem_nn : 0 ≤ 2 * condNumber G * ‖Delta‖ * M_J * R_U + condNumber G * M_J ^ 2 * R_U ^ 2 :=
    by positivity
  have hden_le : 4 * ‖G‖ * lyapunovMatrixNorm G Delta ^ 2 ≤ 4 * ‖G‖ * (2 * condNumber G * ‖Delta‖ *
      M_J * R_U + lyapunovMatrixNorm G Delta ^ 2 + condNumber G * M_J ^ 2 * R_U ^ 2) := by
    linarith [mul_nonneg (mul_nonneg zero_le_four hG_pos.le) hrem_nn]
  rw [slowBetaStar_def, div_le_iff₀ (lt_of_lt_of_le hden0_pos hden_le)]
  exact hsq.trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hden_le hG_pos.le))

omit [DecidableEq ι_y] in
/-- Positive upper bound `M_J = max 1 ‖J_{yx}‖` on `‖J_{yx}‖`. -/
def biasMJ (J_yx : Matrix ι_y ι_x ℝ) : ℝ := max 1 ‖J_yx‖

omit [DecidableEq ι_y] in
/-- Definitional expansion of `Papers.arxiv_2609_20409.biasMJ`. -/
theorem biasMJ_def (J_yx : Matrix ι_y ι_x ℝ) : biasMJ J_yx = max 1 ‖J_yx‖ := by rfl

omit [DecidableEq ι_y] in
/-- `1 ≤ biasMJ J_yx`. -/
theorem one_le_biasMJ (J_yx : Matrix ι_y ι_x ℝ) : 1 ≤ biasMJ J_yx := le_max_left 1 _

omit [DecidableEq ι_y] in
/-- Strict positivity of `biasMJ J_yx`. -/
theorem biasMJ_pos (J_yx : Matrix ι_y ι_x ℝ) : 0 < biasMJ J_yx :=
  lt_of_lt_of_le zero_lt_one (one_le_biasMJ J_yx)

omit [DecidableEq ι_y] in
/-- `‖J_yx‖ ≤ biasMJ J_yx`. -/
theorem l2_opNorm_le_biasMJ (J_yx : Matrix ι_y ι_x ℝ) : ‖J_yx‖ ≤ biasMJ J_yx := le_max_right 1 _

/-- Calibrated Riccati radius `R_{ric} = (4 ‖G‖ √(κ(G)) M_J)⁻¹`. -/
def biasRadiusU (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
  1 / (4 * ‖G‖ * Real.sqrt (condNumber G) * biasMJ J_yx)

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasRadiusU`. -/
theorem biasRadiusU_def (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasRadiusU J_xx J_xy J_yx J_yy = 1 / (4 * ‖lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)‖ *
      Real.sqrt (condNumber (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))) *
      biasMJ J_yx) := by rfl

/-- Nonnegativity of `biasRadiusU`. -/
theorem biasRadiusU_nonneg (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    0 ≤ biasRadiusU J_xx J_xy J_yx J_yy := by
  rw [biasRadiusU_def]; have := (biasMJ_pos J_yx).le; positivity

/-- Strict positivity of `biasRadiusU` when `-(J_yy - J_yx J_xx⁻¹ J_xy)` is Hurwitz stable on a
nonempty slow index type. -/
theorem biasRadiusU_pos [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) :
    0 < biasRadiusU J_xx J_xy J_yx J_yy := by
  rw [biasRadiusU_def]; set G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
  have hG := posDef_lyapunovSolution hDelta; have := l2_opNorm_pos_of_posDef hG
  have := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_condNumber hG))
  have := biasMJ_pos J_yx; positivity

/-- Calibration identity `4 ‖G‖ √(κ(G)) M_J R_{ric} = 1` when `-Δ` is Hurwitz stable. -/
theorem biasRadiusU_cal_eq_one [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) :
    let G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
    4 * ‖G‖ * Real.sqrt (condNumber G) * biasMJ J_yx * biasRadiusU J_xx J_xy J_yx J_yy = 1 := by
  dsimp only; set G := lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy)
  have hG := posDef_lyapunovSolution hDelta; have := l2_opNorm_pos_of_posDef hG
  have := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_condNumber hG))
  have := biasMJ_pos J_yx; rw [biasRadiusU_def]; exact mul_one_div_cancel (by positivity)

/-- Fast step-size threshold `\alpha^*` (Eq. (8), `Sections/appendix.tex:43`). -/
def biasAlphaStar (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (μ_f : ℝ) : ℝ :=
  let R_U := biasRadiusU J_xx J_xy J_yx J_yy; let U₀ := riccatiInit J_xx J_xy
  let eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
  min (1 / μ_f) (min (fastAlphaStar (lyapunovSolution J_xx) J_xx J_yx R_U U₀ eps4)
    (1 / (‖J_xx‖ + (R_U + ‖U₀‖) * ‖J_yx‖)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasAlphaStar`. -/
theorem biasAlphaStar_def (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (μ_f : ℝ) :
    biasAlphaStar J_xx J_xy J_yx J_yy μ_f = min (1 / μ_f)
      (min (fastAlphaStar (lyapunovSolution J_xx) J_xx J_yx (biasRadiusU J_xx J_xy J_yx J_yy)
          (riccatiInit J_xx J_xy)
          (min (riccatiEps0 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
            (riccatiEps1 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))))
        (1 / (‖J_xx‖ + (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖))) :=
  by rfl

/-- Strict positivity of `biasAlphaStar`. -/
theorem biasAlphaStar_pos [Nonempty ι_x] {J_xx : Matrix ι_x ι_x ℝ} (hJxx : (-J_xx).IsHurwitzStable)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    {μ_f : ℝ} (hμf : 0 < μ_f) : 0 < biasAlphaStar J_xx J_xy J_yx J_yy μ_f := by
  rw [biasAlphaStar_def]; have h1 : 0 < 1 / μ_f := one_div_pos.mpr hμf
  have h2 := fastAlphaStar_pos (posDef_lyapunovSolution hJxx)
    (transpose_mul_lyapunovSolution_add_mul hJxx) J_yx (biasRadiusU J_xx J_xy J_yx J_yy)
    (riccatiInit J_xx J_xy) (min (riccatiEps0 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
      (riccatiEps1 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy)))
  have := l2_opNorm_pos_of_isUnit (isUnit_of_neg_isHurwitzStable hJxx)
  have := biasRadiusU_nonneg J_xx J_xy J_yx J_yy; exact lt_min h1 (lt_min h2 (by positivity))

/-- Slow step-size threshold `\beta^*` (Eq. (9), `Sections/appendix.tex:56`). -/
def biasBetaStar (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (μ_g : ℝ) : ℝ :=
  let Delta := J_yy - J_yx * J_xx⁻¹ * J_xy; let R_U := biasRadiusU J_xx J_xy J_yx J_yy
  min (1 / μ_g) (min (slowBetaStar (lyapunovSolution Delta) Delta (biasMJ J_yx) R_U)
    (1 / (‖Delta‖ + R_U * ‖J_yx‖)))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasBetaStar`. -/
theorem biasBetaStar_def (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (μ_g : ℝ) :
    biasBetaStar J_xx J_xy J_yx J_yy μ_g = min (1 / μ_g)
      (min (slowBetaStar (lyapunovSolution (J_yy - J_yx * J_xx⁻¹ * J_xy))
          (J_yy - J_yx * J_xx⁻¹ * J_xy) (biasMJ J_yx) (biasRadiusU J_xx J_xy J_yx J_yy))
        (1 / (‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + biasRadiusU J_xx J_xy J_yx J_yy * ‖J_yx‖))) := by
  rfl

/-- Strict positivity of `biasBetaStar`. -/
theorem biasBetaStar_pos [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) {μ_g : ℝ} (hμg : 0 < μ_g) :
    0 < biasBetaStar J_xx J_xy J_yx J_yy μ_g := by
  rw [biasBetaStar_def]; have h1 : 0 < 1 / μ_g := one_div_pos.mpr hμg
  have hRU := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta
  have h2 := slowBetaStar_pos (posDef_lyapunovSolution hDelta)
    (transpose_mul_lyapunovSolution_add_mul hDelta) (biasMJ_pos J_yx).le hRU
  have := l2_opNorm_pos_of_isUnit (isUnit_of_neg_isHurwitzStable hDelta)
  exact lt_min h1 (lt_min h2 (by positivity))

/-- Step-size ratio threshold `\omega^*` (Eq. (10), `Sections/appendix.tex:70`, with repaired
`sylvesterEps2`). -/
def biasOmegaStar (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) : ℝ :=
  let L := lyapunovSolution J_xx; let R_U := biasRadiusU J_xx J_xy J_yx J_yy
  let U₀ := riccatiInit J_xx J_xy
  let eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
  min 1 (min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (min (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
    (min (sylvesterEps2 J_xx J_xy J_yx J_yy R_U) (min (sylvesterEps3 J_xx J_xy J_yx J_yy R_U)
      (fastEps5 L J_xx J_yx R_U U₀ (biasMJ J_yx) (fastAlphaStar L J_xx J_yx R_U U₀ eps4))))))

/-- Definitional expansion of `Papers.arxiv_2609_20409.biasOmegaStar`. -/
theorem biasOmegaStar_def (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) :
    biasOmegaStar J_xx J_xy J_yx J_yy =
      min 1 (min (riccatiEps0 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
        (min (riccatiEps1 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
          (min (sylvesterEps2 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
            (min (sylvesterEps3 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
              (fastEps5 (lyapunovSolution J_xx) J_xx J_yx (biasRadiusU J_xx J_xy J_yx J_yy)
                (riccatiInit J_xx J_xy) (biasMJ J_yx)
                (fastAlphaStar (lyapunovSolution J_xx) J_xx J_yx (biasRadiusU J_xx J_xy J_yx J_yy)
                  (riccatiInit J_xx J_xy)
                  (min (riccatiEps0 J_xx J_xy J_yx J_yy (biasRadiusU J_xx J_xy J_yx J_yy))
                    (riccatiEps1 J_xx J_xy J_yx J_yy
                      (biasRadiusU J_xx J_xy J_yx J_yy))))))))) := by rfl

/-- Strict positivity of `biasOmegaStar`. -/
theorem biasOmegaStar_pos [Nonempty ι_x] [Nonempty ι_y] {J_xx : Matrix ι_x ι_x ℝ}
    (hJxx : (-J_xx).IsHurwitzStable) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) :
    0 < biasOmegaStar J_xx J_xy J_yx J_yy := by
  rw [biasOmegaStar_def]; have hJxx_u := isUnit_of_neg_isHurwitzStable hJxx
  have hnd := ne_zero_or_ne_zero_of_isUnit_schur (isUnit_of_neg_isHurwitzStable hDelta)
  have hRU := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta
  have he0 := riccatiEps0_pos hJxx_u J_xy hnd hRU; have he1 := riccatiEps1_pos hJxx_u J_xy hnd hRU
  have he2 := sylvesterEps2_pos hJxx_u J_xy hnd hRU
  have he3 := sylvesterEps3_pos hJxx_u J_xy hnd hRU
  set L := lyapunovSolution J_xx; have hL := posDef_lyapunovSolution hJxx
  have := l2_opNorm_pos_of_posDef hL
  have := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_condNumber hL))
  have := condNumber_nonneg L; have := biasMJ_pos J_yx
  set R_U := biasRadiusU J_xx J_xy J_yx J_yy
  set eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
  have := fastAlphaStar_pos hL (transpose_mul_lyapunovSolution_add_mul hJxx) J_yx R_U
    (riccatiInit J_xx J_xy) eps4
  have he5 : 0 < fastEps5 L J_xx J_yx R_U (riccatiInit J_xx J_xy) (biasMJ J_yx)
      (fastAlphaStar L J_xx J_yx R_U (riccatiInit J_xx J_xy) eps4) := by
    rw [fastEps5_def]; positivity
  exact lt_min zero_lt_one (lt_min he0 (lt_min he1 (lt_min he2 (lt_min he3 he5))))

end ThresholdDefs

end BiasThresholds

/-! ### 2. Uniform Neumann Resolvent Bounds -/

section NeumannResolventBounds

open scoped Matrix.Norms.L2Operator

variable {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]

/-- Operator-norm drift bound `‖J_xx + (β / α) • (U * J_yx)‖ ≤ ‖J_xx‖ + (R_U + ‖U₀‖) * ‖J_yx‖`
(`C_Jx`). -/
theorem l2_opNorm_fast_drift_le (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) {U : Matrix ι_x ι_y ℝ} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hω : β / α ≤ 1)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    ‖J_xx + (β / α) • (U * J_yx)‖ ≤
      ‖J_xx‖ + (biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖) * ‖J_yx‖ := by
  have hU_le : ‖U‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy + ‖riccatiInit J_xx J_xy‖ :=
    l2_opNorm_le_of_mem_riccatiBall (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hU))
  calc ‖J_xx + (β / α) • (U * J_yx)‖ ≤ ‖J_xx‖ + ‖(β / α) • (U * J_yx)‖ := norm_add_le _ _
    _ = ‖J_xx‖ + (β / α) * ‖U * J_yx‖ := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ hα.le)]
    _ ≤ ‖J_xx‖ + 1 * (‖U‖ * ‖J_yx‖) :=
        add_le_add_right (mul_le_mul hω (Matrix.l2_opNorm_mul U J_yx) (norm_nonneg _) zero_le_one) _
    _ ≤ _ := by rw [one_mul]; gcongr

/-- Uniform Neumann contraction bound `α * ‖J_xx + (β / α) • (U * J_yx)‖ ≤ 3 / 4`
(`Sections/Appendix_Sections/lemmas.tex:642`). -/
theorem l2_opNorm_fast_perturbed_step_le [Nonempty ι_x] [Nonempty ι_y] {J_xx : Matrix ι_x ι_x ℝ}
    (hJxx : (-J_xx).IsHurwitzStable) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    {μ_f α β : ℝ} {U : Matrix ι_x ι_y ℝ} (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy μ_f) (hβ_pos : 0 < β)
    (hω_lt : β / α < biasOmegaStar J_xx J_xy J_yx J_yy)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    α * ‖J_xx + (β / α) • (U * J_yx)‖ ≤ 3 / 4 := by
  set L := lyapunovSolution J_xx; set R_U := biasRadiusU J_xx J_xy J_yx J_yy
  set U₀ := riccatiInit J_xx J_xy; set M_J := biasMJ J_yx
  set eps4 := min (riccatiEps0 J_xx J_xy J_yx J_yy R_U) (riccatiEps1 J_xx J_xy J_yx J_yy R_U)
  set alphaTilde := fastAlphaStar L J_xx J_yx R_U U₀ eps4
  have hL := posDef_lyapunovSolution hJxx; have hLyap := transpose_mul_lyapunovSolution_add_mul hJxx
  have hL_pos : 0 < ‖L‖ := l2_opNorm_pos_of_posDef hL
  have hJ_pos : 0 < lyapunovMatrixNorm L J_xx := lyapunovMatrixNorm_pos_of_lyapunov hL hLyap
  have hK := condNumber_nonneg L
  have hα_at : α ≤ alphaTilde := by
    have hlt := hα_lt; rw [biasAlphaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
  have hα_L : α ≤ ‖L‖ := hα_at.trans (fastAlphaStar_le_l2_opNorm hL hLyap J_yx R_U U₀ eps4)
  have hαJxx : α * ‖J_xx‖ ≤ 1 / 2 := by
    have hden0_pos : 0 < 4 * ‖L‖ * lyapunovMatrixNorm L J_xx ^ 2 := by positivity
    have hrem_nn : 0 ≤ eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 := by positivity
    have hα_inv : α ≤ 1 / (4 * ‖L‖ * lyapunovMatrixNorm L J_xx ^ 2) := by
      refine hα_at.trans ?_; dsimp only [alphaTilde]; rw [fastAlphaStar_def]
      exact one_div_le_one_div_of_le hden0_pos
        (by linarith [mul_nonneg (mul_nonneg zero_le_four hL_pos.le) hrem_nn])
    have hLne : ‖L‖ ≠ 0 := hL_pos.ne'; have hJne : lyapunovMatrixNorm L J_xx ≠ 0 := hJ_pos.ne'
    exact (mul_le_mul hα_inv (l2_opNorm_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm_sq hL hLyap)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hU_le : ‖U‖ ≤ R_U + ‖U₀‖ :=
    l2_opNorm_le_of_mem_riccatiBall (Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hU))
  have hRU_pos := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta; have hMJ_pos := biasMJ_pos J_yx
  have hK1 : 1 ≤ Real.sqrt (condNumber L) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_condNumber hL)
  have hω_e5 : β / α ≤ fastEps5 L J_xx J_yx R_U U₀ M_J alphaTilde := by
    have hlt := hω_lt; rw [biasOmegaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp
      (lt_min_iff.mp hlt).2).2).2).2).2.le
  have hAT_nn : 0 ≤ alphaTilde := (fastAlphaStar_pos hL hLyap J_yx R_U U₀ eps4).le
  have he5_le : fastEps5 L J_xx J_yx R_U U₀ M_J alphaTilde * ‖L‖ ≤
      1 / (4 * (R_U + ‖U₀‖) * M_J) := by
    have hden_pos : 0 < 4 * ‖L‖ * (R_U + ‖U₀‖) * M_J := by positivity
    have hterm1 : 0 ≤ 2 * alphaTilde * condNumber L * ‖J_yx‖ * ‖J_xx‖ := by positivity
    have hterm2 : 2 * M_J ≤ 2 * Real.sqrt (condNumber L) * M_J := by nlinarith
    have hden_le : 4 * ‖L‖ * (R_U + ‖U₀‖) * M_J ≤ 2 * ‖L‖ * (R_U + ‖U₀‖) *
        (2 * alphaTilde * condNumber L * ‖J_yx‖ * ‖J_xx‖ + 2 * Real.sqrt (condNumber L) * M_J) :=
      by have hm : 0 ≤ 2 * ‖L‖ * (R_U + ‖U₀‖) := by positivity
         linarith [mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hm]
    have hLne : ‖L‖ ≠ 0 := hL_pos.ne'; rw [fastEps5_def]
    exact (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hden_pos hden_le)
      hL_pos.le).trans_eq (by field_simp)
  have hβUJ : β * ‖U * J_yx‖ ≤ 1 / 4 := by
    have he5_nn : 0 ≤ fastEps5 L J_xx J_yx R_U U₀ M_J alphaTilde := by
      rw [fastEps5_def]; positivity
    have hβ_le : β ≤ 1 / (4 * (R_U + ‖U₀‖) * M_J) :=
      ((div_le_iff₀ hα_pos).mp hω_e5).trans ((mul_le_mul_of_nonneg_left hα_L he5_nn).trans he5_le)
    have hUJ_le : ‖U * J_yx‖ ≤ (R_U + ‖U₀‖) * M_J := (Matrix.l2_opNorm_mul U J_yx).trans
      (mul_le_mul hU_le (l2_opNorm_le_biasMJ J_yx) (norm_nonneg _) (by positivity))
    exact (mul_le_mul hβ_le hUJ_le (norm_nonneg _) (by positivity)).trans_eq
      (by rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]; ring)
  have htri : α * ‖J_xx + (β / α) • (U * J_yx)‖ ≤ α * ‖J_xx‖ + β * ‖U * J_yx‖ :=
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) hα_pos.le).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ_pos.le hα_pos.le), mul_add,
        ← mul_assoc, mul_div_cancel₀ β hα_pos.ne'])
  linarith

omit [Fintype ι_x] [DecidableEq ι_y] in
/-- Algebra identity `1 - α J_{xx} - β U J_{yx} = 1 - α (J_{xx} + (β / α) U J_{yx})`. -/
private theorem fast_perturbed_eq (J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (U : Matrix ι_x ι_y ℝ) {α β : ℝ} (hα : α ≠ 0) :
    1 - α • J_xx - β • (U * J_yx) = 1 - α • (J_xx + (β / α) • (U * J_yx)) := by
  rw [smul_add, smul_smul, mul_div_cancel₀ β hα, sub_add_eq_sub_sub]

/-- Invertibility of `1 - α • J_xx - β • (U * J_yx)`. -/
theorem isUnit_one_sub_fast_perturbed [Nonempty ι_x] [Nonempty ι_y] {J_xx : Matrix ι_x ι_x ℝ}
    (hJxx : (-J_xx).IsHurwitzStable) (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (J_yy : Matrix ι_y ι_y ℝ) (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    {μ_f α β : ℝ} {U : Matrix ι_x ι_y ℝ} (hα_pos : 0 < α)
    (hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy μ_f) (hβ_pos : 0 < β)
    (hω_lt : β / α < biasOmegaStar J_xx J_xy J_yx J_yy)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    IsUnit (1 - α • J_xx - β • (U * J_yx)) := by
  rw [fast_perturbed_eq J_xx J_yx U hα_pos.ne']; refine isUnit_one_sub_of_l2_opNorm_lt_one ?_
  rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
  exact (l2_opNorm_fast_perturbed_step_le hJxx J_xy J_yx J_yy hDelta hα_pos hα_lt hβ_pos hω_lt
    hU).trans_lt (by norm_num)

/-- Uniform Neumann resolvent norm bound `‖(1 - α • J_xx - β • (U * J_yx))⁻¹‖ ≤ 4`. -/
theorem l2_opNorm_inv_one_sub_fast_perturbed_le [Nonempty ι_x] [Nonempty ι_y]
    {J_xx : Matrix ι_x ι_x ℝ} (hJxx : (-J_xx).IsHurwitzStable) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) {μ_f α β : ℝ}
    {U : Matrix ι_x ι_y ℝ} (hα_pos : 0 < α) (hα_lt : α < biasAlphaStar J_xx J_xy J_yx J_yy μ_f)
    (hβ_pos : 0 < β) (hω_lt : β / α < biasOmegaStar J_xx J_xy J_yx J_yy)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    ‖(1 - α • J_xx - β • (U * J_yx))⁻¹‖ ≤ 4 := by
  rw [fast_perturbed_eq J_xx J_yx U hα_pos.ne']
  have hnorm : ‖α • (J_xx + (β / α) • (U * J_yx))‖ ≤ 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hα_pos.le]
    exact l2_opNorm_fast_perturbed_step_le hJxx J_xy J_yx J_yy hDelta hα_pos hα_lt hβ_pos hω_lt hU
  refine (l2_opNorm_one_sub_inv_le (hnorm.trans_lt (by norm_num))).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith

omit [Fintype ι_y] [DecidableEq ι_y] in
/-- Algebra identity `J_{yy} - J_{yx} U = Δ - J_{yx} (U - U_0)`. -/
theorem schur_sub_eq (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) (U : Matrix ι_x ι_y ℝ) :
    J_yy - J_yx * U = (J_yy - J_yx * J_xx⁻¹ * J_xy) - J_yx * (U - riccatiInit J_xx J_xy) := by
  rw [riccatiInit_def, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Operator-norm drift bound `‖J_yy - J_yx * U‖ ≤ ‖Delta‖ + ‖J_yx‖ * R_U` (`C_Jy`). -/
theorem l2_opNorm_slow_drift_le (J_xx : Matrix ι_x ι_x ℝ) (J_xy : Matrix ι_x ι_y ℝ)
    (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ) {U : Matrix ι_x ι_y ℝ}
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    ‖J_yy - J_yx * U‖ ≤
      ‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + ‖J_yx‖ * biasRadiusU J_xx J_xy J_yx J_yy := by
  rw [schur_sub_eq J_xx J_xy J_yx J_yy U]
  calc ‖(J_yy - J_yx * J_xx⁻¹ * J_xy) - J_yx * (U - riccatiInit J_xx J_xy)‖
      ≤ ‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + ‖J_yx * (U - riccatiInit J_xx J_xy)‖ := norm_sub_le _ _
    _ ≤ ‖J_yy - J_yx * J_xx⁻¹ * J_xy‖ + ‖J_yx‖ * ‖U - riccatiInit J_xx J_xy‖ :=
        add_le_add_right (Matrix.l2_opNorm_mul _ _) _
    _ ≤ _ := by gcongr

/-- Uniform Neumann contraction bound `β * ‖Delta - J_yx * (U - U₀)‖ ≤ 3 / 4`
(Appendix E, Lemma 7, `Sections/Appendix_Sections/lemmas.tex:733`). -/
theorem l2_opNorm_slow_perturbed_step_le [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable)
    {μ_g β : ℝ} {U : Matrix ι_x ι_y ℝ} (hβ_pos : 0 < β)
    (hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy μ_g)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    β * ‖(J_yy - J_yx * J_xx⁻¹ * J_xy) - J_yx * (U - riccatiInit J_xx J_xy)‖ ≤ 3 / 4 := by
  set Delta := J_yy - J_yx * J_xx⁻¹ * J_xy; set G := lyapunovSolution Delta
  set R_U := biasRadiusU J_xx J_xy J_yx J_yy; set M_J := biasMJ J_yx
  have hG := posDef_lyapunovSolution hDelta
  have hLyap := transpose_mul_lyapunovSolution_add_mul hDelta
  have hG_pos : 0 < ‖G‖ := l2_opNorm_pos_of_posDef hG
  have hD_pos : 0 < lyapunovMatrixNorm G Delta := lyapunovMatrixNorm_pos_of_lyapunov hG hLyap
  have hRU_pos := biasRadiusU_pos J_xx J_xy J_yx J_yy hDelta; have hMJ_pos := biasMJ_pos J_yx
  have hβ_sb : β ≤ slowBetaStar G Delta M_J R_U := by
    have hlt := hβ_lt; rw [biasBetaStar_def] at hlt
    exact (lt_min_iff.mp (lt_min_iff.mp hlt).2).1.le
  have hβ_G : β ≤ ‖G‖ := hβ_sb.trans (slowBetaStar_le_l2_opNorm hG hLyap hMJ_pos.le hRU_pos.le)
  have hβDelta : β * ‖Delta‖ ≤ 1 / 2 := by
    have hden0_pos : 0 < 4 * ‖G‖ * lyapunovMatrixNorm G Delta ^ 2 := by positivity
    have hK := condNumber_nonneg G
    have hrem_nn : 0 ≤ 2 * condNumber G * ‖Delta‖ * M_J * R_U +
        condNumber G * M_J ^ 2 * R_U ^ 2 := by positivity
    have hβ_inv : β ≤ 1 / (4 * ‖G‖ * lyapunovMatrixNorm G Delta ^ 2) := by
      refine hβ_sb.trans ?_; rw [slowBetaStar_def]
      exact one_div_le_one_div_of_le hden0_pos
        (by linarith [mul_nonneg (mul_nonneg zero_le_four hG_pos.le) hrem_nn])
    have hGne : ‖G‖ ≠ 0 := hG_pos.ne'; have hDne : lyapunovMatrixNorm G Delta ≠ 0 := hD_pos.ne'
    exact (mul_le_mul hβ_inv (l2_opNorm_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm_sq hG hLyap)
      (norm_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hK1 : 1 ≤ Real.sqrt (condNumber G) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_condNumber hG)
  have hcal := biasRadiusU_cal_eq_one J_xx J_xy J_yx J_yy hDelta
  have hβJU : β * ‖J_yx * (U - riccatiInit J_xx J_xy)‖ ≤ 1 / 4 := by
    have hJU : ‖J_yx * (U - riccatiInit J_xx J_xy)‖ ≤ M_J * R_U :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (l2_opNorm_le_biasMJ J_yx) hU (norm_nonneg _) hMJ_pos.le)
    have hnn : 0 ≤ M_J * R_U := by positivity
    calc β * ‖J_yx * (U - riccatiInit J_xx J_xy)‖ ≤ ‖G‖ * (M_J * R_U) :=
          mul_le_mul hβ_G hJU (norm_nonneg _) hG_pos.le
      _ ≤ (‖G‖ * Real.sqrt (condNumber G)) * (M_J * R_U) := by nlinarith
      _ = 1 / 4 := by linarith
  have htri : β * ‖Delta - J_yx * (U - riccatiInit J_xx J_xy)‖ ≤
      β * ‖Delta‖ + β * ‖J_yx * (U - riccatiInit J_xx J_xy)‖ :=
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ_pos.le).trans_eq (by ring)
  linarith

/-- Invertibility of `1 - β • (J_yy - J_yx * U)`. -/
theorem isUnit_one_sub_slow_perturbed [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) {μ_g β : ℝ}
    {U : Matrix ι_x ι_y ℝ} (hβ_pos : 0 < β) (hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy μ_g)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    IsUnit (1 - β • (J_yy - J_yx * U)) := by
  refine isUnit_one_sub_of_l2_opNorm_lt_one ?_
  rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, schur_sub_eq J_xx J_xy J_yx J_yy U]
  exact (l2_opNorm_slow_perturbed_step_le J_xx J_xy J_yx J_yy hDelta hβ_pos hβ_lt hU).trans_lt
    (by norm_num)

/-- Uniform Neumann resolvent norm bound `‖(1 - β • (J_yy - J_yx * U))⁻¹‖ ≤ 4`. -/
theorem l2_opNorm_inv_one_sub_slow_perturbed_le [Nonempty ι_y] (J_xx : Matrix ι_x ι_x ℝ)
    (J_xy : Matrix ι_x ι_y ℝ) (J_yx : Matrix ι_y ι_x ℝ) (J_yy : Matrix ι_y ι_y ℝ)
    (hDelta : (-(J_yy - J_yx * J_xx⁻¹ * J_xy)).IsHurwitzStable) {μ_g β : ℝ}
    {U : Matrix ι_x ι_y ℝ} (hβ_pos : 0 < β) (hβ_lt : β < biasBetaStar J_xx J_xy J_yx J_yy μ_g)
    (hU : ‖U - riccatiInit J_xx J_xy‖ ≤ biasRadiusU J_xx J_xy J_yx J_yy) :
    ‖(1 - β • (J_yy - J_yx * U))⁻¹‖ ≤ 4 := by
  have hnorm : ‖β • (J_yy - J_yx * U)‖ ≤ 3 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, schur_sub_eq J_xx J_xy J_yx J_yy U]
    exact l2_opNorm_slow_perturbed_step_le J_xx J_xy J_yx J_yy hDelta hβ_pos hβ_lt hU
  refine (l2_opNorm_one_sub_inv_le (hnorm.trans_lt (by norm_num))).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith

end NeumannResolventBounds

end Papers.arxiv_2609_20409

