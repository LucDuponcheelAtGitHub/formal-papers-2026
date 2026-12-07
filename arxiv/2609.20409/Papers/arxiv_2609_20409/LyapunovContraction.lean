module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djamel Rassem Lamouri, Dorian Baudry, and
   Nicolas Gast, "The Bias of Nonlinear Two-Time-scale Stochastic Approximation under Constant
   Step-Sizes", arXiv:2609.20409 (v1), https://arxiv.org/abs/2609.20409. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.FractionalPower
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Analysis.Matrix.WeightedNorm
public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Continuous Lyapunov Equations, Weighted Norms, and Perturbed Contractions

This module formalizes the continuous-time Lyapunov matrix equations, Lyapunov-weighted vector
and operator norms, condition numbers, and perturbed discrete-time contraction lemmas from
Section 3 (Notation) and Appendix E (Lemmas 5 and 6, `lemmas.tex:451, 524`) of Djamel Rassem
Lamouri, Dorian Baudry, and Nicolas Gast, *"The Bias of Nonlinear Two-Time-scale Stochastic
Approximation under Constant Step-Sizes"* (`arXiv:2609.20409v1`):

- **Continuous Lyapunov solver (`Jᵀ L + L J = I`)**:
  `Papers.arxiv_2609_20409.lyapunovSolution`, proving symmetry, positive definiteness,
  `Jᵀ L + L J = 1`, and uniqueness when `-J` is Hurwitz stable.
- **Condition number and Lyapunov-induced matrix norm**: `Papers.arxiv_2609_20409.condNumber`
  (`\kappa(L) = \|L\| \|L^{-1}\| = \lambda_{\max}(L) / \lambda_{\min}(L)`) and
  `Papers.arxiv_2609_20409.lyapunovMatrixNorm` (`\|M\|_L = \|L^{1/2} M L^{-1/2}\|_{2 \to 2}`),
  together with submultiplicativity, norm-equivalence bounds `\|M\| \le \sqrt{\kappa(L)} \|M\|_L`,
  and positive lower bounds on `\|J\|_L` when `Jᵀ L + L J = 1`.
- **Lemma 5**:
  `Papers.arxiv_2609_20409.lyapunov_fast_contraction`, proving
  `\|I - \alpha J_{xx} - \beta U J_{yx}\|_L \le \exp(-c \alpha)` with `c = (8 \|L\|)^{-1}` for
  `0 < \alpha \le \alpha^*` and `0 \le \beta \le \varepsilon_5^* \alpha`.
- **Lemma 6**:
  `Papers.arxiv_2609_20409.lyapunov_slow_contraction`, proving
  `\|I - \beta (\Delta - J_{yx}(U - U_0))\|_G \le \exp(-d \beta)` with `d = (8 \|G\|)^{-1}` for
  `0 < \beta \le \beta^*`.
- **Neumann-series invertibility and uniform resolvent bounds**:
  `Papers.arxiv_2609_20409.isUnit_one_sub_of_l2_opNorm_lt_one` and
  `Papers.arxiv_2609_20409.l2_opNorm_one_sub_inv_le`.

## Source correspondence

- Section 3 (`\kappa(L) = \lambda_{\max}(L)/\lambda_{\min}(L)`): `condNumber`,
  `condNumber_eq_eigenvalues₀_div`.
- Appendix D (`Sections/Appendix_Sections/proof_thm_bias.tex:767, 1163`):
  `lyapunovSolution`, `transpose_mul_lyapunovSolution_add_mul`, `posDef_lyapunovSolution`,
  `eq_lyapunovSolution_of_transpose_mul_add_mul`.
- Appendix E, Lemma 5 (`Sections/Appendix_Sections/lemmas.tex:451`): `fastAlphaStar`, `fastEps5`,
  `lyapunov_fast_contraction`.
- Appendix E, Lemma 6 (`Sections/Appendix_Sections/lemmas.tex:524`): `slowBetaStar`,
  `lyapunov_slow_contraction`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2609_20409

/-! ### 1. Continuous Lyapunov Equation Solver `Jᵀ L + L J = 1` -/

section LyapunovSolver

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Canonical solution `L = ∫_0^∞ exp(-t Jᵀ) exp(-t J) dt` to the continuous Lyapunov equation
`Jᵀ L + L J = 1` when `-J` is Hurwitz stable. -/
def lyapunovSolution (J : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.infiniteControllabilityGramian (-Jᵀ) (1 : Matrix ι ι ℝ)

/-- Definitional expansion of `Papers.arxiv_2609_20409.lyapunovSolution`. -/
theorem lyapunovSolution_def (J : Matrix ι ι ℝ) :
    lyapunovSolution J = Matrix.infiniteControllabilityGramian (-Jᵀ) (1 : Matrix ι ι ℝ) := by
  rfl

/-- `lyapunovSolution J` is symmetric. -/
theorem isSymm_lyapunovSolution (J : Matrix ι ι ℝ) : (lyapunovSolution J).IsSymm :=
  Matrix.isSymm_infiniteControllabilityGramian (-Jᵀ) (1 : Matrix ι ι ℝ)

/-- `lyapunovSolution J` is Hermitian. -/
theorem isHermitian_lyapunovSolution (J : Matrix ι ι ℝ) : (lyapunovSolution J).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_lyapunovSolution J)

/-- When `-J` is Hurwitz stable, `L = lyapunovSolution J` satisfies `Jᵀ * L + L * J = 1`. -/
theorem transpose_mul_lyapunovSolution_add_mul {J : Matrix ι ι ℝ} (hJ : (-J).IsHurwitzStable) :
    Jᵀ * lyapunovSolution J + lyapunovSolution J * J = 1 := by
  have hJT : (-Jᵀ).IsHurwitzStable := by
    simpa only [Matrix.transpose_neg] using hJ.transpose
  have hgram := hJT.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix ι ι ℝ)
  rw [← lyapunovSolution_def, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.transpose_one, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, ← neg_add] at hgram
  exact neg_inj.mp hgram

/-- When `-J` is Hurwitz stable, `lyapunovSolution J` is symmetric positive definite. -/
theorem posDef_lyapunovSolution {J : Matrix ι ι ℝ} (hJ : (-J).IsHurwitzStable) :
    (lyapunovSolution J).PosDef := by
  have hJT : (-Jᵀ).IsHurwitzStable := by
    simpa only [Matrix.transpose_neg] using hJ.transpose
  rw [lyapunovSolution_def, hJT.posDef_infiniteControllabilityGramian_iff (1 : Matrix ι ι ℝ),
    Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h0 := hv 0
  simpa only [pow_zero, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mulVec] using h0

/-- Uniqueness of solutions to `Jᵀ * L' + L' * J = 1` when `-J` is Hurwitz stable. -/
theorem eq_lyapunovSolution_of_transpose_mul_add_mul {J L' : Matrix ι ι ℝ}
    (hJ : (-J).IsHurwitzStable) (hL' : Jᵀ * L' + L' * J = 1) :
    L' = lyapunovSolution J := by
  have hJT : (-Jᵀ).IsHurwitzStable := by
    simpa only [Matrix.transpose_neg] using hJ.transpose
  refine hJT.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
    (B := (1 : Matrix ι ι ℝ)) ?_
  rw [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.transpose_one, Matrix.mul_one,
    Matrix.neg_mul, Matrix.mul_neg, ← neg_add, hL']

end LyapunovSolver

/-! ### 2. Condition Number and Lyapunov-Weighted Matrix Norm -/

section LyapunovNorms

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral condition number `\kappa(L) = \|L\| \|L^{-1}\|` in the `ℓ²` operator norm
(paper alias for `Matrix.l2CondNumber`). -/
abbrev condNumber (L : Matrix ι ι ℝ) : ℝ :=
  Matrix.l2CondNumber L

/-- Definitional expansion of `Papers.arxiv_2609_20409.condNumber`. -/
theorem condNumber_def (L : Matrix ι ι ℝ) : condNumber L = ‖L‖ * ‖L⁻¹‖ :=
  Matrix.l2CondNumber_def L

/-- Nonnegativity of `Papers.arxiv_2609_20409.condNumber`. -/
theorem condNumber_nonneg (L : Matrix ι ι ℝ) : 0 ≤ condNumber L :=
  Matrix.l2CondNumber_nonneg L

/-- On a nonempty index type, `1 ≤ ‖(1 : Matrix ι ι ℝ)‖`. -/
theorem one_le_l2_opNorm_one [Nonempty ι] : 1 ≤ ‖(1 : Matrix ι ι ℝ)‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix ι ι ℝ) i₀ i₀
  simpa only [Matrix.one_apply_eq, norm_one] using h

/-- On a nonempty index type, `‖(1 : Matrix ι ι ℝ)‖ = 1`. -/
theorem l2_opNorm_one [Nonempty ι] : ‖(1 : Matrix ι ι ℝ)‖ = 1 :=
  le_antisymm Matrix.l2_opNorm_one_le one_le_l2_opNorm_one

/-- For a positive definite matrix `L` on a nonempty index type, `1 ≤ condNumber L`. -/
theorem one_le_condNumber [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    1 ≤ condNumber L :=
  Matrix.one_le_l2CondNumber
    ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hL.det_pos.ne'))

/-- For a positive definite matrix `L` on a nonempty index type, `0 < ‖L‖`. -/
theorem l2_opNorm_pos_of_posDef [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    0 < ‖L‖ := by
  by_contra hle
  have h0 : ‖L‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg L)
  have h1 := one_le_condNumber hL
  rw [condNumber_def, h0, zero_mul] at h1
  linarith

/-- For a positive definite matrix `L` on a nonempty index type, `0 < ‖L⁻¹‖`. -/
theorem l2_opNorm_inv_pos_of_posDef [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    0 < ‖L⁻¹‖ := by
  by_contra hle
  have h0 : ‖L⁻¹‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg L⁻¹)
  have h1 := one_le_condNumber hL
  rw [condNumber_def, h0, mul_zero] at h1
  linarith

/-- Exact spectral formula `\kappa(L) = \lambda_{\max}(L) / \lambda_{\min}(L)` for a positive
definite real matrix `L` on a nonempty finite index type. -/
theorem condNumber_eq_eigenvalues₀_div [Nonempty ι] {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    condNumber L =
      (hL.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) /
        (hL.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩) := by
  let U : Matrix ι ι ℝ := ↑hL.isHermitian.eigenvectorUnitary
  let d : ι → ℝ := hL.isHermitian.eigenvalues
  let dinv : ι → ℝ := fun i ↦ (d i)⁻¹
  have hspec : L = U * Matrix.diagonal d * star U := hL.isHermitian.spectral_theorem
  have hSU : star U * U = 1 := Unitary.star_mul_self_of_mem hL.isHermitian.eigenvectorUnitary.prop
  have hUS : U * star U = 1 := Unitary.mul_star_self_of_mem hL.isHermitian.eigenvectorUnitary.prop
  have hd_pos : ∀ i : ι, 0 < d i := hL.eigenvalues_pos
  have hLinv : L⁻¹ = U * Matrix.diagonal dinv * star U := by
    refine Matrix.inv_eq_right_inv (A := L) (B := U * Matrix.diagonal dinv * star U) ?_
    calc L * (U * Matrix.diagonal dinv * star U)
        = (U * Matrix.diagonal d * star U) * (U * Matrix.diagonal dinv * star U) := by rw [hspec]
      _ = U * Matrix.diagonal d * (star U * U) * Matrix.diagonal dinv * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal dinv) * star U := by
          rw [hSU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * (1 : Matrix ι ι ℝ) * star U := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [dinv, mul_inv_cancel₀ (hd_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hUS]
  have hnorm_Linv : ‖L⁻¹‖ = ‖dinv‖ := by
    rw [hLinv, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
      Matrix.l2_opNorm_diagonal]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let kLast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩
  have he (k : Fin (Fintype.card ι)) : d (e k) = hL.isHermitian.eigenvalues₀ k := by
    simp [d, Matrix.IsHermitian.eigenvalues, e]
  have hmin_pos : 0 < hL.isHermitian.eigenvalues₀ kLast := by
    rw [← he]; exact hd_pos (e kLast)
  have hnorm_dinv : ‖dinv‖ = (hL.isHermitian.eigenvalues₀ kLast)⁻¹ := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hmin_pos.le)).2 fun i ↦ ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos i).le)]
      have hle : e.symm i ≤ kLast :=
        Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm i).2)
      have hant := hL.isHermitian.eigenvalues₀_antitone hle
      rw [← he (e.symm i), Equiv.apply_symm_apply] at hant
      exact inv_anti₀ hmin_pos hant
    · have hle := norm_le_pi_norm dinv (e kLast)
      simpa only [dinv, he kLast, Real.norm_of_nonneg (inv_nonneg.mpr hmin_pos.le)] using hle
  rw [condNumber_def, hL.posSemidef.l2_opNorm_eq_eigenvalues₀_zero, hnorm_Linv, hnorm_dinv,
    div_eq_mul_inv]

/-- The `L`-weighted induced operator norm `\|M\|_L = \|L^{1/2} M L^{-1/2}\|_{2 \to 2}` on
square matrices. -/
def lyapunovMatrixNorm (L M : Matrix ι ι ℝ) : ℝ :=
  Matrix.singleMetricStretching (Matrix.posSemidefRpow (1 / 2) L) M

/-- Definitional expansion of `Papers.arxiv_2609_20409.lyapunovMatrixNorm`. -/
theorem lyapunovMatrixNorm_def (L M : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L M = Matrix.singleMetricStretching (Matrix.posSemidefRpow (1 / 2) L) M := by
  rfl

private lemma posSemidefRpow_half_mul_self {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (1 / 2) L = L := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Matrix.posSemidefRpow_one hL.isHermitian]

private lemma posSemidefRpow_half_mul_neg_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (-(1 / 2)) L = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef, add_neg_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hL]

private lemma posSemidefRpow_neg_half_mul_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (1 / 2) L = 1 := by
  rw [Matrix.posSemidefRpow_mul_posSemidefRpow hL.posSemidef, neg_add_cancel,
    Matrix.posSemidefRpow_zero_of_posDef hL]

private lemma inv_posSemidefRpow_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    (Matrix.posSemidefRpow (1 / 2) L)⁻¹ = Matrix.posSemidefRpow (-(1 / 2)) L :=
  Matrix.inv_eq_right_inv (posSemidefRpow_half_mul_neg_half hL)

private lemma isUnit_posSemidefRpow_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    IsUnit (Matrix.posSemidefRpow (1 / 2) L) :=
  ⟨⟨Matrix.posSemidefRpow (1 / 2) L, Matrix.posSemidefRpow (-(1 / 2)) L,
    posSemidefRpow_half_mul_neg_half hL, posSemidefRpow_neg_half_mul_half hL⟩, rfl⟩

private lemma posSemidefRpow_neg_half_mul_self {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (-(1 / 2)) L = L⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc L * (Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (-(1 / 2)) L)
      = (Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (1 / 2) L) *
          (Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (-(1 / 2)) L) := by
          rw [posSemidefRpow_half_mul_self hL]
    _ = Matrix.posSemidefRpow (1 / 2) L *
          (Matrix.posSemidefRpow (1 / 2) L * Matrix.posSemidefRpow (-(1 / 2)) L) *
          Matrix.posSemidefRpow (-(1 / 2)) L := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [posSemidefRpow_half_mul_neg_half hL, Matrix.mul_one,
            posSemidefRpow_half_mul_neg_half hL]

private lemma l2_opNorm_posSemidefRpow_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    ‖Matrix.posSemidefRpow (1 / 2) L‖ = Real.sqrt ‖L‖ := by
  have hsq : ‖Matrix.posSemidefRpow (1 / 2) L‖ ^ 2 = ‖L‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial, (Matrix.isSymm_posSemidefRpow (1 / 2) L).eq,
      posSemidefRpow_half_mul_self hL]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma l2_opNorm_posSemidefRpow_neg_half {L : Matrix ι ι ℝ} (hL : L.PosDef) :
    ‖Matrix.posSemidefRpow (-(1 / 2)) L‖ = Real.sqrt ‖L⁻¹‖ := by
  have hsq : ‖Matrix.posSemidefRpow (-(1 / 2)) L‖ ^ 2 = ‖L⁻¹‖ := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.isSymm_posSemidefRpow (-(1 / 2)) L).eq, posSemidefRpow_neg_half_mul_self hL]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Explicit formula `lyapunovMatrixNorm L M = ‖L^{1/2} * M * L^{-1/2}‖` for `L.PosDef`. -/
theorem lyapunovMatrixNorm_eq_norm_rpow {L : Matrix ι ι ℝ} (hL : L.PosDef) (M : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L M =
      ‖Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L‖ := by
  rw [lyapunovMatrixNorm_def, Matrix.singleMetricStretching_def, inv_posSemidefRpow_half hL]

/-- Nonnegativity of `Papers.arxiv_2609_20409.lyapunovMatrixNorm`. -/
theorem lyapunovMatrixNorm_nonneg (L M : Matrix ι ι ℝ) : 0 ≤ lyapunovMatrixNorm L M := by
  rw [lyapunovMatrixNorm_def, Matrix.singleMetricStretching_def]
  exact norm_nonneg _

/-- Subadditivity of `Papers.arxiv_2609_20409.lyapunovMatrixNorm`. -/
theorem lyapunovMatrixNorm_add_le (L M₁ M₂ : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L (M₁ + M₂) ≤ lyapunovMatrixNorm L M₁ + lyapunovMatrixNorm L M₂ := by
  simp only [lyapunovMatrixNorm_def, Matrix.singleMetricStretching_def, Matrix.mul_add,
    Matrix.add_mul]
  exact norm_add_le _ _

/-- Positive homogeneity of `Papers.arxiv_2609_20409.lyapunovMatrixNorm`. -/
theorem lyapunovMatrixNorm_smul (L : Matrix ι ι ℝ) (c : ℝ) (M : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L (c • M) = |c| * lyapunovMatrixNorm L M := by
  rw [lyapunovMatrixNorm_def, Matrix.singleMetricStretching_smul, ← lyapunovMatrixNorm_def]

/-- Submultiplicativity of `Papers.arxiv_2609_20409.lyapunovMatrixNorm` for `L.PosDef`. -/
theorem lyapunovMatrixNorm_mul_le {L : Matrix ι ι ℝ} (hL : L.PosDef) (M₁ M₂ : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L (M₁ * M₂) ≤ lyapunovMatrixNorm L M₁ * lyapunovMatrixNorm L M₂ := by
  simp only [lyapunovMatrixNorm_def, ← Matrix.stretchingFactor_self]
  exact Matrix.stretchingFactor_comp_le (isUnit_posSemidefRpow_half hL)

/-- Power bound `lyapunovMatrixNorm L (M ^ k) ≤ lyapunovMatrixNorm L M ^ k` for `L.PosDef`. -/
theorem lyapunovMatrixNorm_pow_le {L : Matrix ι ι ℝ} (hL : L.PosDef) (M : Matrix ι ι ℝ) (k : ℕ) :
    lyapunovMatrixNorm L (M ^ k) ≤ lyapunovMatrixNorm L M ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, lyapunovMatrixNorm_eq_norm_rpow hL, Matrix.mul_one,
      posSemidefRpow_half_mul_neg_half hL]
    exact Matrix.l2_opNorm_one_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (lyapunovMatrixNorm_mul_le hL (M ^ k) M).trans
      (mul_le_mul_of_nonneg_right ih (lyapunovMatrixNorm_nonneg L M))

/-- Equivalence upper bound `‖M‖ ≤ √(condNumber L) * lyapunovMatrixNorm L M` for `L.PosDef`. -/
theorem l2_opNorm_le_sqrt_condNumber_mul_lyapunovMatrixNorm {L : Matrix ι ι ℝ} (hL : L.PosDef)
    (M : Matrix ι ι ℝ) :
    ‖M‖ ≤ Real.sqrt (condNumber L) * lyapunovMatrixNorm L M := by
  have hM : M = Matrix.posSemidefRpow (-(1 / 2)) L *
      (Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L) *
      Matrix.posSemidefRpow (1 / 2) L := by
    calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (1 / 2) L) * M *
            (Matrix.posSemidefRpow (-(1 / 2)) L * Matrix.posSemidefRpow (1 / 2) L) := by
          rw [posSemidefRpow_neg_half_mul_half hL]
      _ = Matrix.posSemidefRpow (-(1 / 2)) L *
            (Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L) *
            Matrix.posSemidefRpow (1 / 2) L := by
          simp only [Matrix.mul_assoc]
  rw [lyapunovMatrixNorm_eq_norm_rpow hL]
  calc ‖M‖
      ≤ ‖Matrix.posSemidefRpow (-(1 / 2)) L *
          (Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L)‖ *
          ‖Matrix.posSemidefRpow (1 / 2) L‖ := by
          conv_lhs => rw [hM]
          exact Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.posSemidefRpow (-(1 / 2)) L‖ *
          ‖Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L‖) *
          ‖Matrix.posSemidefRpow (1 / 2) L‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖Matrix.posSemidefRpow (1 / 2) L‖ * ‖Matrix.posSemidefRpow (-(1 / 2)) L‖) *
          ‖Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L‖ := by ring
    _ = Real.sqrt (condNumber L) *
          ‖Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L‖ := by
          rw [l2_opNorm_posSemidefRpow_half hL, l2_opNorm_posSemidefRpow_neg_half hL,
            ← Real.sqrt_mul (norm_nonneg _), condNumber_def]

/-- Equivalence upper bound `lyapunovMatrixNorm L M ≤ √(condNumber L) * ‖M‖` for `L.PosDef`. -/
theorem lyapunovMatrixNorm_le_sqrt_condNumber_mul_l2_opNorm {L : Matrix ι ι ℝ} (hL : L.PosDef)
    (M : Matrix ι ι ℝ) :
    lyapunovMatrixNorm L M ≤ Real.sqrt (condNumber L) * ‖M‖ := by
  rw [lyapunovMatrixNorm_eq_norm_rpow hL]
  calc ‖Matrix.posSemidefRpow (1 / 2) L * M * Matrix.posSemidefRpow (-(1 / 2)) L‖
      ≤ ‖Matrix.posSemidefRpow (1 / 2) L * M‖ * ‖Matrix.posSemidefRpow (-(1 / 2)) L‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Matrix.posSemidefRpow (1 / 2) L‖ * ‖M‖) * ‖Matrix.posSemidefRpow (-(1 / 2)) L‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖Matrix.posSemidefRpow (1 / 2) L‖ * ‖Matrix.posSemidefRpow (-(1 / 2)) L‖) * ‖M‖ := by
        ring
    _ = Real.sqrt (condNumber L) * ‖M‖ := by
        rw [l2_opNorm_posSemidefRpow_half hL, l2_opNorm_posSemidefRpow_neg_half hL,
          ← Real.sqrt_mul (norm_nonneg _), condNumber_def]

/-- Operator-norm compatibility `Matrix.weightedNorm L (M.toEuclideanLin x) ≤
lyapunovMatrixNorm L M * Matrix.weightedNorm L x` for `L.PosDef`. -/
theorem weightedNorm_toEuclideanLin_le_lyapunovMatrixNorm {L : Matrix ι ι ℝ} (hL : L.PosDef)
    (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm L (M.toEuclideanLin x) ≤
      lyapunovMatrixNorm L M * Matrix.weightedNorm L x := by
  have hsymm : (Matrix.posSemidefRpow (1 / 2) L)ᵀ * Matrix.posSemidefRpow (1 / 2) L = L := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq, posSemidefRpow_half_mul_self hL]
  rw [lyapunovMatrixNorm_def, ← Matrix.stretchingFactor_self]
  exact Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul hsymm hsymm
    (isUnit_posSemidefRpow_half hL) M x

/-- Two-sided Euclidean vs `L`-weighted vector norm comparison for `L.PosDef`. -/
theorem weightedNorm_le_sqrt_l2_opNorm_mul {L : Matrix ι ι ℝ} (hL : L.PosDef)
    (x : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm L x ≤ Real.sqrt ‖L‖ * ‖x‖ := by
  have hsymm : (Matrix.posSemidefRpow (1 / 2) L)ᵀ * Matrix.posSemidefRpow (1 / 2) L = L := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq, posSemidefRpow_half_mul_self hL]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, ← Matrix.toEuclideanCLM_apply]
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.posSemidefRpow (1 / 2) L)).le_opNorm x).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_posSemidefRpow_half hL]

/-- Lower bound `‖x‖ ≤ √‖L⁻¹‖ * Matrix.weightedNorm L x` for `L.PosDef`. -/
theorem norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm {L : Matrix ι ι ℝ} (hL : L.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ Real.sqrt ‖L⁻¹‖ * Matrix.weightedNorm L x := by
  have hsymm : (Matrix.posSemidefRpow (1 / 2) L)ᵀ * Matrix.posSemidefRpow (1 / 2) L = L := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq, posSemidefRpow_half_mul_self hL]
  have hx : x = (Matrix.posSemidefRpow (-(1 / 2)) L).toEuclideanLin
      ((Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin x) := by
    rw [← Matrix.mul_toEuclideanLin_apply, posSemidefRpow_neg_half_mul_half hL,
      Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  conv_lhs => rw [hx]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, ← Matrix.toEuclideanCLM_apply]
  refine ((Matrix.toEuclideanCLM (𝕜 := ℝ)
    (Matrix.posSemidefRpow (-(1 / 2)) L)).le_opNorm _).trans ?_
  rw [Matrix.l2_opNorm_toEuclideanCLM, l2_opNorm_posSemidefRpow_neg_half hL]

private lemma toEuclideanLin_add (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  ext i; exact congrFun (Matrix.add_mulVec A B x.ofLp) i

private lemma toEuclideanLin_sub (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i; exact congrFun (Matrix.sub_mulVec A B x.ofLp) i

private lemma toEuclideanLin_smul (c : ℝ) (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  ext i; exact congrFun (Matrix.smul_mulVec c A x.ofLp) i

private lemma inner_sqrt_lyapunov_self {J L : Matrix ι ι ℝ} (hL : L.PosDef)
    (hLyap : Jᵀ * L + L * J = 1) (u : EuclideanSpace ℝ ι) :
    2 * ⟪(Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin u,
      (Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin (J.toEuclideanLin u)⟫_ℝ = ‖u‖ ^ 2 := by
  let L_sqrt := Matrix.posSemidefRpow (1 / 2) L
  have hsym_v : ⟪L_sqrt.toEuclideanLin u, L_sqrt.toEuclideanLin (J.toEuclideanLin u)⟫_ℝ =
      ⟪u, (L * J).toEuclideanLin u⟫_ℝ := by
    calc ⟪L_sqrt.toEuclideanLin u, L_sqrt.toEuclideanLin (J.toEuclideanLin u)⟫_ℝ
        = ⟪u, (LinearMap.adjoint L_sqrt.toEuclideanLin)
            (L_sqrt.toEuclideanLin (J.toEuclideanLin u))⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u, L_sqrt.toEuclideanLin (L_sqrt.toEuclideanLin (J.toEuclideanLin u))⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial,
            (Matrix.isSymm_posSemidefRpow (1 / 2) L).eq]
      _ = ⟪u, ((L_sqrt * L_sqrt) * J).toEuclideanLin u⟫_ℝ := by
          rw [← Matrix.mul_toEuclideanLin_apply, ← Matrix.mul_toEuclideanLin_apply]
      _ = ⟪u, (L * J).toEuclideanLin u⟫_ℝ := by
          rw [posSemidefRpow_half_mul_self hL]
  have htr : ⟪u, (Jᵀ * L).toEuclideanLin u⟫_ℝ = ⟪u, (L * J).toEuclideanLin u⟫_ℝ := by
    calc ⟪u, (Jᵀ * L).toEuclideanLin u⟫_ℝ
        = ⟪u, Jᵀ.toEuclideanLin (L.toEuclideanLin u)⟫_ℝ := by
          rw [Matrix.mul_toEuclideanLin_apply]
      _ = ⟪u, (LinearMap.adjoint J.toEuclideanLin) (L.toEuclideanLin u)⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial]
      _ = ⟪J.toEuclideanLin u, L.toEuclideanLin u⟫_ℝ :=
          LinearMap.adjoint_inner_right _ _ _
      _ = ⟪L.toEuclideanLin u, J.toEuclideanLin u⟫_ℝ := real_inner_comm _ _
      _ = ⟪u, (LinearMap.adjoint L.toEuclideanLin) (J.toEuclideanLin u)⟫_ℝ :=
          (LinearMap.adjoint_inner_right _ _ _).symm
      _ = ⟪u, L.toEuclideanLin (J.toEuclideanLin u)⟫_ℝ := by
          rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, hL.isHermitian.isSymm.eq]
      _ = ⟪u, (L * J).toEuclideanLin u⟫_ℝ := by
          rw [← Matrix.mul_toEuclideanLin_apply]
  have hsum : ⟪u, (Jᵀ * L).toEuclideanLin u⟫_ℝ + ⟪u, (L * J).toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 := by
    rw [← inner_add_right, ← toEuclideanLin_add, hLyap, Matrix.toEuclideanLin,
      Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  linarith

/-- If `Jᵀ * L + L * J = 1` with `L.PosDef` on a nonempty index type, then
`1 ≤ 2 * ‖L‖ * lyapunovMatrixNorm L J` (and in particular `0 < lyapunovMatrixNorm L J`). -/
theorem one_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm [Nonempty ι] {J L : Matrix ι ι ℝ}
    (hL : L.PosDef) (hLyap : Jᵀ * L + L * J = 1) :
    1 ≤ 2 * ‖L‖ * lyapunovMatrixNorm L J := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hsymm : (Matrix.posSemidefRpow (1 / 2) L)ᵀ * Matrix.posSemidefRpow (1 / 2) L = L := by
    rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq, posSemidefRpow_half_mul_self hL]
  have h2 : (1 : ℝ) =
      2 * ⟪(Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin e,
        (Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin (J.toEuclideanLin e)⟫_ℝ := by
    rw [inner_sqrt_lyapunov_self hL hLyap e, he, one_pow]
  have h3 : ⟪(Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin e,
      (Matrix.posSemidefRpow (1 / 2) L).toEuclideanLin (J.toEuclideanLin e)⟫_ℝ ≤
      lyapunovMatrixNorm L J * Matrix.weightedNorm L e ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm,
      ← Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, sq]
    calc Matrix.weightedNorm L e * Matrix.weightedNorm L (J.toEuclideanLin e)
        ≤ Matrix.weightedNorm L e * (lyapunovMatrixNorm L J * Matrix.weightedNorm L e) :=
          mul_le_mul_of_nonneg_left (weightedNorm_toEuclideanLin_le_lyapunovMatrixNorm hL J e)
            (Matrix.weightedNorm_nonneg L e)
      _ = lyapunovMatrixNorm L J * (Matrix.weightedNorm L e * Matrix.weightedNorm L e) := by ring
  have h4 : Matrix.weightedNorm L e ^ 2 ≤ ‖L‖ := by
    calc Matrix.weightedNorm L e ^ 2
        ≤ (Real.sqrt ‖L‖ * ‖e‖) ^ 2 :=
          pow_le_pow_left₀ (Matrix.weightedNorm_nonneg L e)
            (weightedNorm_le_sqrt_l2_opNorm_mul hL e) 2
      _ = ‖L‖ := by rw [he, mul_one, Real.sq_sqrt (norm_nonneg L)]
  linarith [mul_le_mul_of_nonneg_left h4 (lyapunovMatrixNorm_nonneg L J)]

/-- Strict positivity of `lyapunovMatrixNorm L J` when `Jᵀ * L + L * J = 1` with `L.PosDef` on a
nonempty index type. -/
theorem lyapunovMatrixNorm_pos_of_lyapunov [Nonempty ι] {J L : Matrix ι ι ℝ}
    (hL : L.PosDef) (hLyap : Jᵀ * L + L * J = 1) :
    0 < lyapunovMatrixNorm L J := by
  by_contra hle
  have h0 : lyapunovMatrixNorm L J = 0 :=
    le_antisymm (not_lt.mp hle) (lyapunovMatrixNorm_nonneg L J)
  have h1 := one_le_two_mul_l2_opNorm_mul_lyapunovMatrixNorm hL hLyap
  rw [h0, mul_zero] at h1
  linarith

end LyapunovNorms

/-! ### 3. Perturbed Discrete-Time Contraction Lemmas (Lemmas 5 and 6) -/

section PerturbedContractions

open scoped Matrix.Norms.L2Operator

variable {ι_x ι_y : Type*} [Fintype ι_x] [DecidableEq ι_x] [Fintype ι_y] [DecidableEq ι_y]

/-- Step-size threshold `\alpha^*(R_U)` in Lemma 5 (`lemmas.tex:458`),
using `‖J_{yx}‖^2` in the `ℓ²` operator norm. -/
def fastAlphaStar (L J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (eps4 : ℝ) : ℝ :=
  1 / (4 * ‖L‖ *
    (lyapunovMatrixNorm L J_xx ^ 2 + eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2))

/-- Definitional expansion of `Papers.arxiv_2609_20409.fastAlphaStar`. -/
theorem fastAlphaStar_def (L J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (eps4 : ℝ) :
    fastAlphaStar L J_xx J_yx R_U U₀ eps4 =
      1 / (4 * ‖L‖ *
        (lyapunovMatrixNorm L J_xx ^ 2 +
          eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2)) := by rfl

/-- Step-size ratio threshold `\varepsilon_5^*` in Lemma 5 (`lemmas.tex:511`). -/
def fastEps5 (L J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (M_J alphaStar : ℝ) : ℝ :=
  1 / (2 * ‖L‖ * (R_U + ‖U₀‖) *
    (2 * alphaStar * condNumber L * ‖J_yx‖ * ‖J_xx‖ + 2 * Real.sqrt (condNumber L) * M_J))

/-- Definitional expansion of `Papers.arxiv_2609_20409.fastEps5`. -/
theorem fastEps5_def (L J_xx : Matrix ι_x ι_x ℝ) (J_yx : Matrix ι_y ι_x ℝ)
    (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (M_J alphaStar : ℝ) :
    fastEps5 L J_xx J_yx R_U U₀ M_J alphaStar =
      1 / (2 * ‖L‖ * (R_U + ‖U₀‖) *
        (2 * alphaStar * condNumber L * ‖J_yx‖ * ‖J_xx‖ + 2 * Real.sqrt (condNumber L) * M_J)) := by
  rfl

/-- Strict positivity of `fastAlphaStar` on a nonempty fast index type. -/
theorem fastAlphaStar_pos [Nonempty ι_x] {L J_xx : Matrix ι_x ι_x ℝ} (hL : L.PosDef)
    (hLyap : J_xxᵀ * L + L * J_xx = 1) (J_yx : Matrix ι_y ι_x ℝ)
    (R_U : ℝ) (U₀ : Matrix ι_x ι_y ℝ) (eps4 : ℝ) :
    0 < fastAlphaStar L J_xx J_yx R_U U₀ eps4 := by
  rw [fastAlphaStar_def]
  have hL_pos : 0 < ‖L‖ := l2_opNorm_pos_of_posDef hL
  have hJ_pos : 0 < lyapunovMatrixNorm L J_xx := lyapunovMatrixNorm_pos_of_lyapunov hL hLyap
  have h2 : 0 ≤ eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 := by
    have hc := condNumber_nonneg L
    positivity
  positivity

/-- **Lemma 5**: if `L.PosDef` solves
`J_{xx}ᵀ L + L J_{xx} = 1`, `‖J_{yx}‖ ≤ M_J`, `‖U‖ ≤ R_U + ‖U_0‖`, `0 < \alpha \le \alpha^*`,
and `0 \le \beta \le \min(\varepsilon_4^*, \varepsilon_5^*) \alpha`, then
`\|I - \alpha J_{xx} - \beta U J_{yx}\|_L \le \exp(-c \alpha)` with `c = (8 \|L\|)^{-1}`. -/
theorem lyapunov_fast_contraction {L J_xx : Matrix ι_x ι_x ℝ} (hL : L.PosDef)
    (hLyap : J_xxᵀ * L + L * J_xx = 1) {J_yx : Matrix ι_y ι_x ℝ} {M_J : ℝ} (hMJ : ‖J_yx‖ ≤ M_J)
    {R_U eps4 α β : ℝ} (hRU : 0 < R_U)
    {U₀ U : Matrix ι_x ι_y ℝ} (hU : ‖U‖ ≤ R_U + ‖U₀‖)
    (hα_pos : 0 < α) (hα_le : α ≤ fastAlphaStar L J_xx J_yx R_U U₀ eps4)
    (hβ_nonneg : 0 ≤ β) (hβ_eps4 : β ≤ eps4 * α)
    (hβ_eps5 : β ≤ fastEps5 L J_xx J_yx R_U U₀ M_J (fastAlphaStar L J_xx J_yx R_U U₀ eps4) * α) :
    lyapunovMatrixNorm L (1 - α • J_xx - β • (U * J_yx)) ≤ Real.exp (-(8 * ‖L‖)⁻¹ * α) := by
  by_cases hne : Nonempty ι_x
  · let : Nonempty ι_x := hne
    have hL_pos : 0 < ‖L‖ := l2_opNorm_pos_of_posDef hL
    have hJ_pos : 0 < lyapunovMatrixNorm L J_xx := lyapunovMatrixNorm_pos_of_lyapunov hL hLyap
    set alphaStar := fastAlphaStar L J_xx J_yx R_U U₀ eps4
    set eps5 := fastEps5 L J_xx J_yx R_U U₀ M_J alphaStar
    have hM_U_pos : 0 < R_U + ‖U₀‖ := add_pos_of_pos_of_nonneg hRU (norm_nonneg U₀)
    have hMJ_nonneg : 0 ≤ M_J := (norm_nonneg J_yx).trans hMJ
    have hK_nonneg : 0 ≤ condNumber L := condNumber_nonneg L
    let L_sqrt := Matrix.posSemidefRpow (1 / 2) L
    let L_inv_sqrt := Matrix.posSemidefRpow (-(1 / 2)) L
    have hsymm : L_sqrtᵀ * L_sqrt = L := by
      rw [(Matrix.isSymm_posSemidefRpow (1 / 2) L).eq, posSemidefRpow_half_mul_self hL]
    let D : Matrix ι_x ι_x ℝ := 1 - α • J_xx - β • (U * J_yx)
    let B : Matrix ι_x ι_x ℝ := L_sqrt * D * L_inv_sqrt
    have hB_eq : lyapunovMatrixNorm L D = ‖B‖ := lyapunovMatrixNorm_eq_norm_rpow hL D
    rw [hB_eq, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun z ↦ ?_
    let u : EuclideanSpace ℝ ι_x := L_inv_sqrt.toEuclideanLin z
    have hLu : L_sqrt.toEuclideanLin u = z := by
      dsimp only [u]
      rw [← Matrix.mul_toEuclideanLin_apply, posSemidefRpow_half_mul_neg_half hL,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hBz : Matrix.toEuclideanCLM (𝕜 := ℝ) B z = L_sqrt.toEuclideanLin (D.toEuclideanLin u) := by
      rw [Matrix.toEuclideanCLM_apply]
      dsimp only [B, u]
      rw [Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply]
    have hnorm_u_sq : ‖u‖ ^ 2 ≤ ‖L⁻¹‖ * ‖z‖ ^ 2 := by
      have h1 := norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm hL u
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hLu] at h1
      calc ‖u‖ ^ 2 ≤ (Real.sqrt ‖L⁻¹‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) h1 2
        _ = ‖L⁻¹‖ * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg L⁻¹)]
    have hnorm_z_sq : ‖z‖ ^ 2 ≤ ‖L‖ * ‖u‖ ^ 2 := by
      have h1 := weightedNorm_le_sqrt_l2_opNorm_mul hL u
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hLu] at h1
      calc ‖z‖ ^ 2 ≤ (Real.sqrt ‖L‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
        _ = ‖L‖ * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg L)]
    have hu_lower : ‖z‖ ^ 2 * ‖L‖⁻¹ ≤ ‖u‖ ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
      linarith
    let v₀ : EuclideanSpace ℝ ι_x := z
    let v₁ : EuclideanSpace ℝ ι_x := L_sqrt.toEuclideanLin (J_xx.toEuclideanLin u)
    let v₂ : EuclideanSpace ℝ ι_x := L_sqrt.toEuclideanLin ((U * J_yx).toEuclideanLin u)
    have hL_Du : L_sqrt.toEuclideanLin (D.toEuclideanLin u) = v₀ - α • v₁ - β • v₂ := by
      have hDu : D.toEuclideanLin u =
          u - α • (J_xx.toEuclideanLin u) - β • ((U * J_yx).toEuclideanLin u) := by
        dsimp only [D]
        rw [toEuclideanLin_sub, toEuclideanLin_sub, toEuclideanLin_smul, toEuclideanLin_smul,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hDu, map_sub, map_sub, map_smul, map_smul, hLu]
    have h_inner_v₀_v₁ : 2 * ⟪v₀, v₁⟫_ℝ = ‖u‖ ^ 2 := by
      have hv₀_eq : v₀ = L_sqrt.toEuclideanLin u := hLu.symm
      rw [hv₀_eq]
      exact inner_sqrt_lyapunov_self hL hLyap u
    have hexpand : ‖L_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 =
        ‖z‖ ^ 2 - α * ‖u‖ ^ 2 + α ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2 -
          2 * β * ⟪v₀, v₂⟫_ℝ + 2 * α * β * ⟪v₁, v₂⟫_ℝ := by
      rw [hL_Du, norm_sub_sq_real, norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, inner_sub_left, inner_smul_left, inner_smul_right,
        conj_trivial]
      have hsq1 : (|α| * ‖v₁‖) ^ 2 = α ^ 2 * ‖v₁‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have hsq2 : (|β| * ‖v₂‖) ^ 2 = β ^ 2 * ‖v₂‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have hlin_inner : 2 * (α * ⟪z, v₁⟫_ℝ) = α * ‖u‖ ^ 2 := by
        calc 2 * (α * ⟪z, v₁⟫_ℝ) = α * (2 * ⟪v₀, v₁⟫_ℝ) := by dsimp only [v₀]; ring
          _ = α * ‖u‖ ^ 2 := by rw [h_inner_v₀_v₁]
      dsimp only [v₀]
      rw [hsq1, hsq2, hlin_inner]
      ring
    have hv₁_bound : ‖v₁‖ ^ 2 ≤ lyapunovMatrixNorm L J_xx ^ 2 * ‖z‖ ^ 2 := by
      have h1 : ‖v₁‖ ≤ lyapunovMatrixNorm L J_xx * ‖z‖ := by
        dsimp only [v₁]
        rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm]
        refine (weightedNorm_toEuclideanLin_le_lyapunovMatrixNorm hL J_xx u).trans ?_
        rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hLu]
      calc ‖v₁‖ ^ 2 ≤ (lyapunovMatrixNorm L J_xx * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg v₁) h1 2
        _ = lyapunovMatrixNorm L J_xx ^ 2 * ‖z‖ ^ 2 := by ring
    have hv₂_bound : ‖v₂‖ ≤ Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * ‖J_yx‖ * ‖z‖ := by
      have hv₂_eq : v₂ = (L_sqrt * U * J_yx * L_inv_sqrt).toEuclideanLin z := by
        dsimp only [v₂, u]
        simp only [Matrix.mul_toEuclideanLin_apply]
      rw [hv₂_eq, ← Matrix.toEuclideanCLM_apply]
      refine ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (L_sqrt * U * J_yx * L_inv_sqrt)).le_opNorm z).trans ?_
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      calc ‖L_sqrt * U * J_yx * L_inv_sqrt‖
          ≤ ‖L_sqrt * U * J_yx‖ * ‖L_inv_sqrt‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖L_sqrt * U‖ * ‖J_yx‖) * ‖L_inv_sqrt‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖L_sqrt‖ * ‖U‖) * ‖J_yx‖) * ‖L_inv_sqrt‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ = (‖L_sqrt‖ * ‖L_inv_sqrt‖) * ‖U‖ * ‖J_yx‖ := by ring
        _ = Real.sqrt (condNumber L) * ‖U‖ * ‖J_yx‖ := by
            rw [l2_opNorm_posSemidefRpow_half hL, l2_opNorm_posSemidefRpow_neg_half hL,
              ← Real.sqrt_mul (norm_nonneg L), condNumber_def]
        _ ≤ Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * ‖J_yx‖ := by
            gcongr
    have hv₂_sq : ‖v₂‖ ^ 2 ≤ condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 * ‖z‖ ^ 2 := by
      calc ‖v₂‖ ^ 2
          ≤ (Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * ‖J_yx‖ * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg v₂) hv₂_bound 2
        _ = condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 * ‖z‖ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK_nonneg]
    have hcross1 : -2 * β * ⟪v₀, v₂⟫_ℝ ≤
        2 * β * Real.sqrt (condNumber L) * M_J * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by
      have hcs : |⟪v₀, v₂⟫_ℝ| ≤ Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * M_J * ‖z‖ ^ 2 := by
        calc |⟪v₀, v₂⟫_ℝ| ≤ ‖v₀‖ * ‖v₂‖ := abs_real_inner_le_norm v₀ v₂
          _ ≤ ‖z‖ * (Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * ‖J_yx‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left hv₂_bound (norm_nonneg z)
          _ ≤ ‖z‖ * (Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * M_J * ‖z‖) := by gcongr
          _ = Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * M_J * ‖z‖ ^ 2 := by ring
      have hneg : -⟪v₀, v₂⟫_ℝ ≤ |⟪v₀, v₂⟫_ℝ| := neg_le_abs _
      calc -2 * β * ⟪v₀, v₂⟫_ℝ = 2 * β * (-⟪v₀, v₂⟫_ℝ) := by ring
        _ ≤ 2 * β * (Real.sqrt (condNumber L) * (R_U + ‖U₀‖) * M_J * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hneg.trans hcs) (by positivity)
        _ = 2 * β * Real.sqrt (condNumber L) * M_J * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by ring
    have hcross2 : 2 * α * β * ⟪v₁, v₂⟫_ℝ ≤
        2 * α * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by
      have hv₁_euc : ‖v₁‖ ≤ Real.sqrt ‖L‖ * ‖J_xx‖ * ‖u‖ := by
        dsimp only [v₁]
        refine (weightedNorm_le_sqrt_l2_opNorm_mul hL (J_xx.toEuclideanLin u) |>.trans_eq'
          (Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm _)).trans ?_
        rw [← Matrix.toEuclideanCLM_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) J_xx).le_opNorm u |>.trans_eq
          (by rw [Matrix.l2_opNorm_toEuclideanCLM])
      have hv₂_euc : ‖v₂‖ ≤ Real.sqrt ‖L‖ * (R_U + ‖U₀‖) * ‖J_yx‖ * ‖u‖ := by
        dsimp only [v₂]
        refine (weightedNorm_le_sqrt_l2_opNorm_mul hL ((U * J_yx).toEuclideanLin u) |>.trans_eq'
          (Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm _)).trans ?_
        rw [← Matrix.toEuclideanCLM_apply, mul_assoc, mul_assoc (Real.sqrt ‖L‖)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (U * J_yx)).le_opNorm u).trans ?_
        rw [Matrix.l2_opNorm_toEuclideanCLM, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
        exact (Matrix.l2_opNorm_mul U J_yx).trans
          (mul_le_mul_of_nonneg_right hU (norm_nonneg J_yx))
      have hcs : ⟪v₁, v₂⟫_ℝ ≤ condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by
        calc ⟪v₁, v₂⟫_ℝ ≤ ‖v₁‖ * ‖v₂‖ := real_inner_le_norm v₁ v₂
          _ ≤ (Real.sqrt ‖L‖ * ‖J_xx‖ * ‖u‖) *
                (Real.sqrt ‖L‖ * (R_U + ‖U₀‖) * ‖J_yx‖ * ‖u‖) :=
              mul_le_mul hv₁_euc hv₂_euc (norm_nonneg v₂) (by positivity)
          _ = (Real.sqrt ‖L‖ * Real.sqrt ‖L‖) * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖u‖ ^ 2 := by
              ring
          _ = ‖L‖ * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖u‖ ^ 2 := by
              rw [Real.mul_self_sqrt (norm_nonneg L)]
          _ ≤ ‖L‖ * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * (‖L⁻¹‖ * ‖z‖ ^ 2) := by
              gcongr
          _ = condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by
              rw [condNumber_def]; ring
      calc 2 * α * β * ⟪v₁, v₂⟫_ℝ
          ≤ 2 * α * β * (condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 2 * α * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by ring
    have hquad_term :
        α ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2 ≤ α * (4 * ‖L‖)⁻¹ * ‖z‖ ^ 2 := by
      have hβ_sq : β ^ 2 ≤ (eps4 * α) ^ 2 := pow_le_pow_left₀ hβ_nonneg hβ_eps4 2
      have hdenom_pos : 0 < 4 * ‖L‖ *
          (lyapunovMatrixNorm L J_xx ^ 2 +
            eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2) := by
        have h2 : 0 ≤ eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 := by positivity
        positivity
      have hα_prod : α * (lyapunovMatrixNorm L J_xx ^ 2 +
          eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2) ≤ (4 * ‖L‖)⁻¹ := by
        have hle : α ≤ fastAlphaStar L J_xx J_yx R_U U₀ eps4 := hα_le
        rw [fastAlphaStar_def, one_div] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hdenom_pos.le
        rw [inv_mul_cancel₀ hdenom_pos.ne'] at hmul
        calc α * (lyapunovMatrixNorm L J_xx ^ 2 +
              eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2)
            = (α * (4 * ‖L‖ * (lyapunovMatrixNorm L J_xx ^ 2 +
                eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2))) * (4 * ‖L‖)⁻¹ := by
              field_simp [hL_pos.ne']
          _ ≤ 1 * (4 * ‖L‖)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (4 * ‖L‖)⁻¹ := one_mul _
      calc α ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2
          ≤ α ^ 2 * (lyapunovMatrixNorm L J_xx ^ 2 * ‖z‖ ^ 2) +
              (eps4 * α) ^ 2 * (condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2 * ‖z‖ ^ 2) := by
            gcongr
        _ = α * (α * (lyapunovMatrixNorm L J_xx ^ 2 +
              eps4 ^ 2 * condNumber L * (R_U + ‖U₀‖) ^ 2 * ‖J_yx‖ ^ 2)) * ‖z‖ ^ 2 := by ring
        _ ≤ α * (4 * ‖L‖)⁻¹ * ‖z‖ ^ 2 := by gcongr
    have hcross_sum :
        -2 * β * ⟪v₀, v₂⟫_ℝ + 2 * α * β * ⟪v₁, v₂⟫_ℝ ≤ α * (2 * ‖L‖)⁻¹ * ‖z‖ ^ 2 := by
      let S := 2 * alphaStar * condNumber L * ‖J_yx‖ * ‖J_xx‖ + 2 * Real.sqrt (condNumber L) * M_J
      have hS_nonneg : 0 ≤ S := by
        have h_as : 0 ≤ alphaStar := (fastAlphaStar_pos hL hLyap J_yx R_U U₀ eps4).le
        positivity
      have hα_bound : 2 * α * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) ≤
          2 * alphaStar * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) := by
        gcongr
      have hβS : β * (R_U + ‖U₀‖) * S ≤ α * (2 * ‖L‖)⁻¹ := by
        by_cases hS0 : S = 0
        · rw [hS0, mul_zero]; positivity
        · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
          have hden_pos : 0 < 2 * ‖L‖ * (R_U + ‖U₀‖) * S := by positivity
          have hle := hβ_eps5
          change β ≤ (1 / (2 * ‖L‖ * (R_U + ‖U₀‖) * S)) * α at hle
          rw [one_div] at hle
          have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
          have hcancel :
              (2 * ‖L‖ * (R_U + ‖U₀‖) * S) * ((2 * ‖L‖ * (R_U + ‖U₀‖) * S)⁻¹ * α) = α := by
            rw [← mul_assoc, mul_inv_cancel₀ hden_pos.ne', one_mul]
          rw [hcancel] at hmul
          calc β * (R_U + ‖U₀‖) * S
              = ((2 * ‖L‖ * (R_U + ‖U₀‖) * S) * β) * (2 * ‖L‖)⁻¹ := by
                field_simp [hL_pos.ne']
            _ ≤ α * (2 * ‖L‖)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
      calc -2 * β * ⟪v₀, v₂⟫_ℝ + 2 * α * β * ⟪v₁, v₂⟫_ℝ
          ≤ 2 * β * Real.sqrt (condNumber L) * M_J * (R_U + ‖U₀‖) * ‖z‖ ^ 2 +
              2 * α * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 :=
            add_le_add hcross1 hcross2
        _ ≤ 2 * β * Real.sqrt (condNumber L) * M_J * (R_U + ‖U₀‖) * ‖z‖ ^ 2 +
              2 * alphaStar * β * condNumber L * ‖J_yx‖ * ‖J_xx‖ * (R_U + ‖U₀‖) * ‖z‖ ^ 2 := by
            gcongr
        _ = (β * (R_U + ‖U₀‖) * S) * ‖z‖ ^ 2 := by dsimp only [S]; ring
        _ ≤ (α * (2 * ‖L‖)⁻¹) * ‖z‖ ^ 2 := by gcongr
        _ = α * (2 * ‖L‖)⁻¹ * ‖z‖ ^ 2 := by ring
    have htotal_sq :
        ‖L_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 ≤
          (1 - α * (4 * ‖L‖)⁻¹) * ‖z‖ ^ 2 := by
      have hα_neg : -α * ‖u‖ ^ 2 ≤ -α * ‖L‖⁻¹ * ‖z‖ ^ 2 := by
        calc -α * ‖u‖ ^ 2 = -(α * ‖u‖ ^ 2) := by ring
          _ ≤ -(α * (‖z‖ ^ 2 * ‖L‖⁻¹)) := neg_le_neg (mul_le_mul_of_nonneg_left hu_lower hα_pos.le)
          _ = -α * ‖L‖⁻¹ * ‖z‖ ^ 2 := by ring
      have hcoeff : 1 * ‖z‖ ^ 2 + (-α * ‖L‖⁻¹ * ‖z‖ ^ 2) + α * (4 * ‖L‖)⁻¹ * ‖z‖ ^ 2 +
          α * (2 * ‖L‖)⁻¹ * ‖z‖ ^ 2 = (1 - α * (4 * ‖L‖)⁻¹) * ‖z‖ ^ 2 := by
        field_simp [hL_pos.ne']; ring
      linarith [hexpand, hα_neg, hquad_term, hcross_sum, hcoeff]
    have hexp_bound : 1 - α * (4 * ‖L‖)⁻¹ ≤ Real.exp (-(8 * ‖L‖)⁻¹ * α) ^ 2 := by
      have h1 : 1 - α * (4 * ‖L‖)⁻¹ ≤ Real.exp (-α * (4 * ‖L‖)⁻¹) := by
        have hlin : 1 - α * (4 * ‖L‖)⁻¹ = -α * (4 * ‖L‖)⁻¹ + 1 := by ring
        rw [hlin]
        exact Real.add_one_le_exp (-α * (4 * ‖L‖)⁻¹)
      have h2 : Real.exp (-(8 * ‖L‖)⁻¹ * α) ^ 2 = Real.exp (-α * (4 * ‖L‖)⁻¹) := by
        rw [sq, ← Real.exp_add]
        congr 1
        field_simp [hL_pos.ne']; ring
      rw [h2]
      exact h1
    rw [hBz]
    have hfinal_sq : ‖L_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 ≤
        (Real.exp (-(8 * ‖L‖)⁻¹ * α) * ‖z‖) ^ 2 := by
      rw [mul_pow]
      exact htotal_sq.trans (mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg ‖z‖))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfinal_sq
  · have : IsEmpty ι_x := not_nonempty_iff.mp hne
    rw [lyapunovMatrixNorm_eq_norm_rpow hL, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun z ↦ ?_
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]

/-- Step-size threshold `\beta^*(R_U)` in Lemma 6 (`lemmas.tex:531`). -/
def slowBetaStar (G Delta : Matrix ι_y ι_y ℝ) (M_J R_U : ℝ) : ℝ :=
  1 / (4 * ‖G‖ *
    (2 * condNumber G * ‖Delta‖ * M_J * R_U + lyapunovMatrixNorm G Delta ^ 2 +
      condNumber G * M_J ^ 2 * R_U ^ 2))

/-- Definitional expansion of `Papers.arxiv_2609_20409.slowBetaStar`. -/
theorem slowBetaStar_def (G Delta : Matrix ι_y ι_y ℝ) (M_J R_U : ℝ) :
    slowBetaStar G Delta M_J R_U =
      1 / (4 * ‖G‖ *
        (2 * condNumber G * ‖Delta‖ * M_J * R_U + lyapunovMatrixNorm G Delta ^ 2 +
          condNumber G * M_J ^ 2 * R_U ^ 2)) := by rfl

/-- Strict positivity of `slowBetaStar` on a nonempty slow index type. -/
theorem slowBetaStar_pos [Nonempty ι_y] {G Delta : Matrix ι_y ι_y ℝ} (hG : G.PosDef)
    (hLyap : Deltaᵀ * G + G * Delta = 1) {M_J R_U : ℝ} (hMJ : 0 ≤ M_J) (hRU : 0 < R_U) :
    0 < slowBetaStar G Delta M_J R_U := by
  rw [slowBetaStar_def]
  have hG_pos : 0 < ‖G‖ := l2_opNorm_pos_of_posDef hG
  have hD_pos : 0 < lyapunovMatrixNorm G Delta := lyapunovMatrixNorm_pos_of_lyapunov hG hLyap
  have hK_nonneg : 0 ≤ condNumber G := condNumber_nonneg G
  have h1 : 0 ≤ 2 * condNumber G * ‖Delta‖ * M_J * R_U := by positivity
  have h3 : 0 ≤ condNumber G * M_J ^ 2 * R_U ^ 2 := by positivity
  positivity

/-- **Lemma 6**: if `G.PosDef` solves
`\Deltaᵀ G + G \Delta = 1`, `‖J_{yx}‖ ≤ M_J`, `0 < R_U` satisfies
`4 ‖G‖ \sqrt{\kappa(G)} M_J R_U ≤ 1`, `‖U - U_0‖ ≤ R_U`, and `0 < \beta \le \beta^*(R_U)`, then
`\|I - \beta (\Delta - J_{yx}(U - U_0))\|_G \le \exp(-d \beta)` with `d = (8 \|G\|)^{-1}`. -/
theorem lyapunov_slow_contraction {G Delta : Matrix ι_y ι_y ℝ} (hG : G.PosDef)
    (hLyap : Deltaᵀ * G + G * Delta = 1) {J_yx : Matrix ι_y ι_x ℝ} {M_J : ℝ} (hMJ : ‖J_yx‖ ≤ M_J)
    {R_U β : ℝ} (hRU_pos : 0 < R_U)
    (hRU_cal : 4 * ‖G‖ * Real.sqrt (condNumber G) * M_J * R_U ≤ 1)
    {U U₀ : Matrix ι_x ι_y ℝ} (hU : ‖U - U₀‖ ≤ R_U)
    (hβ_pos : 0 < β) (hβ_le : β ≤ slowBetaStar G Delta M_J R_U) :
    lyapunovMatrixNorm G (1 - β • (Delta - J_yx * (U - U₀))) ≤ Real.exp (-(8 * ‖G‖)⁻¹ * β) := by
  by_cases hne : Nonempty ι_y
  · let : Nonempty ι_y := hne
    have hG_pos : 0 < ‖G‖ := l2_opNorm_pos_of_posDef hG
    have hMJ_nonneg : 0 ≤ M_J := (norm_nonneg J_yx).trans hMJ
    have hD_pos : 0 < lyapunovMatrixNorm G Delta := lyapunovMatrixNorm_pos_of_lyapunov hG hLyap
    have hK_nonneg : 0 ≤ condNumber G := condNumber_nonneg G
    let G_sqrt := Matrix.posSemidefRpow (1 / 2) G
    let G_inv_sqrt := Matrix.posSemidefRpow (-(1 / 2)) G
    have hsymm : G_sqrtᵀ * G_sqrt = G := by
      rw [(Matrix.isSymm_posSemidefRpow (1 / 2) G).eq, posSemidefRpow_half_mul_self hG]
    let P : Matrix ι_y ι_y ℝ := J_yx * (U - U₀)
    have hP_norm : ‖P‖ ≤ M_J * R_U :=
      (Matrix.l2_opNorm_mul J_yx (U - U₀)).trans (mul_le_mul hMJ hU (norm_nonneg _) hMJ_nonneg)
    let D : Matrix ι_y ι_y ℝ := 1 - β • Delta + β • P
    have hD_eq : 1 - β • (Delta - J_yx * (U - U₀)) = D := by
      dsimp only [D, P]; rw [smul_sub, sub_sub_eq_add_sub]; abel
    rw [hD_eq, lyapunovMatrixNorm_eq_norm_rpow hG, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun z ↦ ?_
    let u : EuclideanSpace ℝ ι_y := G_inv_sqrt.toEuclideanLin z
    have hGu : G_sqrt.toEuclideanLin u = z := by
      dsimp only [u]
      rw [← Matrix.mul_toEuclideanLin_apply, posSemidefRpow_half_mul_neg_half hG,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    have hBz : Matrix.toEuclideanCLM (𝕜 := ℝ) (G_sqrt * D * G_inv_sqrt) z =
        G_sqrt.toEuclideanLin (D.toEuclideanLin u) := by
      rw [Matrix.toEuclideanCLM_apply]
      dsimp only [u]
      rw [Matrix.mul_toEuclideanLin_apply, Matrix.mul_toEuclideanLin_apply]
    have hnorm_u_sq : ‖u‖ ^ 2 ≤ ‖G⁻¹‖ * ‖z‖ ^ 2 := by
      have h1 := norm_le_sqrt_l2_opNorm_inv_mul_weightedNorm hG u
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hGu] at h1
      calc ‖u‖ ^ 2 ≤ (Real.sqrt ‖G⁻¹‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) h1 2
        _ = ‖G⁻¹‖ * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg G⁻¹)]
    have hnorm_z_sq : ‖z‖ ^ 2 ≤ ‖G‖ * ‖u‖ ^ 2 := by
      have h1 := weightedNorm_le_sqrt_l2_opNorm_mul hG u
      rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hGu] at h1
      calc ‖z‖ ^ 2 ≤ (Real.sqrt ‖G‖ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
        _ = ‖G‖ * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (norm_nonneg G)]
    have hu_lower : ‖z‖ ^ 2 * ‖G‖⁻¹ ≤ ‖u‖ ^ 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hG_pos]
      linarith
    let v₀ : EuclideanSpace ℝ ι_y := z
    let v₁ : EuclideanSpace ℝ ι_y := G_sqrt.toEuclideanLin (Delta.toEuclideanLin u)
    let v₂ : EuclideanSpace ℝ ι_y := G_sqrt.toEuclideanLin (P.toEuclideanLin u)
    have hG_Du : G_sqrt.toEuclideanLin (D.toEuclideanLin u) = v₀ - β • v₁ + β • v₂ := by
      have hDu : D.toEuclideanLin u =
          u - β • (Delta.toEuclideanLin u) + β • (P.toEuclideanLin u) := by
        dsimp only [D]
        rw [toEuclideanLin_add, toEuclideanLin_sub, toEuclideanLin_smul, toEuclideanLin_smul,
          Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      rw [hDu, map_add, map_sub, map_smul, map_smul, hGu]
    have h_inner_v₀_v₁ : 2 * ⟪v₀, v₁⟫_ℝ = ‖u‖ ^ 2 := by
      have hv₀_eq : v₀ = G_sqrt.toEuclideanLin u := hGu.symm
      rw [hv₀_eq]
      exact inner_sqrt_lyapunov_self hG hLyap u
    have hexpand : ‖G_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 =
        ‖z‖ ^ 2 - β * ‖u‖ ^ 2 + β ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2 +
          2 * β * ⟪v₀, v₂⟫_ℝ - 2 * β ^ 2 * ⟪v₁, v₂⟫_ℝ := by
      rw [hG_Du, norm_add_sq_real, norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, inner_sub_left, inner_smul_left, inner_smul_right,
        conj_trivial]
      have hsq1 : (|β| * ‖v₁‖) ^ 2 = β ^ 2 * ‖v₁‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have hsq2 : (|β| * ‖v₂‖) ^ 2 = β ^ 2 * ‖v₂‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have hlin_inner : 2 * (β * ⟪z, v₁⟫_ℝ) = β * ‖u‖ ^ 2 := by
        calc 2 * (β * ⟪z, v₁⟫_ℝ) = β * (2 * ⟪v₀, v₁⟫_ℝ) := by dsimp only [v₀]; ring
          _ = β * ‖u‖ ^ 2 := by rw [h_inner_v₀_v₁]
      dsimp only [v₀]
      rw [hsq1, hsq2, hlin_inner]
      ring
    have hv₁_bound : ‖v₁‖ ^ 2 ≤ lyapunovMatrixNorm G Delta ^ 2 * ‖z‖ ^ 2 := by
      have h1 : ‖v₁‖ ≤ lyapunovMatrixNorm G Delta * ‖z‖ := by
        dsimp only [v₁]
        rw [← Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm]
        refine (weightedNorm_toEuclideanLin_le_lyapunovMatrixNorm hG Delta u).trans ?_
        rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm, hGu]
      calc ‖v₁‖ ^ 2 ≤ (lyapunovMatrixNorm G Delta * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg v₁) h1 2
        _ = lyapunovMatrixNorm G Delta ^ 2 * ‖z‖ ^ 2 := by ring
    have hv₂_bound : ‖v₂‖ ≤ Real.sqrt (condNumber G) * M_J * R_U * ‖z‖ := by
      have hv₂_eq : v₂ = (G_sqrt * P * G_inv_sqrt).toEuclideanLin z := by
        dsimp only [v₂, u]
        simp only [Matrix.mul_toEuclideanLin_apply]
      rw [hv₂_eq, ← Matrix.toEuclideanCLM_apply]
      refine ((Matrix.toEuclideanCLM (𝕜 := ℝ) (G_sqrt * P * G_inv_sqrt)).le_opNorm z).trans ?_
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)
      calc ‖G_sqrt * P * G_inv_sqrt‖
          ≤ ‖G_sqrt * P‖ * ‖G_inv_sqrt‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖G_sqrt‖ * ‖P‖) * ‖G_inv_sqrt‖ :=
            mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
        _ = (‖G_sqrt‖ * ‖G_inv_sqrt‖) * ‖P‖ := by ring
        _ = Real.sqrt (condNumber G) * ‖P‖ := by
            rw [l2_opNorm_posSemidefRpow_half hG, l2_opNorm_posSemidefRpow_neg_half hG,
              ← Real.sqrt_mul (norm_nonneg G), condNumber_def]
        _ ≤ Real.sqrt (condNumber G) * (M_J * R_U) :=
            mul_le_mul_of_nonneg_left hP_norm (Real.sqrt_nonneg _)
        _ = Real.sqrt (condNumber G) * M_J * R_U := by ring
    have hv₂_sq : ‖v₂‖ ^ 2 ≤ condNumber G * M_J ^ 2 * R_U ^ 2 * ‖z‖ ^ 2 := by
      calc ‖v₂‖ ^ 2 ≤ (Real.sqrt (condNumber G) * M_J * R_U * ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg v₂) hv₂_bound 2
        _ = condNumber G * M_J ^ 2 * R_U ^ 2 * ‖z‖ ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hK_nonneg]
    have hcross1 : 2 * β * ⟪v₀, v₂⟫_ℝ ≤ β * (2 * ‖G‖)⁻¹ * ‖z‖ ^ 2 := by
      have hcal : 2 * Real.sqrt (condNumber G) * M_J * R_U ≤ (2 * ‖G‖)⁻¹ := by
        calc 2 * Real.sqrt (condNumber G) * M_J * R_U
            = (4 * ‖G‖ * Real.sqrt (condNumber G) * M_J * R_U) * (2 * ‖G‖)⁻¹ := by
              field_simp [hG_pos.ne']; ring
          _ ≤ 1 * (2 * ‖G‖)⁻¹ := mul_le_mul_of_nonneg_right hRU_cal (by positivity)
          _ = (2 * ‖G‖)⁻¹ := one_mul _
      calc 2 * β * ⟪v₀, v₂⟫_ℝ ≤ 2 * β * (‖v₀‖ * ‖v₂‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm v₀ v₂) (by positivity)
        _ ≤ 2 * β * (‖z‖ * (Real.sqrt (condNumber G) * M_J * R_U * ‖z‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv₂_bound (norm_nonneg z))
              (by positivity)
        _ = β * (2 * Real.sqrt (condNumber G) * M_J * R_U) * ‖z‖ ^ 2 := by ring
        _ ≤ β * (2 * ‖G‖)⁻¹ * ‖z‖ ^ 2 := by gcongr
    have hcross2 : -2 * β ^ 2 * ⟪v₁, v₂⟫_ℝ ≤
        2 * β ^ 2 * condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 := by
      have hv₁_euc : ‖v₁‖ ≤ Real.sqrt ‖G‖ * ‖Delta‖ * ‖u‖ := by
        dsimp only [v₁]
        refine (weightedNorm_le_sqrt_l2_opNorm_mul hG (Delta.toEuclideanLin u) |>.trans_eq'
          (Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm _)).trans ?_
        rw [← Matrix.toEuclideanCLM_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) Delta).le_opNorm u |>.trans_eq
          (by rw [Matrix.l2_opNorm_toEuclideanCLM])
      have hv₂_euc : ‖v₂‖ ≤ Real.sqrt ‖G‖ * (M_J * R_U) * ‖u‖ := by
        dsimp only [v₂]
        refine (weightedNorm_le_sqrt_l2_opNorm_mul hG (P.toEuclideanLin u) |>.trans_eq'
          (Matrix.weightedNorm_eq_norm_toEuclideanLin hsymm _)).trans ?_
        rw [← Matrix.toEuclideanCLM_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) P).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right
            (by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact hP_norm) (norm_nonneg u))
      have hcs : |⟪v₁, v₂⟫_ℝ| ≤ condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 := by
        calc |⟪v₁, v₂⟫_ℝ| ≤ ‖v₁‖ * ‖v₂‖ := abs_real_inner_le_norm v₁ v₂
          _ ≤ (Real.sqrt ‖G‖ * ‖Delta‖ * ‖u‖) * (Real.sqrt ‖G‖ * (M_J * R_U) * ‖u‖) :=
              mul_le_mul hv₁_euc hv₂_euc (norm_nonneg v₂) (by positivity)
          _ = (Real.sqrt ‖G‖ * Real.sqrt ‖G‖) * ‖Delta‖ * M_J * R_U * ‖u‖ ^ 2 := by ring
          _ = ‖G‖ * ‖Delta‖ * M_J * R_U * ‖u‖ ^ 2 := by rw [Real.mul_self_sqrt (norm_nonneg G)]
          _ ≤ ‖G‖ * ‖Delta‖ * M_J * R_U * (‖G⁻¹‖ * ‖z‖ ^ 2) := by gcongr
          _ = condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 := by rw [condNumber_def]; ring
      calc -2 * β ^ 2 * ⟪v₁, v₂⟫_ℝ = 2 * β ^ 2 * (-⟪v₁, v₂⟫_ℝ) := by ring
        _ ≤ 2 * β ^ 2 * (condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hcs) (by positivity)
        _ = 2 * β ^ 2 * condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 := by ring
    have hquad_term :
        β ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2 +
          2 * β ^ 2 * condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 ≤
          β * (4 * ‖G‖)⁻¹ * ‖z‖ ^ 2 := by
      let B_den := 2 * condNumber G * ‖Delta‖ * M_J * R_U + lyapunovMatrixNorm G Delta ^ 2 +
        condNumber G * M_J ^ 2 * R_U ^ 2
      have hB_pos : 0 < B_den := by
        have h1 : 0 ≤ 2 * condNumber G * ‖Delta‖ * M_J * R_U := by positivity
        have h3 : 0 ≤ condNumber G * M_J ^ 2 * R_U ^ 2 := by positivity
        dsimp only [B_den]; positivity
      have hden_pos : 0 < 4 * ‖G‖ * B_den := by positivity
      have hβ_prod : β * B_den ≤ (4 * ‖G‖)⁻¹ := by
        have hle := hβ_le
        rw [slowBetaStar_def, one_div] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hden_pos.le
        rw [inv_mul_cancel₀ hden_pos.ne'] at hmul
        calc β * B_den = (β * (4 * ‖G‖ * B_den)) * (4 * ‖G‖)⁻¹ := by
              field_simp [hG_pos.ne']
          _ ≤ 1 * (4 * ‖G‖)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = (4 * ‖G‖)⁻¹ := one_mul _
      calc β ^ 2 * ‖v₁‖ ^ 2 + β ^ 2 * ‖v₂‖ ^ 2 +
            2 * β ^ 2 * condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2
          ≤ β ^ 2 * (lyapunovMatrixNorm G Delta ^ 2 * ‖z‖ ^ 2) +
              β ^ 2 * (condNumber G * M_J ^ 2 * R_U ^ 2 * ‖z‖ ^ 2) +
              2 * β ^ 2 * condNumber G * ‖Delta‖ * M_J * R_U * ‖z‖ ^ 2 := by gcongr
        _ = β * (β * B_den) * ‖z‖ ^ 2 := by dsimp only [B_den]; ring
        _ ≤ β * (4 * ‖G‖)⁻¹ * ‖z‖ ^ 2 := by gcongr
    have htotal_sq :
        ‖G_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 ≤
          (1 - β * (4 * ‖G‖)⁻¹) * ‖z‖ ^ 2 := by
      have hβ_neg : -β * ‖u‖ ^ 2 ≤ -β * ‖G‖⁻¹ * ‖z‖ ^ 2 := by
        calc -β * ‖u‖ ^ 2 = -(β * ‖u‖ ^ 2) := by ring
          _ ≤ -(β * (‖z‖ ^ 2 * ‖G‖⁻¹)) := neg_le_neg (mul_le_mul_of_nonneg_left hu_lower hβ_pos.le)
          _ = -β * ‖G‖⁻¹ * ‖z‖ ^ 2 := by ring
      have hcoeff : 1 * ‖z‖ ^ 2 + (-β * ‖G‖⁻¹ * ‖z‖ ^ 2) + β * (4 * ‖G‖)⁻¹ * ‖z‖ ^ 2 +
          β * (2 * ‖G‖)⁻¹ * ‖z‖ ^ 2 = (1 - β * (4 * ‖G‖)⁻¹) * ‖z‖ ^ 2 := by
        field_simp [hG_pos.ne']; ring
      linarith [hexpand, hβ_neg, hcross1, hcross2, hquad_term, hcoeff]
    have hexp_bound : 1 - β * (4 * ‖G‖)⁻¹ ≤ Real.exp (-(8 * ‖G‖)⁻¹ * β) ^ 2 := by
      have h1 : 1 - β * (4 * ‖G‖)⁻¹ ≤ Real.exp (-β * (4 * ‖G‖)⁻¹) := by
        have hlin : 1 - β * (4 * ‖G‖)⁻¹ = -β * (4 * ‖G‖)⁻¹ + 1 := by ring
        rw [hlin]
        exact Real.add_one_le_exp (-β * (4 * ‖G‖)⁻¹)
      have h2 : Real.exp (-(8 * ‖G‖)⁻¹ * β) ^ 2 = Real.exp (-β * (4 * ‖G‖)⁻¹) := by
        rw [sq, ← Real.exp_add]
        congr 1
        field_simp [hG_pos.ne']; ring
      rw [h2]
      exact h1
    rw [hBz]
    have hfinal_sq : ‖G_sqrt.toEuclideanLin (D.toEuclideanLin u)‖ ^ 2 ≤
        (Real.exp (-(8 * ‖G‖)⁻¹ * β) * ‖z‖) ^ 2 := by
      rw [mul_pow]
      exact htotal_sq.trans (mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg ‖z‖))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hfinal_sq
  · have : IsEmpty ι_y := not_nonempty_iff.mp hne
    rw [lyapunovMatrixNorm_eq_norm_rpow hG, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun z ↦ ?_
    have hz : z = 0 := Subsingleton.elim z 0
    simp [hz]

end PerturbedContractions

/-! ### 4. Neumann Invertibility and Resolvent Norm Bounds -/

section NeumannBounds

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `‖M‖ < 1` in the `ℓ²` operator norm, then `1 - M` is a unit in `Matrix ι ι ℝ`. -/
theorem isUnit_one_sub_of_l2_opNorm_lt_one {M : Matrix ι ι ℝ} (hM : ‖M‖ < 1) :
    IsUnit (1 - M) := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let u : (Matrix ι ι ℝ)ˣ := Units.oneSub M hM
  have hu : (u : Matrix ι ι ℝ) = 1 - M := Units.val_oneSub M hM
  rw [← hu]
  exact u.isUnit

/-- If `‖M‖ < 1` in the `ℓ²` operator norm, then `‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹`. -/
theorem l2_opNorm_one_sub_inv_le {M : Matrix ι ι ℝ} (hM : ‖M‖ < 1) :
    ‖(1 - M)⁻¹‖ ≤ (1 - ‖M‖)⁻¹ := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  have h1 : 0 < 1 - ‖M‖ := sub_pos.mpr hM
  have hunit : IsUnit (1 - M) := isUnit_one_sub_of_l2_opNorm_lt_one hM
  have hinv : (1 - M) * (1 - M)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - M) ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hnorm_one : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hsub : (1 - M)⁻¹ - M * (1 - M)⁻¹ = 1 := by
    calc (1 - M)⁻¹ - M * (1 - M)⁻¹
        = (1 - M) * (1 - M)⁻¹ := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = 1 := hinv
  have hinv_eq : (1 - M)⁻¹ = 1 + M * (1 - M)⁻¹ := by
    calc (1 - M)⁻¹
        = ((1 - M)⁻¹ - M * (1 - M)⁻¹) + M * (1 - M)⁻¹ := (sub_add_cancel _ _).symm
      _ = 1 + M * (1 - M)⁻¹ := by rw [hsub]
  have htri : ‖(1 - M)⁻¹‖ ≤ 1 + ‖M‖ * ‖(1 - M)⁻¹‖ := by
    calc ‖(1 - M)⁻¹‖
        = ‖1 + M * (1 - M)⁻¹‖ := by conv_lhs => rw [hinv_eq]
      _ ≤ ‖(1 : Matrix ι ι ℝ)‖ + ‖M * (1 - M)⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖M‖ * ‖(1 - M)⁻¹‖ := add_le_add hnorm_one (Matrix.l2_opNorm_mul M _)
  have hmul : (1 - ‖M‖) * ‖(1 - M)⁻¹‖ ≤ 1 := by
    calc (1 - ‖M‖) * ‖(1 - M)⁻¹‖ = ‖(1 - M)⁻¹‖ - ‖M‖ * ‖(1 - M)⁻¹‖ := by ring
      _ ≤ 1 := sub_le_iff_le_add.mpr htri
  exact (le_div_iff₀' h1).mpr hmul |>.trans_eq (one_div _)

end NeumannBounds

end Papers.arxiv_2609_20409
