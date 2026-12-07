module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Juan R. Torregrosa,
   "Improving the efficiency of a Hyperpower method for approximating inverse matrices",
   arXiv:2609.04433 (v1), https://arxiv.org/abs/2609.04433v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04433.MainConvergence
import Mathlib.Tactic.FinCases

/-!
# Error Recurrence, Order of Convergence, and `2 × 2` Counterexample

This module formalizes the error recurrence `e_k = A⁻¹ - X_k` from the second half of the proof
of Theorem 2.1 (`ex_article.tex:108-175`) in Cordero and Torregrosa, *Improving the efficiency of a
Hyperpower method for approximating inverse matrices* (`arXiv:2609.04433v1`), establishes
unconditional fourth-order convergence for all matrix sizes `n` and sixth-order convergence in the
balanced scalar-residual regime (including `1 × 1` real-residual matrices), and constructs explicit
`2 × 2` counterexamples showing that (1) sixth-order error decay `N(e_{k+1}) ≤ C N(e_k)⁶` does not
hold unconditionally for `n ≥ 2`, and (2) the literal `σ < 1` residual threshold does not guarantee
convergence to `A⁻¹`.

## Main declarations

- `Papers.arxiv_2609_04433.ctmError_ctmStep_eq`: exact error recurrence
  `e_{k+1} = -ν_k e_k (A e_k) + (1 + ν_k) e_k (A e_k)³`.
- `Papers.arxiv_2609_04433.norm_ctmError_ctmStep_le_fourth_order` and
  `Papers.arxiv_2609_04433.norm_ctmError_ctmSeq_succ_le_fourth_order`: unconditional
  fourth-order error decay `N(e_{k+1}) ≤ (2 N(A)³ + N(A)³ σ²) N(e_k)⁴` for all `n`.
- `Papers.arxiv_2609_04433.norm_ctmError_ctmStep_le_sixth_order_of_balanced` and
  `Papers.arxiv_2609_04433.norm_ctmError_ctmStep_le_sixth_order_of_real_scalar`: exact
  sixth-order bound `N(e_{k+1}) ≤ N(A)⁵ N(e_k)⁶` when `ν_k I = R_k²` (and for scalar real
  residuals / `1 × 1` real-residual matrices).
- `Papers.arxiv_2609_04433.exists_fin_two_fourth_order_lower_bound`: explicit `2 × 2` family
  `X₀ = diag(1 - ε, 1 - ε / 2)` for `A = I₂` with `N(I₂ - A X₀) = ε < (1 / 3)^(1 / 3)` satisfying
  `N(e₁) > (1 / 8) N(e₀)⁴ > (1 + N(A)⁵) N(e₀)⁶`.
- `Papers.arxiv_2609_04433.exists_fin_two_diverges_of_norm_lt_one`: explicit `2 × 2` example
  with `N(I₂ - A X₀) = 4 / 5 < 1` whose CTM iterates fail to converge to `A⁻¹`.

## Source correspondence

- Proof of Theorem 2.1 (`ex_article.tex:154-175`, error recurrence): `mul_ctmError_eq_ctmResidual`,
  `ctmError_eq_inv_mul_ctmResidual`, `ctmError_ctmStep_eq`,
  `norm_ctmError_ctmStep_le_fourth_order`, `norm_ctmError_ctmSeq_succ_le_fourth_order`,
  `norm_ctmError_ctmStep_le_sixth_order_of_balanced`,
  `norm_ctmError_ctmStep_le_sixth_order_of_real_scalar`.

## Formalization Notes

In `ex_article.tex:154-175` (Theorem 2.1), the proof estimates
`‖ν_k A e_k - (A e_k)³‖ = ‖(ν_k I - R_k²) R_k‖` as `o(‖e_k‖³)` to conclude `‖e_{k+1}‖ ≤ C ‖e_k‖⁶`.
While `ν_k ≤ N(R_k)²`, the scalar multiple `ν_k I` does not cancel `R_k²` when `n ≥ 2` and `R_k²`
is not a scalar matrix of norm `N(R_k)²`; `exists_fin_two_fourth_order_lower_bound` proves that
`N(e₁) = Θ(N(e₀)⁴)` on `X₀ = diag(1 - ε, 1 - ε / 2)`. Likewise,
`exists_fin_two_diverges_of_norm_lt_one` shows that the literal `σ < 1` threshold in Theorem 2.1
(`ex_article.tex:109`) is insufficient for convergence without `3 σ³ < 1`. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_04433

section ErrorIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma matrix_inv_unit_eq {A : Matrix n n ℂ} (hu : IsUnit A) :
    (↑hu.unit : Matrix n n ℂ)⁻¹ = ↑hu.unit⁻¹ := by
  have hinv_left : (↑hu.unit⁻¹ : Matrix n n ℂ) * A = 1 := by
    calc (↑hu.unit⁻¹ : Matrix n n ℂ) * A
        = (↑hu.unit⁻¹ : Matrix n n ℂ) * (hu.unit : Matrix n n ℂ) := by rw [hu.unit_spec]
      _ = 1 := Units.inv_mul hu.unit
  rw [hu.unit_spec]
  exact Matrix.inv_eq_left_inv hinv_left

/-- Relation `A e = R` between the error `e = A⁻¹ - X` and the residual `R = I - A X`. -/
theorem mul_ctmError_eq_ctmResidual (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    A * ctmError A hu X = ctmResidual A X := by
  have hmul : A * (↑hu.unit : Matrix n n ℂ)⁻¹ = 1 := by
    calc A * (↑hu.unit : Matrix n n ℂ)⁻¹
        = (hu.unit : Matrix n n ℂ) * (↑hu.unit⁻¹ : Matrix n n ℂ) := by
            rw [matrix_inv_unit_eq hu, hu.unit_spec]
      _ = 1 := Units.mul_inv hu.unit
  rw [ctmError_def, ctmResidual_def, mul_sub, hmul]

/-- Relation `e = A⁻¹ R` between the error `e = A⁻¹ - X` and the residual `R = I - A X`. -/
theorem ctmError_eq_inv_mul_ctmResidual (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    ctmError A hu X = (↑hu.unit⁻¹ : Matrix n n ℂ) * ctmResidual A X := by
  have hmul : (↑hu.unit⁻¹ : Matrix n n ℂ) * A = 1 := by
    calc (↑hu.unit⁻¹ : Matrix n n ℂ) * A
        = (↑hu.unit⁻¹ : Matrix n n ℂ) * (hu.unit : Matrix n n ℂ) := by rw [hu.unit_spec]
      _ = 1 := Units.inv_mul hu.unit
  rw [ctmError_def, ctmResidual_def, matrix_inv_unit_eq hu, mul_sub, mul_one,
    ← mul_assoc, hmul, one_mul]

/-- Exact one-step error recurrence for the CTM method:
`e_{k+1} = -ν_k e_k (A e_k) + (1 + ν_k) e_k (A e_k)³`. -/
theorem ctmError_ctmStep_eq (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    ctmError A hu (ctmStep N A X) =
      -(ctmAccel N A X : ℂ) • (ctmError A hu X * (A * ctmError A hu X)) +
        (1 + (ctmAccel N A X : ℂ)) • (ctmError A hu X * (A * ctmError A hu X) ^ 3) := by
  rw [ctmError_eq_inv_mul_ctmResidual, ctmResidual_ctmStep_eq]
  set Ainv : Matrix n n ℂ := ↑hu.unit⁻¹
  set R := ctmResidual A X
  set ν : ℂ := (ctmAccel N A X : ℂ)
  have hR : R = A * ctmError A hu X := (mul_ctmError_eq_ctmResidual A hu X).symm
  have he : Ainv * R = ctmError A hu X := by
    dsimp only [Ainv, R]
    exact (ctmError_eq_inv_mul_ctmResidual A hu X).symm
  have hp2 : Ainv * R ^ 2 = (Ainv * R) * R := by rw [sq, mul_assoc]
  have hp4 : Ainv * R ^ 4 = (Ainv * R) * R ^ 3 := by
    have h4 : R ^ 4 = R * R ^ 3 := pow_succ' R 3
    rw [h4, mul_assoc]
  rw [mul_add, mul_smul_comm, mul_smul_comm, hp2, hp4, he, hR]

end ErrorIdentities

section OrderOfConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma algebraNorm_cube_le (N : AlgebraNorm ℂ (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    N (X ^ 3) ≤ N X ^ 3 := by
  have h2 : N (X ^ 2) ≤ N X ^ 2 := by
    rw [sq, sq]
    exact map_mul_le_mul N X X
  calc
    N (X ^ 3) = N (X * X ^ 2) := by rw [pow_succ']
    _ ≤ N X * N (X ^ 2) := map_mul_le_mul N X (X ^ 2)
    _ ≤ N X * N X ^ 2 := mul_le_mul_of_nonneg_left h2 (apply_nonneg N X)
    _ = N X ^ 3 := by ring

/-- Unconditional one-step fourth-order error bound valid for every matrix dimension `n` and
every submultiplicative matrix algebra norm `N`:
`N(e_{k+1}) ≤ (2 + N(R_k)²) N(A)³ N(e_k)⁴`. -/
theorem norm_ctmError_ctmStep_le_fourth_order (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) :
    N (ctmError A hu (ctmStep N A X)) ≤
      (2 + N (ctmResidual A X) ^ 2) * N A ^ 3 * N (ctmError A hu X) ^ 4 := by
  rw [ctmError_ctmStep_eq]
  set e := ctmError A hu X
  set R := A * e
  set ν := ctmAccel N A X
  have hν_nonneg : 0 ≤ ν := ctmAccel_nonneg N A X
  have hR_norm : N R ≤ N A * N e := map_mul_le_mul N A e
  have hν_le_R0 : ν ≤ N (ctmResidual A X) ^ 2 := ctmAccel_le_norm_sq N A X
  have hν_le : ν ≤ N A ^ 2 * N e ^ 2 := by
    have h1 : ν ≤ N R ^ 2 := by
      have h := mul_ctmError_eq_ctmResidual A hu X
      dsimp only [R, e]
      rw [h]
      exact hν_le_R0
    have h2 : N R ^ 2 ≤ (N A * N e) ^ 2 := by
      nlinarith [apply_nonneg N R, apply_nonneg N A, apply_nonneg N e]
    nlinarith
  have hnorm_ν : ‖(ν : ℂ)‖ = ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg hν_nonneg]
  have hnorm_1ν : ‖(1 + (ν : ℂ))‖ = 1 + ν := by
    have hcast : (1 + (ν : ℂ)) = ((1 + ν : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hterm1 : N (-(ν : ℂ) • (e * R)) ≤ N A ^ 3 * N e ^ 4 := by
    rw [neg_smul, map_neg_eq_map, map_smul_eq_mul, hnorm_ν]
    have hmul : N (e * R) ≤ N e * (N A * N e) :=
      le_trans (map_mul_le_mul N e R) (mul_le_mul_of_nonneg_left hR_norm (apply_nonneg N e))
    have hprod : ν * N (e * R) ≤ (N A ^ 2 * N e ^ 2) * (N e * (N A * N e)) :=
      mul_le_mul hν_le hmul (apply_nonneg N _) (by positivity)
    linarith [show (N A ^ 2 * N e ^ 2) * (N e * (N A * N e)) = N A ^ 3 * N e ^ 4 by ring]
  have hR3 : N (R ^ 3) ≤ (N A * N e) ^ 3 :=
    le_trans (algebraNorm_cube_le N R) (pow_le_pow_left₀ (apply_nonneg N R) hR_norm 3)
  have hterm2 : N ((1 + (ν : ℂ)) • (e * R ^ 3)) ≤
      (1 + N (ctmResidual A X) ^ 2) * N A ^ 3 * N e ^ 4 := by
    rw [map_smul_eq_mul, hnorm_1ν]
    have hmul : N (e * R ^ 3) ≤ N e * (N A * N e) ^ 3 :=
      le_trans (map_mul_le_mul N e (R ^ 3)) (mul_le_mul_of_nonneg_left hR3 (apply_nonneg N e))
    have hprod : (1 + ν) * N (e * R ^ 3) ≤
        (1 + N (ctmResidual A X) ^ 2) * (N e * (N A * N e) ^ 3) :=
      mul_le_mul (by linarith) hmul (apply_nonneg N _) (by positivity)
    linarith [show (1 + N (ctmResidual A X) ^ 2) * (N e * (N A * N e) ^ 3) =
      (1 + N (ctmResidual A X) ^ 2) * N A ^ 3 * N e ^ 4 by ring]
  have hsum := add_le_add hterm1 hterm2
  have hring : N A ^ 3 * N e ^ 4 + (1 + N (ctmResidual A X) ^ 2) * N A ^ 3 * N e ^ 4 =
      (2 + N (ctmResidual A X) ^ 2) * N A ^ 3 * N e ^ 4 := by ring
  exact le_trans (map_add_le_add N _ _) (by linarith)

/-- Along any CTM trajectory with `N(I - A X₀) ≤ σ` and `3 σ³ < 1`, the error decays with
unconditional fourth-order bound `N(e_{k+1}) ≤ (2 N(A)³ + N(A)³ σ²) N(e_k)⁴` for every `k : ℕ`. -/
theorem norm_ctmError_ctmSeq_succ_le_fourth_order (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) (hu : IsUnit A) (X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) (k : ℕ) :
    N (ctmError A hu (ctmSeq N A X₀ (k + 1))) ≤
      (2 * N A ^ 3 + N A ^ 3 * σ ^ 2) * N (ctmError A hu (ctmSeq N A X₀ k)) ^ 4 := by
  rw [ctmSeq_succ]
  set Xk := ctmSeq N A X₀ k
  have h1 := norm_ctmError_ctmStep_le_fourth_order N A hu Xk
  have hRk : N (ctmResidual A Xk) ≤ σ := norm_ctmResidual_ctmSeq_le_sigma N A X₀ hR₀ hσ k
  have hsq : N (ctmResidual A Xk) ^ 2 ≤ σ ^ 2 :=
    pow_le_pow_left₀ (apply_nonneg N _) hRk 2
  have hnonneg : 0 ≤ N A ^ 3 * N (ctmError A hu Xk) ^ 4 := by positivity
  have hmul : (2 + N (ctmResidual A Xk) ^ 2) * (N A ^ 3 * N (ctmError A hu Xk) ^ 4) ≤
      (2 + σ ^ 2) * (N A ^ 3 * N (ctmError A hu Xk) ^ 4) :=
    mul_le_mul_of_nonneg_right (by linarith) hnonneg
  have hring1 : (2 + N (ctmResidual A Xk) ^ 2) * N A ^ 3 * N (ctmError A hu Xk) ^ 4 =
      (2 + N (ctmResidual A Xk) ^ 2) * (N A ^ 3 * N (ctmError A hu Xk) ^ 4) := by ring
  have hring2 : (2 + σ ^ 2) * (N A ^ 3 * N (ctmError A hu Xk) ^ 4) =
      (2 * N A ^ 3 + N A ^ 3 * σ ^ 2) * N (ctmError A hu Xk) ^ 4 := by ring
  linarith

/-- Exact sixth-order error bound `N(e_{k+1}) ≤ N(A)⁵ N(e_k)⁶` whenever the scalar accelerator
balances the squared residual (`(ctmAccel N A X : ℂ) • 1 = (ctmResidual A X)²`). -/
theorem norm_ctmError_ctmStep_le_sixth_order_of_balanced (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ)
    (hbal : (ctmAccel N A X : ℂ) • (1 : Matrix n n ℂ) = (ctmResidual A X) ^ 2) :
    N (ctmError A hu (ctmStep N A X)) ≤ N A ^ 5 * N (ctmError A hu X) ^ 6 := by
  rw [ctmError_ctmStep_eq]
  set e := ctmError A hu X
  set R := A * e
  set ν := ctmAccel N A X
  have hR_eq : ctmResidual A X = R := (mul_ctmError_eq_ctmResidual A hu X).symm
  have hbalR : (ν : ℂ) • (1 : Matrix n n ℂ) = R ^ 2 := by simpa [hR_eq] using hbal
  have hcancel : -(ν : ℂ) • (e * R) + (1 + (ν : ℂ)) • (e * R ^ 3) = (ν : ℂ) • (e * R ^ 3) := by
    have h1 : (ν : ℂ) • (e * R) = e * ((ν : ℂ) • (1 : Matrix n n ℂ) * R) := by
      rw [smul_mul_assoc, one_mul, mul_smul_comm]
    have h2 : (1 + (ν : ℂ)) • (e * R ^ 3) = e * R ^ 3 + (ν : ℂ) • (e * R ^ 3) := by
      rw [add_smul, one_smul]
    rw [neg_smul, h1, hbalR, h2, ← pow_succ, neg_add_cancel_left]
  rw [hcancel, map_smul_eq_mul]
  have hν_nonneg : 0 ≤ ν := ctmAccel_nonneg N A X
  have hnorm_ν : ‖(ν : ℂ)‖ = ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg hν_nonneg]
  have hR_norm : N R ≤ N A * N e := map_mul_le_mul N A e
  have hν_le : ν ≤ N A ^ 2 * N e ^ 2 := by
    have h1 : ν ≤ N (ctmResidual A X) ^ 2 := ctmAccel_le_norm_sq N A X
    rw [hR_eq] at h1
    nlinarith [apply_nonneg N R, apply_nonneg N A, apply_nonneg N e]
  have hR3 : N (R ^ 3) ≤ (N A * N e) ^ 3 :=
    le_trans (algebraNorm_cube_le N R) (pow_le_pow_left₀ (apply_nonneg N R) hR_norm 3)
  rw [hnorm_ν]
  have hmul : N (e * R ^ 3) ≤ N e * (N A * N e) ^ 3 :=
    le_trans (map_mul_le_mul N e (R ^ 3)) (mul_le_mul_of_nonneg_left hR3 (apply_nonneg N e))
  have hprod : ν * N (e * R ^ 3) ≤ (N A ^ 2 * N e ^ 2) * (N e * (N A * N e) ^ 3) :=
    mul_le_mul hν_le hmul (apply_nonneg N _) (by positivity)
  linarith [show (N A ^ 2 * N e ^ 2) * (N e * (N A * N e) ^ 3) = N A ^ 5 * N e ^ 6 by ring]

/-- Whenever `N 1 = 1` and the residual is a real scalar multiple of the identity
(`ctmResidual A X = (r : ℂ) • 1`, covering in particular `1 × 1` real-residual matrices), the
balancing condition `(ctmAccel N A X : ℂ) • 1 = (ctmResidual A X)²` holds and hence the exact
sixth-order error bound `N(e_{k+1}) ≤ N(A)⁵ N(e_k)⁶` applies. -/
theorem norm_ctmError_ctmStep_le_sixth_order_of_real_scalar
    (N : AlgebraNorm ℂ (Matrix n n ℂ)) (hN1 : N 1 = 1)
    (A : Matrix n n ℂ) (hu : IsUnit A) (X : Matrix n n ℂ) (r : ℝ)
    (hR : ctmResidual A X = (r : ℂ) • (1 : Matrix n n ℂ)) :
    N (ctmError A hu (ctmStep N A X)) ≤ N A ^ 5 * N (ctmError A hu X) ^ 6 := by
  refine norm_ctmError_ctmStep_le_sixth_order_of_balanced N A hu X ?_
  have hRY : ctmPredictorResidual A X = ((r ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [ctmPredictorResidual_eq_sq, hR, sq, smul_mul_smul_comm, one_mul, ← sq]
    push_cast
    rfl
  have hν : ctmAccel N A X = r ^ 2 := by
    rw [ctmAccel_def, hR, hRY, map_smul_eq_mul, map_smul_eq_mul, hN1, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    by_cases hr : r = 0
    · simp [hr]
    · have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
      field_simp [hr2]
  rw [hν, hR]
  conv_rhs => rw [sq, smul_mul_smul_comm, one_mul, ← sq]
  push_cast
  rfl

end OrderOfConvergence

section CounterexampleFinTwo

/-- Concrete `2 × 2` counterexample showing that sixth-order error decay does not hold
unconditionally for `n ≥ 2`: for `A = I₂` under the `ℓ_∞` operator matrix norm
`N := linftyAlgebraNorm`, and `X₀ = diag(1 - ε, 1 - ε / 2)` with `0 < ε < 1 / 4`,
the initial residual satisfies `N(I₂ - A X₀) = ε < (1 / 3)^(1 / 3) < 1`, yet
`N(e₁) > (1 / 8) N(e₀)⁴ > (1 + N(A)⁵) N(e₀)⁶`. -/
theorem exists_fin_two_fourth_order_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let N : AlgebraNorm ℂ (Matrix (Fin 2) (Fin 2) ℂ) := linftyAlgebraNorm
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 - (ε : ℂ)), (1 - (ε : ℂ) / 2)]
    N (ctmResidual A X₀) = ε ∧
      3 * N (ctmResidual A X₀) ^ 3 < 1 ∧
      (1 / 8 : ℝ) * N (ctmError A isUnit_one X₀) ^ 4 <
        N (ctmError A isUnit_one (ctmStep N A X₀)) ∧
      (1 + N A ^ 5) * N (ctmError A isUnit_one X₀) ^ 6 <
        N (ctmError A isUnit_one (ctmStep N A X₀)) := by
  intro N A X₀
  have hN_apply : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      N M = @Norm.norm _ Matrix.linftyOpNormedRing.toNorm M := fun _ ↦ rfl
  have hR₀ : ctmResidual A X₀ = Matrix.diagonal ![(ε : ℂ), (ε : ℂ) / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, X₀, ctmResidual_def]
  have hnorm_R₀ : N (ctmResidual A X₀) = ε := by
    rw [hN_apply, hR₀, Matrix.linfty_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.sup_insert, Finset.sup_singleton]
    have hle : ‖(ε : ℂ) / 2‖₊ ≤ ‖(ε : ℂ)‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      simp [abs_of_pos hε0]
      linarith
    rw [max_eq_left hle, coe_nnNorm]
    simp [abs_of_pos hε0]
  have he₀ : ctmError A isUnit_one X₀ = ctmResidual A X₀ := by
    simp [A, ctmError_def, ctmResidual_def]
  have hnorm_e₀ : N (ctmError A isUnit_one X₀) = ε := by
    rw [he₀, hnorm_R₀]
  have hRY₀ : ctmPredictorResidual A X₀ = Matrix.diagonal ![(ε : ℂ) ^ 2, ((ε : ℂ) / 2) ^ 2] := by
    rw [ctmPredictorResidual_eq_sq, hR₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq]
  have hnorm_RY₀ : N (ctmPredictorResidual A X₀) = ε ^ 2 := by
    rw [hN_apply, hRY₀, Matrix.linfty_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.sup_insert, Finset.sup_singleton]
    have hle : ‖((ε : ℂ) / 2) ^ 2‖₊ ≤ ‖(ε : ℂ) ^ 2‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      simp [abs_of_pos hε0]
      nlinarith
    rw [max_eq_left hle, coe_nnNorm]
    simp [abs_of_pos hε0]
  have hν₀ : ctmAccel N A X₀ = ε ^ 2 := by
    rw [ctmAccel_def, hnorm_RY₀, hnorm_R₀]
    have hε_ne : ε ≠ 0 := ne_of_gt hε0
    field_simp
  have hR₁ : ctmResidual A (ctmStep N A X₀) =
      Matrix.diagonal ![(ε : ℂ) ^ 6, -((ε : ℂ) ^ 2) * ((ε : ℂ) / 2) ^ 2 +
        (1 + (ε : ℂ) ^ 2) * ((ε : ℂ) / 2) ^ 4] := by
    rw [ctmResidual_ctmStep_eq, hν₀, hR₀]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]; ring
  have he₁ : ctmError A isUnit_one (ctmStep N A X₀) = ctmResidual A (ctmStep N A X₀) := by
    simp [A, ctmError_def, ctmResidual_def]
  have hentry11 : ‖ctmError A isUnit_one (ctmStep N A X₀) 1 1‖ =
      (3 / 16 : ℝ) * ε ^ 4 - (1 / 16 : ℝ) * ε ^ 6 := by
    rw [he₁, hR₁]
    simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hval : -((ε : ℂ) ^ 2) * ((ε : ℂ) / 2) ^ 2 + (1 + (ε : ℂ) ^ 2) * ((ε : ℂ) / 2) ^ 4 =
        -(((3 / 16 : ℝ) * ε ^ 4 - (1 / 16 : ℝ) * ε ^ 6 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hval, norm_neg, Complex.norm_real, Real.norm_of_nonneg]
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have hε4 : 0 ≤ ε ^ 4 := by positivity
    nlinarith
  have hnorm_e₁_ge : (3 / 16 : ℝ) * ε ^ 4 - (1 / 16 : ℝ) * ε ^ 6 ≤
      N (ctmError A isUnit_one (ctmStep N A X₀)) := by
    rw [← hentry11, hN_apply]
    exact Matrix.norm_apply_le_linfty_opNorm _ 1 1
  have hlower4 : (1 / 8 : ℝ) * ε ^ 4 < (3 / 16 : ℝ) * ε ^ 4 - (1 / 16 : ℝ) * ε ^ 6 := by
    have hε2 : ε ^ 2 < 1 / 16 := by nlinarith
    have hε4 : 0 < ε ^ 4 := by positivity
    nlinarith
  have hnorm_A : N A = 1 := by
    have hdiag : A = Matrix.diagonal ![(1 : ℂ), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    rw [hN_apply, hdiag, Matrix.linfty_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      nnNorm_one, max_self, Finset.sup_insert, Finset.sup_singleton, NNReal.coe_one]
  have hlower6 : (1 + N A ^ 5) * ε ^ 6 < (3 / 16 : ℝ) * ε ^ 4 - (1 / 16 : ℝ) * ε ^ 6 := by
    rw [hnorm_A]
    have hε2 : ε ^ 2 < 1 / 16 := by nlinarith
    have hε4 : 0 < ε ^ 4 := by positivity
    nlinarith
  refine ⟨hnorm_R₀, ?_, ?_, ?_⟩
  · rw [hnorm_R₀]
    nlinarith
  · rw [hnorm_e₀]
    linarith
  · rw [hnorm_e₀]
    linarith

/-- Concrete `2 × 2` counterexample showing that the literal `σ < 1` threshold in Theorem 2.1
(`ex_article.tex:108-110`) does not guarantee convergence to `A⁻¹`: for `A = I₂`,
`N := linftyAlgebraNorm`, and `X₀ = (1 - (4 / 5) i) I₂`, the initial residual satisfies
`N(I₂ - A X₀) = 4 / 5 < 1` (violating `3 σ³ < 1`), yet `N(R_k) > 1` for all `k ≥ 1` and
`ctmSeq N A X₀` does not converge to `A⁻¹ = I₂`. -/
theorem exists_fin_two_diverges_of_norm_lt_one :
    let N : AlgebraNorm ℂ (Matrix (Fin 2) (Fin 2) ℂ) := linftyAlgebraNorm
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X₀ : Matrix (Fin 2) (Fin 2) ℂ :=
      (1 - (4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    N (ctmResidual A X₀) = 4 / 5 ∧
      N (ctmResidual A X₀) < 1 ∧
      (∀ k : ℕ, 1 ≤ k → 1 < N (ctmResidual A (ctmSeq N A X₀ k))) ∧
      ¬ Filter.Tendsto (ctmSeq N A X₀) Filter.atTop (nhds 1) := by
  intro N A X₀
  have hN_apply : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      N M = @Norm.norm _ Matrix.linftyOpNormedRing.toNorm M := fun _ ↦ rfl
  have hnorm_one : N (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(1 : ℂ), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hN_apply, hdiag, Matrix.linfty_opNorm_diagonal, Pi.norm_def, Finset.univ_fin2]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      nnNorm_one, max_self, Finset.sup_insert, Finset.sup_singleton, NNReal.coe_one]
  have hR₀ : ctmResidual A X₀ = ((4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ctmResidual_def]
    simp only [A, X₀, one_mul, sub_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hnorm_R₀ : N (ctmResidual A X₀) = 4 / 5 := by
    rw [hR₀, map_smul_eq_mul, hnorm_one, mul_one, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hRY₀ : ctmPredictorResidual A X₀ =
      ((-16 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ctmPredictorResidual_eq_sq, hR₀, sq, smul_mul_smul_comm, one_mul]
    have hsq : ((4 / 5 : ℂ) * Complex.I) * ((4 / 5 : ℂ) * Complex.I) =
        ((-16 / 25 : ℝ) : ℂ) := by
      calc ((4 / 5 : ℂ) * Complex.I) * ((4 / 5 : ℂ) * Complex.I)
          = (16 / 25 : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (16 / 25 : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = ((-16 / 25 : ℝ) : ℂ) := by push_cast; ring
    rw [hsq]
  have hν₀ : ctmAccel N A X₀ = 16 / 25 := by
    rw [ctmAccel_def, hnorm_R₀, hRY₀, map_smul_eq_mul, hnorm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hR₁ : ctmResidual A (ctmSeq N A X₀ 1) =
      ((16896 / 15625 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [ctmSeq_succ, ctmSeq_zero, ctmResidual_ctmStep_eq, hν₀, hR₀]
    have hp2 : (((4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 =
        ((-16 / 25 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [sq, smul_mul_smul_comm, one_mul]
      have hsq : ((4 / 5 : ℂ) * Complex.I) * ((4 / 5 : ℂ) * Complex.I) =
          ((-16 / 25 : ℝ) : ℂ) := by
        calc ((4 / 5 : ℂ) * Complex.I) * ((4 / 5 : ℂ) * Complex.I)
            = (16 / 25 : ℂ) * (Complex.I * Complex.I) := by ring
          _ = (16 / 25 : ℂ) * (-1) := by rw [Complex.I_mul_I]
          _ = ((-16 / 25 : ℝ) : ℂ) := by push_cast; ring
      rw [hsq]
    have hp4 : (((4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 4 =
        ((256 / 625 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hpow : (((4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 4 =
          ((((4 / 5 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) ^ 2 := by
        rw [← pow_mul]
      rw [hpow, hp2, sq, smul_mul_smul_comm, one_mul]
      push_cast
      norm_num
    rw [hp2, hp4, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    norm_num
  let r : ℕ → ℝ := Nat.rec (16896 / 15625) (fun _ x ↦ x ^ 6)
  have hr_gt_one : ∀ m : ℕ, 1 < r m := by
    intro m
    induction m with
    | zero => dsimp [r]; norm_num
    | succ m ih => exact one_lt_pow₀ ih (by decide)
  have hRk_form : ∀ m : ℕ,
      ctmResidual A (ctmSeq N A X₀ (m + 1)) =
        Complex.ofReal (r m) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro m
    induction m with
    | zero => exact hR₁
    | succ m ih =>
      rw [ctmSeq_succ, ctmResidual_ctmStep_eq]
      have hRYm : ctmPredictorResidual A (ctmSeq N A X₀ (m + 1)) =
          Complex.ofReal (r m ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [ctmPredictorResidual_eq_sq, ih, sq, smul_mul_smul_comm, one_mul, ← sq]
        push_cast
        rfl
      have hm_pos : 0 < r m := lt_trans zero_lt_one (hr_gt_one m)
      have hνm : ctmAccel N A (ctmSeq N A X₀ (m + 1)) = r m ^ 2 := by
        rw [ctmAccel_def, ih, hRYm, map_smul_eq_mul, map_smul_eq_mul, hnorm_one, mul_one, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hm_pos),
          Real.norm_of_nonneg (sq_nonneg (r m))]
        have hrm2 : r m ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hm_pos)
        field_simp [hrm2]
      rw [hνm, ih]
      have hp2 : (Complex.ofReal (r m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2 =
          Complex.ofReal (r m ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [sq, smul_mul_smul_comm, one_mul, ← sq]; push_cast; rfl
      have hp4 : (Complex.ofReal (r m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 4 =
          Complex.ofReal (r m ^ 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        have hpow : (Complex.ofReal (r m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 4 =
            ((Complex.ofReal (r m) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2) ^ 2 := by
          rw [← pow_mul]
        rw [hpow, hp2, sq, smul_mul_smul_comm, one_mul]
        push_cast
        ring_nf
      rw [hp2, hp4, smul_smul, smul_smul, ← add_smul]
      have hcoeff : -Complex.ofReal (r m ^ 2) * Complex.ofReal (r m ^ 2) +
          (1 + Complex.ofReal (r m ^ 2)) * Complex.ofReal (r m ^ 4) =
          Complex.ofReal (r (m + 1)) := by
        dsimp [r]
        push_cast
        ring
      rw [hcoeff]
  have hnorm_ge : ∀ k : ℕ, 1 ≤ k → 1 < N (ctmResidual A (ctmSeq N A X₀ k)) := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [hRk_form m, map_smul_eq_mul, hnorm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (lt_trans zero_lt_one (hr_gt_one m)))]
    exact hr_gt_one m
  refine ⟨hnorm_R₀, by linarith, hnorm_ge, ?_⟩
  intro hlim
  have hcont00 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h00 : Filter.Tendsto (fun k ↦ ctmSeq N A X₀ k 0 0) Filter.atTop
      (nhds ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) :=
    hcont00.continuousAt.tendsto.comp hlim
  have hres00 : Filter.Tendsto (fun k ↦ (ctmResidual A (ctmSeq N A X₀ k)) 0 0)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun k ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 - ctmSeq N A X₀ k 0 0)
        Filter.atTop (nhds ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
          (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0)) :=
      tendsto_const_nhds.sub h00
    rw [sub_self] at hsub
    refine hsub.congr fun k ↦ ?_
    simp [A, ctmResidual_def]
  have hnorm00 : Filter.Tendsto (fun k ↦ ‖(ctmResidual A (ctmSeq N A X₀ k)) 0 0‖)
      Filter.atTop (nhds 0) := by
    rw [← norm_zero (E := ℂ)]
    exact continuous_norm.continuousAt.tendsto.comp hres00
  have hge1 : ∀ᶠ k in Filter.atTop, (1 : ℝ) ≤ ‖(ctmResidual A (ctmSeq N A X₀ k)) 0 0‖ := by
    refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [hRk_form m]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt (lt_trans zero_lt_one (hr_gt_one m)))]
    exact le_of_lt (hr_gt_one m)
  have h1le0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hnorm00 hge1
  linarith

end CounterexampleFinTwo

end Papers.arxiv_2609_04433
