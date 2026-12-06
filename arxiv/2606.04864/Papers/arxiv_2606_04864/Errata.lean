module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_04864.Convergence

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Formalization Notes Witnesses for Lemma 3 and Theorem 4 of `arXiv:2606.04864`

This module formalizes under standard Lean axioms genuine 1D elliptic finite element
counterexamples witnessing that the sign assumptions invoked in the proof of Lemma 3
(`main-text.tex:540–593`) and inherited by Theorem 4 (`main-text.tex:596–654`) do not follow from
symmetric positive definiteness of an elliptic Galerkin stiffness matrix alone:

1. `dirichletDiffusionBilin`: the 1D steady-state elliptic diffusion bilinear form
   $a(p, q) = \int_0^1 p'(t) q'(t)\,dt$ on `Polynomial ℝ`.
2. `exists_galerkinStiffness_negRowSum_counterexample` and
   `exists_galerkinStiffness_negRowSum_thmConvergence_counterexample`: an explicit linearly
   independent four-element polynomial basis vanishing at $t = 1$ whose Galerkin stiffness matrix
   is symmetric positive definite with nonpositive off-diagonal entries, positive definite local
   weight matrices, and positive semidefinite local Neumann matrices, yet has a strictly negative
   row sum and violates both Lemma 3 (`main-text.tex:540–548`) and Theorem 4
   (`main-text.tex:596–608`).
3. `exists_galerkinStiffness_posOffDiag_counterexample` and
   `exists_galerkinStiffness_posOffDiag_thmConvergence_counterexample`: an explicit linearly
   independent four-element polynomial basis vanishing at $t = 1$ whose Galerkin stiffness matrix
   is symmetric positive definite with nonnegative (strictly positive) row sums, positive
   semidefinite local Neumann matrices, and positive definite local weight matrices, yet has a
   strictly positive cut off-diagonal entry and violates both Lemma 3 (`main-text.tex:540–548`)
   and Theorem 4 (`main-text.tex:596–608`).

## Main declarations

* `Papers.arxiv_2606_04864.dirichletDiffusionBilin`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_apply`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_comm`,
  `Papers.arxiv_2606_04864.dirichletDiffusionBilin_self_nonneg`.
* `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_counterexample`,
  `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_counterexample`,
  `Papers.arxiv_2606_04864.exists_galerkinStiffness_negRowSum_thmConvergence_counterexample`,
  `Papers.arxiv_2606_04864.exists_galerkinStiffness_posOffDiag_thmConvergence_counterexample`.

## Source correspondence

* `main-text.tex`, Section 4, Lemma 3 (`main-text.tex:540–593`) and Theorem 4
  (`main-text.tex:596–654`): `exists_galerkinStiffness_negRowSum_counterexample`,
  `exists_galerkinStiffness_posOffDiag_counterexample`,
  `exists_galerkinStiffness_negRowSum_thmConvergence_counterexample`,
  `exists_galerkinStiffness_posOffDiag_thmConvergence_counterexample`.
-/

public section

open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2606_04864

section GalerkinCounterexamples

/-- The 1D steady-state elliptic diffusion bilinear form $a(p, q) = \int_0^1 p'(t) q'(t)\,dt$ on
`Polynomial ℝ`. -/
noncomputable def dirichletDiffusionBilin : Polynomial ℝ →ₗ[ℝ] Polynomial ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q ↦ ∫ t in (0 : ℝ)..1, p.derivative.eval t * q.derivative.eval t)
    (fun p₁ p₂ q ↦ by
      have hcongr : (fun t ↦ (p₁ + p₂).derivative.eval t * q.derivative.eval t) =
          fun t ↦ p₁.derivative.eval t * q.derivative.eval t +
            p₂.derivative.eval t * q.derivative.eval t := by ext t; simp [add_mul]
      rw [hcongr]
      exact intervalIntegral.integral_add
        ((p₁.derivative.continuous.mul q.derivative.continuous).intervalIntegrable 0 1)
        ((p₂.derivative.continuous.mul q.derivative.continuous).intervalIntegrable 0 1))
    (fun c p q ↦ by
      have hcongr : (fun t ↦ (c • p).derivative.eval t * q.derivative.eval t) =
          fun t ↦ c * (p.derivative.eval t * q.derivative.eval t) := by ext t; simp [mul_assoc]
      rw [hcongr, intervalIntegral.integral_const_mul, smul_eq_mul])
    (fun p q₁ q₂ ↦ by
      have hcongr : (fun t ↦ p.derivative.eval t * (q₁ + q₂).derivative.eval t) =
          fun t ↦ p.derivative.eval t * q₁.derivative.eval t +
            p.derivative.eval t * q₂.derivative.eval t := by ext t; simp [mul_add]
      rw [hcongr]
      exact intervalIntegral.integral_add
        ((p.derivative.continuous.mul q₁.derivative.continuous).intervalIntegrable 0 1)
        ((p.derivative.continuous.mul q₂.derivative.continuous).intervalIntegrable 0 1))
    (fun c p q ↦ by
      have hcongr : (fun t ↦ p.derivative.eval t * (c • q).derivative.eval t) =
          fun t ↦ c * (p.derivative.eval t * q.derivative.eval t) := by ext t; simp [mul_left_comm]
      rw [hcongr, intervalIntegral.integral_const_mul, smul_eq_mul])

/-- Definitional unfolding of `dirichletDiffusionBilin` on a pair of polynomials. -/
@[simp, grind =] theorem dirichletDiffusionBilin_apply (p q : Polynomial ℝ) :
    dirichletDiffusionBilin p q = ∫ t in (0 : ℝ)..1, p.derivative.eval t * q.derivative.eval t := by
  rfl

/-- Symmetry of `dirichletDiffusionBilin`. -/
theorem dirichletDiffusionBilin_comm (p q : Polynomial ℝ) :
    dirichletDiffusionBilin p q = dirichletDiffusionBilin q p := by
  simp only [dirichletDiffusionBilin_apply, mul_comm]

/-- Nonnegativity of `dirichletDiffusionBilin p p` for every polynomial `p`. -/
theorem dirichletDiffusionBilin_self_nonneg (p : Polynomial ℝ) :
    0 ≤ dirichletDiffusionBilin p p := by
  rw [dirichletDiffusionBilin_apply]
  exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ mul_self_nonneg _

private lemma integral_zero_one_deg6 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) :
    (∫ t in (0 : ℝ)..1,
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6) =
      a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 + a₅ / 6 + a₆ / 7 := by
  let Q : Polynomial ℝ :=
    Polynomial.C a₀ * Polynomial.X + Polynomial.C (a₁ / 2) * Polynomial.X ^ 2 +
    Polynomial.C (a₂ / 3) * Polynomial.X ^ 3 + Polynomial.C (a₃ / 4) * Polynomial.X ^ 4 +
    Polynomial.C (a₄ / 5) * Polynomial.X ^ 5 + Polynomial.C (a₅ / 6) * Polynomial.X ^ 6 +
    Polynomial.C (a₆ / 7) * Polynomial.X ^ 7
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Q.eval t)
        (a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 + a₅ * x ^ 5 + a₆ * x ^ 6) x := by
    intro x _
    convert Q.hasDerivAt x using 1
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_zero, Nat.cast_ofNat]
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦
      a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6)
      MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C]; ring

private noncomputable def legAntideriv : Fin 4 → Polynomial ℝ
  | 0 => Polynomial.X - 1
  | 1 => 3 * Polynomial.X ^ 2 - 3 * Polynomial.X
  | 2 => 10 * Polynomial.X ^ 3 - 15 * Polynomial.X ^ 2 + 5 * Polynomial.X
  | 3 => 35 * Polynomial.X ^ 4 - 70 * Polynomial.X ^ 3 + 42 * Polynomial.X ^ 2 - 7 * Polynomial.X

private lemma legAntideriv_eval_one (m : Fin 4) : (legAntideriv m).eval 1 = 0 := by
  fin_cases m <;> simp [legAntideriv] <;> norm_num

private lemma dirichletDiffusionBilin_legAntideriv_zero (n : Fin 4) :
    dirichletDiffusionBilin (legAntideriv 0) (legAntideriv n) = if n = 0 then 1 else 0 := by
  rw [dirichletDiffusionBilin_apply]
  have hcongr : (fun t : ℝ ↦ (legAntideriv 0).derivative.eval t *
      (legAntideriv n).derivative.eval t) = fun t ↦ (legAntideriv n).derivative.eval t := by
    ext t; simp [legAntideriv]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (legAntideriv n).hasDerivAt x)
    ((legAntideriv n).derivative.continuous.intervalIntegrable 0 1), legAntideriv_eval_one]
  fin_cases n <;> simp [legAntideriv]

private lemma dirichletDiffusionBilin_legAntideriv (m n : Fin 4) :
    dirichletDiffusionBilin (legAntideriv m) (legAntideriv n) =
      if m = n then (![1, 3, 5, 7] : Fin 4 → ℝ) m else 0 := by
  have heval : ∀ (a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℝ) (p q : Polynomial ℝ),
      (∀ t : ℝ, p.derivative.eval t * q.derivative.eval t =
        a₀ + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5 + a₆ * t ^ 6) →
      dirichletDiffusionBilin p q =
        a₀ + a₁ / 2 + a₂ / 3 + a₃ / 4 + a₄ / 5 + a₅ / 6 + a₆ / 7 := fun _ _ _ _ _ _ _ _ _ h ↦ by
    rw [dirichletDiffusionBilin_apply, funext h, integral_zero_one_deg6]
  have h11 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 1) = 3 := by
    rw [heval 9 (-36) 36 0 0 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h12 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 2) = 0 := by
    rw [heval (-15) 120 (-270) 180 0 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h13 : dirichletDiffusionBilin (legAntideriv 1) (legAntideriv 3) = 0 := by
    rw [heval 21 (-294) 1134 (-1680) 840 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h22 : dirichletDiffusionBilin (legAntideriv 2) (legAntideriv 2) = 5 := by
    rw [heval 25 (-300) 1200 (-1800) 900 0 0] <;> [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h23 : dirichletDiffusionBilin (legAntideriv 2) (legAntideriv 3) = 0 := by
    rw [heval (-35) 630 (-3780) 9520 (-10500) 4200 0] <;>
      [norm_num; (intro t; simp [legAntideriv]; ring)]
  have h33 : dirichletDiffusionBilin (legAntideriv 3) (legAntideriv 3) = 7 := by
    rw [heval 49 (-1176) 9996 (-37240) 67620 (-58800) 19600] <;>
      [norm_num; (intro t; simp [legAntideriv]; ring)]
  fin_cases m <;> fin_cases n
  · exact dirichletDiffusionBilin_legAntideriv_zero 0
  · exact dirichletDiffusionBilin_legAntideriv_zero 1
  · exact dirichletDiffusionBilin_legAntideriv_zero 2
  · exact dirichletDiffusionBilin_legAntideriv_zero 3
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 1
  · exact h11
  · exact h12
  · exact h13
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 2
  · rw [dirichletDiffusionBilin_comm]; exact h12
  · exact h22
  · exact h23
  · rw [dirichletDiffusionBilin_comm]; exact dirichletDiffusionBilin_legAntideriv_zero 3
  · rw [dirichletDiffusionBilin_comm]; exact h13
  · rw [dirichletDiffusionBilin_comm]; exact h23
  · exact h33

private def twoBlockPartition : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

private lemma isSubdomainPartition_twoBlockPartition :
    IsSubdomainPartition twoBlockPartition := by
  rw [isSubdomainPartition_iff]
  refine ⟨fun i j hij ↦ ?_, fun u ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [twoBlockPartition]
  · fin_cases u <;> [exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
      exact ⟨1, by decide⟩; exact ⟨1, by decide⟩]

private lemma card_twoBlockPartition (i : Fin 2) : (twoBlockPartition i).card = 2 := by
  fin_cases i <;> decide

private noncomputable def negRowSumBasis : Fin 4 → Polynomial ℝ
  | 0 => legAntideriv 0
  | 1 => (-2 : ℝ) • legAntideriv 0 + legAntideriv 1
  | 2 => -legAntideriv 1 + legAntideriv 2
  | 3 => -legAntideriv 2 + legAntideriv 3

private noncomputable def posOffDiagBasis : Fin 4 → Polynomial ℝ
  | 0 => legAntideriv 0 + (2 : ℝ) • legAntideriv 1
  | 1 => legAntideriv 0 - (2 : ℝ) • legAntideriv 1 + legAntideriv 3
  | 2 => (2 : ℝ) • legAntideriv 1 + legAntideriv 2
  | 3 => legAntideriv 0 - (2 : ℝ) • legAntideriv 1 - legAntideriv 3

private lemma galerkinStiffness_negRowSumBasis :
    Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis =
      ![![1, -2, 0, 0], ![-2, 7, -3, 0], ![0, -3, 8, -5], ![0, 0, -5, 12]] := by
  ext j k; rw [Matrix.galerkinStiffness_apply]
  fin_cases j <;> fin_cases k <;>
    simp only [negRowSumBasis, map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, dirichletDiffusionBilin_legAntideriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

private lemma galerkinStiffness_posOffDiagBasis :
    Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis =
      ![![13, -11, 12, -11], ![-11, 20, -12, 6], ![12, -12, 17, -12], ![-11, 6, -12, 20]] := by
  ext j k; rw [Matrix.galerkinStiffness_apply]
  fin_cases j <;> fin_cases k <;>
    simp only [posOffDiagBasis, map_add, map_sub, map_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, dirichletDiffusionBilin_legAntideriv,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    norm_num

private lemma eq_zero_of_sq_le_zero {r : ℝ} (h : r ^ 2 ≤ 0) : r = 0 :=
  sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg r))

private lemma linearIndependent_of_posDef_galerkin {Φ : Fin 4 → Polynomial ℝ}
    (hpd : (Matrix.galerkinStiffness dirichletDiffusionBilin Φ).PosDef) :
    LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hq : dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin Φ *ᵥ c) = 0 := by
    simp [Matrix.dotProduct_mulVec_galerkinStiffness, hc]
  by_contra hne
  have hpos := hpd.dotProduct_mulVec_pos (fun h0 ↦ hne (fun j ↦ congrFun h0 j))
  rw [star_trivial, hq] at hpos; exact lt_irrefl 0 hpos

private lemma not_exists_decomp_of_lt {A : Matrix (Fin 4) (Fin 4) ℝ} {x : Fin 4 → ℝ}
    (hlt : Matrix.energyQuad A x <
      ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i))
        (subdomainRestriction (twoBlockPartition i) *ᵥ x)) :
    ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
  rintro ⟨x_loc, hx_eq, hle⟩
  have hx := (isSubdomainPartition_twoBlockPartition.eq_sum_prolongation_iff x x_loc).mp hx_eq
  simp_rw [hx] at hle; linarith

private lemma negRowSumStiffness_quad (c : Fin 4 → ℝ) :
    dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis *ᵥ c) =
      (c 0 - 2 * c 1) ^ 2 + 3 * (c 1 - c 2) ^ 2 + 5 * (c 2 - c 3) ^ 2 + 7 * c 3 ^ 2 := by
  rw [galerkinStiffness_negRowSumBasis]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma negRowSumStiffness_posDef :
    (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis).PosDef := by
  have hsymm := Matrix.isSymm_galerkinStiffness negRowSumBasis dirichletDiffusionBilin_comm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun c hc ↦ ?_
  rw [star_trivial, negRowSumStiffness_quad c]; by_contra hle; push Not at hle
  have h3 := eq_zero_of_sq_le_zero (r := c 3)
    (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 3)])
  have h2 := eq_zero_of_sq_le_zero (r := c 2 - c 3)
    (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 1 - c 2), sq_nonneg (c 3)])
  have h1 := eq_zero_of_sq_le_zero (r := c 1 - c 2)
    (by linarith [sq_nonneg (c 0 - 2 * c 1), sq_nonneg (c 2 - c 3), sq_nonneg (c 3)])
  have h0 := eq_zero_of_sq_le_zero (r := c 0 - 2 * c 1)
    (by linarith [sq_nonneg (c 1 - c 2), sq_nonneg (c 2 - c 3), sq_nonneg (c 3)])
  refine hc (funext fun j ↦ ?_)
  fin_cases j
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · change c 2 = 0; linarith
  · exact h3

private lemma negRowSumStiffness_offDiag_nonpos (j k : Fin 4) (hjk : j ≠ k) :
    Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis j k ≤ 0 := by
  rw [galerkinStiffness_negRowSumBasis]; fin_cases j <;> fin_cases k <;> simp_all

private lemma negRowSumStiffness_localWeightDiag (i : Fin 2) (u : twoBlockPartition i) :
    localWeightDiag (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis)
      (twoBlockPartition i) u = if i = 0 then 2 else 5 := by
  rcases u with ⟨u, hu⟩
  rw [localWeightDiag_eq_neg_sum_finset_erase, galerkinStiffness_negRowSumBasis]
  fin_cases i <;> fin_cases u <;>
    (dsimp only at hu ⊢;
      first
      | exact absurd hu (by decide)
      | simp [twoBlockPartition])

private lemma negRowSumStiffness_localWeight_posDef (i : Fin 2) :
    (localWeightMatrix (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis)
      (twoBlockPartition i)).PosDef := by
  rw [posDef_localWeightMatrix_iff]; intro u
  rw [negRowSumStiffness_localWeightDiag]; split_ifs <;> norm_num

private lemma posOffDiagStiffness_quad (c : Fin 4 → ℝ) :
    dotProduct c (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis *ᵥ c) =
      (c 0 + c 1 + c 3) ^ 2 + 3 * (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3) ^ 2 +
        5 * c 2 ^ 2 + 7 * (c 1 - c 3) ^ 2 := by
  rw [galerkinStiffness_posOffDiagBasis]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

private lemma posOffDiagStiffness_posDef :
    (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis).PosDef := by
  have hsymm := Matrix.isSymm_galerkinStiffness posOffDiagBasis dirichletDiffusionBilin_comm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun c hc ↦ ?_
  rw [star_trivial, posOffDiagStiffness_quad c]; by_contra hle; push Not at hle
  have h2 := eq_zero_of_sq_le_zero (r := c 2) (by
    linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3),
      sq_nonneg (c 1 - c 3)])
  have h13 := eq_zero_of_sq_le_zero (r := c 1 - c 3) (by
    linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3),
      sq_nonneg (c 2)])
  have h013 := eq_zero_of_sq_le_zero (r := c 0 + c 1 + c 3) (by
    linarith [sq_nonneg (2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3), sq_nonneg (c 2),
      sq_nonneg (c 1 - c 3)])
  have hmid := eq_zero_of_sq_le_zero (r := 2 * c 0 - 2 * c 1 + 2 * c 2 - 2 * c 3) (by
    linarith [sq_nonneg (c 0 + c 1 + c 3), sq_nonneg (c 2), sq_nonneg (c 1 - c 3)])
  refine hc (funext fun j ↦ ?_)
  fin_cases j
  · change c 0 = 0; linarith
  · change c 1 = 0; linarith
  · exact h2
  · change c 3 = 0; linarith

private lemma posOffDiagStiffness_rowSum_nonneg (j : Fin 4) :
    0 ≤ ∑ k, Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis j k := by
  rw [galerkinStiffness_posOffDiagBasis]; fin_cases j <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma posOffDiagStiffness_localOff_nonpos (i : Fin 2)
    (u v : twoBlockPartition i) (huv : u ≠ v) :
    localStiffness (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis)
      (twoBlockPartition i) u v ≤ 0 := by
  rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
  rw [localStiffness_apply, galerkinStiffness_posOffDiagBasis]
  have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
  fin_cases i <;> fin_cases u <;> fin_cases v <;>
    (dsimp only at hu hv ⊢;
      first
      | exact absurd hu (by decide)
      | exact absurd hv (by decide)
      | simp_all [twoBlockPartition])

private lemma posOffDiagStiffness_localWeightDiag (i : Fin 2) (u : twoBlockPartition i) :
    localWeightDiag (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis)
      (twoBlockPartition i) u = if i = 0 then 11 else 12 := by
  rcases u with ⟨u, hu⟩
  rw [localWeightDiag_eq_neg_sum_finset_erase, galerkinStiffness_posOffDiagBasis]
  fin_cases i <;> fin_cases u <;>
    (dsimp only at hu ⊢;
      first
      | exact absurd hu (by decide)
      | simp [twoBlockPartition])

private lemma posOffDiagStiffness_localWeight_posDef (i : Fin 2) :
    (localWeightMatrix (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis)
      (twoBlockPartition i)).PosDef := by
  rw [posDef_localWeightMatrix_iff]; intro u
  rw [posOffDiagStiffness_localWeightDiag]; split_ifs <;> norm_num

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that nonpositive off-diagonal
entries and symmetric positive definiteness do not imply nonnegative row sums or the unguarded
subdomain Neumann energy bound. -/
theorem exists_galerkinStiffness_negRowSum_counterexample :
    ∃ (Φ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)),
      LinearIndependent ℝ Φ ∧ (∀ j, (Φ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Φ
      A.PosDef ∧ IsSubdomainPartition Ω ∧ (∀ i, (Ω i).card = 2) ∧
      (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
      (∀ i, (localWeightMatrix A (Ω i)).PosDef) ∧
      (∀ j k, j ≠ k → A j k ≤ 0) ∧ (∃ j, ∑ k, A j k < 0) ∧
      (∃ x : Fin 4 → ℝ, ¬ ∃ x_loc : ∀ i, Ω i → ℝ,
        x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
          ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (x_loc i) ≤
            Matrix.energyQuad A x) := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_pd : A.PosDef := negRowSumStiffness_posDef
  have hoff : ∀ j k, j ≠ k → A j k ≤ 0 := negRowSumStiffness_offDiag_nonpos
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef :=
    negRowSumStiffness_localWeight_posDef
  let x : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hfail : ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
    refine not_exists_decomp_of_lt ?_
    have heq := energyQuad_eq_sum_localNeumann_add_rowSum_add_cut hA_symm
      isSubdomainPartition_twoBlockPartition x
    have hglob : Matrix.energyQuad A x = 1 := by
      rw [Matrix.energyQuad_apply]; change dotProduct x (A *ᵥ x) = 1
      rw [negRowSumStiffness_quad]; norm_num [x]
    have hrow_x : ∑ j : Fin 4, (∑ k : Fin 4, A j k) * x j ^ 2 = -1 := by
      change ∑ j : Fin 4,
        (∑ k : Fin 4, Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis j k) *
          x j ^ 2 = -1
      rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_four, x]; norm_num
    have hcut_x : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i', (-A u v) * (x u - x v) ^ 2 = 0 := by
      change (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis u v) *
            (x u - x v) ^ 2 = 0
      rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_two, twoBlockPartition, x]
    linarith
  exact ⟨negRowSumBasis, twoBlockPartition, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [negRowSumBasis, legAntideriv_eval_one],
    hA_pd, isSubdomainPartition_twoBlockPartition, card_twoBlockPartition,
    fun i ↦ posSemidef_localNeumannMatrix hA_symm hoff _, hS_pd, hoff,
    ⟨0, by rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_four]⟩,
    ⟨x, hfail⟩⟩

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that symmetric positive
definiteness, strictly positive row sums, positive semidefinite local Neumann matrices, and
positive definite local weighting matrices do not imply nonpositive cut off-diagonal entries or
the unguarded subdomain Neumann energy bound. -/
theorem exists_galerkinStiffness_posOffDiag_counterexample :
    ∃ (Ψ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)),
      LinearIndependent ℝ Ψ ∧ (∀ j, (Ψ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Ψ
      A.PosDef ∧ (∀ j, 0 ≤ ∑ k, A j k) ∧ IsSubdomainPartition Ω ∧ (∀ i, (Ω i).card = 2) ∧
      (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
      (∀ i, (localWeightMatrix A (Ω i)).PosDef) ∧
      (∃ j k, j ≠ k ∧ 0 < A j k) ∧
      (∃ x : Fin 4 → ℝ, ¬ ∃ x_loc : ∀ i, Ω i → ℝ,
        x = ∑ i, (subdomainRestriction (Ω i))ᵀ *ᵥ x_loc i ∧
          ∑ i, Matrix.energyQuad (localNeumannMatrix A (Ω i)) (x_loc i) ≤
            Matrix.energyQuad A x) := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_pd : A.PosDef := posOffDiagStiffness_posDef
  have hrow_nn : ∀ j, 0 ≤ ∑ k, A j k := posOffDiagStiffness_rowSum_nonneg
  have hloc_off : ∀ i, ∀ u v : twoBlockPartition i,
      u ≠ v → localStiffness A (twoBlockPartition i) u v ≤ 0 := posOffDiagStiffness_localOff_nonpos
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef :=
    posOffDiagStiffness_localWeight_posDef
  let x : Fin 4 → ℝ := ![1, 0, -1, 0]
  have hfail : ¬ ∃ x_loc : ∀ i, twoBlockPartition i → ℝ,
      x = ∑ i, (subdomainRestriction (twoBlockPartition i))ᵀ *ᵥ x_loc i ∧
        ∑ i, Matrix.energyQuad (localNeumannMatrix A (twoBlockPartition i)) (x_loc i) ≤
          Matrix.energyQuad A x := by
    refine not_exists_decomp_of_lt ?_
    have heq := energyQuad_eq_sum_localNeumann_add_rowSum_add_cut hA_symm
      isSubdomainPartition_twoBlockPartition x
    have hglob : Matrix.energyQuad A x = 6 := by
      rw [Matrix.energyQuad_apply]; change dotProduct x (A *ᵥ x) = 6
      rw [posOffDiagStiffness_quad]; norm_num [x]
    have hrow_x : ∑ j : Fin 4, (∑ k : Fin 4, A j k) * x j ^ 2 = 8 := by
      change ∑ j : Fin 4,
        (∑ k : Fin 4, Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis j k) *
          x j ^ 2 = 8
      rw [galerkinStiffness_posOffDiagBasis]; simp [Fin.sum_univ_four, x]; norm_num
    have hcut_x : (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-A u v) * (x u - x v) ^ 2 = -25 := by
      change (1 / 2 : ℝ) * ∑ i : Fin 2, ∑ i' ∈ Finset.univ.erase i,
        ∑ u ∈ twoBlockPartition i, ∑ v ∈ twoBlockPartition i',
          (-Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis u v) *
            (x u - x v) ^ 2 = -25
      rw [galerkinStiffness_posOffDiagBasis]
      simp [Fin.sum_univ_two, twoBlockPartition, x]; norm_num
    linarith
  exact ⟨posOffDiagBasis, twoBlockPartition, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [posOffDiagBasis, legAntideriv_eval_one],
    hA_pd, hrow_nn, isSubdomainPartition_twoBlockPartition, card_twoBlockPartition,
    fun i ↦ posSemidef_neumannModifiedMatrix (isSymm_localStiffness hA_symm _) (hloc_off i),
    hS_pd, ⟨0, 2, by decide, by rw [galerkinStiffness_posOffDiagBasis]; norm_num⟩,
    ⟨x, hfail⟩⟩

private lemma isUnit_cfcSqrt {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : M.PosDef) : IsUnit (CFC.sqrt M) :=
  hM.isStrictlyPositive.isUnit_cfcSqrt M

private lemma inv_sqrt_mul_self_inv {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (hM : M.PosDef) : (CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹ = M⁻¹ := by
  have hdet : IsUnit (CFC.sqrt M).det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hM)
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  refine (Matrix.inv_eq_right_inv ?_).symm
  calc M * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹)
      = (CFC.sqrt M * CFC.sqrt M) * ((CFC.sqrt M)⁻¹ * (CFC.sqrt M)⁻¹) := by congr 1; exact hsq.symm
    _ = CFC.sqrt M * (CFC.sqrt M * (CFC.sqrt M)⁻¹) * (CFC.sqrt M)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdet]

private lemma dotProduct_symm_mulVec_left {I : Type*} [Fintype I]
    {M : Matrix I I ℝ} (hM : M.IsSymm) (u v : I → ℝ) :
    (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq,
    dotProduct_comm]

private lemma energyQuad_inv_lt_of_lt_mul {I : Type*} [Fintype I] [DecidableEq I]
    {B : Matrix I I ℝ} (hB : B.PosDef) {c : ℝ} (hc : 0 < c)
    (hBlt : ∀ u : I → ℝ, u ≠ 0 → dotProduct u (B *ᵥ u) < c * dotProduct u u)
    {u : I → ℝ} (hu : u ≠ 0) :
    (1 / c) * dotProduct u u < dotProduct u (B⁻¹ *ᵥ u) := by
  let Bsqrt := CFC.sqrt B
  have hBsqrt_symm : Bsqrt.IsSymm := by
    change Bsqrtᵀ = Bsqrt
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hBinvSqrt_symm : Bsqrt⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hBsqrt_symm.eq]
  have hBsqrt_det : IsUnit Bsqrt.det := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cfcSqrt hB)
  have hBsq : Bsqrt * Bsqrt = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hBinv : Bsqrt⁻¹ * Bsqrt⁻¹ = B⁻¹ := inv_sqrt_mul_self_inv hB
  let x : EuclideanSpace ℝ I := WithLp.toLp 2 (Bsqrt *ᵥ u)
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (Bsqrt⁻¹ *ᵥ u)
  have hinner : ⟪x, y⟫_ℝ = dotProduct u u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    change (Bsqrt *ᵥ u) ⬝ᵥ (Bsqrt⁻¹ *ᵥ u) = u ⬝ᵥ u
    rw [dotProduct_symm_mulVec_left hBsqrt_symm, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hBsqrt_det, Matrix.one_mulVec]
  have hnx : ‖x‖ ^ 2 = dotProduct u (B *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (Bsqrt *ᵥ u) ⬝ᵥ (Bsqrt *ᵥ u) = u ⬝ᵥ (B *ᵥ u)
    rw [dotProduct_symm_mulVec_left hBsqrt_symm, Matrix.mulVec_mulVec, hBsq]
  have hny : ‖y‖ ^ 2 = dotProduct u (B⁻¹ *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (Bsqrt⁻¹ *ᵥ u) ⬝ᵥ (Bsqrt⁻¹ *ᵥ u) = u ⬝ᵥ (B⁻¹ *ᵥ u)
    rw [dotProduct_symm_mulVec_left hBinvSqrt_symm, Matrix.mulVec_mulVec, hBinv]
  have hcs := real_inner_le_norm x y
  rw [hinner] at hcs
  have hu_norm : dotProduct u u = ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hu_nn : 0 ≤ dotProduct u u := hu_norm ▸ sq_nonneg _
  have hsq : dotProduct u u ^ 2 ≤ dotProduct u (B *ᵥ u) * dotProduct u (B⁻¹ *ᵥ u) := by
    have hpow := pow_le_pow_left₀ hu_nn hcs 2
    rw [mul_pow, hnx, hny] at hpow
    exact hpow
  have hu_pos : 0 < dotProduct u u := by
    rw [hu_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu (congrArg WithLp.ofLp h0))
  have hBinv_pos : 0 < dotProduct u (B⁻¹ *ᵥ u) := by
    simpa only [star_trivial] using hB.inv.dotProduct_mulVec_pos hu
  have hlt_prod : dotProduct u u ^ 2 < (c * dotProduct u u) * dotProduct u (B⁻¹ *ᵥ u) :=
    lt_of_le_of_lt hsq (mul_lt_mul_of_pos_right (hBlt u hu) hBinv_pos)
  have hlt_one : dotProduct u u < c * dotProduct u (B⁻¹ *ᵥ u) := by nlinarith
  rw [one_div, inv_mul_lt_iff₀ hc]
  exact hlt_one

private lemma energyQuad_inv_dualSymmetrizedSmoother_dampedJacobi_gt
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {A S : Matrix I I ℝ}
    (hA : A.PosDef) (hS : S.PosDef) {w : I → ℝ} (hw : w ≠ 0) :
    (scaledMaxEigenvalue hA hS / 2) * Matrix.energyQuad S w <
      Matrix.energyQuad (dualSymmetrizedSmoother A (dampedJacobiSmoother hA hS 1))⁻¹ w := by
  let Λ := scaledMaxEigenvalue hA hS
  let R := dampedJacobiSmoother hA hS 1
  let Rtilde := dualSymmetrizedSmoother A R
  have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA hS
  have hRtilde_eq : Rtilde = symmetrizedSmoother A R := by
    rw [show Rtilde = dualSymmetrizedSmoother A R from rfl,
      dualSymmetrizedSmoother_eq_symmetrizedSmoother_transpose,
      (isSymm_dampedJacobiSmoother hA hS 1).eq]
  have hR_pd : (symmetrizedSmoother A R).PosDef :=
    posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
  have hRtilde_pd : Rtilde.PosDef :=
    (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA R).mp hR_pd
  have hSsqrt_symm : (CFC.sqrt S).IsSymm := by
    change (CFC.sqrt S)ᵀ = CFC.sqrt S
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hSsqrt_unit : IsUnit (CFC.sqrt S) := isUnit_cfcSqrt hS
  have hSsqrt_det : IsUnit (CFC.sqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hSsqrt_unit
  have hSsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hSinv_eq : (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := inv_sqrt_mul_self_inv hS
  have hS_mul_inv : CFC.sqrt S * S⁻¹ = (CFC.sqrt S)⁻¹ := by
    rw [← hSinv_eq, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSsqrt_det, Matrix.one_mul]
  have hSinv_mul : S⁻¹ * CFC.sqrt S = (CFC.sqrt S)⁻¹ := by
    rw [← hSinv_eq, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSsqrt_det, Matrix.mul_one]
  let B := CFC.sqrt S * Rtilde * CFC.sqrt S
  have hB_pd : B.PosDef := by
    have hstar : star (CFC.sqrt S) = CFC.sqrt S := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        hSsqrt_symm.eq]
    rw [show B = star (CFC.sqrt S) * Rtilde * CFC.sqrt S by rw [hstar]]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hSsqrt_unit).mpr hRtilde_pd
  have hB_eq : B = (2 / Λ) • (1 : Matrix I I ℝ) -
      (1 / Λ ^ 2) • ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹) := by
    let α := 1 / Λ
    have hR_def : dampedJacobiSmoother hA hS 1 = α • S⁻¹ := dampedJacobiSmoother_def hA hS 1
    rw [show B = CFC.sqrt S * symmetrizedSmoother A R * CFC.sqrt S by rw [← hRtilde_eq]]
    dsimp only [R]
    rw [symmetrizedSmoother_def, (isSymm_dampedJacobiSmoother hA hS 1).eq, hR_def]
    have h1 : CFC.sqrt S * (α • S⁻¹ + α • S⁻¹) * CFC.sqrt S = (2 * α) • 1 := by
      rw [← add_smul, two_mul, Matrix.mul_smul, Matrix.smul_mul, hS_mul_inv,
        Matrix.nonsing_inv_mul _ hSsqrt_det]
    have h2 : CFC.sqrt S * ((α • S⁻¹) * A * (α • S⁻¹)) * CFC.sqrt S =
        (α ^ 2) • ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]; congr 1
      calc CFC.sqrt S * (S⁻¹ * A * S⁻¹) * CFC.sqrt S
          = (CFC.sqrt S * S⁻¹) * A * (S⁻¹ * CFC.sqrt S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hS_mul_inv, hSinv_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    simp only [α, show 2 * (1 / Λ) = 2 / Λ by ring, show (1 / Λ) ^ 2 = 1 / Λ ^ 2 by ring]
  have hX_pd : ((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹).PosDef :=
    posDef_inv_sqrt_mul_mul_inv_sqrt hA hS
  have hBlt : ∀ u : I → ℝ, u ≠ 0 → dotProduct u (B *ᵥ u) < (2 / Λ) * dotProduct u u := by
    intro u hu
    rw [hB_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hX_pos : 0 < dotProduct u (((CFC.sqrt S)⁻¹ * A * (CFC.sqrt S)⁻¹) *ᵥ u) := by
      simpa only [star_trivial] using hX_pd.dotProduct_mulVec_pos hu
    have hcoef : 0 < 1 / Λ ^ 2 := div_pos one_pos (sq_pos_of_pos hΛ_pos)
    linarith [mul_pos hcoef hX_pos]
  let u := CFC.sqrt S *ᵥ w
  have hu : u ≠ 0 := by
    intro h0
    have h1 := congrArg ((CFC.sqrt S)⁻¹ *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSsqrt_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact hw h1
  have hlt := energyQuad_inv_lt_of_lt_mul hB_pd (div_pos two_pos hΛ_pos) hBlt hu
  have hu_dot : dotProduct u u = Matrix.energyQuad S w := by
    rw [Matrix.energyQuad_apply]
    change (CFC.sqrt S *ᵥ w) ⬝ᵥ (CFC.sqrt S *ᵥ w) = w ⬝ᵥ (S *ᵥ w)
    rw [dotProduct_symm_mulVec_left hSsqrt_symm, Matrix.mulVec_mulVec, hSsq]
  have hB_inv_eq : B⁻¹ = (CFC.sqrt S)⁻¹ * Rtilde⁻¹ * (CFC.sqrt S)⁻¹ := by
    have hRtilde_det : IsUnit Rtilde.det :=
      (Matrix.isUnit_iff_isUnit_det Rtilde).mp hRtilde_pd.isUnit
    have hmul : B * ((CFC.sqrt S)⁻¹ * Rtilde⁻¹ * (CFC.sqrt S)⁻¹) = 1 := by
      calc B * ((CFC.sqrt S)⁻¹ * Rtilde⁻¹ * (CFC.sqrt S)⁻¹)
          = (CFC.sqrt S * Rtilde) * (CFC.sqrt S * (CFC.sqrt S)⁻¹) *
              (Rtilde⁻¹ * (CFC.sqrt S)⁻¹) := by simp only [B, Matrix.mul_assoc]
        _ = CFC.sqrt S * (Rtilde * Rtilde⁻¹) * (CFC.sqrt S)⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hSsqrt_det, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv _ hRtilde_det, Matrix.mul_one,
              Matrix.mul_nonsing_inv _ hSsqrt_det]
    exact (Matrix.inv_eq_right_inv hmul)
  have hBinv_dot : dotProduct u (B⁻¹ *ᵥ u) = Matrix.energyQuad Rtilde⁻¹ w := by
    rw [Matrix.energyQuad_apply, hB_inv_eq]
    change (CFC.sqrt S *ᵥ w) ⬝ᵥ (((CFC.sqrt S)⁻¹ * Rtilde⁻¹ * (CFC.sqrt S)⁻¹) *ᵥ
      (CFC.sqrt S *ᵥ w)) = w ⬝ᵥ (Rtilde⁻¹ *ᵥ w)
    rw [dotProduct_symm_mulVec_left hSsqrt_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSsqrt_det, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSsqrt_det, Matrix.one_mul]
  rw [hu_dot, hBinv_dot, one_div_div] at hlt
  exact hlt

private lemma twoBlock_spectral {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsSymm)
    {s : Finset (Fin 4)} (hs_card : s.card = 2) {a : ℝ} (ha : 0 < a)
    (hdiag : ∀ u : s, localWeightDiag A s u = a)
    (hoff_s : ∀ u v : s, u ≠ v → A u v = -a) :
    localEigenvalue hA s ⟨1, by rw [hs_card]; decide⟩ = 2 ∧
      ∀ u v : s, localEigenvector hA s ⟨0, by rw [hs_card]; decide⟩ u =
        localEigenvector hA s ⟨0, by rw [hs_card]; decide⟩ v := by
  have hstd_entry : ∀ u v : s, standardLocalMatrix A s u v = if u = v then 1 else -1 := by
    intro u v
    rw [standardLocalMatrix_def, Matrix.mul_apply]
    have hw_diag : ∀ x : s, localInvSqrtWeight A s x x = (Real.sqrt a)⁻¹ := fun x ↦ by
      simp [localInvSqrtWeight_def, hdiag x]
    have hmul_row : (localInvSqrtWeight A s * localNeumannMatrix A s) u v =
        (Real.sqrt a)⁻¹ * localNeumannMatrix A s u v := by
      rw [Matrix.mul_apply, Finset.sum_eq_single u
        (fun x _ hxu ↦ by simp [localInvSqrtWeight_def, hxu.symm])
        (fun hmem ↦ absurd (Finset.mem_univ u) hmem), hw_diag u]
    rw [Finset.sum_eq_single v
      (fun x _ hxv ↦ by simp [localInvSqrtWeight_def, hxv])
      (fun hmem ↦ absurd (Finset.mem_univ v) hmem), hmul_row, hw_diag v]
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have hsqrt_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    split_ifs with huv
    · subst huv
      have hloc_diag : localNeumannMatrix A s u u = a := by
        simpa [localWeightDiag_def] using hdiag u
      rw [hloc_diag]
      field_simp [hsqrt_ne]
      exact (Real.sq_sqrt ha.le).symm
    · have hloc_off : localNeumannMatrix A s u v = -a := by
        change neumannModifiedMatrix (localStiffness A s) u v = -a
        rw [neumannModifiedMatrix_apply_of_ne _ huv, localStiffness_apply, hoff_s u v huv]
      rw [hloc_off]
      field_simp [hsqrt_ne]
      linarith [Real.sq_sqrt ha.le]
  have hstd_mulVec : ∀ (y : s → ℝ) (u : s),
      (standardLocalMatrix A s *ᵥ y) u = 2 * y u - ∑ v : s, y v := by
    intro y u
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∑ v : s, standardLocalMatrix A s u v * y v =
        ∑ v : s, ((if u = v then (2 : ℝ) else 0) * y v - y v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hstd_entry u v]
      split_ifs <;> ring
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_eq_single u
      (fun v _ hvu ↦ by simp [hvu.symm]) (fun hmem ↦ absurd (Finset.mem_univ u) hmem)]
    simp
  have hcard_s : Fintype.card s = 2 := by rw [Fintype.card_coe, hs_card]
  have hdichotomy : ∀ k : Fin s.card,
      (localEigenvalue hA s k = 2 ∧ ∑ v : s, localStdEigenvector hA s k v = 0) ∨
      (localEigenvalue hA s k = 0 ∧
        ∀ u v : s, localStdEigenvector hA s k u = localStdEigenvector hA s k v) := by
    intro k
    let z := localStdEigenvector hA s k
    let lam := localEigenvalue hA s k
    have hz_ne : z ≠ 0 := localStdEigenvector_ne_zero hA s k
    have hz_eig : standardLocalMatrix A s *ᵥ z = lam • z :=
      standardLocalMatrix_mulVec_localStdEigenvector hA s k
    have hsum_eq : ∑ u : s, (2 * z u - ∑ v : s, z v) = lam * ∑ u : s, z u := by
      calc ∑ u : s, (2 * z u - ∑ v : s, z v)
          = ∑ u : s, (standardLocalMatrix A s *ᵥ z) u :=
            Finset.sum_congr rfl fun u _ ↦ (hstd_mulVec z u).symm
        _ = ∑ u : s, lam * z u := Finset.sum_congr rfl fun u _ ↦ by rw [hz_eig]; rfl
        _ = lam * ∑ u : s, z u := (Finset.mul_sum Finset.univ z lam).symm
    have hsum_lhs : ∑ u : s, (2 * z u - ∑ v : s, z v) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        hcard_s, nsmul_eq_mul]
      norm_num
    have hprod_zero : lam * ∑ u : s, z u = 0 := hsum_eq.symm.trans hsum_lhs
    by_cases hsum0 : ∑ v : s, z v = 0
    · left
      refine ⟨?_, hsum0⟩
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hz_ne
      have heq_u := congrFun hz_eig u
      rw [hstd_mulVec z u, hsum0, sub_zero] at heq_u
      change 2 * z u = lam * z u at heq_u
      exact mul_right_cancel₀ hu heq_u.symm
    · right
      have hlam0 : lam = 0 := (mul_eq_zero.mp hprod_zero).resolve_right hsum0
      refine ⟨hlam0, fun u v ↦ ?_⟩
      have heq_u := congrFun hz_eig u
      have heq_v := congrFun hz_eig v
      rw [hstd_mulVec z u, hlam0, zero_smul] at heq_u
      rw [hstd_mulVec z v, hlam0, zero_smul] at heq_v
      change 2 * z u - ∑ w : s, z w = 0 at heq_u
      change 2 * z v - ∑ w : s, z w = 0 at heq_v
      linarith
  let k₀ : Fin s.card := ⟨0, by rw [hs_card]; decide⟩
  let k₁ : Fin s.card := ⟨1, by rw [hs_card]; decide⟩
  have hk_ne : k₀ ≠ k₁ := by simp [k₀, k₁, Fin.ext_iff]
  have hmono : localEigenvalue hA s k₀ ≤ localEigenvalue hA s k₁ :=
    localEigenvalue_mono hA s (by simp [k₀, k₁])
  have horth : dotProduct (localStdEigenvector hA s k₀) (localStdEigenvector hA s k₁) = 0 := by
    simp [dotProduct_localStdEigenvector, hk_ne]
  have hz₀_ne : localStdEigenvector hA s k₀ ≠ 0 := localStdEigenvector_ne_zero hA s k₀
  have hz₁_ne : localStdEigenvector hA s k₁ ≠ 0 := localStdEigenvector_ne_zero hA s k₁
  obtain ⟨a₀, b₀, hab₀, hs_eq⟩ := Finset.card_eq_two.mp hs_card
  let u₀ : s := ⟨a₀, hs_eq ▸ Finset.mem_insert_self a₀ {b₀}⟩
  let u₁ : s := ⟨b₀, hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩
  have hu_ne : u₀ ≠ u₁ := fun h ↦ hab₀ (congrArg Subtype.val h)
  have hsum_pair : ∀ f : s → ℝ, ∑ u : s, f u = f u₀ + f u₁ := fun f ↦ by
    have huniv : (Finset.univ : Finset s) = {u₀, u₁} := by
      ext ⟨u, hu⟩
      have hu' : u = a₀ ∨ u = b₀ := by simpa [hs_eq] using hu
      rcases hu' with rfl | rfl <;> simp [u₀, u₁]
    rw [huniv, Finset.sum_pair hu_ne]
  rcases hdichotomy k₁ with ⟨hlam₁, hsum₁⟩ | ⟨hlam₁, hconst₁⟩
  · refine ⟨hlam₁, fun u v ↦ ?_⟩
    rcases hdichotomy k₀ with ⟨hlam₀, hsum₀⟩ | ⟨-, hconst₀⟩
    · exfalso
      have h0 : localStdEigenvector hA s k₀ u₀ + localStdEigenvector hA s k₀ u₁ = 0 := by
        simpa only [hsum_pair] using hsum₀
      have h1 : localStdEigenvector hA s k₁ u₀ + localStdEigenvector hA s k₁ u₁ = 0 := by
        simpa only [hsum_pair] using hsum₁
      have hdot : 2 * (localStdEigenvector hA s k₀ u₀ * localStdEigenvector hA s k₁ u₀) = 0 := by
        have horth' := horth
        rw [dotProduct, hsum_pair] at horth'
        have hu1_0 : localStdEigenvector hA s k₀ u₁ = -localStdEigenvector hA s k₀ u₀ := by
          linarith
        have hu1_1 : localStdEigenvector hA s k₁ u₁ = -localStdEigenvector hA s k₁ u₀ := by
          linarith
        rw [hu1_0, hu1_1] at horth'
        linarith
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left (by norm_num)) with h00 | h10
      · apply hz₀_ne; ext ⟨w, hw⟩
        have hw' : (⟨w, hw⟩ : s) = u₀ ∨ (⟨w, hw⟩ : s) = u₁ := by
          have : w = a₀ ∨ w = b₀ := by simpa [hs_eq] using hw
          rcases this with rfl | rfl <;> simp [u₀, u₁]
        rcases hw' with hwu | hwu <;> simp [hwu, h00]; linarith
      · apply hz₁_ne; ext ⟨w, hw⟩
        have hw' : (⟨w, hw⟩ : s) = u₀ ∨ (⟨w, hw⟩ : s) = u₁ := by
          have : w = a₀ ∨ w = b₀ := by simpa [hs_eq] using hw
          rcases this with rfl | rfl <;> simp [u₀, u₁]
        rcases hw' with hwu | hwu <;> simp [hwu, h10]; linarith
    · rw [localEigenvector_def, localInvSqrtWeight_def, Matrix.mulVec_diagonal,
        Matrix.mulVec_diagonal, hdiag u, hdiag v, hconst₀ u v]
  · exfalso
    rcases hdichotomy k₀ with ⟨hlam₀, _⟩ | ⟨_, hconst₀⟩
    · linarith
    · have hdot : 2 * (localStdEigenvector hA s k₀ u₀ * localStdEigenvector hA s k₁ u₀) = 0 := by
        have horth' := horth
        rw [dotProduct, hsum_pair, hconst₀ u₁ u₀, hconst₁ u₁ u₀] at horth'
        linarith
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_left (by norm_num)) with h00 | h10
      · apply hz₀_ne; ext w; rw [hconst₀ w u₀, h00]; rfl
      · apply hz₁_ne; ext w; rw [hconst₁ w u₀, h10]; rfl

private lemma multiscaleProlongation_twoBlock_const {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : A.IsSymm)
    (hconst : ∀ i : Fin 2, ∀ u v : twoBlockPartition i,
      localEigenvector hA (twoBlockPartition i) ⟨0, by rw [card_twoBlockPartition i]; decide⟩ u =
        localEigenvector hA (twoBlockPartition i) ⟨0, by rw [card_twoBlockPartition i]; decide⟩ v)
    (y : CoarseIdx (![1, 1] : Fin 2 → ℕ) → ℝ) :
    let w := multiscaleProlongation hA twoBlockPartition ![1, 1] *ᵥ y
    w 0 = w 1 ∧ w 2 = w 3 := by
  intro w
  let W := multiscaleProlongation hA twoBlockPartition ![1, 1]
  have hcol : ∀ idx : CoarseIdx (![1, 1] : Fin 2 → ℕ), W 0 idx = W 1 idx ∧ W 2 idx = W 3 idx := by
    rintro ⟨i, k⟩
    have hk0 : k.1 = 0 := by
      have hk : k.1 < (![1, 1] : Fin 2 → ℕ) i := k.2
      fin_cases i <;> simp at hk <;> omega
    have hk_card : k.1 < (twoBlockPartition i).card := by rw [card_twoBlockPartition i]; omega
    dsimp only [W]
    rw [multiscaleProlongation_def]
    simp only [Matrix.of_apply, hk_card, ↓reduceDIte]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · have hk0_fin : (⟨k.1, hk_card⟩ : Fin (twoBlockPartition 0).card) =
          ⟨0, by rw [card_twoBlockPartition 0]; decide⟩ := Fin.ext hk0
      have hm0 : (0 : Fin 4) ∈ twoBlockPartition 0 := by decide
      have hm1 : (1 : Fin 4) ∈ twoBlockPartition 0 := by decide
      have hm2 : (2 : Fin 4) ∉ twoBlockPartition 0 := by decide
      have hm3 : (3 : Fin 4) ∉ twoBlockPartition 0 := by decide
      simp only [transpose_subdomainRestriction_mulVec, hm0, hm1, hm2, hm3, ↓reduceDIte]
      refine ⟨?_, trivial⟩
      rw [hk0_fin]
      exact hconst 0 ⟨0, hm0⟩ ⟨1, hm1⟩
    · have hk0_fin : (⟨k.1, hk_card⟩ : Fin (twoBlockPartition 1).card) =
          ⟨0, by rw [card_twoBlockPartition 1]; decide⟩ := Fin.ext hk0
      have hm0 : (0 : Fin 4) ∉ twoBlockPartition 1 := by decide
      have hm1 : (1 : Fin 4) ∉ twoBlockPartition 1 := by decide
      have hm2 : (2 : Fin 4) ∈ twoBlockPartition 1 := by decide
      have hm3 : (3 : Fin 4) ∈ twoBlockPartition 1 := by decide
      simp only [transpose_subdomainRestriction_mulVec, hm0, hm1, hm2, hm3, ↓reduceDIte]
      refine ⟨trivial, ?_⟩
      rw [hk0_fin]
      exact hconst 1 ⟨2, hm2⟩ ⟨3, hm3⟩
  change (W *ᵥ y) 0 = (W *ᵥ y) 1 ∧ (W *ᵥ y) 2 = (W *ᵥ y) 3
  constructor
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [(hcol idx).1]
  · simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [(hcol idx).2]

private lemma sum_twoBlockPartition_zero (f : twoBlockPartition 0 → ℝ) :
    ∑ u : twoBlockPartition 0, f u = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  have huniv : (Finset.univ : Finset (twoBlockPartition 0)) =
      {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases u
    · left; rfl
    · right; rfl
    · exact absurd hu (by decide)
    · exact absurd hu (by decide)
  rw [huniv, Finset.sum_pair (by simp [Subtype.ext_iff])]

private lemma sum_twoBlockPartition_one (f : twoBlockPartition 1 → ℝ) :
    ∑ u : twoBlockPartition 1, f u = f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  have huniv : (Finset.univ : Finset (twoBlockPartition 1)) =
      {⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    fin_cases u
    · exact absurd hu (by decide)
    · exact absurd hu (by decide)
    · left; rfl
    · right; rfl
  rw [huniv, Finset.sum_pair (by simp [Subtype.ext_iff])]

private lemma negRowSum_twoBlock_spectral
    (hA : (Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis).IsSymm)
    (i : Fin 2) :
    localEigenvalue hA (twoBlockPartition i) ⟨1, by rw [card_twoBlockPartition i]; decide⟩ = 2 ∧
      ∀ u v : twoBlockPartition i,
        localEigenvector hA (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ u =
        localEigenvector hA (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ v := by
  fin_cases i
  · refine twoBlock_spectral hA (card_twoBlockPartition 0) (by norm_num : (0 : ℝ) < 2)
      (fun u ↦ by simp [negRowSumStiffness_localWeightDiag])
      (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_)
    rw [galerkinStiffness_negRowSumBasis]
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | simp_all [twoBlockPartition])
  · refine twoBlock_spectral hA (card_twoBlockPartition 1) (by norm_num : (0 : ℝ) < 5)
      (fun u ↦ by simp [negRowSumStiffness_localWeightDiag])
      (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_)
    rw [galerkinStiffness_negRowSumBasis]
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | simp_all [twoBlockPartition])

private lemma posOffDiag_twoBlock_spectral
    (hA : (Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis).IsSymm)
    (i : Fin 2) :
    localEigenvalue hA (twoBlockPartition i) ⟨1, by rw [card_twoBlockPartition i]; decide⟩ = 2 ∧
      ∀ u v : twoBlockPartition i,
        localEigenvector hA (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ u =
        localEigenvector hA (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ v := by
  fin_cases i
  · refine twoBlock_spectral hA (card_twoBlockPartition 0) (by norm_num : (0 : ℝ) < 11)
      (fun u ↦ by simp [posOffDiagStiffness_localWeightDiag])
      (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_)
    rw [galerkinStiffness_posOffDiagBasis]
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | simp_all [twoBlockPartition])
  · refine twoBlock_spectral hA (card_twoBlockPartition 1) (by norm_num : (0 : ℝ) < 12)
      (fun u ↦ by simp [posOffDiagStiffness_localWeightDiag])
      (fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_)
    rw [galerkinStiffness_posOffDiagBasis]
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    fin_cases u <;> fin_cases v <;>
      (dsimp only at hu hv ⊢;
        first
        | exact absurd hu (by decide)
        | exact absurd hv (by decide)
        | simp_all [twoBlockPartition])

private lemma exists_min_energyQuad_sub_err {I J : Type*} [Fintype I] [Fintype J]
    {M : Matrix I I ℝ} (hM : M.PosDef) (W : Matrix I J ℝ) (v : I → ℝ) :
    ∃ y₀ : J → ℝ,
      Matrix.energyQuad M (v - W *ᵥ y₀) = (⨅ y : J → ℝ, Matrix.energyQuad M (v - W *ᵥ y)) ∧
      Wᵀ *ᵥ (M *ᵥ (v - W *ᵥ y₀)) = 0 := by
  let y₀ : J → ℝ := Matrix.ritzCoeff M W (M *ᵥ v)
  have hle_all : ∀ y : J → ℝ,
      Matrix.energyQuad M (v - W *ᵥ y₀) ≤ Matrix.energyQuad M (v - W *ᵥ y) := fun y ↦ by
    simpa only [y₀, ← Matrix.ritzProjection_def] using hM.energyQuad_sub_ritzProjection_le W v y
  have hbdd : BddBelow (Set.range fun y : J → ℝ ↦ Matrix.energyQuad M (v - W *ᵥ y)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hM.energyQuad_nonneg _⟩
  refine ⟨y₀, le_antisymm (le_ciInf hle_all) (ciInf_le hbdd y₀), ?_⟩
  simpa only [y₀, ← Matrix.ritzProjection_def, Matrix.mulVec_sub] using
    hM.transpose_mulVec_sub_ritzProjection W (M *ᵥ v)

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that symmetric positive
definiteness, nonpositive off-diagonal entries, positive definite local weight matrices, and
positive semidefinite local Neumann matrices do not imply Theorem 4 (`main-text.tex:596–608`)
when nonnegative row sums (`hrow`) are omitted. -/
theorem exists_galerkinStiffness_negRowSum_thmConvergence_counterexample :
    ∃ (Φ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)) (m : Fin 2 → ℕ),
      LinearIndependent ℝ Φ ∧ (∀ j, (Φ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Φ
      ∃ (hA : A.PosDef) (hpart : IsSubdomainPartition Ω)
        (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef),
        (∀ i, (Ω i).card = 2) ∧
        (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
        (∀ j k, j ≠ k → A j k ≤ 0) ∧ (∃ j, ∑ k, A j k < 0) ∧
        (∃ i₀, m i₀ < (Ω i₀).card) ∧
        let hS := posDef_globalWeightMatrix hpart hs
        let R := dampedJacobiSmoother hA hS 1
        let hR := posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
        let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
        let μ_c := coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m
        let C := smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR
        let Λ := scaledMaxEigenvalue hA hS
        0 < μ_c ∧ μ_c < C ∧ C ≤ Λ ∧
          1 - μ_c / C < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ∧
          1 - μ_c / Λ < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin negRowSumBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_pd : A.PosDef := negRowSumStiffness_posDef
  have hoff : ∀ j k, j ≠ k → A j k ≤ 0 := negRowSumStiffness_offDiag_nonpos
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef :=
    negRowSumStiffness_localWeight_posDef
  have hspec0 := negRowSum_twoBlock_spectral hA_pd.isHermitian.isSymm 0
  have hspec1 := negRowSum_twoBlock_spectral hA_pd.isHermitian.isSymm 1
  let m : Fin 2 → ℕ := ![1, 1]
  have hact : ∃ i₀ : Fin 2, m i₀ < (twoBlockPartition i₀).card := ⟨0, by decide⟩
  let hS := posDef_globalWeightMatrix isSubdomainPartition_twoBlockPartition hS_pd
  let R := dampedJacobiSmoother hA_pd hS 1
  let hR := posDef_symmetrizedSmoother_dampedJacobi hA_pd hS zero_lt_one one_lt_two
  let W := multiscaleProlongation hA_pd.isHermitian.isSymm twoBlockPartition m
  let μ_c := coarseMinExcludedEigenvalue hA_pd.isHermitian.isSymm twoBlockPartition m
  let C := smootherSpectralConst A (globalWeightMatrix A twoBlockPartition) R hA_pd hS hR
  let Λ := scaledMaxEigenvalue hA_pd hS
  have hμ_eq : μ_c = 2 := by
    have hset : {lam : ℝ | ∃ (i : Fin 2) (hi : m i < (twoBlockPartition i).card),
        lam = localEigenvalue hA_pd.isHermitian.isSymm (twoBlockPartition i) ⟨m i, hi⟩} = {2} := by
      ext lam; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact hspec0.1
        · exact hspec1.1
      · rintro rfl
        exact ⟨0, by decide, hspec0.1.symm⟩
    dsimp only [μ_c]
    rw [coarseMinExcludedEigenvalue_def, hset, csInf_singleton]
  have hC_le_Λ : C ≤ Λ := smootherSpectralConst_dampedJacobi_le hA_pd hS
  have hC_ge : (7 / 2 : ℝ) ≤ C := by
    let e₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
    have hbd := energyQuad_le_smootherSpectralConst_mul A (globalWeightMatrix A twoBlockPartition) R
      hA_pd hS hR e₁
    have hAe₁ : Matrix.energyQuad A e₁ = 7 := by
      rw [Matrix.energyQuad_apply]; change dotProduct e₁ (A *ᵥ e₁) = 7
      rw [negRowSumStiffness_quad]; norm_num [e₁]
    have hSe₁ : Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) e₁ = 2 := by
      rw [energyQuad_globalWeightMatrix, Fin.sum_univ_two,
        energyQuad_localWeightMatrix, energyQuad_localWeightMatrix]
      have h0 : ∑ u : twoBlockPartition 0, localWeightDiag A (twoBlockPartition 0) u *
          (subdomainRestriction (twoBlockPartition 0) *ᵥ e₁) u ^ 2 = 2 := by
        rw [sum_twoBlockPartition_zero]
        simp only [subdomainRestriction_mulVec]
        rw [negRowSumStiffness_localWeightDiag 0, negRowSumStiffness_localWeightDiag 0]
        norm_num [e₁]
      have h1 : ∑ u : twoBlockPartition 1, localWeightDiag A (twoBlockPartition 1) u *
          (subdomainRestriction (twoBlockPartition 1) *ᵥ e₁) u ^ 2 = 0 := by
        rw [sum_twoBlockPartition_one]
        simp only [subdomainRestriction_mulVec]
        norm_num [e₁]
      linarith
    rw [hAe₁, hSe₁] at hbd; linarith
  have hμ_lt_C : μ_c < C := by linarith
  have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA_pd hS
  have hC_pos : 0 < C := by linarith
  have herr_gt : 1 - μ_c / Λ < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
    obtain ⟨hlt1, hK1, hKv⟩ := energyOpNorm_twoLevelErrorOp_lt_one_and_ciInf_le hA_pd hR W
    let v : Fin 4 → ℝ := ![1, 0, 0, 0]
    let Rtilde := dualSymmetrizedSmoother A R
    have hRtilde_pd : Rtilde.PosDef :=
      (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA_pd R).mp hR
    have hconst_sub : ∀ i : Fin 2, ∀ u v : twoBlockPartition i,
        localEigenvector hA_pd.isHermitian.isSymm (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ u =
        localEigenvector hA_pd.isHermitian.isSymm (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ v := fun i ↦ by
      fin_cases i
      · exact hspec0.2
      · exact hspec1.2
    obtain ⟨y₀, hy₀_eq, -⟩ := exists_min_energyQuad_sub_err hRtilde_pd.inv W v
    have hw_const := multiscaleProlongation_twoBlock_const hA_pd.isHermitian.isSymm hconst_sub y₀
    have hw_ne : v - W *ᵥ y₀ ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      have h01 := congrFun h0 1
      simp only [Pi.sub_apply, Pi.zero_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01
      linarith [hw_const.1]
    have hS_lb : 1 ≤ Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) (v - W *ᵥ y₀) := by
      rw [energyQuad_globalWeightMatrix, Fin.sum_univ_two,
        energyQuad_localWeightMatrix, energyQuad_localWeightMatrix]
      have h0 : ∑ u : twoBlockPartition 0, localWeightDiag A (twoBlockPartition 0) u *
          (subdomainRestriction (twoBlockPartition 0) *ᵥ (v - W *ᵥ y₀)) u ^ 2 ≥ 1 := by
        rw [sum_twoBlockPartition_zero]
        simp only [subdomainRestriction_mulVec, Pi.sub_apply]
        rw [negRowSumStiffness_localWeightDiag 0, negRowSumStiffness_localWeightDiag 0]
        have h01_eq : (W *ᵥ y₀) 0 = (W *ᵥ y₀) 1 := hw_const.1
        dsimp only [v]
        norm_num
        nlinarith [sq_nonneg ((W *ᵥ y₀) 0 - 1 / 2)]
      have h1 : 0 ≤ ∑ u : twoBlockPartition 1, localWeightDiag A (twoBlockPartition 1) u *
          (subdomainRestriction (twoBlockPartition 1) *ᵥ (v - W *ᵥ y₀)) u ^ 2 := by
        refine Finset.sum_nonneg fun u _ ↦ mul_nonneg ?_ (sq_nonneg _)
        exact le_of_lt ((posDef_localWeightMatrix_iff A _).mp (hS_pd 1) u)
      linarith
    have hRtilde_gt := energyQuad_inv_dualSymmetrizedSmoother_dampedJacobi_gt hA_pd hS hw_ne
    have hAv : Matrix.energyQuad A v = 1 := by
      rw [Matrix.energyQuad_apply]; change dotProduct v (A *ᵥ v) = 1
      rw [negRowSumStiffness_quad]; norm_num [v]
    have hK_gt : Λ / 2 < (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹ := by
      have hle_K := hKv v
      rw [← hy₀_eq, hAv, mul_one] at hle_K
      have hhalf : Λ / 2 ≤ (Λ / 2) *
          Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) (v - W *ᵥ y₀) := by
        nlinarith
      exact lt_of_le_of_lt hhalf (lt_of_lt_of_le hRtilde_gt hle_K)
    have hden_pos : 0 < 1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
      have hnn := energyOpNorm_nonneg A (twoLevelErrorOp A R W)
      nlinarith
    have hinv_lt : 1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2 < 2 / Λ := by
      rw [lt_div_iff₀ hΛ_pos]
      have h1 := mul_lt_mul_of_pos_right hK_gt hden_pos
      rw [inv_mul_cancel₀ hden_pos.ne'] at h1
      linarith
    rw [hμ_eq]
    linarith
  have herr_gt_C : 1 - μ_c / C < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
    have hdiv : μ_c / Λ ≤ μ_c / C := div_le_div_of_nonneg_left (by linarith) hC_pos hC_le_Λ
    linarith
  exact ⟨negRowSumBasis, twoBlockPartition, m, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [negRowSumBasis, legAntideriv_eval_one],
    hA_pd, isSubdomainPartition_twoBlockPartition, hS_pd, card_twoBlockPartition,
    fun i ↦ posSemidef_localNeumannMatrix hA_symm hoff _, hoff,
    ⟨0, by rw [galerkinStiffness_negRowSumBasis]; simp [Fin.sum_univ_four]⟩,
    hact, by linarith, hμ_lt_C, hC_le_Λ, herr_gt_C, herr_gt⟩

/-- Genuine 1D elliptic Galerkin stiffness counterexample showing that symmetric positive
definiteness, nonnegative row sums, positive semidefinite local Neumann matrices, and positive
definite local weight matrices do not imply Theorem 4 (`main-text.tex:596–608`) when global
nonpositive off-diagonal entries (`hoff`) are omitted. -/
theorem exists_galerkinStiffness_posOffDiag_thmConvergence_counterexample :
    ∃ (Ψ : Fin 4 → Polynomial ℝ) (Ω : Fin 2 → Finset (Fin 4)) (m : Fin 2 → ℕ),
      LinearIndependent ℝ Ψ ∧ (∀ j, (Ψ j).eval 1 = 0) ∧
      let A := Matrix.galerkinStiffness dirichletDiffusionBilin Ψ
      ∃ (hA : A.PosDef) (hpart : IsSubdomainPartition Ω)
        (hs : ∀ i, (localWeightMatrix A (Ω i)).PosDef),
        (∀ i, (Ω i).card = 2) ∧
        (∀ i, (localNeumannMatrix A (Ω i)).PosSemidef) ∧
        (∀ j, 0 ≤ ∑ k, A j k) ∧ (∃ j k, j ≠ k ∧ 0 < A j k) ∧
        (∃ i₀, m i₀ < (Ω i₀).card) ∧
        let hS := posDef_globalWeightMatrix hpart hs
        let R := dampedJacobiSmoother hA hS 1
        let hR := posDef_symmetrizedSmoother_dampedJacobi hA hS zero_lt_one one_lt_two
        let W := multiscaleProlongation hA.isHermitian.isSymm Ω m
        let μ_c := coarseMinExcludedEigenvalue hA.isHermitian.isSymm Ω m
        let C := smootherSpectralConst A (globalWeightMatrix A Ω) R hA hS hR
        let Λ := scaledMaxEigenvalue hA hS
        0 < μ_c ∧ μ_c < C ∧ C ≤ Λ ∧
          1 - μ_c / C < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 ∧
          1 - μ_c / Λ < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
  let A := Matrix.galerkinStiffness dirichletDiffusionBilin posOffDiagBasis
  have hA_symm : A.IsSymm := Matrix.isSymm_galerkinStiffness _ dirichletDiffusionBilin_comm
  have hA_pd : A.PosDef := posOffDiagStiffness_posDef
  have hrow_nn : ∀ j, 0 ≤ ∑ k, A j k := posOffDiagStiffness_rowSum_nonneg
  have hloc_off : ∀ i, ∀ u v : twoBlockPartition i,
      u ≠ v → localStiffness A (twoBlockPartition i) u v ≤ 0 := posOffDiagStiffness_localOff_nonpos
  have hS_pd : ∀ i, (localWeightMatrix A (twoBlockPartition i)).PosDef :=
    posOffDiagStiffness_localWeight_posDef
  have hspec0 := posOffDiag_twoBlock_spectral hA_pd.isHermitian.isSymm 0
  have hspec1 := posOffDiag_twoBlock_spectral hA_pd.isHermitian.isSymm 1
  let m : Fin 2 → ℕ := ![1, 1]
  have hact : ∃ i₀ : Fin 2, m i₀ < (twoBlockPartition i₀).card := ⟨0, by decide⟩
  let hS := posDef_globalWeightMatrix isSubdomainPartition_twoBlockPartition hS_pd
  let R := dampedJacobiSmoother hA_pd hS 1
  let hR := posDef_symmetrizedSmoother_dampedJacobi hA_pd hS zero_lt_one one_lt_two
  let W := multiscaleProlongation hA_pd.isHermitian.isSymm twoBlockPartition m
  let μ_c := coarseMinExcludedEigenvalue hA_pd.isHermitian.isSymm twoBlockPartition m
  let C := smootherSpectralConst A (globalWeightMatrix A twoBlockPartition) R hA_pd hS hR
  let Λ := scaledMaxEigenvalue hA_pd hS
  have hμ_eq : μ_c = 2 := by
    have hset : {lam : ℝ | ∃ (i : Fin 2) (hi : m i < (twoBlockPartition i).card),
        lam = localEigenvalue hA_pd.isHermitian.isSymm (twoBlockPartition i) ⟨m i, hi⟩} = {2} := by
      ext lam; simp only [Set.mem_ofPred, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        fin_cases i
        · exact hspec0.1
        · exact hspec1.1
      · rintro rfl
        exact ⟨0, by decide, hspec0.1.symm⟩
    dsimp only [μ_c]
    rw [coarseMinExcludedEigenvalue_def, hset, csInf_singleton]
  have hC_le_Λ : C ≤ Λ := smootherSpectralConst_dampedJacobi_le hA_pd hS
  have hC_ge : (99 / 23 : ℝ) ≤ C := by
    let e₁ : Fin 4 → ℝ := ![1, -1, 1, -1]
    have hbd := energyQuad_le_smootherSpectralConst_mul A (globalWeightMatrix A twoBlockPartition) R
      hA_pd hS hR e₁
    have hAe₁ : Matrix.energyQuad A e₁ = 198 := by
      rw [Matrix.energyQuad_apply]; change dotProduct e₁ (A *ᵥ e₁) = 198
      rw [posOffDiagStiffness_quad]; norm_num [e₁]
    have hSe₁ : Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) e₁ = 46 := by
      rw [energyQuad_globalWeightMatrix, Fin.sum_univ_two,
        energyQuad_localWeightMatrix, energyQuad_localWeightMatrix]
      have h0 : ∑ u : twoBlockPartition 0, localWeightDiag A (twoBlockPartition 0) u *
          (subdomainRestriction (twoBlockPartition 0) *ᵥ e₁) u ^ 2 = 22 := by
        rw [sum_twoBlockPartition_zero]
        simp only [subdomainRestriction_mulVec]
        rw [posOffDiagStiffness_localWeightDiag 0, posOffDiagStiffness_localWeightDiag 0]
        norm_num [e₁]
      have h1 : ∑ u : twoBlockPartition 1, localWeightDiag A (twoBlockPartition 1) u *
          (subdomainRestriction (twoBlockPartition 1) *ᵥ e₁) u ^ 2 = 24 := by
        rw [sum_twoBlockPartition_one]
        simp only [subdomainRestriction_mulVec]
        rw [posOffDiagStiffness_localWeightDiag 1, posOffDiagStiffness_localWeightDiag 1]
        norm_num [e₁]
      linarith
    rw [hAe₁, hSe₁] at hbd; linarith
  have hμ_lt_C : μ_c < C := by linarith
  have hΛ_pos : 0 < Λ := scaledMaxEigenvalue_pos hA_pd hS
  have hC_pos : 0 < C := by linarith
  have herr_gt : 1 - μ_c / Λ < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
    obtain ⟨hlt1, hK1, hKv⟩ := energyOpNorm_twoLevelErrorOp_lt_one_and_ciInf_le hA_pd hR W
    let v : Fin 4 → ℝ := ![1, 0, -1, 0]
    let Rtilde := dualSymmetrizedSmoother A R
    have hRtilde_pd : Rtilde.PosDef :=
      (posDef_symmetrizedSmoother_iff_dualSymmetrizedSmoother hA_pd R).mp hR
    have hconst_sub : ∀ i : Fin 2, ∀ u v : twoBlockPartition i,
        localEigenvector hA_pd.isHermitian.isSymm (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ u =
        localEigenvector hA_pd.isHermitian.isSymm (twoBlockPartition i)
          ⟨0, by rw [card_twoBlockPartition i]; decide⟩ v := fun i ↦ by
      fin_cases i
      · exact hspec0.2
      · exact hspec1.2
    obtain ⟨y₀, hy₀_eq, -⟩ := exists_min_energyQuad_sub_err hRtilde_pd.inv W v
    have hw_const := multiscaleProlongation_twoBlock_const hA_pd.isHermitian.isSymm hconst_sub y₀
    have hw_ne : v - W *ᵥ y₀ ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      have h01 := congrFun h0 1
      simp only [Pi.sub_apply, Pi.zero_apply, v, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h00 h01
      linarith [hw_const.1]
    have hS_lb : (23 / 2 : ℝ) ≤
        Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) (v - W *ᵥ y₀) := by
      rw [energyQuad_globalWeightMatrix, Fin.sum_univ_two,
        energyQuad_localWeightMatrix, energyQuad_localWeightMatrix]
      have h0 : ∑ u : twoBlockPartition 0, localWeightDiag A (twoBlockPartition 0) u *
          (subdomainRestriction (twoBlockPartition 0) *ᵥ (v - W *ᵥ y₀)) u ^ 2 ≥ 11 / 2 := by
        rw [sum_twoBlockPartition_zero]
        simp only [subdomainRestriction_mulVec, Pi.sub_apply]
        rw [posOffDiagStiffness_localWeightDiag 0, posOffDiagStiffness_localWeightDiag 0]
        have h01_eq : (W *ᵥ y₀) 0 = (W *ᵥ y₀) 1 := hw_const.1
        dsimp only [v]
        norm_num
        nlinarith [sq_nonneg ((W *ᵥ y₀) 0 - 1 / 2)]
      have h1 : ∑ u : twoBlockPartition 1, localWeightDiag A (twoBlockPartition 1) u *
          (subdomainRestriction (twoBlockPartition 1) *ᵥ (v - W *ᵥ y₀)) u ^ 2 ≥ 6 := by
        rw [sum_twoBlockPartition_one]
        simp only [subdomainRestriction_mulVec, Pi.sub_apply]
        rw [posOffDiagStiffness_localWeightDiag 1, posOffDiagStiffness_localWeightDiag 1]
        have h23_eq : (W *ᵥ y₀) 2 = (W *ᵥ y₀) 3 := hw_const.2
        dsimp only [v]
        norm_num
        nlinarith [sq_nonneg ((W *ᵥ y₀) 2 + 1 / 2)]
      linarith
    have hRtilde_gt := energyQuad_inv_dualSymmetrizedSmoother_dampedJacobi_gt hA_pd hS hw_ne
    have hAv : Matrix.energyQuad A v = 6 := by
      rw [Matrix.energyQuad_apply]; change dotProduct v (A *ᵥ v) = 6
      rw [posOffDiagStiffness_quad]; norm_num [v]
    have hK_gt : (23 / 24 : ℝ) * Λ < (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹ := by
      have hle_K := hKv v
      rw [← hy₀_eq, hAv] at hle_K
      have hmid : (23 / 4 : ℝ) * Λ ≤ (Λ / 2) *
          Matrix.energyQuad (globalWeightMatrix A twoBlockPartition) (v - W *ᵥ y₀) := by
        nlinarith
      have hlt6 : (23 / 4 : ℝ) * Λ <
          (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹ * 6 :=
        lt_of_le_of_lt hmid (lt_of_lt_of_le hRtilde_gt hle_K)
      linarith
    have hK_gt_half : Λ / 2 < (1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2)⁻¹ := by
      nlinarith
    have hden_pos : 0 < 1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
      have hnn := energyOpNorm_nonneg A (twoLevelErrorOp A R W)
      nlinarith
    have hinv_lt : 1 - energyOpNorm A (twoLevelErrorOp A R W) ^ 2 < 2 / Λ := by
      rw [lt_div_iff₀ hΛ_pos]
      have h1 := mul_lt_mul_of_pos_right hK_gt_half hden_pos
      rw [inv_mul_cancel₀ hden_pos.ne'] at h1
      linarith
    rw [hμ_eq]
    linarith
  have herr_gt_C : 1 - μ_c / C < energyOpNorm A (twoLevelErrorOp A R W) ^ 2 := by
    have hdiv : μ_c / Λ ≤ μ_c / C := div_le_div_of_nonneg_left (by linarith) hC_pos hC_le_Λ
    linarith
  exact ⟨posOffDiagBasis, twoBlockPartition, m, linearIndependent_of_posDef_galerkin hA_pd,
    fun j ↦ by fin_cases j <;> simp [posOffDiagBasis, legAntideriv_eval_one],
    hA_pd, isSubdomainPartition_twoBlockPartition, hS_pd, card_twoBlockPartition,
    fun i ↦ posSemidef_neumannModifiedMatrix (isSymm_localStiffness hA_symm _) (hloc_off i),
    hrow_nn, ⟨0, 2, by decide, by rw [galerkinStiffness_posOffDiagBasis]; norm_num⟩,
    hact, by linarith, hμ_lt_C, hC_le_Λ, herr_gt_C, herr_gt⟩

end GalerkinCounterexamples

end Papers.arxiv_2606_04864
