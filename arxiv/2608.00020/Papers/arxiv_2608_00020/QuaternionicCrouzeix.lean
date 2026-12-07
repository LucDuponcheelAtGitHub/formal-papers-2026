module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Quaternionic Kittaneh
   Numerical Radius Inequalities", arXiv:2608.00020, https://arxiv.org/abs/2608.00020v4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CrouzeixPalencia.Basic
public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Quaternion.CrouzeixProblem

import PaperLib.Analysis.CrouzeixPalencia.SpectralSet

/-!
# Complex Crouzeix--Palencia Bound and the Quaternionic Crouzeix Problem

This module formalizes Section 4 of K. Mahesh Krishna, *Quaternionic Kittaneh Numerical Radius
Inequalities* (`arXiv:2608.00020v4`, 2026):

* Unconditional proof of the complex matrix Crouzeix--Palencia inequality
  `‖p(M)‖ ≤ (1 + √2) * sup_{z ∈ W_ℂ(M)} |p(z)|` for every `d ∈ ℕ`, `M : Matrix (Fin d) (Fin d) ℂ`,
  and `p : Polynomial ℂ` (including the empty-matrix case `d = 0`).
* Canonical open-problem predicates `QuaternionicCrouzeixProblem` (existence of a universal
  dimension-free constant `R ≥ 0`) and `QuaternionicCrouzeixConjectureFour` (`R = 4`), together
  with equivalence to the positive-dimension unguarded-`R` formulation, the implication from
  `R = 4`, unconditional low-dimensional proofs (`d = 0` and `d = 1`), and the universal lower
  bound `1 ≤ R`.

## Main declarations

* `Papers.arxiv_2608_00020.crouzeix_palencia_complex_matrix`: the Crouzeix--Palencia
  `(1 + √2)` polynomial functional calculus inequality on `Matrix (Fin d) (Fin d) ℂ`.
* `Papers.arxiv_2608_00020.QuaternionicCrouzeixProblem`: the open problem asking for a
  dimension-free constant `R ≥ 0` bounding `(A.quatPolyEval p).quatOpNorm` by `R` times the
  uniform norm of `p` on `A.quatNumericalRange`.
* `Papers.arxiv_2608_00020.QuaternionicCrouzeixConjectureFour`: the conjectured specialization
  with universal constant `R = 4`.
* `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_iff_pos_dim`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixConjectureFour_iff_pos_dim`: equivalence with the
  positive-dimension (`0 < d`), unguarded-`R` formulation.
* `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_of_four`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_of_d_eq_zero`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_of_d_eq_one`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one`,
  `Papers.arxiv_2608_00020.one_le_of_quaternionicCrouzeixBound`: implication, low-dimensional
  cases, and constant lower bound.

## Source correspondence

* Source file: `KITTANEH.tex` (`arXiv:2608.00020v4`).
* Theorem 4.1 (`KITTANEH.tex:339-344`):
  `Papers.arxiv_2608_00020.crouzeix_palencia_complex_matrix`.
* Problem 4.2 (Quaternionic Crouzeix Problem and `R = 4` Conjecture, `KITTANEH.tex:353-360`):
  `Papers.arxiv_2608_00020.QuaternionicCrouzeixProblem`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_def`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_iff`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_iff_pos_dim`,
  `Papers.arxiv_2608_00020.QuaternionicCrouzeixConjectureFour`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixConjectureFour_def`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixConjectureFour_iff`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixConjectureFour_iff_pos_dim`,
  `Papers.arxiv_2608_00020.quaternionicCrouzeixProblem_of_four`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_of_d_eq_zero`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_of_d_eq_one`,
  `Papers.arxiv_2608_00020.quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one`,
  `Papers.arxiv_2608_00020.one_le_of_quaternionicCrouzeixBound`.

## Formalization Notes

* `QuaternionicCrouzeixProblem` explicitly records `0 ≤ R`, includes `d = 0` in `d : ℕ`, and
  evaluates `p : Polynomial ℍ` with left coefficients (`∑ c_k A^k` via `Matrix.quatPolyEval`).
  As shown in `quaternionicCrouzeixProblem_iff_pos_dim`, `one_le_of_quaternionicCrouzeixBound`,
  and `quatOpNorm_quatPolyEval_le_of_d_eq_zero`, both `0 ≤ R` and `d = 0` are equivalent to the
  unguarded positive-dimension (`0 < d`) formulation.
-/

public section

open Complex ContinuousLinearMap Polynomial Quaternion
open scoped InnerProductSpace Matrix.Norms.L2Operator Quaternion

namespace Papers.arxiv_2608_00020

section ComplexCrouzeixPalencia

private lemma numericalRange_toEuclideanCLM_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M).numericalRange = M.numericalRange := by
  ext z
  simp only [ContinuousLinearMap.mem_numericalRange_iff, Matrix.mem_numericalRange_iff,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ContinuousLinearMap.coe_coe]

private lemma toEuclideanCLM_aeval_eq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (p : Polynomial ℂ) :
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (Polynomial.aeval M p) =
      Polynomial.aeval (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M) p := by
  simpa using
    (Polynomial.aeval_algHom_apply
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).toAlgEquiv.toAlgHom M p).symm

/-- **Crouzeix--Palencia theorem for complex matrices**: for every `d ∈ ℕ`, every complex matrix
`M : Matrix (Fin d) (Fin d) ℂ`, and every polynomial `p : Polynomial ℂ`,
`‖Polynomial.aeval M p‖ ≤ (1 + √2) * Complex.uniformNormOn (fun z ↦ p.eval z) M.numericalRange`.
-/
theorem crouzeix_palencia_complex_matrix (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval M p‖ ≤
      (1 + Real.sqrt 2) * Complex.uniformNormOn (fun z ↦ p.eval z) M.numericalRange := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hzero : Polynomial.aeval M p = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero, M.numericalRange_eq_empty_of_isEmpty, Complex.uniformNormOn_def]
    simp
  · have : Nontrivial (EuclideanSpace ℂ (Fin d)) := by
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
      refine ⟨EuclideanSpace.single i0 1, 0, fun h ↦ ?_⟩
      simpa using congrArg (fun x : EuclideanSpace ℂ (Fin d) ↦ x.ofLp i0) h
    have hbound := ContinuousLinearMap.norm_aeval_le_crouzeixPalencia
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) M) p
    rwa [← toEuclideanCLM_aeval_eq M p, Matrix.l2_opNorm_toEuclideanCLM,
      numericalRange_toEuclideanCLM_eq M] at hbound

end ComplexCrouzeixPalencia

section QuaternionicCrouzeix

/-- **Quaternionic Crouzeix Problem**: existence of a universal dimension-free constant `R ≥ 0`
such that for every `d : ℕ`, every quaternionic matrix `A : Matrix (Fin d) (Fin d) ℍ`, and every
left-coefficient polynomial `p : Polynomial ℍ`,
`(A.quatPolyEval p).quatOpNorm ≤ R * quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange`. -/
def QuaternionicCrouzeixProblem : Prop :=
  Matrix.QuaternionicCrouzeixProblem

/-- Definitional unfolding of `QuaternionicCrouzeixProblem`. -/
theorem quaternionicCrouzeixProblem_def :
    QuaternionicCrouzeixProblem ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          R * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

@[simp, grind =]
theorem quaternionicCrouzeixProblem_iff :
    QuaternionicCrouzeixProblem ↔
      ∃ R : ℝ, 0 ≤ R ∧ ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          R * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

/-- **Quaternionic Crouzeix Constant-Four Conjecture**: the conjectured specialization of the
Quaternionic Crouzeix bound with universal constant `R = 4`. -/
def QuaternionicCrouzeixConjectureFour : Prop :=
  Matrix.QuaternionicCrouzeixConjectureFour

/-- Definitional unfolding of `QuaternionicCrouzeixConjectureFour`. -/
theorem quaternionicCrouzeixConjectureFour_def :
    QuaternionicCrouzeixConjectureFour ↔
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          4 * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

@[simp, grind =]
theorem quaternionicCrouzeixConjectureFour_iff :
    QuaternionicCrouzeixConjectureFour ↔
      ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          4 * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Iff.rfl

/-- The constant-`4` conjecture implies `QuaternionicCrouzeixProblem` with witness `R = 4`. -/
theorem quaternionicCrouzeixProblem_of_four (h : QuaternionicCrouzeixConjectureFour) :
    QuaternionicCrouzeixProblem :=
  Matrix.quaternionicCrouzeixProblem_of_four h

/-- Unconditional verification of the Quaternionic Crouzeix inequality in dimension `d = 0` for
every `0 ≤ R`. -/
theorem quatOpNorm_quatPolyEval_le_of_d_eq_zero {R : ℝ} (hR : 0 ≤ R)
    (A : Matrix (Fin 0) (Fin 0) ℍ) (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      R * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Matrix.quatOpNorm_quatPolyEval_le_of_d_eq_zero hR A p

/-- Unconditional verification of the Quaternionic Crouzeix inequality in dimension `d = 1` with
sharp constant `1`. -/
theorem quatOpNorm_quatPolyEval_le_of_d_eq_one (A : Matrix (Fin 1) (Fin 1) ℍ) (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Matrix.quatOpNorm_quatPolyEval_le_of_d_eq_one A p

/-- Unconditional verification of the constant-`4` Quaternionic Crouzeix bound in dimension
`d = 1`. -/
theorem quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one (A : Matrix (Fin 1) (Fin 1) ℍ)
    (p : Polynomial ℍ) :
    (A.quatPolyEval p).quatOpNorm ≤
      4 * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange :=
  Matrix.quatOpNorm_quatPolyEval_le_four_mul_of_d_eq_one A p

/-- Every admissible dimension-free Quaternionic Crouzeix constant `R` satisfies `1 ≤ R`. -/
theorem one_le_of_quaternionicCrouzeixBound {R : ℝ}
    (hR : ∀ (d : ℕ) (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
      (A.quatPolyEval p).quatOpNorm ≤
        R * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange) :
    1 ≤ R :=
  Matrix.one_le_of_quaternionicCrouzeixBound hR

/-- `QuaternionicCrouzeixProblem` is equivalent to the formulation without the explicit `0 ≤ R`
guard and restricted to positive matrix dimensions `0 < d`. -/
theorem quaternionicCrouzeixProblem_iff_pos_dim :
    QuaternionicCrouzeixProblem ↔
      ∃ R : ℝ, ∀ (d : ℕ), 0 < d → ∀ (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          R * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange := by
  constructor
  · rintro ⟨R, _, hR⟩
    exact ⟨R, fun d _ A p ↦ hR d A p⟩
  · rintro ⟨R, hR⟩
    have hR1 : 1 ≤ R := by
      let A1 : Matrix (Fin 1) (Fin 1) ℍ := 1
      have h1 := hR 1 Nat.one_pos A1 (Polynomial.C 1)
      have hnorm : (A1.quatPolyEval (Polynomial.C 1)).quatOpNorm = 1 := by
        rw [Matrix.quatPolyEval_C, map_one, Matrix.quatOpNorm_one]
      let x0 : PiLp 2 (fun _ : Fin 1 ↦ ℍ) := WithLp.toLp 2 (fun _ ↦ (1 : ℍ))
      have hx0 : ‖x0‖ = 1 := by
        have hsq : ‖x0‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [x0]
        nlinarith [norm_nonneg x0]
      have hq : Quaternion.hermitianInner x0 (A1.toQuatCLM x0) ∈ A1.quatNumericalRange :=
        ContinuousLinearMap.hermitianInner_mem_quatNumericalRange A1.toQuatCLM hx0
      have hbdd : BddAbove ((fun w : ℍ ↦ ‖(Polynomial.C (1 : ℍ)).eval w‖) ''
          A1.quatNumericalRange) :=
        ⟨1, by rintro _ ⟨w, _, rfl⟩; simp⟩
      have hunif : Matrix.quatUniformNormOn (fun z : ℍ ↦ (Polynomial.C (1 : ℍ)).eval z)
          A1.quatNumericalRange = 1 := by
        refine le_antisymm
          (Matrix.quatUniformNormOn_le_of_forall_le zero_le_one fun w _ ↦ by simp) ?_
        simpa using Matrix.norm_le_quatUniformNormOn_of_bddAbove hq hbdd
      rw [hnorm, hunif, mul_one] at h1
      exact h1
    refine ⟨R, le_trans zero_le_one hR1, fun d A p ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact quatOpNorm_quatPolyEval_le_of_d_eq_zero (le_trans zero_le_one hR1) A p
    · exact hR d hd A p

/-- `QuaternionicCrouzeixConjectureFour` is equivalent to its restriction to positive matrix
dimensions `0 < d`. -/
theorem quaternionicCrouzeixConjectureFour_iff_pos_dim :
    QuaternionicCrouzeixConjectureFour ↔
      ∀ (d : ℕ), 0 < d → ∀ (A : Matrix (Fin d) (Fin d) ℍ) (p : Polynomial ℍ),
        (A.quatPolyEval p).quatOpNorm ≤
          4 * Matrix.quatUniformNormOn (fun z ↦ p.eval z) A.quatNumericalRange := by
  constructor
  · intro h d _ A p
    exact h d A p
  · intro h d A p
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact quatOpNorm_quatPolyEval_le_of_d_eq_zero (by norm_num) A p
    · exact h d hd A p

end QuaternionicCrouzeix

end Papers.arxiv_2608_00020
