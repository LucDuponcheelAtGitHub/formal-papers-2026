module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Malinzi, Amina Eladdadi, Rachid
   Ouifki, Raluca Eftimie, Anotida Madzvamuse, Helen M. Byrne, "A Predictive Model for
   Synergistic Oncolytic Virotherapy: Unveiling the Ping-Pong Mechanism and Optimal Timing of
   Combined Vesicular Stomatitis and Vaccinia Viruses", arXiv:2601.10405 (v1),
   https://arxiv.org/abs/2601.10405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2601_10405.CombinedJacobian
public import Papers.arxiv_2601_10405.MonotherapyVV
public import Papers.arxiv_2601_10405.MonotherapyVSV
public import Papers.arxiv_2601_10405.ReproductionNumbers
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Boundary Equilibria, Transverse Viral Invasion, and Stability of the 5D Combined Model

This module formalizes the boundary equilibrium structure, exact $5 \times 5$ Jacobian matrices,
block-triangular characteristic polynomial factorizations, transverse viral invasion reproduction
numbers, Routh–Hurwitz and Poincaré–Lyapunov nonlinear local exponential stability criteria, and
sharp stability counterexamples for the 5-dimensional dimensionless QSSA combined Vaccinia Virus
(VV) and Vesicular Stomatitis Virus (VSV) virotherapy model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.combinedX0`, `Papers.arxiv_2601_10405.combinedJacobianX0`,
  `Papers.arxiv_2601_10405.charpoly_combinedJacobianX0`,
  `Papers.arxiv_2601_10405.not_isHurwitzStable_combinedJacobianX0`,
  `Papers.arxiv_2601_10405.exists_trajectory_escape_combinedX0`, and
  `Papers.arxiv_2601_10405.not_lyapunovStable_combinedX0`: Tumor-free equilibrium
  $X^3_0 = (0, 0, 0, 0, 0)$, lower-triangular Jacobian, factored characteristic polynomial, and
  both linearized and nonlinear Lyapunov instability.
* `Papers.arxiv_2601_10405.combinedX1`, `Papers.arxiv_2601_10405.combinedJacobianX1`,
  `Papers.arxiv_2601_10405.charpoly_combinedJacobianX1`,
  `Papers.arxiv_2601_10405.isHurwitzStable_combinedJacobianX1_iff_treatmentFailure`, and
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_combinedX1`: Tumor-dominant equilibrium
  $X^3_1 = (1, 0, 0, 0, 0)$, factored characteristic polynomial, equivalence with
  `IsTreatmentFailureRegime p`, and nonlinear local exponential stability.
* `Papers.arxiv_2601_10405.vsvInvasionBlock`, `Papers.arxiv_2601_10405.vsvInvasionR0`,
  `Papers.arxiv_2601_10405.charpoly_qssaJacobianAt_embedVVOnly`,
  `Papers.arxiv_2601_10405.isHurwitzStable_qssaJacobianAt_embedVVOnly_iff`,
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_embedVVOnly`,
  `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
  `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_strongSynergy_hurwitz5D`, and
  `Papers.arxiv_2601_10405.not_forall_pos_vvOnlyEquilibrium_hurwitz5D`: Embedded VV-only
  boundary equilibrium $X^1_c$, transverse VSV invasion analysis, repaired 5D stability, and
  witnesses/disproofs for transverse invasion instability and strong-synergy exclusion.
* `Papers.arxiv_2601_10405.vvInvasionBlock`, `Papers.arxiv_2601_10405.vvInvasionR0`,
  `Papers.arxiv_2601_10405.charpoly_qssaJacobianAt_embedVSVOnly`,
  `Papers.arxiv_2601_10405.isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff`,
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_embedVSVOnly`,
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_strongSynergy_hurwitz5D`,
  `Papers.arxiv_2601_10405.not_forall_pos_vsvOnlyEquilibrium_hurwitz5D`, and
  `Papers.arxiv_2601_10405.not_forall_strongSynergy_monotherapyBoundary_unstable`: Parallel 5D
  boundary stability and transverse VV invasion theory for $X^2_c = (y_u^*, 0, y_2^*, 0, x_2^*)$.

## Source correspondence

* Section 4.2.3, Theorem 4(1)–(4), and Appendix D.4 of `arXiv:2601.10405v1`.

## Formalization Notes

* In Appendix D.4 of `arXiv:2601.10405v1`, $J(E^3_1)$ displays $0$
  at entry $(0, 2)$ rather than $-1$ (`combinedJacobianX1`); since column $0$ vanishes below row
  $0$, this display discrepancy does not affect the characteristic polynomial of $X^3_1$.
* Theorem 4(3)–(4) (`Main_file.tex:498-499`) and Appendix D.4
  (`Main_file.tex:1309, 1313`) of `arXiv:2601.10405v1` state
  that $X^1_c$ and $X^2_c$ are locally asymptotically stable in 5D whenever $\mathcal{R}_0^1 > 1$
  (resp. $\mathcal{R}_0^2 > 1$) and unstable whenever both hold. In fact 5D Hurwitz stability
  requires 3D Routh–Hurwitz stability plus subthreshold transverse invasion
  (`exists_pos_vvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
  `exists_pos_vsvOnlyEquilibrium_hurwitz3D_not_hurwitz5D`,
  `not_forall_pos_vvOnlyEquilibrium_hurwitz5D`,
  `not_forall_pos_vsvOnlyEquilibrium_hurwitz5D`), while $X^1_c$ or $X^2_c$ can remain
  5D-Hurwitz-stable inside `IsStrongSynergyRegime p` via tumor-depletion exclusion
  (`exists_pos_vvOnlyEquilibrium_strongSynergy_hurwitz5D`,
  `exists_pos_vsvOnlyEquilibrium_strongSynergy_hurwitz5D`,
  `not_forall_strongSynergy_monotherapyBoundary_unstable`).
-/

public section

open Matrix
open Polynomial (C aeval)

namespace Papers.arxiv_2601_10405

/-! ### Shared Block-Triangular and Transverse Invasion Helpers -/

private theorem qssaJacobianAt_eq (p : NondimParams) (Y : Fin 5 → ℝ) :
    qssaJacobianAt p Y =
      let D₁ := p.κ₁ + Y 0 + Y 1 + Y 2; let D₂ := p.κ₂ + Y 0 + Y 1 + Y 2
      let T := p.θ₂ + Y 1; let S := 1 + (p.θ₁ / T) * Y 2; let β₂eff := p.β₂ / S
      let d₁₀ := p.β₁ * Y 3 * (p.κ₁ + Y 1 + Y 2) / D₁ ^ 2
      let d₁₁ := -p.β₁ * (Y 0 * Y 3) / D₁ ^ 2; let d₁₂ := -p.β₁ * (Y 0 * Y 3) / D₁ ^ 2
      let d₁₃ := p.β₁ * Y 0 / D₁; let d₂₀ := β₂eff * Y 4 * (p.κ₂ + Y 1 + Y 2) / D₂ ^ 2
      let d₂₁ := (p.β₂ * p.θ₁ * Y 2 / (S ^ 2 * T ^ 2)) * (Y 0 * Y 4) / D₂ -
        β₂eff * (Y 0 * Y 4) / D₂ ^ 2
      let d₂₂ := -(p.β₂ * p.θ₁ / (S ^ 2 * T)) * (Y 0 * Y 4) / D₂ - β₂eff * (Y 0 * Y 4) / D₂ ^ 2
      let d₂₄ := β₂eff * Y 0 / D₂
      Matrix.of
        ![![1 - 2 * Y 0 - Y 1 - Y 2 - d₁₀ - d₂₀, -Y 0 - d₁₁ - d₂₁, -Y 0 - d₁₂ - d₂₂, -d₁₃, -d₂₄],
          ![d₁₀, d₁₁ - p.a₁, d₁₂, d₁₃, 0], ![d₂₀, d₂₁, d₂₂ - p.a₂, 0, d₂₄],
          ![-d₁₀, p.b₁ - d₁₁, -d₁₂, -d₁₃ - p.δ₁, 0],
          ![-d₂₀, -d₂₁, p.b₂ - d₂₂, 0, -d₂₄ - p.δ₂]] := rfl

private theorem vvOnlyJacobianAt_eq (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyJacobianAt p X =
      let D := p.κ₁ + X 0 + X 1; let d₀ := p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2
      let d₁ := -p.β₁ * (X 0 * X 2) / D ^ 2; let d₂ := p.β₁ * X 0 / D
      Matrix.of ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
        ![d₀, d₁ - p.a₁, d₂], ![-d₀, p.b₁ - d₁, -d₂ - p.δ₁]] := rfl

private theorem vsvOnlyJacobianAt_eq (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyJacobianAt p X =
      let c := p.θ₁ / p.θ₂; let S := 1 + c * X 1; let D := p.κ₂ + X 0 + X 1
      let d₀ := (p.β₂ / S) * X 2 * (p.κ₂ + X 1) / D ^ 2
      let d₁ := -(p.β₂ * c / S ^ 2) * (X 0 * X 2) / D - (p.β₂ / S) * (X 0 * X 2) / D ^ 2
      let d₂ := (p.β₂ / S) * X 0 / D
      Matrix.of ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
        ![d₀, d₁ - p.a₂, d₂], ![-d₀, p.b₂ - d₁, -d₂ - p.δ₂]] := rfl

private theorem vvOnlyJacobianX0_eq (p : NondimParams) :
    vvOnlyJacobianX0 p = Matrix.of ![![1, 0, 0], ![0, -p.a₁, 0], ![0, p.b₁, -p.δ₁]] := rfl

private theorem vvOnlyJacobianX1_eq (p : NondimParams) :
    vvOnlyJacobianX1 p = Matrix.of ![![-1, -1, -p.β₁ / (p.κ₁ + 1)],
      ![0, -p.a₁, p.β₁ / (p.κ₁ + 1)], ![0, p.b₁, -p.β₁ / (p.κ₁ + 1) - p.δ₁]] := rfl

private def permVV : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inl 2 => 3 | Sum.inr 0 => 2 | Sum.inr 1 => 4
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0 | 3 => Sum.inl 2 | 4 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

private def permVSV : Fin 3 ⊕ Fin 2 ≃ Fin 5 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inl 2 => 4 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1 | 4 => Sum.inl 2
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

private lemma charpoly_of_perm_blocks (e : Fin 3 ⊕ Fin 2 ≃ Fin 5) (M : Matrix (Fin 5) (Fin 5) ℝ)
    (B₁₁ : Matrix (Fin 3) (Fin 3) ℝ) (B₂₂ : Matrix (Fin 2) (Fin 2) ℝ)
    (h₁₁ : ∀ i j, M (e (Sum.inl i)) (e (Sum.inl j)) = B₁₁ i j)
    (h₂₁ : ∀ i j, M (e (Sum.inr i)) (e (Sum.inl j)) = 0)
    (h₂₂ : ∀ i j, M (e (Sum.inr i)) (e (Sum.inr j)) = B₂₂ i j) :
    M.charpoly = B₁₁.charpoly * B₂₂.charpoly := by
  let B₁₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ M (e (Sum.inl i)) (e (Sum.inr j))
  have hreindex : Matrix.reindex e.symm e.symm M = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    ext x y; rcases x with i | i <;> rcases y with j | j <;> simp [B₁₂, h₁₁, h₂₁, h₂₂]
  rw [← Matrix.charpoly_reindex e.symm M, hreindex, Matrix.charpoly_fromBlocks_zero₂₁]

private lemma isHurwitzStable_iff_of_charpoly_eq_mul
    {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    {M : Matrix ι ι ℝ} {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (hchar : M.charpoly = M₁.charpoly * M₂.charpoly) :
    M.IsHurwitzStable ↔ M₁.IsHurwitzStable ∧ M₂.IsHurwitzStable := by
  simp only [Matrix.isHurwitzStable_iff, hchar, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨h₁, h₂⟩ z hz ↦ hz.elim (h₁ z) (h₂ z)⟩

private noncomputable def invasionBlockAux (a β b δ κ u y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-a, β * u / (κ + u + y)], ![b, -β * u / (κ + u + y) - δ]]

private lemma isHurwitzStable_invasionBlockAux_iff {a β b δ κ u y : ℝ}
    (ha : 0 < a) (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 < κ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    (invasionBlockAux a β b δ κ u y).IsHurwitzStable ↔
      b * β * u < a * (δ * (κ + u + y) + β * u) := by
  set D := κ + u + y; have hD : 0 < D := by dsimp [D]; linarith
  have htr : (invasionBlockAux a β b δ κ u y).trace < 0 := by
    rw [Matrix.trace_fin_two]
    simp only [invasionBlockAux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : 0 ≤ β * u / D := by positivity
    have : -β * u / D = -(β * u / D) := by ring
    change -a + (-β * u / D - δ) < 0; linarith
  have hdet : (invasionBlockAux a β b δ κ u y).det = (a * (δ * D + β * u) - b * β * u) / D := by
    rw [Matrix.det_fin_two]
    simp only [invasionBlockAux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    change -a * (-β * u / D - δ) - β * u / D * b = (a * (δ * D + β * u) - b * β * u) / D
    field_simp [hD.ne']; ring
  rw [Matrix.isHurwitzStable_fin_two_iff, hdet]
  exact ⟨fun ⟨_, hd⟩ ↦ by linarith [(div_pos_iff_of_pos_right hD).mp hd],
    fun hlt ↦ ⟨htr, div_pos (by linarith) hD⟩⟩

private lemma invasionR0_lt_aux {a b β δ κ u y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β) (hδ : 0 < δ) (hκ : 0 < κ)
    (hu_pos : 0 < u) (hu_lt : u < 1) (hy : 0 ≤ y) :
    b * β * u / (a * (δ * (κ + u + y) + β * u)) < b * β / (a * (δ + β + δ * κ)) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : b * β * (a * (δ * (κ + u + y) + β * u)) - b * β * u * (a * (δ + β + δ * κ)) =
      a * b * β * δ * (κ * (1 - u) + y) := by ring
  have hpos : 0 < a * b * β * δ * (κ * (1 - u) + y) := by
    have : 0 < 1 - u := sub_pos.mpr hu_lt; positivity
  linarith

/-! ### Section 1: Tumor-Free Equilibrium $X^3_0 = (0, 0, 0, 0, 0)$ -/

/-- Tumor-free equilibrium state $X^3_0 = (0, 0, 0, 0, 0)$ of the 5D combined QSSA model. -/
@[expose]
def combinedX0 : Fin 5 → ℝ := 0
/-- Definitional unfolding of `combinedX0`. -/
theorem combinedX0_def : combinedX0 = (0 : Fin 5 → ℝ) := rfl
@[simp, grind =] theorem combinedX0_apply (i : Fin 5) : combinedX0 i = 0 := rfl
@[simp, grind =] theorem embedVVOnly_vvOnlyX0 : embedVVOnly vvOnlyX0 = combinedX0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem embedVSVOnly_vsvOnlyX0 : embedVSVOnly vsvOnlyX0 = combinedX0 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem qssaVectorField_combinedX0 (p : NondimParams) :
    qssaVectorField p combinedX0 = 0 := qssaVectorField_zero p

/-- Lower-triangular $5 \times 5$ Jacobian matrix of `qssaVectorField p` at $X^3_0 = 0$. -/
@[expose]
noncomputable def combinedJacobianX0 (p : NondimParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 0, 0], ![0, -p.a₁, 0, 0, 0], ![0, 0, -p.a₂, 0, 0],
    ![0, p.b₁, 0, -p.δ₁, 0], ![0, 0, p.b₂, 0, -p.δ₂]]

/-- Definitional unfolding of `combinedJacobianX0`. -/
theorem combinedJacobianX0_def (p : NondimParams) :
    combinedJacobianX0 p = Matrix.of ![![1, 0, 0, 0, 0], ![0, -p.a₁, 0, 0, 0],
      ![0, 0, -p.a₂, 0, 0], ![0, p.b₁, 0, -p.δ₁, 0], ![0, 0, p.b₂, 0, -p.δ₂]] := rfl

@[simp, grind =] theorem qssaJacobianAt_combinedX0 (p : NondimParams) :
    qssaJacobianAt p combinedX0 = combinedJacobianX0 p := by
  rw [qssaJacobianAt_eq, combinedJacobianX0_def]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exact Fréchet derivative of `qssaVectorField p` at $X^3_0$ when $\kappa_1, \kappa_2, \theta_2$
are nonzero. -/
theorem hasFDerivAt_qssaVectorField_combinedX0 (p : NondimParams)
    (hκ₁ : p.κ₁ ≠ 0) (hκ₂ : p.κ₂ ≠ 0) (hθ₂ : p.θ₂ ≠ 0) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (combinedJacobianX0 p).mulVecLin) combinedX0 := by
  rw [← qssaJacobianAt_combinedX0]
  exact hasFDerivAt_qssaVectorField_at p combinedX0
    (by simpa using hκ₁) (by simpa using hκ₂) (by simpa using hθ₂) (by simp)

/-- Fréchet derivative of `qssaVectorField p` at `combinedX0` under `p.IsPositive`. -/
theorem hasFDerivAt_qssaVectorField_combinedX0_of_isPositive {p : NondimParams}
    (hp : p.IsPositive) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (combinedJacobianX0 p).mulVecLin) combinedX0 :=
  hasFDerivAt_qssaVectorField_combinedX0 p hp.κ₁_pos.ne' hp.κ₂_pos.ne' hp.θ₂_pos.ne'

/-- Factored characteristic polynomial of `combinedJacobianX0 p` at $X^3_0$:
$(\lambda - 1)(\lambda + a_1)(\lambda + a_2)(\lambda + \delta_1)(\lambda + \delta_2)$. -/
theorem charpoly_combinedJacobianX0 (p : NondimParams) :
    (combinedJacobianX0 p).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + C p.a₁) * (Polynomial.X + C p.a₂) *
        (Polynomial.X + C p.δ₁) * (Polynomial.X + C p.δ₂) := by
  let B₂₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-p.a₂, 0], ![p.b₂, -p.δ₂]]
  have hchar := charpoly_of_perm_blocks permVV (combinedJacobianX0 p) (vvOnlyJacobianX0 p) B₂₂
    (fun i j ↦ by
      rw [combinedJacobianX0_def, vvOnlyJacobianX0_eq]; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by rw [combinedJacobianX0_def]; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by rw [combinedJacobianX0_def]; fin_cases i <;> fin_cases j <;> rfl)
  have hchar₁ : (vvOnlyJacobianX0 p).charpoly =
      (Polynomial.X - 1) * (Polynomial.X + C p.a₁) * (Polynomial.X + C p.δ₁) := by
    rw [vvOnlyJacobianX0_eq, Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three,
      Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul, map_neg, map_one, map_zero]
    ring
  have hchar₂ : B₂₂.charpoly = (Polynomial.X + C p.a₂) * (Polynomial.X + C p.δ₂) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [B₂₂, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_sub,
      map_mul, map_neg, map_zero]
    ring
  rw [hchar, hchar₁, hchar₂]; ring

/-- Eigenvalue characterization of `combinedJacobianX0 p` over $\mathbb{C}$: its roots are
precisely $1, -a_1, -a_2, -\delta_1, -\delta_2$. -/
theorem aeval_charpoly_combinedJacobianX0_eq_zero_iff (p : NondimParams) (z : ℂ) :
    aeval z (combinedJacobianX0 p).charpoly = 0 ↔
      z = 1 ∨ z = -p.a₁ ∨ z = -p.a₂ ∨ z = -p.δ₁ ∨ z = -p.δ₂ := by
  rw [charpoly_combinedJacobianX0]
  simp only [map_mul, map_sub, map_add, map_one, Polynomial.aeval_X, Polynomial.aeval_C,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  change ((((z = 1 ∨ z = -↑p.a₁) ∨ z = -↑p.a₂) ∨ z = -↑p.δ₁) ∨ z = -↑p.δ₂) ↔ _; tauto

/-- The Jacobian matrix `combinedJacobianX0 p` at $X^3_0$ has positive eigenvalue $\lambda = 1$. -/
theorem eigenvalue_one_combinedJacobianX0 (p : NondimParams) :
    aeval (1 : ℂ) (combinedJacobianX0 p).charpoly = 0 :=
  (aeval_charpoly_combinedJacobianX0_eq_zero_iff p 1).mpr (Or.inl rfl)

/-- Unconditional Hurwitz instability of the tumor-free equilibrium $X^3_0 = (0, 0, 0, 0, 0)$. -/
theorem not_isHurwitzStable_combinedJacobianX0 (p : NondimParams) :
    ¬ (combinedJacobianX0 p).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]; intro h
  have h1 := h (1 : ℂ) (eigenvalue_one_combinedJacobianX0 p); norm_num at h1

/-! ### Section 2: Tumor-Dominant Equilibrium $X^3_1 = (1, 0, 0, 0, 0)$ -/

/-- Tumor-dominant virus-free equilibrium state $X^3_1 = (1, 0, 0, 0, 0)$ of the 5D QSSA model. -/
@[expose]
def combinedX1 : Fin 5 → ℝ := mkQssaState 1 0 0 0 0
/-- Definitional unfolding of `combinedX1`. -/
theorem combinedX1_def : combinedX1 = mkQssaState 1 0 0 0 0 := rfl
@[simp, grind =] theorem combinedX1_zero : combinedX1 0 = 1 := rfl
@[simp, grind =] theorem combinedX1_one : combinedX1 1 = 0 := rfl
@[simp, grind =] theorem combinedX1_two : combinedX1 2 = 0 := rfl
@[simp, grind =] theorem combinedX1_three : combinedX1 3 = 0 := rfl
@[simp, grind =] theorem combinedX1_four : combinedX1 4 = 0 := rfl
@[simp, grind =] theorem embedVVOnly_vvOnlyX1 : embedVVOnly vvOnlyX1 = combinedX1 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem embedVSVOnly_vsvOnlyX1 : embedVSVOnly vsvOnlyX1 = combinedX1 := by
  ext i; fin_cases i <;> rfl
@[simp, grind =] theorem qssaVectorField_combinedX1 (p : NondimParams) :
    qssaVectorField p combinedX1 = 0 := qssaVectorField_tumorDominant p

private noncomputable def logisticEscape5D (u₀ t : ℝ) : ℝ :=
  u₀ * Real.exp t / (1 - u₀ + u₀ * Real.exp t)

private lemma logisticEscape5D_pos {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < logisticEscape5D u₀ t := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  exact div_pos (mul_pos hu₀.1 (Real.exp_pos t)) hden

private lemma logisticEscape5D_lt_one {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    logisticEscape5D u₀ t < 1 := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  rw [logisticEscape5D, div_lt_one hden]
  linarith [hu₀.2]

private lemma logisticEscape5D_zero (u₀ : ℝ) : logisticEscape5D u₀ 0 = u₀ := by
  simp [logisticEscape5D, Real.exp_zero]

private lemma hasDerivAt_logisticEscape5D {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (logisticEscape5D u₀)
      (logisticEscape5D u₀ t * (1 - logisticEscape5D u₀ t)) t := by
  have hden : 1 - u₀ + u₀ * Real.exp t ≠ 0 := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  have hnum : HasDerivAt (fun s ↦ u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul u₀
  have hden' : HasDerivAt (fun s ↦ 1 - u₀ + u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    hnum.const_add (1 - u₀)
  refine (hnum.div hden' hden).congr_deriv ?_
  simp only [logisticEscape5D]
  field_simp [hden]

private lemma tendsto_logisticEscape5D {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (logisticEscape5D u₀) Filter.atTop (nhds 1) := by
  have heq : logisticEscape5D u₀ = fun t ↦ u₀ / ((1 - u₀) * Real.exp (-t) + u₀) := by
    ext t
    rw [logisticEscape5D, Real.exp_neg]
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp [hexp]
  rw [heq]
  have hden :
      Filter.Tendsto (fun t ↦ (1 - u₀) * Real.exp (-t) + u₀) Filter.atTop (nhds u₀) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - u₀)).add_const u₀)
  have hlim := (tendsto_const_nhds (x := u₀)).div hden hu₀.1.ne'
  simpa [Pi.div_def, div_self hu₀.1.ne'] using hlim

private lemma norm_mkQssaState_zero_rest (u : ℝ) : ‖mkQssaState u 0 0 0 0‖ = |u| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg u)]
    intro i; fin_cases i <;> simp
  · simpa using norm_le_pi_norm (mkQssaState u 0 0 0 0) 0

/-- Explicit nonlinear trajectory divergence from the tumor-free 5D equilibrium
$X^3_0 = (0, 0, 0, 0, 0)$ (Theorem 4(1), `Main_file.tex:496`): for any positive parameter set
`hp : p.IsPositive`, any perturbation bound `δ > 0`, and any escape radius `r ∈ (0, 1)`, there
exists a global solution `x : ℝ → Fin 5 → ℝ` of `qssaVectorField p` remaining inside the invariant
biological domain $\Omega(p) = \mathrm{boundedDomain}\;p$ with `0 < ‖x 0 - combinedX0‖ < δ` that
converges to $X^3_1 = (1, 0, 0, 0, 0)$ as $t \to \infty$ and escapes the $r$-ball around $X^3_0$
(`∀ t ≥ T, r ≤ ‖x t - combinedX0‖`). -/
theorem exists_trajectory_escape_combinedX0 {p : NondimParams} (hp : p.IsPositive)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : ℝ → Fin 5 → ℝ,
      (∀ t : ℝ, HasDerivAt x (qssaVectorField p (x t)) t) ∧
      (∀ t : ℝ, x t ∈ boundedDomain p) ∧
      0 < ‖x 0 - combinedX0‖ ∧ ‖x 0 - combinedX0‖ < δ ∧
      Filter.Tendsto x Filter.atTop (nhds combinedX1) ∧
      ∃ T ≥ (0 : ℝ), ∀ t ≥ T, r ≤ ‖x t - combinedX0‖ := by
  let u₀ : ℝ := min (δ / 2) (1 / 2)
  have hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (half_pos hδ) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let x : ℝ → Fin 5 → ℝ := fun t ↦ mkQssaState (logisticEscape5D u₀ t) 0 0 0 0
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    let v := mkQssaState (logisticEscape5D u₀ t * (1 - logisticEscape5D u₀ t)) (0 : ℝ) 0 0 0
    have hvf : qssaVectorField p (x t) = v := by
      ext i; fin_cases i <;> simp [x, v]
    rw [hvf, hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt x
        (ContinuousLinearMap.pi fun i : Fin 5 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) t := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact (hasDerivAt_logisticEscape5D hu₀ t).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
    have hclm : ContinuousLinearMap.pi (fun i : Fin 5 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) =
        ContinuousLinearMap.toSpanSingleton ℝ v := by
      apply ContinuousLinearMap.ext_ring; funext i; simp
    rw [← hclm]
    exact hpi
  · intro t
    rw [mem_boundedDomain_iff_coords]
    have hpos := logisticEscape5D_pos hu₀ t
    have hlt := logisticEscape5D_lt_one hu₀ t
    refine ⟨fun i ↦ ?_, by simpa [x] using hlt.le, ?_, ?_⟩
    · fin_cases i <;> simp [x, hpos.le]
    · simp only [x, mkQssaState_three]
      exact div_nonneg hp.b₁_pos.le hp.δ₁_pos.le
    · simp only [x, mkQssaState_four]
      exact div_nonneg hp.b₂_pos.le hp.δ₂_pos.le
  · simp [x, combinedX0, logisticEscape5D_zero, norm_mkQssaState_zero_rest,
      abs_of_pos hu₀.1, hu₀.1]
  · simp only [x, combinedX0, sub_zero, logisticEscape5D_zero, norm_mkQssaState_zero_rest,
      abs_of_pos hu₀.1]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa [x, combinedX1] using tendsto_logisticEscape5D hu₀
    · simp [x, combinedX1]
    · simp [x, combinedX1]
    · simp [x, combinedX1]
    · simp [x, combinedX1]
  · obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_logisticEscape5D hu₀).eventually (Ioi_mem_nhds hr.2))
    refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have hpos := (logisticEscape5D_pos hu₀ t).le
    have hgt : r < logisticEscape5D u₀ t := hT₀ t (le_trans (le_max_left _ _) ht)
    simpa [x, combinedX0, norm_mkQssaState_zero_rest, abs_of_nonneg hpos] using hgt.le

/-- Nonlinear Lyapunov instability of the tumor-free 5D equilibrium $X^3_0 = (0, 0, 0, 0, 0)$
(Theorem 4(1), `Main_file.tex:496`): for every radius $r \in (0, 1)$, no $\delta > 0$ keeps all
trajectories in $\Omega(p) = \mathrm{boundedDomain}\;p$ starting within $\delta$ of $X^3_0$
inside the $r$-ball around $X^3_0$ for all $t \ge 0$. -/
theorem not_lyapunovStable_combinedX0 {p : NondimParams} (hp : p.IsPositive)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ δ > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (qssaVectorField p (x t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), x t ∈ boundedDomain p) →
        ‖x 0 - combinedX0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - combinedX0‖ < r := by
  rintro ⟨δ, hδ, hstab⟩
  obtain ⟨x, hderiv, hdom, _, hx0, _, T, hT0, hT⟩ :=
    exists_trajectory_escape_combinedX0 hp hδ hr
  have hcont : ContinuousOn x (Set.Ici 0) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hderivWithin : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (qssaVectorField p (x t)) (Set.Ici 0) t :=
    fun t _ ↦ (hderiv t).hasDerivWithinAt
  have hdom' : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ boundedDomain p := fun t _ ↦ hdom t
  have hlt := hstab x hcont hderivWithin hdom' hx0 T hT0
  exact absurd (hT T le_rfl) (not_le_of_gt hlt)

/-- Explicit $5 \times 5$ Jacobian matrix of `qssaVectorField p` at $X^3_1 = (1, 0, 0, 0, 0)$.
Entry $(0, 2)$ equals $-1$; the display matrix $J(E^3_1)$ in
Appendix D.4 prints $0$ at $(0, 2)$, which does not affect the characteristic
polynomial since column $0$ vanishes below row $0$. -/
@[expose]
noncomputable def combinedJacobianX1 (p : NondimParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![-1, -1, -1, -p.β₁ / (p.κ₁ + 1), -p.β₂ / (p.κ₂ + 1)],
    ![0, -p.a₁, 0, p.β₁ / (p.κ₁ + 1), 0], ![0, 0, -p.a₂, 0, p.β₂ / (p.κ₂ + 1)],
    ![0, p.b₁, 0, -p.β₁ / (p.κ₁ + 1) - p.δ₁, 0], ![0, 0, p.b₂, 0, -p.β₂ / (p.κ₂ + 1) - p.δ₂]]

/-- Definitional unfolding of `combinedJacobianX1`. -/
theorem combinedJacobianX1_def (p : NondimParams) :
    combinedJacobianX1 p = Matrix.of ![![-1, -1, -1, -p.β₁ / (p.κ₁ + 1), -p.β₂ / (p.κ₂ + 1)],
      ![0, -p.a₁, 0, p.β₁ / (p.κ₁ + 1), 0], ![0, 0, -p.a₂, 0, p.β₂ / (p.κ₂ + 1)],
      ![0, p.b₁, 0, -p.β₁ / (p.κ₁ + 1) - p.δ₁, 0],
      ![0, 0, p.b₂, 0, -p.β₂ / (p.κ₂ + 1) - p.δ₂]] := rfl

@[simp, grind =] theorem qssaJacobianAt_combinedX1 (p : NondimParams) :
    qssaJacobianAt p combinedX1 = combinedJacobianX1 p := by
  rw [qssaJacobianAt_eq, combinedJacobianX1_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]; norm_num

/-- Exact Fréchet derivative of `qssaVectorField p` at $X^3_1 = (1, 0, 0, 0, 0)$ whenever
$\kappa_1 + 1 \neq 0$, $\kappa_2 + 1 \neq 0$, and $\theta_2 \neq 0$. -/
theorem hasFDerivAt_qssaVectorField_combinedX1 (p : NondimParams)
    (hκ₁ : p.κ₁ + 1 ≠ 0) (hκ₂ : p.κ₂ + 1 ≠ 0) (hθ₂ : p.θ₂ ≠ 0) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (combinedJacobianX1 p).mulVecLin) combinedX1 := by
  rw [← qssaJacobianAt_combinedX1]
  exact hasFDerivAt_qssaVectorField_at p combinedX1
    (by simpa using hκ₁) (by simpa using hκ₂) (by simpa using hθ₂) (by simp)

/-- Fréchet derivative of `qssaVectorField p` at `combinedX1` under `p.IsPositive`. -/
theorem hasFDerivAt_qssaVectorField_combinedX1_of_isPositive {p : NondimParams}
    (hp : p.IsPositive) :
    HasFDerivAt (qssaVectorField p)
      (LinearMap.toContinuousLinearMap (combinedJacobianX1 p).mulVecLin) combinedX1 :=
  hasFDerivAt_qssaVectorField_combinedX1 p
    (by linarith [hp.κ₁_pos]) (by linarith [hp.κ₂_pos]) hp.θ₂_pos.ne'

private lemma charpoly_combinedJacobianX1_blocks (p : NondimParams) :
    (combinedJacobianX1 p).charpoly =
      (vvOnlyJacobianX1 p).charpoly *
        (invasionBlockAux p.a₂ p.β₂ p.b₂ p.δ₂ p.κ₂ 1 0).charpoly := by
  refine charpoly_of_perm_blocks permVV (combinedJacobianX1 p) (vvOnlyJacobianX1 p)
    (invasionBlockAux p.a₂ p.β₂ p.b₂ p.δ₂ p.κ₂ 1 0)
    (fun i j ↦ by
      rw [combinedJacobianX1_def, vvOnlyJacobianX1_eq]; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by rw [combinedJacobianX1_def]; fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ ?_)
  rw [combinedJacobianX1_def]
  fin_cases i <;> fin_cases j <;> simp [permVV, invasionBlockAux, neg_div]

/-- Exact factored characteristic polynomial of `combinedJacobianX1 p` at $X^3_1 = (1, 0, 0, 0, 0)$
into the carrying-capacity mode $(\lambda + 1)$ and the decoupled VV and VSV quadratic factors. -/
theorem charpoly_combinedJacobianX1 (p : NondimParams)
    (hκ₁ : p.κ₁ + 1 ≠ 0) (hκ₂ : p.κ₂ + 1 ≠ 0) :
    (combinedJacobianX1 p).charpoly =
      (Polynomial.X + 1) *
        (Polynomial.X ^ 2 +
          C ((p.δ₁ + p.β₁ + p.a₁ + p.δ₁ * p.κ₁ + p.a₁ * p.κ₁) / (p.κ₁ + 1)) * Polynomial.X +
          C ((p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) - p.b₁ * p.β₁) / (p.κ₁ + 1))) *
        (Polynomial.X ^ 2 +
          C ((p.δ₂ + p.β₂ + p.a₂ + p.δ₂ * p.κ₂ + p.a₂ * p.κ₂) / (p.κ₂ + 1)) * Polynomial.X +
          C ((p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) - p.b₂ * p.β₂) / (p.κ₂ + 1))) := by
  rw [charpoly_combinedJacobianX1_blocks, charpoly_vvOnlyJacobianX1 p hκ₁]
  set B₂₂ := invasionBlockAux p.a₂ p.β₂ p.b₂ p.δ₂ p.κ₂ 1 0
  have htr : B₂₂.trace = -((p.δ₂ + p.β₂ + p.a₂ + p.δ₂ * p.κ₂ + p.a₂ * p.κ₂) / (p.κ₂ + 1)) := by
    rw [Matrix.trace_fin_two]
    simp only [B₂₂, invasionBlockAux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, add_zero]
    field_simp [hκ₂]; ring
  have hdet : B₂₂.det = (p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) - p.b₂ * p.β₂) / (p.κ₂ + 1) := by
    rw [Matrix.det_fin_two]
    simp only [B₂₂, invasionBlockAux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, add_zero]
    field_simp [hκ₂]; ring
  rw [Matrix.charpoly_fin_two, htr, hdet, map_neg]; ring

/-- Necessary and sufficient condition for 5D Hurwitz stability of $X^3_1$ under `p.IsPositive`. -/
theorem isHurwitzStable_combinedJacobianX1_iff {p : NondimParams} (hp : p.IsPositive) :
    (combinedJacobianX1 p).IsHurwitzStable ↔
      p.b₁ * p.β₁ < p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) ∧
        p.b₂ * p.β₂ < p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) := by
  rw [isHurwitzStable_iff_of_charpoly_eq_mul (charpoly_combinedJacobianX1_blocks p),
    isHurwitzStable_vvOnlyJacobianX1_iff hp,
    isHurwitzStable_invasionBlockAux_iff hp.a₂_pos hp.β₂_pos hp.δ₂_pos hp.κ₂_pos zero_le_one le_rfl]
  have heq :
      p.a₂ * (p.δ₂ * (p.κ₂ + 1 + 0) + p.β₂ * 1) = p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) := by ring
  rw [mul_one, heq]

/-- Equivalence between 5D Hurwitz stability of $X^3_1$ and `IsTreatmentFailureRegime p`. -/
theorem isHurwitzStable_combinedJacobianX1_iff_treatmentFailure {p : NondimParams}
    (hp : p.IsPositive) :
    (combinedJacobianX1 p).IsHurwitzStable ↔ IsTreatmentFailureRegime p := by
  rw [isHurwitzStable_combinedJacobianX1_iff hp, isTreatmentFailureRegime_iff,
    vvR0_lt_one_iff hp, vsvR0_lt_one_iff hp]

/-- Nonlinear 5D local exponential stability of $X^3_1 = (1, 0, 0, 0, 0)$ when both viruses lie
below their replication thresholds. -/
theorem exists_ball_localExpDecay_combinedX1 {p : NondimParams} (hp : p.IsPositive)
    (hstab₁ : p.b₁ * p.β₁ < p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁))
    (hstab₂ : p.b₂ * p.β₂ < p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂)) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (qssaVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - combinedX1‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - combinedX1‖ < r ∧
          ‖x t - combinedX1‖ ≤ K * Real.exp (-α * t) * ‖x 0 - combinedX1‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (qssaVectorField_combinedX1 p) (hasFDerivAt_qssaVectorField_combinedX1_of_isPositive hp)
    ((isHurwitzStable_combinedJacobianX1_iff hp).mpr ⟨hstab₁, hstab₂⟩)

/-! ### Section 3: Embedded VV-Only Equilibrium $X^1_c$ and Transverse VSV Invasion -/

/-- Injectivity of the VV monotherapy subspace embedding `embedVVOnly`. -/
theorem embedVVOnly_injective : Function.Injective embedVVOnly := by
  intro X Y h; ext i; fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 3

@[simp, grind =] theorem embedVVOnly_eq_zero_iff (X : Fin 3 → ℝ) : embedVVOnly X = 0 ↔ X = 0 :=
  ⟨fun h ↦ embedVVOnly_injective (h.trans embedVVOnly_vvOnlyX0.symm),
    fun h ↦ h ▸ embedVVOnly_vvOnlyX0⟩

/-- Equilibrium embedding equivalence between `qssaVectorField` and `vvOnlyVectorField`. -/
theorem qssaVectorField_embedVVOnly_eq_zero_iff (p : NondimParams) (X : Fin 3 → ℝ) :
    qssaVectorField p (embedVVOnly X) = 0 ↔ vvOnlyVectorField p X = 0 := by
  rw [qssaVectorField_embedVVOnly, embedVVOnly_eq_zero_iff]

/-- Necessary and sufficient condition for unique existence of a positive VV-only boundary
equilibrium $X^1_c = (y_u^*, y_1^*, 0, x_1^*, 0)$ in the 5D combined model. -/
theorem existsUnique_pos_vvBoundaryEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) :
    (∃! Y : Fin 5 → ℝ,
      0 < Y 0 ∧ 0 < Y 1 ∧ Y 2 = 0 ∧ 0 < Y 3 ∧ Y 4 = 0 ∧ qssaVectorField p Y = 0) ↔
      p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ := by
  rw [← existsUnique_pos_vvOnlyEquilibrium_iff hp]; constructor
  · rintro ⟨Y, ⟨h0, h1, h2, h3, h4, hF⟩, huniq⟩
    let X : Fin 3 → ℝ := mkMonoState (Y 0) (Y 1) (Y 3)
    have hYX : embedVVOnly X = Y := by ext i; fin_cases i <;> simp [X, h2, h4]
    refine ⟨X, ⟨h0, h1, h3, (qssaVectorField_embedVVOnly_eq_zero_iff p X).mp (hYX ▸ hF)⟩,
      fun Z ⟨hz0, hz1, hz3, hzF⟩ ↦ embedVVOnly_injective ?_⟩
    exact (huniq (embedVVOnly Z) ⟨hz0, hz1, rfl, hz3, rfl,
      (qssaVectorField_embedVVOnly_eq_zero_iff p Z).mpr hzF⟩).trans hYX.symm
  · rintro ⟨X, ⟨h0, h1, h3, hF⟩, huniq⟩
    refine ⟨embedVVOnly X, ⟨h0, h1, rfl, h3, rfl,
      (qssaVectorField_embedVVOnly_eq_zero_iff p X).mpr hF⟩,
      fun Y ⟨hy0, hy1, hy2, hy3, hy4, hyF⟩ ↦ ?_⟩
    let Z : Fin 3 → ℝ := mkMonoState (Y 0) (Y 1) (Y 3)
    have hYZ : embedVVOnly Z = Y := by ext i; fin_cases i <;> simp [Z, hy2, hy4]
    have hZF := (qssaVectorField_embedVVOnly_eq_zero_iff p Z).mp (hYZ ▸ hyF)
    rw [← hYZ, huniq Z ⟨hy0, hy1, hy3, hZF⟩]

/-- Transverse $2 \times 2$ VSV invasion Jacobian block at `embedVVOnly X = (y_u, y_1, 0, x_1, 0)`.
-/
@[expose]
noncomputable def vsvInvasionBlock (p : NondimParams) (X : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-p.a₂, p.β₂ * X 0 / (p.κ₂ + X 0 + X 1)],
    ![p.b₂, -p.β₂ * X 0 / (p.κ₂ + X 0 + X 1) - p.δ₂]]

/-- Definitional unfolding of `vsvInvasionBlock`. -/
theorem vsvInvasionBlock_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvInvasionBlock p X = Matrix.of ![![-p.a₂, p.β₂ * X 0 / (p.κ₂ + X 0 + X 1)],
      ![p.b₂, -p.β₂ * X 0 / (p.κ₂ + X 0 + X 1) - p.δ₂]] := rfl

/-- Transverse VSV invasion reproduction number into an embedded VV-only state
$X = (y_u, y_1, x_1)$: `b₂ * β₂ * y_u / (a₂ * (δ₂ * (κ₂ + y_u + y₁) + β₂ * y_u))`. -/
@[expose]
noncomputable def vsvInvasionR0 (p : NondimParams) (X : Fin 3 → ℝ) : ℝ :=
  p.b₂ * p.β₂ * X 0 / (p.a₂ * (p.δ₂ * (p.κ₂ + X 0 + X 1) + p.β₂ * X 0))

/-- Definitional unfolding of `vsvInvasionR0`. -/
theorem vsvInvasionR0_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvInvasionR0 p X =
      p.b₂ * p.β₂ * X 0 / (p.a₂ * (p.δ₂ * (p.κ₂ + X 0 + X 1) + p.β₂ * X 0)) := rfl

@[simp, grind =] theorem vsvInvasionR0_vvOnlyX1 (p : NondimParams) :
    vsvInvasionR0 p vvOnlyX1 = vsvR0 p := by
  rw [vsvInvasionR0_def, vsvR0_def]
  simp only [vvOnlyX1_def, mkMonoState_zero, mkMonoState_one, mul_one, add_zero]; congr 1; ring

/-- Resource-depletion bound: for $0 < y_u < 1$ and $0 \le y_1$, `vsvInvasionR0 p X < vsvR0 p`. -/
theorem vsvInvasionR0_lt_vsvR0 {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0_pos : 0 < X 0) (h0_lt : X 0 < 1) (h1 : 0 ≤ X 1) :
    vsvInvasionR0 p X < vsvR0 p := by
  rw [vsvInvasionR0_def, vsvR0_def]
  exact invasionR0_lt_aux hp.a₂_pos hp.b₂_pos hp.β₂_pos hp.δ₂_pos hp.κ₂_pos h0_pos h0_lt h1

/-- Block-triangular characteristic polynomial factorization at `embedVVOnly X`. -/
theorem charpoly_qssaJacobianAt_embedVVOnly (p : NondimParams) (X : Fin 3 → ℝ) :
    (qssaJacobianAt p (embedVVOnly X)).charpoly =
      (vvOnlyJacobianAt p X).charpoly * (vsvInvasionBlock p X).charpoly := by
  refine charpoly_of_perm_blocks permVV (qssaJacobianAt p (embedVVOnly X))
    (vvOnlyJacobianAt p X) (vsvInvasionBlock p X) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [qssaJacobianAt_eq, vvOnlyJacobianAt_eq]; fin_cases i <;> fin_cases j <;> simp [permVV]
  · rw [qssaJacobianAt_eq]; fin_cases i <;> fin_cases j <;> simp [permVV]
  · rw [qssaJacobianAt_eq, vsvInvasionBlock_def]
    fin_cases i <;> fin_cases j <;> simp [permVV, neg_div]

/-- Hurwitz stability characterization of `vsvInvasionBlock p X` for $X_0, X_1 \ge 0$. -/
theorem isHurwitzStable_vsvInvasionBlock_iff {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (vsvInvasionBlock p X).IsHurwitzStable ↔
      p.b₂ * p.β₂ * X 0 < p.a₂ * (p.δ₂ * (p.κ₂ + X 0 + X 1) + p.β₂ * X 0) :=
  isHurwitzStable_invasionBlockAux_iff hp.a₂_pos hp.β₂_pos hp.δ₂_pos hp.κ₂_pos h0 h1

/-- Equivalence between Hurwitz stability of `vsvInvasionBlock p X` and `vsvInvasionR0 p X < 1`. -/
theorem isHurwitzStable_vsvInvasionBlock_iff_vsvInvasionR0 {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (vsvInvasionBlock p X).IsHurwitzStable ↔ vsvInvasionR0 p X < 1 := by
  rw [isHurwitzStable_vsvInvasionBlock_iff hp h0 h1, vsvInvasionR0_def]
  have := hp.a₂_pos; have := hp.δ₂_pos; have := hp.κ₂_pos; have := hp.β₂_pos
  exact (div_lt_one (by positivity)).symm

/-- Exact 5D Hurwitz stability equivalence for `embedVVOnly X`. -/
theorem isHurwitzStable_qssaJacobianAt_embedVVOnly_iff (p : NondimParams) (X : Fin 3 → ℝ) :
    (qssaJacobianAt p (embedVVOnly X)).IsHurwitzStable ↔
      (vvOnlyJacobianAt p X).IsHurwitzStable ∧ (vsvInvasionBlock p X).IsHurwitzStable :=
  isHurwitzStable_iff_of_charpoly_eq_mul (charpoly_qssaJacobianAt_embedVVOnly p X)

/-- Expanded Routh–Hurwitz and transverse invasion criterion for 5D Hurwitz stability of $X^1_c$. -/
theorem isHurwitzStable_qssaJacobianAt_embedVVOnly_iff_routhHurwitz {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    (qssaJacobianAt p (embedVVOnly X)).IsHurwitzStable ↔
      0 < (vvOnlyJacobianAt p X).principalMinorSum 2 ∧
        -(vvOnlyJacobianAt p X).det <
          -(vvOnlyJacobianAt p X).trace * (vvOnlyJacobianAt p X).principalMinorSum 2 ∧
        vsvInvasionR0 p X < 1 := by
  rw [isHurwitzStable_qssaJacobianAt_embedVVOnly_iff, isHurwitzStable_vvOnlyJacobianAt_iff hp hX,
    isHurwitzStable_vsvInvasionBlock_iff_vsvInvasionR0 hp hX.1.le hX.2.1.le, and_assoc]

/-- Nonlinear 5D local exponential stability of `embedVVOnly X` under the 3D Routh–Hurwitz Hopf
inequality and `vsvInvasionR0 p X < 1`. -/
theorem exists_ball_localExpDecay_embedVVOnly {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X)
    (hhopf : -(vvOnlyJacobianAt p X).det <
      -(vvOnlyJacobianAt p X).trace * (vvOnlyJacobianAt p X).principalMinorSum 2)
    (hinv : vsvInvasionR0 p X < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (qssaVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - embedVVOnly X‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - embedVVOnly X‖ < r ∧
          ‖x t - embedVVOnly X‖ ≤ K * Real.exp (-α * t) * ‖x 0 - embedVVOnly X‖ := by
  have htr := trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX
  have hdet := det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX
  have h3D := (Matrix.isHurwitzStable_fin_three_iff_minimal (vvOnlyJacobianAt p X)).mpr
    ⟨htr, hdet, by linarith⟩
  have h2D := (isHurwitzStable_vsvInvasionBlock_iff_vsvInvasionR0 hp hX.1.le hX.2.1.le).mpr hinv
  have hreg := nonnegOrthant_subset_regularDomain hp
    ((mem_nonnegOrthant_iff_coords (embedVVOnly X)).mpr
      ⟨hX.1.le, hX.2.1.le, le_rfl, hX.2.2.1.le, le_rfl⟩)
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    ((qssaVectorField_embedVVOnly_eq_zero_iff p X).mpr hX.2.2.2)
    (hasFDerivAt_qssaVectorField_of_mem_regularDomain hreg)
    ((isHurwitzStable_qssaJacobianAt_embedVVOnly_iff p X).mpr ⟨h3D, h2D⟩)

private noncomputable def vvWitnessParams (b₂ : ℝ) : NondimParams :=
  { β₁ := 1, β₂ := 1, κ₁ := 3 / 4, κ₂ := 3 / 4, a₁ := 1 / 2, a₂ := 1 / 2,
    b₁ := 2, b₂ := b₂, δ₁ := 1, δ₂ := 1, θ₁ := 1, θ₂ := 1 }

private lemma isPosAndHurwitz_vvWitnessParams (b₂ : ℝ) (hb₂ : 0 < b₂) :
    let p := vvWitnessParams b₂; let X₀ := mkMonoState (1 / 2) (1 / 4) (3 / 8)
    p.IsStrictlyPositive ∧ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ ∧
      IsPosMonoEquilibrium (vvOnlyVectorField p) X₀ ∧ (vvOnlyJacobianAt p X₀).IsHurwitzStable := by
  dsimp only; refine ⟨?_, by norm_num [vvWitnessParams], ?_, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]
    refine ⟨?_, ?_⟩ <;> norm_num [vvWitnessParams, hb₂]
  · rw [isPosMonoEquilibrium_iff]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vvOnlyVectorField_apply_zero,
        vvOnlyVectorField_apply_one, vvOnlyVectorField_apply_two, vvWitnessParams,
        mkMonoState_zero, mkMonoState_one, mkMonoState_two] <;> norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff, vvOnlyJacobianAt_eq, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    simp only [vvWitnessParams, mkMonoState_zero, mkMonoState_one, mkMonoState_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num

/-- Counterexample to unconditional 5D stability of $X^1_c$: a 3D-Hurwitz-stable VV equilibrium
with `1 < vsvInvasionR0 p X` that is unstable in 5D. -/
theorem exists_pos_vvOnlyEquilibrium_hurwitz3D_not_hurwitz5D :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ ∧
      IsPosMonoEquilibrium (vvOnlyVectorField p) X ∧ (vvOnlyJacobianAt p X).IsHurwitzStable ∧
      1 < vsvInvasionR0 p X ∧ ¬ (qssaJacobianAt p (embedVVOnly X)).IsHurwitzStable := by
  obtain ⟨hp, hlt, hX, h3D⟩ := isPosAndHurwitz_vvWitnessParams 3 (by norm_num)
  have hinv : 1 < vsvInvasionR0 (vvWitnessParams 3) (mkMonoState (1 / 2) (1 / 4) (3 / 8)) := by
    rw [vsvInvasionR0_def]; simp only [vvWitnessParams, mkMonoState_zero, mkMonoState_one]; norm_num
  refine ⟨vvWitnessParams 3, mkMonoState (1 / 2) (1 / 4) (3 / 8), hp, hlt, hX, h3D, hinv, ?_⟩
  rw [isHurwitzStable_qssaJacobianAt_embedVVOnly_iff,
    isHurwitzStable_vsvInvasionBlock_iff_vsvInvasionR0 hp.isPositive (by norm_num) (by norm_num)]
  rintro ⟨_, h⟩; linarith

/-- Counterexample to simultaneous boundary instability of $X^1_c$ in `IsStrongSynergyRegime p`:
for $b_2 = 7/4$, both $\mathcal{R}_0^1 > 1$ and $\mathcal{R}_0^2 > 1$ yet `embedVVOnly X` is
5D-Hurwitz-stable (`vsvInvasionR0 p X = 7/8 < 1`). -/
theorem exists_pos_vvOnlyEquilibrium_strongSynergy_hurwitz5D :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ IsStrongSynergyRegime p ∧
      IsPosMonoEquilibrium (vvOnlyVectorField p) X ∧
      (qssaJacobianAt p (embedVVOnly X)).IsHurwitzStable := by
  obtain ⟨hp, _, hX, h3D⟩ := isPosAndHurwitz_vvWitnessParams (7 / 4) (by norm_num)
  refine ⟨vvWitnessParams (7 / 4), mkMonoState (1 / 2) (1 / 4) (3 / 8), hp, ?_, hX, ?_⟩
  · rw [isStrongSynergyRegime_iff, vvR0_def, vsvR0_def]; norm_num [vvWitnessParams]
  · rw [isHurwitzStable_qssaJacobianAt_embedVVOnly_iff]; refine ⟨h3D, ?_⟩
    rw [isHurwitzStable_vsvInvasionBlock_iff_vsvInvasionR0 hp.isPositive
      (by norm_num) (by norm_num), vsvInvasionR0_def]
    simp only [vvWitnessParams, mkMonoState_zero, mkMonoState_one]; norm_num

/-! ### Section 4: Embedded VSV-Only Equilibrium $X^2_c$ and Transverse VV Invasion -/

/-- Injectivity of the VSV monotherapy subspace embedding `embedVSVOnly`. -/
theorem embedVSVOnly_injective : Function.Injective embedVSVOnly := by
  intro X Y h; ext i; fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2
  · exact congrFun h 4

@[simp, grind =] theorem embedVSVOnly_eq_zero_iff (X : Fin 3 → ℝ) : embedVSVOnly X = 0 ↔ X = 0 :=
  ⟨fun h ↦ embedVSVOnly_injective (h.trans embedVSVOnly_vsvOnlyX0.symm),
    fun h ↦ h ▸ embedVSVOnly_vsvOnlyX0⟩

/-- Equilibrium embedding equivalence between `qssaVectorField` and `vsvOnlyVectorField`. -/
theorem qssaVectorField_embedVSVOnly_eq_zero_iff (p : NondimParams) (X : Fin 3 → ℝ) :
    qssaVectorField p (embedVSVOnly X) = 0 ↔ vsvOnlyVectorField p X = 0 := by
  rw [qssaVectorField_embedVSVOnly, embedVSVOnly_eq_zero_iff]

/-- Necessary and sufficient condition for existence of a positive VSV-only boundary equilibrium
$X^2_c = (y_u^*, 0, y_2^*, 0, x_2^*)$ in the 5D combined model. -/
theorem exists_pos_vsvBoundaryEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) :
    (∃ Y : Fin 5 → ℝ,
      0 < Y 0 ∧ Y 1 = 0 ∧ 0 < Y 2 ∧ Y 3 = 0 ∧ 0 < Y 4 ∧ qssaVectorField p Y = 0) ↔
      p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ := by
  rw [← exists_pos_vsvOnlyEquilibrium_iff hp]; constructor
  · rintro ⟨Y, h0, h1, h2, h3, h4, hF⟩
    let X : Fin 3 → ℝ := mkMonoState (Y 0) (Y 2) (Y 4)
    have hYX : embedVSVOnly X = Y := by ext i; fin_cases i <;> simp [X, h1, h3]
    exact ⟨X, h0, h2, h4, (qssaVectorField_embedVSVOnly_eq_zero_iff p X).mp (hYX ▸ hF)⟩
  · rintro ⟨X, h0, h2, h4, hF⟩
    exact ⟨embedVSVOnly X, h0, rfl, h2, rfl, h4,
      (qssaVectorField_embedVSVOnly_eq_zero_iff p X).mpr hF⟩

/-- Transverse $2 \times 2$ VV invasion Jacobian block at `embedVSVOnly X = (y_u, 0, y_2, 0, x_2)`.
-/
@[expose]
noncomputable def vvInvasionBlock (p : NondimParams) (X : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-p.a₁, p.β₁ * X 0 / (p.κ₁ + X 0 + X 1)],
    ![p.b₁, -p.β₁ * X 0 / (p.κ₁ + X 0 + X 1) - p.δ₁]]

/-- Definitional unfolding of `vvInvasionBlock`. -/
theorem vvInvasionBlock_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vvInvasionBlock p X = Matrix.of ![![-p.a₁, p.β₁ * X 0 / (p.κ₁ + X 0 + X 1)],
      ![p.b₁, -p.β₁ * X 0 / (p.κ₁ + X 0 + X 1) - p.δ₁]] := rfl

/-- Transverse VV invasion reproduction number into an embedded VSV-only state
$X = (y_u, y_2, x_2)$: `b₁ * β₁ * y_u / (a₁ * (δ₁ * (κ₁ + y_u + y₂) + β₁ * y_u))`. -/
@[expose]
noncomputable def vvInvasionR0 (p : NondimParams) (X : Fin 3 → ℝ) : ℝ :=
  p.b₁ * p.β₁ * X 0 / (p.a₁ * (p.δ₁ * (p.κ₁ + X 0 + X 1) + p.β₁ * X 0))

/-- Definitional unfolding of `vvInvasionR0`. -/
theorem vvInvasionR0_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vvInvasionR0 p X =
      p.b₁ * p.β₁ * X 0 / (p.a₁ * (p.δ₁ * (p.κ₁ + X 0 + X 1) + p.β₁ * X 0)) := rfl

@[simp, grind =] theorem vvInvasionR0_vsvOnlyX1 (p : NondimParams) :
    vvInvasionR0 p vsvOnlyX1 = vvR0 p := by
  rw [vvInvasionR0_def, vvR0_def]
  simp only [vsvOnlyX1_def, mkMonoState_zero, mkMonoState_one, mul_one, add_zero]; congr 1; ring

/-- Resource-depletion bound: for $0 < y_u < 1$ and $0 \le y_2$, `vvInvasionR0 p X < vvR0 p`. -/
theorem vvInvasionR0_lt_vvR0 {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0_pos : 0 < X 0) (h0_lt : X 0 < 1) (h1 : 0 ≤ X 1) :
    vvInvasionR0 p X < vvR0 p := by
  rw [vvInvasionR0_def, vvR0_def]
  exact invasionR0_lt_aux hp.a₁_pos hp.b₁_pos hp.β₁_pos hp.δ₁_pos hp.κ₁_pos h0_pos h0_lt h1

/-- Block-triangular characteristic polynomial factorization at `embedVSVOnly X`. -/
theorem charpoly_qssaJacobianAt_embedVSVOnly (p : NondimParams) (X : Fin 3 → ℝ) :
    (qssaJacobianAt p (embedVSVOnly X)).charpoly =
      (vsvOnlyJacobianAt p X).charpoly * (vvInvasionBlock p X).charpoly := by
  refine charpoly_of_perm_blocks permVSV (qssaJacobianAt p (embedVSVOnly X))
    (vsvOnlyJacobianAt p X) (vvInvasionBlock p X) (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
  · rw [qssaJacobianAt_eq, vsvOnlyJacobianAt_eq]
    fin_cases i <;> fin_cases j <;> simp [permVSV, div_mul_eq_div_div, neg_div] <;> ring1
  · rw [qssaJacobianAt_eq]; fin_cases i <;> fin_cases j <;> simp [permVSV]
  · rw [qssaJacobianAt_eq, vvInvasionBlock_def]
    fin_cases i <;> fin_cases j <;> simp [permVSV, neg_div]

/-- Hurwitz stability characterization of `vvInvasionBlock p X` for $X_0, X_1 \ge 0$. -/
theorem isHurwitzStable_vvInvasionBlock_iff {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (vvInvasionBlock p X).IsHurwitzStable ↔
      p.b₁ * p.β₁ * X 0 < p.a₁ * (p.δ₁ * (p.κ₁ + X 0 + X 1) + p.β₁ * X 0) :=
  isHurwitzStable_invasionBlockAux_iff hp.a₁_pos hp.β₁_pos hp.δ₁_pos hp.κ₁_pos h0 h1

/-- Equivalence between Hurwitz stability of `vvInvasionBlock p X` and `vvInvasionR0 p X < 1`. -/
theorem isHurwitzStable_vvInvasionBlock_iff_vvInvasionR0 {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (vvInvasionBlock p X).IsHurwitzStable ↔ vvInvasionR0 p X < 1 := by
  rw [isHurwitzStable_vvInvasionBlock_iff hp h0 h1, vvInvasionR0_def]
  have := hp.a₁_pos; have := hp.δ₁_pos; have := hp.κ₁_pos; have := hp.β₁_pos
  exact (div_lt_one (by positivity)).symm

/-- Exact 5D Hurwitz stability equivalence for `embedVSVOnly X`. -/
theorem isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff (p : NondimParams) (X : Fin 3 → ℝ) :
    (qssaJacobianAt p (embedVSVOnly X)).IsHurwitzStable ↔
      (vsvOnlyJacobianAt p X).IsHurwitzStable ∧ (vvInvasionBlock p X).IsHurwitzStable :=
  isHurwitzStable_iff_of_charpoly_eq_mul (charpoly_qssaJacobianAt_embedVSVOnly p X)

/-- Expanded Routh–Hurwitz and transverse invasion criterion for 5D Hurwitz stability of $X^2_c$. -/
theorem isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff_routhHurwitz {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ} (h0 : 0 ≤ X 0) (h1 : 0 ≤ X 1) :
    (qssaJacobianAt p (embedVSVOnly X)).IsHurwitzStable ↔
      0 < -(vsvOnlyJacobianAt p X).trace ∧
        0 < (vsvOnlyJacobianAt p X).principalMinorSum 2 ∧
        0 < -(vsvOnlyJacobianAt p X).det ∧
        -(vsvOnlyJacobianAt p X).det <
          -(vsvOnlyJacobianAt p X).trace * (vsvOnlyJacobianAt p X).principalMinorSum 2 ∧
        vvInvasionR0 p X < 1 := by
  rw [isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff, isHurwitzStable_vsvOnlyJacobianAt_iff p X,
    isHurwitzStable_vvInvasionBlock_iff_vvInvasionR0 hp h0 h1]; tauto

/-- Nonlinear 5D local exponential stability of `embedVSVOnly X` under the 3D Routh–Hurwitz
criteria and `vvInvasionR0 p X < 1`. -/
theorem exists_ball_localExpDecay_embedVSVOnly {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vsvOnlyVectorField p) X)
    (htr : 0 < -(vsvOnlyJacobianAt p X).trace) (hdet : 0 < -(vsvOnlyJacobianAt p X).det)
    (hhopf : -(vsvOnlyJacobianAt p X).det <
      -(vsvOnlyJacobianAt p X).trace * (vsvOnlyJacobianAt p X).principalMinorSum 2)
    (hinv : vvInvasionR0 p X < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 5 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (qssaVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - embedVSVOnly X‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - embedVSVOnly X‖ < r ∧
          ‖x t - embedVSVOnly X‖ ≤ K * Real.exp (-α * t) * ‖x 0 - embedVSVOnly X‖ := by
  have h3D := (Matrix.isHurwitzStable_fin_three_iff_minimal (vsvOnlyJacobianAt p X)).mpr
    ⟨by linarith, by linarith, by linarith⟩
  have h2D := (isHurwitzStable_vvInvasionBlock_iff_vvInvasionR0 hp hX.1.le hX.2.1.le).mpr hinv
  have hreg := nonnegOrthant_subset_regularDomain hp
    ((mem_nonnegOrthant_iff_coords (embedVSVOnly X)).mpr
      ⟨hX.1.le, le_rfl, hX.2.1.le, le_rfl, hX.2.2.1.le⟩)
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    ((qssaVectorField_embedVSVOnly_eq_zero_iff p X).mpr hX.2.2.2)
    (hasFDerivAt_qssaVectorField_of_mem_regularDomain hreg)
    ((isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff p X).mpr ⟨h3D, h2D⟩)

private noncomputable def vsvWitnessParams (b₁ : ℝ) : NondimParams :=
  { β₁ := 1, β₂ := 1, κ₁ := 3 / 4, κ₂ := 3 / 4, a₁ := 1 / 2, a₂ := 1 / 2,
    b₁ := b₁, b₂ := 19 / 8, δ₁ := 1, δ₂ := 1, θ₁ := 1, θ₂ := 1 }

private lemma isPosAndHurwitz_vsvWitnessParams (b₁ : ℝ) (hb₁ : 0 < b₁) :
    let p := vsvWitnessParams b₁; let X₀ := mkMonoState (1 / 2) (1 / 4) (15 / 32)
    p.IsStrictlyPositive ∧ p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ ∧
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X₀ ∧
      (vsvOnlyJacobianAt p X₀).IsHurwitzStable := by
  dsimp only; refine ⟨?_, by norm_num [vsvWitnessParams], ?_, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]
    refine ⟨?_, ?_⟩ <;> norm_num [vsvWitnessParams, hb₁]
  · rw [isPosMonoEquilibrium_iff]; refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vsvOnlyVectorField_apply_zero,
        vsvOnlyVectorField_apply_one, vsvOnlyVectorField_apply_two, vsvWitnessParams,
        mkMonoState_zero, mkMonoState_one, mkMonoState_two] <;> norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff, vsvOnlyJacobianAt_eq, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    simp only [vsvWitnessParams, mkMonoState_zero, mkMonoState_one, mkMonoState_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Counterexample to unconditional 5D stability of $X^2_c$: a 3D-Hurwitz-stable VSV equilibrium
with `1 < vvInvasionR0 p X` that is unstable in 5D. -/
theorem exists_pos_vsvOnlyEquilibrium_hurwitz3D_not_hurwitz5D :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ ∧
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X ∧ (vsvOnlyJacobianAt p X).IsHurwitzStable ∧
      1 < vvInvasionR0 p X ∧ ¬ (qssaJacobianAt p (embedVSVOnly X)).IsHurwitzStable := by
  obtain ⟨hp, hlt, hX, h3D⟩ := isPosAndHurwitz_vsvWitnessParams 3 (by norm_num)
  have hinv : 1 < vvInvasionR0 (vsvWitnessParams 3) (mkMonoState (1 / 2) (1 / 4) (15 / 32)) := by
    rw [vvInvasionR0_def]; simp only [vsvWitnessParams, mkMonoState_zero, mkMonoState_one]; norm_num
  refine ⟨vsvWitnessParams 3, mkMonoState (1 / 2) (1 / 4) (15 / 32), hp, hlt, hX, h3D, hinv, ?_⟩
  rw [isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff,
    isHurwitzStable_vvInvasionBlock_iff_vvInvasionR0 hp.isPositive (by norm_num) (by norm_num)]
  rintro ⟨_, h⟩; linarith

/-- Counterexample to simultaneous boundary instability of $X^2_c$ in `IsStrongSynergyRegime p`:
for $b_1 = 7/4$, both $\mathcal{R}_0^1 > 1$ and $\mathcal{R}_0^2 > 1$ yet `embedVSVOnly X` is
5D-Hurwitz-stable (`vvInvasionR0 p X = 7/8 < 1`). -/
theorem exists_pos_vsvOnlyEquilibrium_strongSynergy_hurwitz5D :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ IsStrongSynergyRegime p ∧
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X ∧
      (qssaJacobianAt p (embedVSVOnly X)).IsHurwitzStable := by
  obtain ⟨hp, _, hX, h3D⟩ := isPosAndHurwitz_vsvWitnessParams (7 / 4) (by norm_num)
  refine ⟨vsvWitnessParams (7 / 4), mkMonoState (1 / 2) (1 / 4) (15 / 32), hp, ?_, hX, ?_⟩
  · rw [isStrongSynergyRegime_iff, vvR0_def, vsvR0_def]; norm_num [vsvWitnessParams]
  · rw [isHurwitzStable_qssaJacobianAt_embedVSVOnly_iff]; refine ⟨h3D, ?_⟩
    rw [isHurwitzStable_vvInvasionBlock_iff_vvInvasionR0 hp.isPositive
      (by norm_num) (by norm_num), vvInvasionR0_def]
    simp only [vsvWitnessParams, mkMonoState_zero, mkMonoState_one]; norm_num

/-- Universal disproof of Theorem 4(3) (`Main_file.tex:498`): it is
false that every positive VV-only equilibrium `embedVVOnly X` under
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$ is 5D-Hurwitz-stable. -/
theorem not_forall_pos_vvOnlyEquilibrium_hurwitz5D :
    ¬ ∀ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive → p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ →
      IsPosMonoEquilibrium (vvOnlyVectorField p) X →
      (qssaJacobianAt p (embedVVOnly X)).IsHurwitzStable := by
  intro h
  obtain ⟨p, X, hp, hlt, hX, _, _, hnot⟩ :=
    exists_pos_vvOnlyEquilibrium_hurwitz3D_not_hurwitz5D
  exact hnot (h p X hp hlt hX)

/-- Universal disproof of Theorem 4(4) (`Main_file.tex:499`): it is
false that every positive VSV-only equilibrium `embedVSVOnly X` under
$a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$ is 5D-Hurwitz-stable. -/
theorem not_forall_pos_vsvOnlyEquilibrium_hurwitz5D :
    ¬ ∀ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive → p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ →
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X →
      (qssaJacobianAt p (embedVSVOnly X)).IsHurwitzStable := by
  intro h
  obtain ⟨p, X, hp, hlt, hX, _, _, hnot⟩ :=
    exists_pos_vsvOnlyEquilibrium_hurwitz3D_not_hurwitz5D
  exact hnot (h p X hp hlt hX)

/-- Universal disproof of Appendix D.4 (`Main_file.tex:1313`):
when both $\mathcal{R}_0^1 > 1$ and $\mathcal{R}_0^2 > 1$ (`IsStrongSynergyRegime p`), it is
false that all positive monotherapy boundary equilibria $X^1_c$ and $X^2_c$ are 5D-unstable. -/
theorem not_forall_strongSynergy_monotherapyBoundary_unstable :
    ¬ ∀ (p : NondimParams), p.IsStrictlyPositive → IsStrongSynergyRegime p →
      (∀ X₁ : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField p) X₁ →
        ¬ (qssaJacobianAt p (embedVVOnly X₁)).IsHurwitzStable) ∧
      (∀ X₂ : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField p) X₂ →
        ¬ (qssaJacobianAt p (embedVSVOnly X₂)).IsHurwitzStable) := by
  intro h
  obtain ⟨p, X, hp, hsyn, hX, hstab⟩ := exists_pos_vvOnlyEquilibrium_strongSynergy_hurwitz5D
  exact (h p hp hsyn).1 X hX hstab

end Papers.arxiv_2601_10405

end
