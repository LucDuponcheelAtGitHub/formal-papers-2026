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
public import Papers.arxiv_2601_10405.Defs
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.IntermediateValue

/-!
# Qualitative Analysis of VV Monotherapy Equilibria and Stability

This module formalizes the qualitative equilibrium and local stability analysis of the
3-dimensional Vaccinia Virus (VV) monotherapy subsystem ($y_2 = 0, x_2 = 0$) of the 5-dimensional
dimensionless QSSA oncolytic virotherapy model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.mkMonoState` and `Papers.arxiv_2601_10405.IsPosMonoEquilibrium`:
  The 3-dimensional monotherapy state constructor $(y_u, y_i, x_i) \in \mathbb{R}^3$ and positive
  coexistence equilibrium predicate.
* `Papers.arxiv_2601_10405.embedVVOnly`, `Papers.arxiv_2601_10405.vvOnlyVectorField`, and
  `Papers.arxiv_2601_10405.qssaVectorField_embedVVOnly`: The 3-dimensional VV-only subsystem
  ($y_2 = 0, x_2 = 0$) and its exact invariant-subspace intertwining with `qssaVectorField`.
* `Papers.arxiv_2601_10405.vvOnlyJacobianAt` and
  `Papers.arxiv_2601_10405.hasFDerivAt_vvOnlyVectorField_at`: The exact $3 \times 3$ Jacobian
  matrix of `vvOnlyVectorField` at any state $X$ with $\kappa_1 + y_u + y_1 \neq 0$.
* `Papers.arxiv_2601_10405.vvOnlyX0`, `Papers.arxiv_2601_10405.vvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.hasFDerivAt_vvOnlyVectorField_vvOnlyX0`,
  `Papers.arxiv_2601_10405.eigenvalue_one_vvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.not_isHurwitzStable_vvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.exists_trajectory_escape_vvOnlyX0`, and
  `Papers.arxiv_2601_10405.not_lyapunovStable_vvOnlyX0`: Linearized and nonlinear Lyapunov
  instability of the tumor-free VV equilibrium $X^1_0 = (0, 0, 0)$.
* `Papers.arxiv_2601_10405.vvOnlyX1`, `Papers.arxiv_2601_10405.vvOnlyJacobianX1`,
  `Papers.arxiv_2601_10405.hasFDerivAt_vvOnlyVectorField_vvOnlyX1`,
  `Papers.arxiv_2601_10405.charpoly_vvOnlyJacobianX1`,
  `Papers.arxiv_2601_10405.isHurwitzStable_vvOnlyJacobianX1_iff`, and
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_vvOnlyX1`: Factored characteristic
  polynomial, exact Hurwitz stability equivalence
  $b_1 \beta_1 < a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1)$, and Poincaré–Lyapunov nonlinear
  local exponential stability of the tumor-dominant VV equilibrium $X^1_1 = (1, 0, 0)$.
* `Papers.arxiv_2601_10405.isPosVVOnlyEquilibrium_iff`,
  `Papers.arxiv_2601_10405.vvCoexistenceState`,
  `Papers.arxiv_2601_10405.isPosMonoEquilibrium_vvCoexistenceState`,
  `Papers.arxiv_2601_10405.eq_vvCoexistenceState_of_isPosMonoEquilibrium`, and
  `Papers.arxiv_2601_10405.existsUnique_pos_vvOnlyEquilibrium_iff`: Explicit quadratic-root
  construction and necessary and sufficient condition
  $a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$ for existence and uniqueness of the
  positive VV coexistence equilibrium $X^1_c = (y_u^*, y_1^*, x_1^*)$.
* `Papers.arxiv_2601_10405.trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium`,
  `Papers.arxiv_2601_10405.det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium`,
  `Papers.arxiv_2601_10405.isHurwitzStable_vvOnlyJacobianAt_iff`,
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_vvOnly_coexistence`,
  `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_isHurwitzStable`,
  `Papers.arxiv_2601_10405.exists_pos_vvOnlyEquilibrium_not_isHurwitzStable`, and
  `Papers.arxiv_2601_10405.not_forall_pos_vvOnlyEquilibrium_isHurwitzStable`: Exact trace and
  determinant negativity at $X^1_c$, the sharp Routh–Hurwitz Hopf stability criterion and local
  exponential stability theorem, a positive Hurwitz-stable witness, and explicit existential and
  universal counterexamples to unconditional stability.

## Source correspondence

* Section 4.2.1, Theorem 2, and Appendix D.2: VV monotherapy subsystem, equilibria
  $X^1_0, X^1_1, X^1_c$, and stability theorems.

## Formalization Notes

* In Theorem 2(3) (Section 4.2.1, `Main_file.tex:466`) and Appendix D.2
  (`Main_file.tex:1264-1267`) of `arXiv:2601.10405v1`, the positive VV
  monotherapy coexistence equilibrium $X^1_c = (y_u^*, y_1^*, x_1^*)$ is stated to be
  unconditionally locally asymptotically stable whenever
  $a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$. While
  $\mathrm{tr}(J(X^1_c)) < 0$ and $\det(J(X^1_c)) < 0$ hold automatically, cubic Routh–Hurwitz
  stability additionally requires the Hopf condition
  $(-\mathrm{tr}(J)) \cdot \Sigma_2(J) > -\det(J)$ (`isHurwitzStable_vvOnlyJacobianAt_iff`); when
  $\kappa_1 < 1$ and $y_u^*$ is small, $\Sigma_2(J) < 0$ and $X^1_c$ loses stability via a Hopf
  bifurcation (`exists_pos_vvOnlyEquilibrium_not_isHurwitzStable`,
  `not_forall_pos_vvOnlyEquilibrium_isHurwitzStable`).
* In Appendix D.2 (`Main_file.tex:1247-1262`), the opening paragraph and
  displayed Jacobian/characteristic polynomial contain a copy-paste of the 5D symbols
  $X^3_0, X^3_1, J(E^3_1)$ rather than the 3D VV monotherapy symbols $X^1_0, X^1_1, J(X^1_1)$
  (`vvOnlyJacobianAt_x1`, `charpoly_vvOnlyJacobianAt_x1`).
-/

public section

open Matrix
open Polynomial (C aeval)

namespace Papers.arxiv_2601_10405

/-! ### Section 1: Monotherapy State Space and Shared Linearization Infrastructure -/

/-- Constructor for a 3-dimensional monotherapy state vector $(y_u, y, x) \in \mathbb{R}^3$,
representing uninfected tumor density $y_u$, infected tumor density $y$, and free virus density
$x$. -/
@[expose]
def mkMonoState (yu y x : ℝ) : Fin 3 → ℝ := ![yu, y, x]

/-- Definitional unfolding of `mkMonoState`. -/
theorem mkMonoState_def (yu y x : ℝ) : mkMonoState yu y x = ![yu, y, x] := rfl

@[simp, grind =] theorem mkMonoState_zero (yu y x : ℝ) : mkMonoState yu y x 0 = yu := rfl
@[simp, grind =] theorem mkMonoState_one (yu y x : ℝ) : mkMonoState yu y x 1 = y := rfl
@[simp, grind =] theorem mkMonoState_two (yu y x : ℝ) : mkMonoState yu y x 2 = x := rfl

/-- Predicate asserting that $X \in \mathbb{R}^3$ is a strictly positive coexistence equilibrium of
a 3-dimensional monotherapy vector field $F : \mathbb{R}^3 \to \mathbb{R}^3$. -/
@[expose]
def IsPosMonoEquilibrium (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X : Fin 3 → ℝ) : Prop :=
  0 < X 0 ∧ 0 < X 1 ∧ 0 < X 2 ∧ F X = 0

/-- Definitional unfolding of `IsPosMonoEquilibrium`. -/
theorem isPosMonoEquilibrium_def (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X : Fin 3 → ℝ) :
    IsPosMonoEquilibrium F X = (0 < X 0 ∧ 0 < X 1 ∧ 0 < X 2 ∧ F X = 0) := rfl

/-- Equational characterization of `IsPosMonoEquilibrium`. -/
@[simp, grind =] theorem isPosMonoEquilibrium_iff (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (X : Fin 3 → ℝ) :
    IsPosMonoEquilibrium F X ↔ 0 < X 0 ∧ 0 < X 1 ∧ 0 < X 2 ∧ F X = 0 := Iff.rfl

private abbrev proj0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
private abbrev proj1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
private abbrev proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)

private def rowCLM (a₀ a₁ a₂ : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  a₀ • proj0 + a₁ • proj1 + a₂ • proj2

@[simp]
private lemma rowCLM_apply (a₀ a₁ a₂ : ℝ) (v : Fin 3 → ℝ) :
    rowCLM a₀ a₁ a₂ v = a₀ * v 0 + a₁ * v 1 + a₂ * v 2 := by simp [rowCLM]

private lemma pi_rowCLM_eq_toContinuousLinearMap_mulVecLin (J : Matrix (Fin 3) (Fin 3) ℝ) :
    ContinuousLinearMap.pi (fun i ↦ rowCLM (J i 0) (J i 1) (J i 2)) =
      LinearMap.toContinuousLinearMap J.mulVecLin := by
  ext v i; simp [rowCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private noncomputable def monoInfectionAux (β κ c : ℝ) (X : Fin 3 → ℝ) : ℝ :=
  (β / (1 + c * X 1)) * (X 0 * X 2) / (κ + X 0 + X 1)

private lemma hasFDerivAt_monoInfectionAux (β κ c : ℝ) (X : Fin 3 → ℝ)
    (hS : 1 + c * X 1 ≠ 0) (hD : κ + X 0 + X 1 ≠ 0) :
    HasFDerivAt (monoInfectionAux β κ c)
      (rowCLM
        ((β / (1 + c * X 1)) * X 2 * (κ + X 1) / (κ + X 0 + X 1) ^ 2)
        (-(β * c / (1 + c * X 1) ^ 2) * (X 0 * X 2) / (κ + X 0 + X 1) -
          (β / (1 + c * X 1)) * (X 0 * X 2) / (κ + X 0 + X 1) ^ 2)
        ((β / (1 + c * X 1)) * X 0 / (κ + X 0 + X 1))) X := by
  have h0 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 0) proj0 X := proj0.hasFDerivAt
  have h1 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 1) proj1 X := proj1.hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 2) proj2 X := proj2.hasFDerivAt
  have hS_d : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ 1 + c * Y 1) (0 + c • proj1) X :=
    (hasFDerivAt_const (1 : ℝ) X).add (h1.const_mul c)
  have hS_inv := (hasDerivAt_inv hS).comp_hasFDerivAt X hS_d
  have hnum_d := (hS_inv.const_mul β).mul (h0.mul h2)
  have hD_d : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ κ + Y 0 + Y 1) ((0 + proj0) + proj1) X :=
    ((hasFDerivAt_const κ X).add h0).add h1
  have hD_inv := (hasDerivAt_inv hD).comp_hasFDerivAt X hD_d
  have hprod := hnum_d.mul hD_inv
  change HasFDerivAt
    (fun Y : Fin 3 → ℝ ↦ (β * (1 + c * Y 1)⁻¹ * (Y 0 * Y 2)) * (κ + Y 0 + Y 1)⁻¹) _ X at hprod
  have hfun :
      (fun Y : Fin 3 → ℝ ↦ (β * (1 + c * Y 1)⁻¹ * (Y 0 * Y 2)) * (κ + Y 0 + Y 1)⁻¹) =
        monoInfectionAux β κ c := by
    ext Y; simp [monoInfectionAux, div_eq_mul_inv]
  rw [hfun] at hprod
  refine hprod.congr_fderiv ?_
  ext v
  simp only [rowCLM_apply, add_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul]
  field_simp [hS, hD]; ring

private lemma hasFDerivAt_logisticAux (X : Fin 3 → ℝ) :
    HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 0 * (1 - Y 0 - Y 1))
      (rowCLM (1 - 2 * X 0 - X 1) (-X 0) 0) X := by
  have h0 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 0) proj0 X := proj0.hasFDerivAt
  have h1 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 1) proj1 X := proj1.hasFDerivAt
  have hsub : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ 1 - Y 0 - Y 1) ((0 - proj0) - proj1) X :=
    ((hasFDerivAt_const (1 : ℝ) X).sub h0).sub h1
  refine (h0.mul hsub).congr_fderiv ?_
  ext v
  simp only [rowCLM_apply, add_apply, sub_apply, smul_apply, zero_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

private noncomputable def monoJacobianX0Aux (a b δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, -a, 0], ![0, b, -δ]]

private lemma aeval_one_charpoly_monoJacobianX0Aux (a b δ : ℝ) :
    aeval (1 : ℂ) (monoJacobianX0Aux a b δ).charpoly = 0 := by
  rw [Matrix.aeval_charpoly_fin_three, Matrix.trace_fin_three,
    Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
  simp only [monoJacobianX0Aux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub, map_mul,
    map_neg, map_one, map_zero]
  ring

private lemma not_isHurwitzStable_monoJacobianX0Aux (a b δ : ℝ) :
    ¬ (monoJacobianX0Aux a b δ).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro h; have h1 := h (1 : ℂ) (aeval_one_charpoly_monoJacobianX0Aux a b δ); norm_num at h1

private noncomputable def monoJacobianX1Aux (β κ a b δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, -1, -β / (κ + 1)], ![0, -a, β / (κ + 1)], ![0, b, -β / (κ + 1) - δ]]

private lemma charpoly_monoJacobianX1Aux {β κ a b δ : ℝ} (hκ : κ + 1 ≠ 0) :
    (monoJacobianX1Aux β κ a b δ).charpoly =
      (Polynomial.X + 1) *
        (Polynomial.X ^ 2 + C ((δ + β + a + δ * κ + a * κ) / (κ + 1)) * Polynomial.X +
          C ((a * (δ + β + δ * κ) - b * β) / (κ + 1))) := by
  set M := monoJacobianX1Aux β κ a b δ
  have htr : M.trace = -(1 + (δ + β + a + δ * κ + a * κ) / (κ + 1)) := by
    rw [Matrix.trace_fin_three]
    simp only [M, monoJacobianX1Aux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hκ]; ring
  have hm2 :
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
          (M 1 1 * M 2 2 - M 1 2 * M 2 1) =
        (δ + β + a + δ * κ + a * κ) / (κ + 1) +
          (a * (δ + β + δ * κ) - b * β) / (κ + 1) := by
    simp only [M, monoJacobianX1Aux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hκ]; ring
  have hdet : M.det = -((a * (δ + β + δ * κ) - b * β) / (κ + 1)) := by
    rw [Matrix.det_fin_three]
    simp only [M, monoJacobianX1Aux, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hκ]; ring
  rw [Matrix.charpoly_fin_three_eq, htr, hm2, hdet]
  simp only [map_neg, map_add, map_one]; ring

private lemma isHurwitzStable_monoJacobianX1Aux_iff {β κ a b δ : ℝ}
    (hβ : 0 < β) (hκ : 0 < κ) (ha : 0 < a) (hδ : 0 < δ) :
    (monoJacobianX1Aux β κ a b δ).IsHurwitzStable ↔ b * β < a * (δ + β + δ * κ) := by
  have hκ1 : 0 < κ + 1 := by linarith
  set c₁ : ℝ := (δ + β + a + δ * κ + a * κ) / (κ + 1)
  set c₀ : ℝ := (a * (δ + β + δ * κ) - b * β) / (κ + 1)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  rw [Matrix.isHurwitzStable_iff, charpoly_monoJacobianX1Aux hκ1.ne']
  have hquad_iff :
      (∀ z : ℂ,
          aeval z ((Polynomial.X + 1) * (Polynomial.X ^ 2 + C c₁ * Polynomial.X + C c₀)) = 0 →
            z.re < 0) ↔
        ∀ z : ℂ, z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ) = 0 → z.re < 0 := by
    constructor
    · intro h z hz
      refine h z ?_
      simp only [map_mul, map_add, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
      change (z + 1) * (z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ)) = 0
      rw [hz, mul_zero]
    · intro h z hz
      simp only [map_mul, map_add, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C] at hz
      change (z + 1) * (z ^ 2 + (c₁ : ℂ) * z + (c₀ : ℂ)) = 0 at hz
      rcases mul_eq_zero.mp hz with hz1 | hzq
      · rw [eq_neg_of_add_eq_zero_left hz1]; norm_num
      · exact h z hzq
  rw [hquad_iff, ODE.forall_re_neg_of_quadratic_iff]
  refine ⟨fun ⟨_, hc₀⟩ ↦ by linarith [(div_pos_iff_of_pos_right hκ1).mp hc₀],
    fun hlt ↦ ⟨hc₁, div_pos (by linarith) hκ1⟩⟩

/-! ### Section 2: VV Monotherapy 3D Subsystem and Equilibria -/

/-- Embedding of a 3-dimensional VV-only state $X = (y_u, y_1, x_1)$ into the 5-dimensional QSSA
state space via $(y_u, y_1, 0, x_1, 0)$. -/
@[expose]
def embedVVOnly (X : Fin 3 → ℝ) : Fin 5 → ℝ := mkQssaState (X 0) (X 1) 0 (X 2) 0

/-- Definitional unfolding of `embedVVOnly`. -/
theorem embedVVOnly_def (X : Fin 3 → ℝ) :
    embedVVOnly X = mkQssaState (X 0) (X 1) 0 (X 2) 0 := rfl

@[simp, grind =] theorem embedVVOnly_zero (X : Fin 3 → ℝ) : embedVVOnly X 0 = X 0 := rfl
@[simp, grind =] theorem embedVVOnly_one (X : Fin 3 → ℝ) : embedVVOnly X 1 = X 1 := rfl
@[simp, grind =] theorem embedVVOnly_two (X : Fin 3 → ℝ) : embedVVOnly X 2 = 0 := rfl
@[simp, grind =] theorem embedVVOnly_three (X : Fin 3 → ℝ) : embedVVOnly X 3 = X 2 := rfl
@[simp, grind =] theorem embedVVOnly_four (X : Fin 3 → ℝ) : embedVVOnly X 4 = 0 := rfl

/-- Right-hand side vector field of the 3-dimensional dimensionless VV monotherapy ODE subsystem
governing $(y_u, y_1, x_1)$ in the absence of VSV ($y_2 = 0, x_2 = 0$). -/
@[expose]
noncomputable def vvOnlyVectorField (p : NondimParams) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mkMonoState
    (X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1))
    (p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.a₁ * X 1)
    (p.b₁ * X 1 - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.δ₁ * X 2)

/-- Definitional unfolding of `vvOnlyVectorField`. -/
theorem vvOnlyVectorField_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyVectorField p X =
      mkMonoState
        (X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1))
        (p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.a₁ * X 1)
        (p.b₁ * X 1 - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.δ₁ * X 2) := rfl

/-- Uninfected tumor cell component ($dy_u / dt$) of `vvOnlyVectorField`. -/
@[simp, grind =] theorem vvOnlyVectorField_apply_zero (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyVectorField p X 0 =
      X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) := rfl

/-- VV-infected tumor cell component ($dy_1 / dt$) of `vvOnlyVectorField`. -/
@[simp, grind =] theorem vvOnlyVectorField_apply_one (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyVectorField p X 1 =
      p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.a₁ * X 1 := rfl

/-- Free VV component ($dx_1 / dt$) of `vvOnlyVectorField`. -/
@[simp, grind =] theorem vvOnlyVectorField_apply_two (p : NondimParams) (X : Fin 3 → ℝ) :
    vvOnlyVectorField p X 2 =
      p.b₁ * X 1 - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.δ₁ * X 2 := rfl

/-- Invariant-subspace intertwining for VV monotherapy: the 5-dimensional QSSA vector field
evaluated on `embedVVOnly X` equals `embedVVOnly (vvOnlyVectorField p X)`. -/
@[simp, grind =] theorem qssaVectorField_embedVVOnly (p : NondimParams) (X : Fin 3 → ℝ) :
    qssaVectorField p (embedVVOnly X) = embedVVOnly (vvOnlyVectorField p X) := by
  ext i; fin_cases i <;> simp

/-- The $3 \times 3$ Jacobian matrix of `vvOnlyVectorField p` at an arbitrary state
$X = (y_u, y_1, x_1) \in \mathbb{R}^3$. -/
@[expose]
noncomputable def vvOnlyJacobianAt (p : NondimParams) (X : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let D := p.κ₁ + X 0 + X 1
  let d₀ := p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2
  let d₁ := -p.β₁ * (X 0 * X 2) / D ^ 2
  let d₂ := p.β₁ * X 0 / D
  Matrix.of
    ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
      ![d₀, d₁ - p.a₁, d₂],
      ![-d₀, p.b₁ - d₁, -d₂ - p.δ₁]]

/-- Exact Fréchet derivative of `vvOnlyVectorField p` at any state $X \in \mathbb{R}^3$ satisfying
$\kappa_1 + X_0 + X_1 \neq 0$. -/
theorem hasFDerivAt_vvOnlyVectorField_at (p : NondimParams) (X : Fin 3 → ℝ)
    (hD : p.κ₁ + X 0 + X 1 ≠ 0) :
    HasFDerivAt (vvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vvOnlyJacobianAt p X).mulVecLin) X := by
  rw [← pi_rowCLM_eq_toContinuousLinearMap_mulVecLin, hasFDerivAt_pi]
  have hI :
      HasFDerivAt (fun Y : Fin 3 → ℝ ↦ p.β₁ * (Y 0 * Y 2) / (p.κ₁ + Y 0 + Y 1))
        (rowCLM
          (p.β₁ * X 2 * (p.κ₁ + X 1) / (p.κ₁ + X 0 + X 1) ^ 2)
          (-p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) ^ 2)
          (p.β₁ * X 0 / (p.κ₁ + X 0 + X 1))) X := by
    have haux := hasFDerivAt_monoInfectionAux p.β₁ p.κ₁ 0 X (by norm_num) hD
    have hfun :
        monoInfectionAux p.β₁ p.κ₁ 0 =
          fun Y : Fin 3 → ℝ ↦ p.β₁ * (Y 0 * Y 2) / (p.κ₁ + Y 0 + Y 1) := by
      ext Y; simp [monoInfectionAux]
    rw [hfun] at haux
    refine haux.congr_fderiv ?_; ext v; simp [rowCLM_apply]; ring
  have hlog := hasFDerivAt_logisticAux X
  have h1 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 1) proj1 X := proj1.hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 2) proj2 X := proj2.hasFDerivAt
  intro i; fin_cases i
  · refine (hlog.sub hI).congr_fderiv ?_; ext v; simp [vvOnlyJacobianAt, rowCLM_apply]; ring
  · refine (hI.sub (h1.const_mul p.a₁)).congr_fderiv ?_
    ext v; simp [vvOnlyJacobianAt, rowCLM_apply]; ring
  · refine (((h1.const_mul p.b₁).sub hI).sub (h2.const_mul p.δ₁)).congr_fderiv ?_
    ext v; simp [vvOnlyJacobianAt, rowCLM_apply]; ring

/-- Tumor-free equilibrium state $X^1_0 = (0, 0, 0)$ of the VV monotherapy model. -/
@[expose]
def vvOnlyX0 : Fin 3 → ℝ := 0

/-- Definitional unfolding of `vvOnlyX0`. -/
theorem vvOnlyX0_def : vvOnlyX0 = (0 : Fin 3 → ℝ) := rfl

/-- The tumor-free state $X^1_0 = (0, 0, 0)$ is an equilibrium of `vvOnlyVectorField`. -/
@[simp, grind =] theorem vvOnlyVectorField_vvOnlyX0 (p : NondimParams) :
    vvOnlyVectorField p vvOnlyX0 = 0 := by ext i; fin_cases i <;> simp [vvOnlyX0]

/-- Jacobian matrix of `vvOnlyVectorField` at the tumor-free equilibrium $X^1_0 = (0, 0, 0)$,
a lower-triangular matrix with diagonal entries $(1, -a_1, -\delta_1)$ and viral burst coupling
$b_1$ at entry $(2, 1)$. -/
@[expose]
noncomputable def vvOnlyJacobianX0 (p : NondimParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, -p.a₁, 0], ![0, p.b₁, -p.δ₁]]

/-- At $X^1_0 = (0, 0, 0)$, the general Jacobian `vvOnlyJacobianAt` reduces to
`vvOnlyJacobianX0`. -/
@[simp, grind =] theorem vvOnlyJacobianAt_vvOnlyX0 (p : NondimParams) :
    vvOnlyJacobianAt p vvOnlyX0 = vvOnlyJacobianX0 p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vvOnlyJacobianAt, vvOnlyJacobianX0, vvOnlyX0]

/-- Fréchet derivative of `vvOnlyVectorField p` at the tumor-free equilibrium $X^1_0 = (0, 0, 0)$
when $\kappa_1 \neq 0$. -/
theorem hasFDerivAt_vvOnlyVectorField_vvOnlyX0 (p : NondimParams) (hκ : p.κ₁ ≠ 0) :
    HasFDerivAt (vvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vvOnlyJacobianX0 p).mulVecLin) vvOnlyX0 := by
  rw [← vvOnlyJacobianAt_vvOnlyX0]
  exact hasFDerivAt_vvOnlyVectorField_at p vvOnlyX0 (by simpa [vvOnlyX0] using hκ)

/-- The Jacobian matrix `vvOnlyJacobianX0 p` at the tumor-free equilibrium $X^1_0$ has positive
eigenvalue $\lambda = 1$. -/
theorem eigenvalue_one_vvOnlyJacobianX0 (p : NondimParams) :
    aeval (1 : ℂ) (vvOnlyJacobianX0 p).charpoly = 0 :=
  aeval_one_charpoly_monoJacobianX0Aux p.a₁ p.b₁ p.δ₁

/-- The tumor-free VV equilibrium $X^1_0 = (0, 0, 0)$ is unstable: its Jacobian matrix
`vvOnlyJacobianX0 p` is never Hurwitz stable. -/
theorem not_isHurwitzStable_vvOnlyJacobianX0 (p : NondimParams) :
    ¬ (vvOnlyJacobianX0 p).IsHurwitzStable :=
  not_isHurwitzStable_monoJacobianX0Aux p.a₁ p.b₁ p.δ₁

/-- Tumor-dominant virus-free equilibrium state $X^1_1 = (1, 0, 0)$ of the VV monotherapy model. -/
@[expose]
def vvOnlyX1 : Fin 3 → ℝ := mkMonoState 1 0 0

/-- Definitional unfolding of `vvOnlyX1`. -/
theorem vvOnlyX1_def : vvOnlyX1 = mkMonoState 1 0 0 := rfl

/-- The tumor-dominant state $X^1_1 = (1, 0, 0)$ is an equilibrium of `vvOnlyVectorField`. -/
@[simp, grind =] theorem vvOnlyVectorField_vvOnlyX1 (p : NondimParams) :
    vvOnlyVectorField p vvOnlyX1 = 0 := by ext i; fin_cases i <;> simp [vvOnlyX1]

private noncomputable def logisticEscapeVV (u₀ t : ℝ) : ℝ :=
  u₀ * Real.exp t / (1 - u₀ + u₀ * Real.exp t)

private lemma logisticEscapeVV_pos {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < logisticEscapeVV u₀ t := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  exact div_pos (mul_pos hu₀.1 (Real.exp_pos t)) hden

private lemma logisticEscapeVV_lt_one {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    logisticEscapeVV u₀ t < 1 := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  rw [logisticEscapeVV, div_lt_one hden]
  linarith [hu₀.2]

private lemma logisticEscapeVV_zero (u₀ : ℝ) : logisticEscapeVV u₀ 0 = u₀ := by
  simp [logisticEscapeVV, Real.exp_zero]

private lemma hasDerivAt_logisticEscapeVV {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (logisticEscapeVV u₀)
      (logisticEscapeVV u₀ t * (1 - logisticEscapeVV u₀ t)) t := by
  have hden : 1 - u₀ + u₀ * Real.exp t ≠ 0 := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  have hnum : HasDerivAt (fun s ↦ u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul u₀
  have hden' : HasDerivAt (fun s ↦ 1 - u₀ + u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    hnum.const_add (1 - u₀)
  refine (hnum.div hden' hden).congr_deriv ?_
  simp only [logisticEscapeVV]
  field_simp [hden]

private lemma tendsto_logisticEscapeVV {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (logisticEscapeVV u₀) Filter.atTop (nhds 1) := by
  have heq : logisticEscapeVV u₀ = fun t ↦ u₀ / ((1 - u₀) * Real.exp (-t) + u₀) := by
    ext t
    rw [logisticEscapeVV, Real.exp_neg]
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp [hexp]
  rw [heq]
  have hden :
      Filter.Tendsto (fun t ↦ (1 - u₀) * Real.exp (-t) + u₀) Filter.atTop (nhds u₀) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - u₀)).add_const u₀)
  have hlim := (tendsto_const_nhds (x := u₀)).div hden hu₀.1.ne'
  simpa [Pi.div_def, div_self hu₀.1.ne'] using hlim

private lemma norm_mkMonoState_zero_zero (u : ℝ) : ‖mkMonoState u 0 0‖ = |u| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg u)]
    intro i; fin_cases i <;> simp
  · simpa using norm_le_pi_norm (mkMonoState u 0 0) 0

/-- Explicit nonlinear trajectory divergence from the tumor-free VV equilibrium
$X^1_0 = (0, 0, 0)$ (Theorem 2(1), `Main_file.tex:464`): for any parameter set `p`, any
perturbation bound `δ > 0`, and any escape radius `r ∈ (0, 1)`, there exists a global
non-negative solution `x : ℝ → Fin 3 → ℝ` of `vvOnlyVectorField p` staying inside the bounded
biologically feasible region (`0 ≤ x t i` and `x t 0 + x t 1 < 1`) with `0 < ‖x 0 - vvOnlyX0‖ < δ`
that converges to $X^1_1 = (1, 0, 0)$ as $t \to \infty$ and escapes the $r$-ball around $X^1_0$
(`∀ t ≥ T, r ≤ ‖x t - vvOnlyX0‖`). -/
theorem exists_trajectory_escape_vvOnlyX0 (p : NondimParams) {δ r : ℝ} (hδ : 0 < δ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : ℝ → Fin 3 → ℝ,
      (∀ t : ℝ, HasDerivAt x (vvOnlyVectorField p (x t)) t) ∧
      (∀ t : ℝ, (∀ i, 0 ≤ x t i) ∧ x t 0 + x t 1 < 1) ∧
      0 < ‖x 0 - vvOnlyX0‖ ∧ ‖x 0 - vvOnlyX0‖ < δ ∧
      Filter.Tendsto x Filter.atTop (nhds vvOnlyX1) ∧
      ∃ T ≥ (0 : ℝ), ∀ t ≥ T, r ≤ ‖x t - vvOnlyX0‖ := by
  let u₀ : ℝ := min (δ / 2) (1 / 2)
  have hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (half_pos hδ) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let x : ℝ → Fin 3 → ℝ := fun t ↦ mkMonoState (logisticEscapeVV u₀ t) 0 0
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    let v := mkMonoState (logisticEscapeVV u₀ t * (1 - logisticEscapeVV u₀ t)) (0 : ℝ) 0
    have hvf : vvOnlyVectorField p (x t) = v := by
      ext i; fin_cases i <;> simp [x, v]
    rw [hvf, hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt x
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) t := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact (hasDerivAt_logisticEscapeVV hu₀ t).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
    have hclm : ContinuousLinearMap.pi (fun i : Fin 3 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) =
        ContinuousLinearMap.toSpanSingleton ℝ v := by
      apply ContinuousLinearMap.ext_ring; funext i; simp
    rw [← hclm]
    exact hpi
  · intro t
    have hpos := logisticEscapeVV_pos hu₀ t
    have hlt := logisticEscapeVV_lt_one hu₀ t
    refine ⟨fun i ↦ ?_, by simpa [x] using hlt⟩
    fin_cases i <;> simp [x, hpos.le]
  · simp [x, vvOnlyX0, logisticEscapeVV_zero, norm_mkMonoState_zero_zero,
      abs_of_pos hu₀.1, hu₀.1]
  · simp only [x, vvOnlyX0, sub_zero, logisticEscapeVV_zero, norm_mkMonoState_zero_zero,
      abs_of_pos hu₀.1]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa [x, vvOnlyX1] using tendsto_logisticEscapeVV hu₀
    · simp [x, vvOnlyX1]
    · simp [x, vvOnlyX1]
  · obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_logisticEscapeVV hu₀).eventually (Ioi_mem_nhds hr.2))
    refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have hpos := (logisticEscapeVV_pos hu₀ t).le
    have hgt : r < logisticEscapeVV u₀ t := hT₀ t (le_trans (le_max_left _ _) ht)
    simpa [x, vvOnlyX0, norm_mkMonoState_zero_zero, abs_of_nonneg hpos] using hgt.le

/-- Nonlinear Lyapunov instability of the tumor-free VV equilibrium $X^1_0 = (0, 0, 0)$
(Theorem 2(1), `Main_file.tex:464`): for every radius $r \in (0, 1)$, no $\delta > 0$ keeps all
non-negative trajectories starting within $\delta$ of $X^1_0$ inside the $r$-ball around
$X^1_0$ for all $t \ge 0$. -/
theorem not_lyapunovStable_vvOnlyX0 (p : NondimParams) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ δ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, 0 ≤ x t i) →
        ‖x 0 - vvOnlyX0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - vvOnlyX0‖ < r := by
  rintro ⟨δ, hδ, hstab⟩
  obtain ⟨x, hderiv, hfeas, _, hx0, _, T, hT0, hT⟩ := exists_trajectory_escape_vvOnlyX0 p hδ hr
  have hcont : ContinuousOn x (Set.Ici 0) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hderivWithin : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (vvOnlyVectorField p (x t)) (Set.Ici 0) t :=
    fun t _ ↦ (hderiv t).hasDerivWithinAt
  have hnn : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, 0 ≤ x t i := fun t _ ↦ (hfeas t).1
  have hlt := hstab x hcont hderivWithin hnn hx0 T hT0
  exact absurd (hT T le_rfl) (not_le_of_gt hlt)

/-- Jacobian matrix of `vvOnlyVectorField` at the tumor-dominant equilibrium $X^1_1 = (1, 0, 0)$. -/
@[expose]
noncomputable def vvOnlyJacobianX1 (p : NondimParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-1, -1, -p.β₁ / (p.κ₁ + 1)],
      ![0, -p.a₁, p.β₁ / (p.κ₁ + 1)],
      ![0, p.b₁, -p.β₁ / (p.κ₁ + 1) - p.δ₁]]

/-- At $X^1_1 = (1, 0, 0)$, the general Jacobian `vvOnlyJacobianAt` reduces to
`vvOnlyJacobianX1`. -/
@[simp, grind =] theorem vvOnlyJacobianAt_vvOnlyX1 (p : NondimParams) :
    vvOnlyJacobianAt p vvOnlyX1 = vvOnlyJacobianX1 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vvOnlyJacobianAt, vvOnlyJacobianX1, vvOnlyX1, neg_div]; ring

/-- Fréchet derivative of `vvOnlyVectorField p` at the tumor-dominant equilibrium
$X^1_1 = (1, 0, 0)$ when $\kappa_1 + 1 \neq 0$. -/
theorem hasFDerivAt_vvOnlyVectorField_vvOnlyX1 (p : NondimParams) (hκ : p.κ₁ + 1 ≠ 0) :
    HasFDerivAt (vvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vvOnlyJacobianX1 p).mulVecLin) vvOnlyX1 := by
  rw [← vvOnlyJacobianAt_vvOnlyX1]
  exact hasFDerivAt_vvOnlyVectorField_at p vvOnlyX1 (by simpa [vvOnlyX1] using hκ)

/-- Factored characteristic polynomial of `vvOnlyJacobianX1 p` at the tumor-dominant equilibrium
$X^1_1 = (1, 0, 0)$. -/
theorem charpoly_vvOnlyJacobianX1 (p : NondimParams) (hκ : p.κ₁ + 1 ≠ 0) :
    (vvOnlyJacobianX1 p).charpoly =
      (Polynomial.X + 1) *
        (Polynomial.X ^ 2 +
          C ((p.δ₁ + p.β₁ + p.a₁ + p.δ₁ * p.κ₁ + p.a₁ * p.κ₁) / (p.κ₁ + 1)) * Polynomial.X +
          C ((p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) - p.b₁ * p.β₁) / (p.κ₁ + 1))) :=
  charpoly_monoJacobianX1Aux hκ

/-- Necessary and sufficient condition for Hurwitz stability of the tumor-dominant VV equilibrium
$X^1_1 = (1, 0, 0)$: for positive parameters, `vvOnlyJacobianX1 p` is Hurwitz stable if and only if
$b_1 \beta_1 < a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1)$. -/
theorem isHurwitzStable_vvOnlyJacobianX1_iff {p : NondimParams} (hp : p.IsPositive) :
    (vvOnlyJacobianX1 p).IsHurwitzStable ↔ p.b₁ * p.β₁ < p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) :=
  isHurwitzStable_monoJacobianX1Aux_iff hp.β₁_pos hp.κ₁_pos hp.a₁_pos hp.δ₁_pos

/-- Nonlinear local exponential stability of the tumor-dominant VV equilibrium $X^1_1 = (1, 0, 0)$
when $b_1 \beta_1 < a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1)$. -/
theorem exists_ball_localExpDecay_vvOnlyX1 {p : NondimParams} (hp : p.IsPositive)
    (hstab : p.b₁ * p.β₁ < p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁)) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - vvOnlyX1‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - vvOnlyX1‖ < r ∧
          ‖x t - vvOnlyX1‖ ≤ K * Real.exp (-α * t) * ‖x 0 - vvOnlyX1‖ := by
  have hκ : p.κ₁ + 1 ≠ 0 := by have := hp.κ₁_pos; linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (vvOnlyVectorField_vvOnlyX1 p) (hasFDerivAt_vvOnlyVectorField_vvOnlyX1 p hκ)
    ((isHurwitzStable_vvOnlyJacobianX1_iff hp).mpr hstab)

/-! ### Section 3: VV Monotherapy Positive Coexistence Equilibrium $X^1_c$ -/

/-- Exact algebraic characterization of any positive VV monotherapy coexistence equilibrium
$X = (y_u, y_1, x_1)$: under positive parameters and $X_0, X_1 > 0$,
`vvOnlyVectorField p X = 0` holds if and only if $X_1 = X_0 (1 - X_0) / (X_0 + a_1)$,
$X_2 = ((b_1 - a_1) / \delta_1) X_1$, and $X_0$ satisfies the quadratic equation
$(b_1 - a_1) \beta_1 X_0^2 + (a_1 (b_1 \beta_1 - a_1 (\beta_1 + \delta_1)) -
a_1 \delta_1 (\kappa_1 + 1)) X_0 - a_1^2 \delta_1 \kappa_1 = 0$. -/
theorem isPosVVOnlyEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0 : 0 < X 0) (h1 : 0 < X 1) :
    vvOnlyVectorField p X = 0 ↔
      X 1 = X 0 * (1 - X 0) / (X 0 + p.a₁) ∧
      X 2 = (p.b₁ - p.a₁) / p.δ₁ * X 1 ∧
      (p.b₁ - p.a₁) * p.β₁ * X 0 ^ 2 +
        (p.a₁ * (p.b₁ * p.β₁ - p.a₁ * (p.β₁ + p.δ₁)) - p.a₁ * p.δ₁ * (p.κ₁ + 1)) * X 0 -
        p.a₁ ^ 2 * p.δ₁ * p.κ₁ = 0 := by
  have ha₁ : 0 < p.a₁ := hp.a₁_pos; have hδ₁ : 0 < p.δ₁ := hp.δ₁_pos
  have hκ₁ : 0 < p.κ₁ := hp.κ₁_pos
  have hD : 0 < p.κ₁ + X 0 + X 1 := by linarith
  have hua : 0 < X 0 + p.a₁ := by linarith
  constructor
  · intro hF
    have hF0 : X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) = 0 := by
      simpa using congrFun hF 0
    have hF1 : p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.a₁ * X 1 = 0 := by
      simpa using congrFun hF 1
    have hF2 : p.b₁ * X 1 - p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) - p.δ₁ * X 2 = 0 := by
      simpa using congrFun hF 2
    have hy1_rel : X 1 * (X 0 + p.a₁) = X 0 * (1 - X 0) := by linear_combination -(hF0 + hF1)
    have hy1 : X 1 = X 0 * (1 - X 0) / (X 0 + p.a₁) := (eq_div_iff hua.ne').mpr hy1_rel
    have hx1_rel : X 2 * p.δ₁ = (p.b₁ - p.a₁) * X 1 := by linear_combination -(hF1 + hF2)
    have hx1 : X 2 = (p.b₁ - p.a₁) / p.δ₁ * X 1 := by
      rw [div_mul_eq_mul_div, eq_div_iff hδ₁.ne']; exact hx1_rel
    have hinf : p.β₁ * (X 0 * X 2) = p.a₁ * X 1 * (p.κ₁ + X 0 + X 1) :=
      (div_eq_iff hD.ne').mp (sub_eq_zero.mp hF1)
    have hquad_mul :
        X 1 * ((p.b₁ - p.a₁) * p.β₁ * X 0 ^ 2 +
          (p.a₁ * (p.b₁ * p.β₁ - p.a₁ * (p.β₁ + p.δ₁)) - p.a₁ * p.δ₁ * (p.κ₁ + 1)) * X 0 -
          p.a₁ ^ 2 * p.δ₁ * p.κ₁) = 0 := by
      linear_combination
        (X 0 + p.a₁) * p.δ₁ * hinf -
        p.β₁ * X 0 * (X 0 + p.a₁) * hx1_rel +
        p.a₁ * p.δ₁ * X 1 * hy1_rel
    exact ⟨hy1, hx1, (mul_eq_zero.mp hquad_mul).resolve_left h1.ne'⟩
  · rintro ⟨hy1, hx1, hquad⟩
    have hy1_rel : X 1 * (X 0 + p.a₁) = X 0 * (1 - X 0) := (eq_div_iff hua.ne').mp hy1
    have hx1_rel : X 2 * p.δ₁ = (p.b₁ - p.a₁) * X 1 := by
      have : X 2 = (p.b₁ - p.a₁) * X 1 / p.δ₁ := by rw [hx1, div_mul_eq_mul_div]
      exact (eq_div_iff hδ₁.ne').mp this
    have hinf_mul :
        (X 0 + p.a₁) * p.δ₁ * (p.β₁ * (X 0 * X 2) - p.a₁ * X 1 * (p.κ₁ + X 0 + X 1)) = 0 := by
      linear_combination
        X 1 * hquad + p.β₁ * X 0 * (X 0 + p.a₁) * hx1_rel - p.a₁ * p.δ₁ * X 1 * hy1_rel
    have hinf : p.β₁ * (X 0 * X 2) = p.a₁ * X 1 * (p.κ₁ + X 0 + X 1) := by
      have hne : (X 0 + p.a₁) * p.δ₁ ≠ 0 := mul_ne_zero hua.ne' hδ₁.ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hinf_mul).resolve_left hne)
    have hdiv : p.β₁ * (X 0 * X 2) / (p.κ₁ + X 0 + X 1) = p.a₁ * X 1 :=
      (div_eq_iff hD.ne').mpr hinf
    ext i; fin_cases i
    · change vvOnlyVectorField p X 0 = 0
      rw [vvOnlyVectorField_apply_zero, hdiv]; linear_combination -hy1_rel
    · change vvOnlyVectorField p X 1 = 0
      rw [vvOnlyVectorField_apply_one, hdiv, sub_self]
    · change vvOnlyVectorField p X 2 = 0
      rw [vvOnlyVectorField_apply_two, hdiv]; linear_combination -hx1_rel

/-- Leading quadratic coefficient $A_1 = (b_1 - a_1) \beta_1$ for the VV coexistence tumor
density $y_u^*$. -/
@[expose]
def vvQuadA (p : NondimParams) : ℝ := (p.b₁ - p.a₁) * p.β₁

/-- Linear quadratic coefficient
$B_1 = a_1 (b_1 \beta_1 - a_1 (\beta_1 + \delta_1)) - a_1 \delta_1 (\kappa_1 + 1)$ for the VV
coexistence tumor density $y_u^*$. -/
@[expose]
def vvQuadB (p : NondimParams) : ℝ :=
  p.a₁ * (p.b₁ * p.β₁ - p.a₁ * (p.β₁ + p.δ₁)) - p.a₁ * p.δ₁ * (p.κ₁ + 1)

/-- Constant quadratic coefficient $C_1 = -a_1^2 \delta_1 \kappa_1$ for the VV coexistence tumor
density $y_u^*$. -/
@[expose]
def vvQuadC (p : NondimParams) : ℝ := -(p.a₁ ^ 2 * p.δ₁ * p.κ₁)

/-- Uninfected tumor density $y_u^*$ at the positive VV coexistence equilibrium $X^1_c$. -/
@[expose]
noncomputable def vvCoexistenceYu (p : NondimParams) : ℝ :=
  (-vvQuadB p + Real.sqrt (vvQuadB p ^ 2 - 4 * vvQuadA p * vvQuadC p)) / (2 * vvQuadA p)

/-- VV-infected tumor cell density $y_1^* = y_u^* (1 - y_u^*) / (y_u^* + a_1)$ at the positive VV
coexistence equilibrium $X^1_c$. -/
@[expose]
noncomputable def vvCoexistenceY1 (p : NondimParams) : ℝ :=
  vvCoexistenceYu p * (1 - vvCoexistenceYu p) / (vvCoexistenceYu p + p.a₁)

/-- Free VV concentration $x_1^* = ((b_1 - a_1) / \delta_1) y_1^*$ at the positive VV coexistence
equilibrium $X^1_c$. -/
@[expose]
noncomputable def vvCoexistenceX1 (p : NondimParams) : ℝ :=
  (p.b₁ - p.a₁) / p.δ₁ * vvCoexistenceY1 p

/-- Explicit positive coexistence equilibrium $X^1_c = (y_u^*, y_1^*, x_1^*)$ of the VV monotherapy
subsystem. -/
@[expose]
noncomputable def vvCoexistenceState (p : NondimParams) : Fin 3 → ℝ :=
  mkMonoState (vvCoexistenceYu p) (vvCoexistenceY1 p) (vvCoexistenceX1 p)

/-- Definitional unfolding of `vvCoexistenceState`. -/
theorem vvCoexistenceState_def (p : NondimParams) :
    vvCoexistenceState p =
      mkMonoState (vvCoexistenceYu p) (vvCoexistenceY1 p) (vvCoexistenceX1 p) := rfl

private lemma vvQuad_eval_one (p : NondimParams) :
    vvQuadA p + vvQuadB p + vvQuadC p =
      (1 + p.a₁) * (p.b₁ * p.β₁ - p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁)) := by
  unfold vvQuadA vvQuadB vvQuadC; ring

private lemma vvQuad_one_sub_identity (p : NondimParams) (u : ℝ) :
    u * (vvQuadA p + vvQuadB p + vvQuadC p) -
        (vvQuadA p * u ^ 2 + vvQuadB p * u + vvQuadC p) =
      (1 - u) * (vvQuadA p * u - vvQuadC p) := by ring

private lemma vvQuad_unique_root_identity (p : NondimParams) (u₁ u₂ : ℝ) :
    u₂ * (vvQuadA p * u₁ ^ 2 + vvQuadB p * u₁ + vvQuadC p) -
        u₁ * (vvQuadA p * u₂ ^ 2 + vvQuadB p * u₂ + vvQuadC p) =
      (u₁ - u₂) * (vvQuadA p * u₁ * u₂ - vvQuadC p) := by ring

/-- When $a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$, the constructed state
`vvCoexistenceState p` is a strictly positive coexistence equilibrium of `vvOnlyVectorField p`
with $y_u^* \in (0, 1)$. -/
theorem isPosMonoEquilibrium_vvCoexistenceState {p : NondimParams} (hp : p.IsPositive)
    (h : p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁) :
    IsPosMonoEquilibrium (vvOnlyVectorField p) (vvCoexistenceState p) ∧
      vvCoexistenceState p 0 < 1 := by
  have hβ₁ : 0 < p.β₁ := hp.β₁_pos; have hκ₁ : 0 < p.κ₁ := hp.κ₁_pos
  have ha₁ : 0 < p.a₁ := hp.a₁_pos; have hδ₁ : 0 < p.δ₁ := hp.δ₁_pos
  have hab : p.a₁ < p.b₁ := by
    have h1 : 0 < p.a₁ * p.δ₁ := mul_pos ha₁ hδ₁
    have h2 : 0 < p.a₁ * p.δ₁ * p.κ₁ := by positivity
    exact lt_of_mul_lt_mul_right (by linarith : p.a₁ * p.β₁ < p.b₁ * p.β₁) hβ₁.le
  have hA : 0 < vvQuadA p := by unfold vvQuadA; positivity
  have hC : vvQuadC p < 0 := by
    unfold vvQuadC; linarith [show 0 < p.a₁ ^ 2 * p.δ₁ * p.κ₁ by positivity]
  have hdisc : vvQuadB p ^ 2 < vvQuadB p ^ 2 - 4 * vvQuadA p * vvQuadC p := by nlinarith
  set s := Real.sqrt (vvQuadB p ^ 2 - 4 * vvQuadA p * vvQuadC p)
  have hsqrt_gt : |vvQuadB p| < s := by
    dsimp [s]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc
  have hB_le : vvQuadB p ≤ |vvQuadB p| := le_abs_self _
  set u := vvCoexistenceYu p
  have hu_def : u = (-vvQuadB p + s) / (2 * vvQuadA p) := rfl
  have hu_pos : 0 < u := by rw [hu_def]; exact div_pos (by linarith) (by linarith)
  have hsq : s ^ 2 = vvQuadB p ^ 2 - 4 * vvQuadA p * vvQuadC p :=
    Real.sq_sqrt (by linarith [sq_nonneg (vvQuadB p)])
  have hquad_u : vvQuadA p * u ^ 2 + vvQuadB p * u + vvQuadC p = 0 := by
    rw [hu_def]; field_simp [hA.ne']; linear_combination hsq
  have hQ1 : 0 < vvQuadA p + vvQuadB p + vvQuadC p := by
    rw [vvQuad_eval_one]; exact mul_pos (by linarith) (by linarith)
  have hu_lt_one : u < 1 := by
    have hid := vvQuad_one_sub_identity p u; rw [hquad_u, sub_zero] at hid
    have hlhs : 0 < u * (vvQuadA p + vvQuadB p + vvQuadC p) := mul_pos hu_pos hQ1
    nlinarith [show 0 < vvQuadA p * u - vvQuadC p by nlinarith]
  have hy1_pos : 0 < vvCoexistenceY1 p := by
    unfold vvCoexistenceY1; have : 0 < 1 - u := by linarith
    positivity
  have hx1_pos : 0 < vvCoexistenceX1 p := by
    unfold vvCoexistenceX1; have : 0 < p.b₁ - p.a₁ := by linarith
    positivity
  have hF0 : vvOnlyVectorField p (vvCoexistenceState p) = 0 := by
    rw [isPosVVOnlyEquilibrium_iff hp hu_pos hy1_pos]; refine ⟨rfl, rfl, ?_⟩
    change (p.b₁ - p.a₁) * p.β₁ * u ^ 2 +
      (p.a₁ * (p.b₁ * p.β₁ - p.a₁ * (p.β₁ + p.δ₁)) - p.a₁ * p.δ₁ * (p.κ₁ + 1)) * u -
      p.a₁ ^ 2 * p.δ₁ * p.κ₁ = 0
    unfold vvQuadA vvQuadB vvQuadC at hquad_u; linear_combination hquad_u
  exact ⟨⟨hu_pos, hy1_pos, hx1_pos, hF0⟩, hu_lt_one⟩

/-- Any positive coexistence equilibrium of `vvOnlyVectorField p` coincides with
`vvCoexistenceState p` and satisfies
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$. -/
theorem eq_vvCoexistenceState_of_isPosMonoEquilibrium {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    X = vvCoexistenceState p ∧ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ := by
  rcases hX with ⟨h0, h1, h2, hF⟩
  obtain ⟨hy1, hx1, hquad⟩ := (isPosVVOnlyEquilibrium_iff hp h0 h1).mp hF
  have ha₁ : 0 < p.a₁ := hp.a₁_pos; have hδ₁ : 0 < p.δ₁ := hp.δ₁_pos
  have hκ₁ : 0 < p.κ₁ := hp.κ₁_pos; have hβ₁ : 0 < p.β₁ := hp.β₁_pos
  have hab : p.a₁ < p.b₁ := by
    have hdiv : 0 < (p.b₁ - p.a₁) / p.δ₁ := pos_of_mul_pos_left (hx1 ▸ h2) h1.le
    linarith [(div_pos_iff_of_pos_right hδ₁).mp hdiv]
  have hu_lt_one : X 0 < 1 := by
    have hua : 0 < X 0 + p.a₁ := by linarith
    have hnum : 0 < X 0 * (1 - X 0) := (div_pos_iff_of_pos_right hua).mp (hy1 ▸ h1)
    linarith [pos_of_mul_pos_right hnum h0.le]
  have hA : 0 < vvQuadA p := by unfold vvQuadA; positivity
  have hC : vvQuadC p < 0 := by
    unfold vvQuadC; linarith [show 0 < p.a₁ ^ 2 * p.δ₁ * p.κ₁ by positivity]
  have hquad' : vvQuadA p * X 0 ^ 2 + vvQuadB p * X 0 + vvQuadC p = 0 := by
    unfold vvQuadA vvQuadB vvQuadC; linear_combination hquad
  have hlt : p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ := by
    have hid := vvQuad_one_sub_identity p (X 0); rw [hquad', sub_zero] at hid
    have hrhs : 0 < (1 - X 0) * (vvQuadA p * X 0 - vvQuadC p) :=
      mul_pos (by linarith) (by nlinarith)
    rw [← hid, vvQuad_eval_one] at hrhs
    have h1a : 0 < X 0 * (1 + p.a₁) := by positivity
    nlinarith
  obtain ⟨⟨hu_c_pos, hy1_c_pos, _, hF_c⟩, _⟩ := isPosMonoEquilibrium_vvCoexistenceState hp hlt
  obtain ⟨_, _, hquad_c⟩ := (isPosVVOnlyEquilibrium_iff hp hu_c_pos hy1_c_pos).mp hF_c
  have hquad_c' :
      vvQuadA p * vvCoexistenceYu p ^ 2 + vvQuadB p * vvCoexistenceYu p + vvQuadC p = 0 := by
    change (p.b₁ - p.a₁) * p.β₁ * vvCoexistenceYu p ^ 2 +
      (p.a₁ * (p.b₁ * p.β₁ - p.a₁ * (p.β₁ + p.δ₁)) - p.a₁ * p.δ₁ * (p.κ₁ + 1)) *
        vvCoexistenceYu p - p.a₁ ^ 2 * p.δ₁ * p.κ₁ = 0 at hquad_c
    unfold vvQuadA vvQuadB vvQuadC; linear_combination hquad_c
  have huniq := vvQuad_unique_root_identity p (X 0) (vvCoexistenceYu p)
  rw [hquad', hquad_c', mul_zero, mul_zero, sub_self] at huniq
  have hfactor_pos : 0 < vvQuadA p * X 0 * vvCoexistenceYu p - vvQuadC p := by
    have : 0 < vvQuadA p * X 0 * vvCoexistenceYu p := mul_pos (mul_pos hA h0) hu_c_pos; linarith
  have hu_eq : X 0 = vvCoexistenceYu p :=
    sub_eq_zero.mp ((mul_eq_zero.mp huniq.symm).resolve_right hfactor_pos.ne')
  have hy_eq : X 1 = vvCoexistenceY1 p := by rw [hy1, hu_eq]; rfl
  have hx_eq : X 2 = vvCoexistenceX1 p := by rw [hx1, hy_eq]; rfl
  refine ⟨?_, hlt⟩
  ext i; fin_cases i <;> assumption

/-- Necessary and sufficient condition for the existence of a positive VV monotherapy coexistence
equilibrium: a positive equilibrium exists if and only if
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$. -/
theorem exists_pos_vvOnlyEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) :
    (∃ X : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField p) X) ↔
      p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ :=
  ⟨fun ⟨_, hX⟩ ↦ (eq_vvCoexistenceState_of_isPosMonoEquilibrium hp hX).2,
    fun h ↦ ⟨vvCoexistenceState p, (isPosMonoEquilibrium_vvCoexistenceState hp h).1⟩⟩

/-- Necessary and sufficient condition for the existence and uniqueness of a positive VV monotherapy
coexistence equilibrium: there exists a unique positive equilibrium if and only if
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$. -/
theorem existsUnique_pos_vvOnlyEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) :
    (∃! X : Fin 3 → ℝ, IsPosMonoEquilibrium (vvOnlyVectorField p) X) ↔
      p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ :=
  ⟨fun ⟨_, hX, _⟩ ↦ (eq_vvCoexistenceState_of_isPosMonoEquilibrium hp hX).2,
    fun h ↦ ⟨vvCoexistenceState p, (isPosMonoEquilibrium_vvCoexistenceState hp h).1,
      fun _ hY ↦ (eq_vvCoexistenceState_of_isPosMonoEquilibrium hp hY).1⟩⟩

/-- Exact negative-trace identity for the VV monotherapy Jacobian at any positive coexistence
equilibrium $X = (y_u^*, y_1^*, x_1^*)$:
$-\mathrm{tr}(J(X)) = y_u^* + a_1 + \frac{\beta_1 y_u^*}{\kappa_1 + y_u^* + y_1^*} + \delta_1$. -/
theorem neg_trace_vvOnlyJacobianAt_eq_of_isPosMonoEquilibrium {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    -(vvOnlyJacobianAt p X).trace =
      X 0 + p.a₁ + p.β₁ * X 0 / (p.κ₁ + X 0 + X 1) + p.δ₁ := by
  rcases hX with ⟨h0, h1, _, hF⟩
  have hκ₁ : 0 < p.κ₁ := hp.κ₁_pos
  set D := p.κ₁ + X 0 + X 1
  have hD : D ≠ 0 := by dsimp [D]; linarith
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h0ne : X 0 ≠ 0 := h0.ne'
  have hF0 : X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / D = 0 := by
    simpa [D] using congrFun hF 0
  have hF1 : p.β₁ * (X 0 * X 2) / D - p.a₁ * X 1 = 0 := by
    simpa [D] using congrFun hF 1
  have hinf : p.β₁ * (X 0 * X 2) = p.a₁ * X 1 * D :=
    (div_eq_iff hD).mp (sub_eq_zero.mp hF1)
  have hlog : X 0 * (1 - X 0 - X 1) = p.a₁ * X 1 := by linear_combination hF0 + hF1
  have hd01 :
      p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2 + p.β₁ * (X 0 * X 2) / D ^ 2 = 1 - X 0 - X 1 := by
    apply mul_left_cancel₀ hD2
    apply mul_left_cancel₀ h0ne
    have hmul :
        X 0 * (D ^ 2 * (p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2 + p.β₁ * (X 0 * X 2) / D ^ 2)) =
          p.β₁ * (X 0 * X 2) * D := by
      rw [mul_add, mul_div_cancel₀ _ hD2, mul_div_cancel₀ _ hD2]
      dsimp [D]; ring
    rw [hmul, hinf]
    linear_combination -D ^ 2 * hlog
  rw [Matrix.trace_fin_three]
  simp only [vvOnlyJacobianAt, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  change -(1 - 2 * X 0 - X 1 - p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2 +
      (-p.β₁ * (X 0 * X 2) / D ^ 2 - p.a₁) + (-(p.β₁ * X 0 / D) - p.δ₁)) =
    X 0 + p.a₁ + p.β₁ * X 0 / D + p.δ₁
  linear_combination hd01

/-- At any positive VV coexistence equilibrium $X$, the Jacobian matrix `vvOnlyJacobianAt p X` has
strictly negative trace. -/
theorem trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    (vvOnlyJacobianAt p X).trace < 0 := by
  have htr := neg_trace_vvOnlyJacobianAt_eq_of_isPosMonoEquilibrium hp hX
  rcases hX with ⟨h0, h1, _, _⟩
  have hβ₁ := hp.β₁_pos; have hκ₁ := hp.κ₁_pos; have ha₁ := hp.a₁_pos; have hδ₁ := hp.δ₁_pos
  have hpos : 0 < X 0 + p.a₁ + p.β₁ * X 0 / (p.κ₁ + X 0 + X 1) + p.δ₁ := by positivity
  linarith

/-- Exact negative-determinant identity for the VV monotherapy Jacobian at any positive coexistence
equilibrium $X = (y_u^*, y_1^*, x_1^*)$:
$-\det(J(X)) = \frac{a_1 \delta_1 y_1^*}{y_u^* (\kappa_1 + y_u^* + y_1^*)}
((y_u^* + a_1) \kappa_1 + (y_u^*)^2 + y_u^* y_1^*)$. -/
theorem neg_det_vvOnlyJacobianAt_eq_of_isPosMonoEquilibrium {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    -(vvOnlyJacobianAt p X).det =
      (p.a₁ * p.δ₁ * X 1 / (X 0 * (p.κ₁ + X 0 + X 1))) *
        ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1) := by
  rcases hX with ⟨h0, h1, _, hF⟩
  have hκ₁ : 0 < p.κ₁ := hp.κ₁_pos
  set D := p.κ₁ + X 0 + X 1
  have hD : D ≠ 0 := by dsimp [D]; linarith
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have h0ne : X 0 ≠ 0 := h0.ne'
  have hF0 : X 0 * (1 - X 0 - X 1) - p.β₁ * (X 0 * X 2) / D = 0 := by
    simpa [D] using congrFun hF 0
  have hF1 : p.β₁ * (X 0 * X 2) / D - p.a₁ * X 1 = 0 := by
    simpa [D] using congrFun hF 1
  have hF2 : p.b₁ * X 1 - p.β₁ * (X 0 * X 2) / D - p.δ₁ * X 2 = 0 := by
    simpa [D] using congrFun hF 2
  have hinf : p.β₁ * (X 0 * X 2) = p.a₁ * X 1 * D :=
    (div_eq_iff hD).mp (sub_eq_zero.mp hF1)
  have hlog : X 0 * (1 - X 0 - X 1) = p.a₁ * X 1 := by linear_combination hF0 + hF1
  have hx1_rel : X 2 * p.δ₁ = (p.b₁ - p.a₁) * X 1 := by linear_combination -(hF1 + hF2)
  set d₀ := p.β₁ * X 2 * (p.κ₁ + X 1) / D ^ 2
  set d₁ := -p.β₁ * (X 0 * X 2) / D ^ 2
  set d₂ := p.β₁ * X 0 / D
  have hdet_poly :
      -(vvOnlyJacobianAt p X).det =
        p.δ₁ * (X 0 + p.a₁) * d₀ -
          (1 - 2 * X 0 - X 1) * (p.δ₁ * (-d₁ + p.a₁) - d₂ * (p.b₁ - p.a₁)) := by
    change -(Matrix.of
      ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
        ![d₀, d₁ - p.a₁, d₂],
        ![-d₀, p.b₁ - d₁, -d₂ - p.δ₁]]).det = _
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hd₂ : d₂ * (p.b₁ - p.a₁) = p.a₁ * p.δ₁ := by
    dsimp [d₂]; rw [div_mul_eq_mul_div, div_eq_iff hD]
    apply mul_right_cancel₀ h1.ne'
    linear_combination p.δ₁ * hinf - p.β₁ * X 0 * hx1_rel
  have hd₁ : D ^ 2 * (-d₁) = p.a₁ * X 1 * D := by
    dsimp [d₁]
    have hneg : -(-p.β₁ * (X 0 * X 2) / D ^ 2) = p.β₁ * (X 0 * X 2) / D ^ 2 := by ring
    rw [hneg, mul_div_cancel₀ _ hD2, hinf]
  have hd₀ : X 0 * (D ^ 2 * d₀) = p.a₁ * X 1 * D * (p.κ₁ + X 1) := by
    dsimp [d₀]; rw [mul_div_cancel₀ _ hD2]
    linear_combination (p.κ₁ + X 1) * hinf
  apply mul_left_cancel₀ hD2
  apply mul_left_cancel₀ h0ne
  have hlhs :
      X 0 * (D ^ 2 * -(vvOnlyJacobianAt p X).det) =
        p.δ₁ * (X 0 + p.a₁) * (X 0 * (D ^ 2 * d₀)) -
          (X 0 * (1 - 2 * X 0 - X 1)) * p.δ₁ * (D ^ 2 * (-d₁)) := by
    rw [hdet_poly, hd₂]; ring
  have hrhs :
      X 0 * (D ^ 2 * ((p.a₁ * p.δ₁ * X 1 / (X 0 * D)) *
          ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1))) =
        p.a₁ * p.δ₁ * X 1 * D * ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1) := by
    have hmul :
        X 0 * (D ^ 2 * ((p.a₁ * p.δ₁ * X 1 / (X 0 * D)) *
            ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1))) =
          D * ((X 0 * D) * (p.a₁ * p.δ₁ * X 1 / (X 0 * D))) *
            ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1) := by ring
    rw [hmul, mul_div_cancel₀ _ (mul_ne_zero h0ne hD)]; ring
  change _ = X 0 * (D ^ 2 * ((p.a₁ * p.δ₁ * X 1 / (X 0 * D)) *
    ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1)))
  rw [hlhs, hrhs, hd₀, hd₁]
  linear_combination -p.a₁ * p.δ₁ * X 1 * D * hlog

/-- At any positive VV coexistence equilibrium $X$, the Jacobian matrix `vvOnlyJacobianAt p X` has
strictly negative determinant. -/
theorem det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium {p : NondimParams}
    (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    (vvOnlyJacobianAt p X).det < 0 := by
  have hdet := neg_det_vvOnlyJacobianAt_eq_of_isPosMonoEquilibrium hp hX
  rcases hX with ⟨h0, h1, _, _⟩
  have hκ₁ := hp.κ₁_pos; have ha₁ := hp.a₁_pos; have hδ₁ := hp.δ₁_pos
  have hpos :
      0 < (p.a₁ * p.δ₁ * X 1 / (X 0 * (p.κ₁ + X 0 + X 1))) *
        ((X 0 + p.a₁) * p.κ₁ + X 0 ^ 2 + X 0 * X 1) := by positivity
  linarith

/-- Sharp Routh–Hurwitz local stability characterization for the positive VV coexistence
equilibrium $X^1_c$: because $-\mathrm{tr}(J(X^1_c)) > 0$ and $-\det(J(X^1_c)) > 0$ hold
automatically at every positive VV coexistence equilibrium, `vvOnlyJacobianAt p X` is Hurwitz
stable if and only if the Hopf condition
$-\det(J(X)) < (-\mathrm{tr}(J(X))) \cdot \Sigma_2(J(X))$ holds (or equivalently
$0 < \Sigma_2(J(X))$ and $-\det(J(X)) < (-\mathrm{tr}(J(X))) \cdot \Sigma_2(J(X))$). -/
theorem isHurwitzStable_vvOnlyJacobianAt_iff {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X) :
    (vvOnlyJacobianAt p X).IsHurwitzStable ↔
      0 < (vvOnlyJacobianAt p X).principalMinorSum 2 ∧
        -(vvOnlyJacobianAt p X).det <
          -(vvOnlyJacobianAt p X).trace * (vvOnlyJacobianAt p X).principalMinorSum 2 := by
  have htr : 0 < -(vvOnlyJacobianAt p X).trace :=
    neg_pos.mpr (trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX)
  have hdet : 0 < -(vvOnlyJacobianAt p X).det :=
    neg_pos.mpr (det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX)
  rw [Matrix.isHurwitzStable_fin_three_iff_charpoly]
  exact ⟨fun ⟨_, hm2, _, hhopf⟩ ↦ ⟨hm2, hhopf⟩, fun ⟨hm2, hhopf⟩ ↦ ⟨htr, hm2, hdet, hhopf⟩⟩

/-- Nonlinear local exponential stability of a positive VV coexistence equilibrium $X^1_c$ whenever
the Routh–Hurwitz Hopf inequality
$-\det(J(X^1_c)) < (-\mathrm{tr}(J(X^1_c))) \cdot \Sigma_2(J(X^1_c))$ holds. -/
theorem exists_ball_localExpDecay_vvOnly_coexistence {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vvOnlyVectorField p) X)
    (hhopf :
      -(vvOnlyJacobianAt p X).det <
        -(vvOnlyJacobianAt p X).trace * (vvOnlyJacobianAt p X).principalMinorSum 2)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - X‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - X‖ < r ∧
          ‖x t - X‖ ≤ K * Real.exp (-α * t) * ‖x 0 - X‖ := by
  have htr : (vvOnlyJacobianAt p X).trace < 0 :=
    trace_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX
  have hdet : (vvOnlyJacobianAt p X).det < 0 :=
    det_vvOnlyJacobianAt_neg_of_isPosMonoEquilibrium hp hX
  have hJ : (vvOnlyJacobianAt p X).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_minimal]
    exact ⟨htr, hdet, by linarith⟩
  rcases hX with ⟨h0, h1, _, hF⟩
  have hD : p.κ₁ + X 0 + X 1 ≠ 0 := by have := hp.κ₁_pos; linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hF
    (hasFDerivAt_vvOnlyVectorField_at p X hD) hJ

/-- Positive Hurwitz-stable witness for the VV monotherapy coexistence equilibrium $X^1_c$: there
exist strictly positive dimensionless parameters `p` (`p.IsStrictlyPositive`,
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$) and a positive coexistence
equilibrium $X = (1/2, 1/4, 3/8)$ at which `vvOnlyJacobianAt p X` is Hurwitz stable. -/
theorem exists_pos_vvOnlyEquilibrium_isHurwitzStable :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ ∧
      IsPosMonoEquilibrium (vvOnlyVectorField p) X ∧
      (vvOnlyJacobianAt p X).IsHurwitzStable := by
  let p : NondimParams :=
    { β₁ := 1, β₂ := 1, κ₁ := 3 / 4, κ₂ := 3 / 4, a₁ := 1 / 2, a₂ := 1 / 2,
      b₁ := 2, b₂ := 2, δ₁ := 1, δ₂ := 1, θ₁ := 1, θ₂ := 1 }
  let X₀ : Fin 3 → ℝ := mkMonoState (1 / 2) (1 / 4) (3 / 8)
  refine ⟨p, X₀, ?_, by norm_num [p], ?_, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]; norm_num [p]
  · rw [isPosMonoEquilibrium_iff]
    refine ⟨by norm_num [X₀], by norm_num [X₀], by norm_num [X₀], ?_⟩
    ext i; fin_cases i <;> simp [vvOnlyVectorField, p, X₀] <;> norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    simp only [vvOnlyJacobianAt, p, X₀, mkMonoState_zero, mkMonoState_one, mkMonoState_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Counterexample to unconditional local asymptotic stability of the positive VV monotherapy
coexistence equilibrium $X^1_c$: using the baseline parameters $a_1 = 0.0417, \delta_1 = 0.0250,
\kappa_1 = 0.1389, \beta_1 = 0.017$ from `baselineNondimParams` with $y_u^* = 1/100$, the unique
positive coexistence equilibrium satisfies $a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) <
b_1 \beta_1$ and `IsPosMonoEquilibrium (vvOnlyVectorField p) X`, yet
`(vvOnlyJacobianAt p X).principalMinorSum 2 < 0` and therefore
`¬ (vvOnlyJacobianAt p X).IsHurwitzStable`. -/
theorem exists_pos_vvOnlyEquilibrium_not_isHurwitzStable :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ ∧
      IsPosMonoEquilibrium (vvOnlyVectorField p) X ∧
      (vvOnlyJacobianAt p X).principalMinorSum 2 < 0 ∧
      ¬ (vvOnlyJacobianAt p X).IsHurwitzStable := by
  let u : ℝ := 1 / 100; let a₁ : ℝ := 0.0417; let κ₁ : ℝ := 0.1389
  let δ₁ : ℝ := 0.0250; let β₁ : ℝ := 0.017
  let y₁ : ℝ := u * (1 - u) / (u + a₁); let D : ℝ := κ₁ + u + y₁
  let x₁ : ℝ := a₁ * y₁ * D / (β₁ * u); let b₁ : ℝ := a₁ + δ₁ * x₁ / y₁
  let p : NondimParams :=
    { baselineNondimParams with a₁ := a₁, κ₁ := κ₁, δ₁ := δ₁, β₁ := β₁, b₁ := b₁ }
  let X₀ : Fin 3 → ℝ := mkMonoState u y₁ x₁
  have hm2 : (vvOnlyJacobianAt p X₀).principalMinorSum 2 < 0 := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [vvOnlyJacobianAt, p, X₀, u, a₁, κ₁, δ₁, β₁, y₁, D, x₁, b₁,
      mkMonoState_zero, mkMonoState_one, mkMonoState_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  refine ⟨p, X₀, ?_, by norm_num [p, u, a₁, κ₁, δ₁, β₁, y₁, D, x₁, b₁], ?_, hm2, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]
    simp only [p, baselineNondimParams_β₂, baselineNondimParams_κ₂, baselineNondimParams_a₂,
      baselineNondimParams_b₂, baselineNondimParams_δ₂, baselineNondimParams_θ₁,
      baselineNondimParams_θ₂]
    norm_num [u, a₁, κ₁, δ₁, β₁, y₁, D, x₁, b₁]
  · rw [isPosMonoEquilibrium_iff]
    refine ⟨by norm_num [X₀, u], by norm_num [X₀, u, a₁, y₁],
      by norm_num [X₀, u, a₁, κ₁, β₁, y₁, D, x₁], ?_⟩
    ext i; fin_cases i <;>
      simp [vvOnlyVectorField, p, X₀, u, a₁, κ₁, δ₁, β₁, y₁, D, x₁, b₁] <;> norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff]; rintro ⟨_, hm2_pos, _, _⟩; linarith

/-- Universal disproof of Theorem 2(3) (`Main_file.tex:466`): it is
false that every positive VV monotherapy coexistence equilibrium $X^1_c$ under
$a_1 (\delta_1 + \beta_1 + \delta_1 \kappa_1) < b_1 \beta_1$ is Hurwitz stable. -/
theorem not_forall_pos_vvOnlyEquilibrium_isHurwitzStable :
    ¬ ∀ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive → p.a₁ * (p.δ₁ + p.β₁ + p.δ₁ * p.κ₁) < p.b₁ * p.β₁ →
      IsPosMonoEquilibrium (vvOnlyVectorField p) X →
      (vvOnlyJacobianAt p X).IsHurwitzStable := by
  intro h
  obtain ⟨p, X, hp, hlt, hX, _, hnot⟩ := exists_pos_vvOnlyEquilibrium_not_isHurwitzStable
  exact hnot (h p X hp hlt hX)

end Papers.arxiv_2601_10405

end
