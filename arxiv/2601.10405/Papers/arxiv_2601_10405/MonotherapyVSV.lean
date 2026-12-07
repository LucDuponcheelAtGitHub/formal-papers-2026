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
public import Papers.arxiv_2601_10405.MonotherapyVV
import PaperLib.Analysis.ODE.PlanarStability
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.IntermediateValue


/-!
# Qualitative Analysis of VSV Monotherapy Equilibria and Stability

This module formalizes the qualitative equilibrium and local stability analysis of the
3-dimensional Vesicular Stomatitis Virus (VSV) monotherapy subsystem ($y_1 = 0, x_1 = 0$) of the
5-dimensional dimensionless QSSA oncolytic virotherapy model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_10405.embedVSVOnly`, `Papers.arxiv_2601_10405.vsvOnlyVectorField`, and
  `Papers.arxiv_2601_10405.qssaVectorField_embedVSVOnly`: The 3-dimensional VSV-only subsystem
  ($y_1 = 0, x_1 = 0$) and its exact invariant-subspace intertwining with `qssaVectorField`.
* `Papers.arxiv_2601_10405.vsvOnlyJacobianAt` and
  `Papers.arxiv_2601_10405.hasFDerivAt_vsvOnlyVectorField_at`: The exact $3 \times 3$ Jacobian
  matrix of `vsvOnlyVectorField` including the $\mathrm{IFN}$-$\alpha$ feedback derivative.
* `Papers.arxiv_2601_10405.vsvOnlyX0`, `Papers.arxiv_2601_10405.vsvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.eigenvalue_one_vsvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.not_isHurwitzStable_vsvOnlyJacobianX0`,
  `Papers.arxiv_2601_10405.exists_trajectory_escape_vsvOnlyX0`, and
  `Papers.arxiv_2601_10405.not_lyapunovStable_vsvOnlyX0`: Linearized and nonlinear Lyapunov
  instability of the tumor-free VSV equilibrium $X^2_0 = (0, 0, 0)$.
* `Papers.arxiv_2601_10405.vsvOnlyX1`, `Papers.arxiv_2601_10405.vsvOnlyJacobianX1`,
  `Papers.arxiv_2601_10405.charpoly_vsvOnlyJacobianX1`,
  `Papers.arxiv_2601_10405.isHurwitzStable_vsvOnlyJacobianX1_iff`, and
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_vsvOnlyX1`: Factored characteristic
  polynomial, exact Hurwitz stability equivalence
  $b_2 \beta_2 < a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2)$, and nonlinear local exponential
  stability of the tumor-dominant VSV equilibrium $X^2_1 = (1, 0, 0)$.
* `Papers.arxiv_2601_10405.isPosVSVOnlyEquilibrium_iff`,
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_of_lt`, and
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_iff`: Algebraic characterization and
  necessary and sufficient condition $a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$
  for existence of a positive VSV coexistence equilibrium $X^2_c = (y_u^*, y_2^*, x_2^*)$.
* `Papers.arxiv_2601_10405.isHurwitzStable_vsvOnlyJacobianAt_iff`,
  `Papers.arxiv_2601_10405.exists_ball_localExpDecay_vsvOnly_coexistence`,
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_isHurwitzStable`,
  `Papers.arxiv_2601_10405.exists_pos_vsvOnlyEquilibrium_not_isHurwitzStable`, and
  `Papers.arxiv_2601_10405.not_forall_pos_vsvOnlyEquilibrium_isHurwitzStable`: Sharp
  Routh–Hurwitz stability characterization, nonlinear local exponential stability, positive
  Hurwitz-stable witness, and explicit existential and universal counterexamples to unconditional
  stability.

## Source correspondence

* Section 4.2.2, Theorem 3, and Appendix D.3: VSV monotherapy subsystem, equilibria
  $X^2_0, X^2_1, X^2_c$, and stability theorems.

## Formalization Notes

* In Theorem 3(3) (Section 4.2.2, `Main_file.tex:481`) and Appendix D.3
  (`Main_file.tex:1286`) of `arXiv:2601.10405v1`, the positive VSV
  monotherapy coexistence equilibrium $X^2_c = (y_u^*, y_2^*, x_2^*)$ is stated to be
  unconditionally locally asymptotically stable whenever
  $a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$; in fact cubic Routh–Hurwitz
  stability requires the additional conditions of `isHurwitzStable_vsvOnlyJacobianAt_iff`, and
  fails when $\Sigma_2(J(X^2_c)) < 0$ (`exists_pos_vsvOnlyEquilibrium_not_isHurwitzStable`,
  `not_forall_pos_vsvOnlyEquilibrium_isHurwitzStable`).
-/

public section

open Matrix
open Polynomial (C aeval)

namespace Papers.arxiv_2601_10405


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


/-! ### Section 4: VSV Monotherapy 3D Subsystem and Equilibria -/

/-- Embedding of a 3-dimensional VSV-only state $X = (y_u, y_2, x_2)$ into the 5-dimensional QSSA
state space via $(y_u, 0, y_2, 0, x_2)$. -/
@[expose]
def embedVSVOnly (X : Fin 3 → ℝ) : Fin 5 → ℝ := mkQssaState (X 0) 0 (X 1) 0 (X 2)

/-- Definitional unfolding of `embedVSVOnly`. -/
theorem embedVSVOnly_def (X : Fin 3 → ℝ) :
    embedVSVOnly X = mkQssaState (X 0) 0 (X 1) 0 (X 2) := rfl

@[simp, grind =] theorem embedVSVOnly_zero (X : Fin 3 → ℝ) : embedVSVOnly X 0 = X 0 := rfl
@[simp, grind =] theorem embedVSVOnly_one (X : Fin 3 → ℝ) : embedVSVOnly X 1 = 0 := rfl
@[simp, grind =] theorem embedVSVOnly_two (X : Fin 3 → ℝ) : embedVSVOnly X 2 = X 1 := rfl
@[simp, grind =] theorem embedVSVOnly_three (X : Fin 3 → ℝ) : embedVSVOnly X 3 = 0 := rfl
@[simp, grind =] theorem embedVSVOnly_four (X : Fin 3 → ℝ) : embedVSVOnly X 4 = X 2 := rfl

/-- Right-hand side vector field of the 3-dimensional dimensionless VSV monotherapy ODE subsystem
governing $(y_u, y_2, x_2)$ in the absence of VV ($y_1 = 0, x_1 = 0$). -/
@[expose]
noncomputable def vsvOnlyVectorField (p : NondimParams) (X : Fin 3 → ℝ) : Fin 3 → ℝ :=
  mkMonoState
    (X 0 * (1 - X 0 - X 1) -
      (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1))
    ((p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) - p.a₂ * X 1)
    (p.b₂ * X 1 -
      (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) - p.δ₂ * X 2)

/-- Definitional unfolding of `vsvOnlyVectorField`. -/
theorem vsvOnlyVectorField_def (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyVectorField p X =
      mkMonoState
        (X 0 * (1 - X 0 - X 1) -
          (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1))
        ((p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) - p.a₂ * X 1)
        (p.b₂ * X 1 -
          (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) -
          p.δ₂ * X 2) := rfl

/-- Uninfected tumor cell component ($dy_u / dt$) of `vsvOnlyVectorField`. -/
@[simp, grind =] theorem vsvOnlyVectorField_apply_zero (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyVectorField p X 0 =
      X 0 * (1 - X 0 - X 1) -
        (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) := rfl

/-- VSV-infected tumor cell component ($dy_2 / dt$) of `vsvOnlyVectorField`. -/
@[simp, grind =] theorem vsvOnlyVectorField_apply_one (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyVectorField p X 1 =
      (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) - p.a₂ * X 1 := rfl

/-- Free VSV component ($dx_2 / dt$) of `vsvOnlyVectorField`. -/
@[simp, grind =] theorem vsvOnlyVectorField_apply_two (p : NondimParams) (X : Fin 3 → ℝ) :
    vsvOnlyVectorField p X 2 =
      p.b₂ * X 1 -
        (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) -
        p.δ₂ * X 2 := rfl

/-- Invariant-subspace intertwining for VSV monotherapy: the 5-dimensional QSSA vector field
evaluated on `embedVSVOnly X` equals `embedVSVOnly (vsvOnlyVectorField p X)`. -/
@[simp, grind =] theorem qssaVectorField_embedVSVOnly (p : NondimParams) (X : Fin 3 → ℝ) :
    qssaVectorField p (embedVSVOnly X) = embedVSVOnly (vsvOnlyVectorField p X) := by
  ext i; fin_cases i <;> simp

/-- The $3 \times 3$ Jacobian matrix of `vsvOnlyVectorField p` at an arbitrary state
$X = (y_u, y_2, x_2) \in \mathbb{R}^3$. -/
@[expose]
noncomputable def vsvOnlyJacobianAt (p : NondimParams) (X : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let c := p.θ₁ / p.θ₂; let S := 1 + c * X 1; let D := p.κ₂ + X 0 + X 1
  let d₀ := (p.β₂ / S) * X 2 * (p.κ₂ + X 1) / D ^ 2
  let d₁ := -(p.β₂ * c / S ^ 2) * (X 0 * X 2) / D - (p.β₂ / S) * (X 0 * X 2) / D ^ 2
  let d₂ := (p.β₂ / S) * X 0 / D
  Matrix.of
    ![![1 - 2 * X 0 - X 1 - d₀, -X 0 - d₁, -d₂],
      ![d₀, d₁ - p.a₂, d₂],
      ![-d₀, p.b₂ - d₁, -d₂ - p.δ₂]]

/-- Exact Fréchet derivative of `vsvOnlyVectorField p` at any state $X \in \mathbb{R}^3$ satisfying
$1 + (\theta_1 / \theta_2) X_1 \neq 0$ and $\kappa_2 + X_0 + X_1 \neq 0$. -/
theorem hasFDerivAt_vsvOnlyVectorField_at (p : NondimParams) (X : Fin 3 → ℝ)
    (hS : 1 + (p.θ₁ / p.θ₂) * X 1 ≠ 0) (hD : p.κ₂ + X 0 + X 1 ≠ 0) :
    HasFDerivAt (vsvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vsvOnlyJacobianAt p X).mulVecLin) X := by
  rw [← pi_rowCLM_eq_toContinuousLinearMap_mulVecLin, hasFDerivAt_pi]
  have hI := hasFDerivAt_monoInfectionAux p.β₂ p.κ₂ (p.θ₁ / p.θ₂) X hS hD
  have hlog := hasFDerivAt_logisticAux X
  have h1 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 1) proj1 X := proj1.hasFDerivAt
  have h2 : HasFDerivAt (fun Y : Fin 3 → ℝ ↦ Y 2) proj2 X := proj2.hasFDerivAt
  intro i; fin_cases i
  · refine (hlog.sub hI).congr_fderiv ?_; ext v; simp [vsvOnlyJacobianAt, rowCLM_apply]; ring
  · refine (hI.sub (h1.const_mul p.a₂)).congr_fderiv ?_
    ext v; simp [vsvOnlyJacobianAt, rowCLM_apply]; ring
  · refine (((h1.const_mul p.b₂).sub hI).sub (h2.const_mul p.δ₂)).congr_fderiv ?_
    ext v; simp [vsvOnlyJacobianAt, rowCLM_apply]; ring

/-- Tumor-free equilibrium state $X^2_0 = (0, 0, 0)$ of the VSV monotherapy model. -/
@[expose]
def vsvOnlyX0 : Fin 3 → ℝ := 0

/-- Definitional unfolding of `vsvOnlyX0`. -/
theorem vsvOnlyX0_def : vsvOnlyX0 = (0 : Fin 3 → ℝ) := rfl

/-- The tumor-free state $X^2_0 = (0, 0, 0)$ is an equilibrium of `vsvOnlyVectorField`. -/
@[simp, grind =] theorem vsvOnlyVectorField_vsvOnlyX0 (p : NondimParams) :
    vsvOnlyVectorField p vsvOnlyX0 = 0 := by ext i; fin_cases i <;> simp [vsvOnlyX0]

/-- Jacobian matrix of `vsvOnlyVectorField` at the tumor-free equilibrium $X^2_0 = (0, 0, 0)$,
a lower-triangular matrix with diagonal entries $(1, -a_2, -\delta_2)$ and viral burst coupling
$b_2$ at entry $(2, 1)$. -/
@[expose]
noncomputable def vsvOnlyJacobianX0 (p : NondimParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, -p.a₂, 0], ![0, p.b₂, -p.δ₂]]

/-- At $X^2_0 = (0, 0, 0)$, the general Jacobian `vsvOnlyJacobianAt` reduces to
`vsvOnlyJacobianX0`. -/
@[simp, grind =] theorem vsvOnlyJacobianAt_vsvOnlyX0 (p : NondimParams) :
    vsvOnlyJacobianAt p vsvOnlyX0 = vsvOnlyJacobianX0 p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [vsvOnlyJacobianAt, vsvOnlyJacobianX0, vsvOnlyX0]

/-- Fréchet derivative of `vsvOnlyVectorField p` at the tumor-free equilibrium $X^2_0 = (0, 0, 0)$
when $\kappa_2 \neq 0$. -/
theorem hasFDerivAt_vsvOnlyVectorField_vsvOnlyX0 (p : NondimParams) (hκ : p.κ₂ ≠ 0) :
    HasFDerivAt (vsvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vsvOnlyJacobianX0 p).mulVecLin) vsvOnlyX0 := by
  rw [← vsvOnlyJacobianAt_vsvOnlyX0]
  exact hasFDerivAt_vsvOnlyVectorField_at p vsvOnlyX0
    (by simp [vsvOnlyX0]) (by simpa [vsvOnlyX0] using hκ)

/-- The Jacobian matrix `vsvOnlyJacobianX0 p` at the tumor-free equilibrium $X^2_0$ has positive
eigenvalue $\lambda = 1$. -/
theorem eigenvalue_one_vsvOnlyJacobianX0 (p : NondimParams) :
    aeval (1 : ℂ) (vsvOnlyJacobianX0 p).charpoly = 0 :=
  aeval_one_charpoly_monoJacobianX0Aux p.a₂ p.b₂ p.δ₂

/-- The tumor-free VSV equilibrium $X^2_0 = (0, 0, 0)$ is unstable: its Jacobian matrix
`vsvOnlyJacobianX0 p` is never Hurwitz stable. -/
theorem not_isHurwitzStable_vsvOnlyJacobianX0 (p : NondimParams) :
    ¬ (vsvOnlyJacobianX0 p).IsHurwitzStable :=
  not_isHurwitzStable_monoJacobianX0Aux p.a₂ p.b₂ p.δ₂

/-- Tumor-dominant virus-free equilibrium state $X^2_1 = (1, 0, 0)$ of the VSV monotherapy model. -/
@[expose]
def vsvOnlyX1 : Fin 3 → ℝ := mkMonoState 1 0 0

/-- Definitional unfolding of `vsvOnlyX1`. -/
theorem vsvOnlyX1_def : vsvOnlyX1 = mkMonoState 1 0 0 := rfl

/-- The tumor-dominant state $X^2_1 = (1, 0, 0)$ is an equilibrium of `vsvOnlyVectorField`. -/
@[simp, grind =] theorem vsvOnlyVectorField_vsvOnlyX1 (p : NondimParams) :
    vsvOnlyVectorField p vsvOnlyX1 = 0 := by ext i; fin_cases i <;> simp [vsvOnlyX1]

private noncomputable def logisticEscapeVSV (u₀ t : ℝ) : ℝ :=
  u₀ * Real.exp t / (1 - u₀ + u₀ * Real.exp t)

private lemma logisticEscapeVSV_pos {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < logisticEscapeVSV u₀ t := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  exact div_pos (mul_pos hu₀.1 (Real.exp_pos t)) hden

private lemma logisticEscapeVSV_lt_one {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    logisticEscapeVSV u₀ t < 1 := by
  have hden : 0 < 1 - u₀ + u₀ * Real.exp t := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  rw [logisticEscapeVSV, div_lt_one hden]
  linarith [hu₀.2]

private lemma logisticEscapeVSV_zero (u₀ : ℝ) : logisticEscapeVSV u₀ 0 = u₀ := by
  simp [logisticEscapeVSV, Real.exp_zero]

private lemma hasDerivAt_logisticEscapeVSV {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (logisticEscapeVSV u₀)
      (logisticEscapeVSV u₀ t * (1 - logisticEscapeVSV u₀ t)) t := by
  have hden : 1 - u₀ + u₀ * Real.exp t ≠ 0 := by
    have h1 : 0 < 1 - u₀ := sub_pos.mpr hu₀.2
    have h2 : 0 < u₀ * Real.exp t := mul_pos hu₀.1 (Real.exp_pos t)
    linarith
  have hnum : HasDerivAt (fun s ↦ u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul u₀
  have hden' : HasDerivAt (fun s ↦ 1 - u₀ + u₀ * Real.exp s) (u₀ * Real.exp t) t :=
    hnum.const_add (1 - u₀)
  refine (hnum.div hden' hden).congr_deriv ?_
  simp only [logisticEscapeVSV]
  field_simp [hden]

private lemma tendsto_logisticEscapeVSV {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (logisticEscapeVSV u₀) Filter.atTop (nhds 1) := by
  have heq : logisticEscapeVSV u₀ = fun t ↦ u₀ / ((1 - u₀) * Real.exp (-t) + u₀) := by
    ext t
    rw [logisticEscapeVSV, Real.exp_neg]
    have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    field_simp [hexp]
  rw [heq]
  have hden :
      Filter.Tendsto (fun t ↦ (1 - u₀) * Real.exp (-t) + u₀) Filter.atTop (nhds u₀) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - u₀)).add_const u₀)
  have hlim := (tendsto_const_nhds (x := u₀)).div hden hu₀.1.ne'
  simpa [Pi.div_def, div_self hu₀.1.ne'] using hlim

private lemma norm_mkMonoState_vsv_zero_zero (u : ℝ) : ‖mkMonoState u 0 0‖ = |u| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg u)]
    intro i; fin_cases i <;> simp
  · simpa using norm_le_pi_norm (mkMonoState u 0 0) 0

/-- Explicit nonlinear trajectory divergence from the tumor-free VSV equilibrium
$X^2_0 = (0, 0, 0)$ (Theorem 3(1), `Main_file.tex:479`): for any parameter set `p`, any
perturbation bound `δ > 0`, and any escape radius `r ∈ (0, 1)`, there exists a global
non-negative solution `x : ℝ → Fin 3 → ℝ` of `vsvOnlyVectorField p` staying inside the bounded
biologically feasible region (`0 ≤ x t i` and `x t 0 + x t 1 < 1`) with `0 < ‖x 0 - vsvOnlyX0‖ < δ`
that converges to $X^2_1 = (1, 0, 0)$ as $t \to \infty$ and escapes the $r$-ball around $X^2_0$
(`∀ t ≥ T, r ≤ ‖x t - vsvOnlyX0‖`). -/
theorem exists_trajectory_escape_vsvOnlyX0 (p : NondimParams) {δ r : ℝ} (hδ : 0 < δ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x : ℝ → Fin 3 → ℝ,
      (∀ t : ℝ, HasDerivAt x (vsvOnlyVectorField p (x t)) t) ∧
      (∀ t : ℝ, (∀ i, 0 ≤ x t i) ∧ x t 0 + x t 1 < 1) ∧
      0 < ‖x 0 - vsvOnlyX0‖ ∧ ‖x 0 - vsvOnlyX0‖ < δ ∧
      Filter.Tendsto x Filter.atTop (nhds vsvOnlyX1) ∧
      ∃ T ≥ (0 : ℝ), ∀ t ≥ T, r ≤ ‖x t - vsvOnlyX0‖ := by
  let u₀ : ℝ := min (δ / 2) (1 / 2)
  have hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_min (half_pos hδ) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  let x : ℝ → Fin 3 → ℝ := fun t ↦ mkMonoState (logisticEscapeVSV u₀ t) 0 0
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    let v := mkMonoState (logisticEscapeVSV u₀ t * (1 - logisticEscapeVSV u₀ t)) (0 : ℝ) 0
    have hvf : vsvOnlyVectorField p (x t) = v := by
      ext i; fin_cases i <;> simp [x, v]
    rw [hvf, hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt x
        (ContinuousLinearMap.pi fun i : Fin 3 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) t := by
      rw [hasFDerivAt_pi]
      intro i; fin_cases i
      · exact (hasDerivAt_logisticEscapeVSV hu₀ t).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
    have hclm : ContinuousLinearMap.pi (fun i : Fin 3 ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (v i)) =
        ContinuousLinearMap.toSpanSingleton ℝ v := by
      apply ContinuousLinearMap.ext_ring; funext i; simp
    rw [← hclm]
    exact hpi
  · intro t
    have hpos := logisticEscapeVSV_pos hu₀ t
    have hlt := logisticEscapeVSV_lt_one hu₀ t
    refine ⟨fun i ↦ ?_, by simpa [x] using hlt⟩
    fin_cases i <;> simp [x, hpos.le]
  · simp [x, vsvOnlyX0, logisticEscapeVSV_zero, norm_mkMonoState_vsv_zero_zero,
      abs_of_pos hu₀.1, hu₀.1]
  · simp only [x, vsvOnlyX0, sub_zero, logisticEscapeVSV_zero, norm_mkMonoState_vsv_zero_zero,
      abs_of_pos hu₀.1]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  · rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa [x, vsvOnlyX1] using tendsto_logisticEscapeVSV hu₀
    · simp [x, vsvOnlyX1]
    · simp [x, vsvOnlyX1]
  · obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_logisticEscapeVSV hu₀).eventually (Ioi_mem_nhds hr.2))
    refine ⟨max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    have hpos := (logisticEscapeVSV_pos hu₀ t).le
    have hgt : r < logisticEscapeVSV u₀ t := hT₀ t (le_trans (le_max_left _ _) ht)
    simpa [x, vsvOnlyX0, norm_mkMonoState_vsv_zero_zero, abs_of_nonneg hpos] using hgt.le

/-- Nonlinear Lyapunov instability of the tumor-free VSV equilibrium $X^2_0 = (0, 0, 0)$
(Theorem 3(1), `Main_file.tex:479`): for every radius $r \in (0, 1)$, no $\delta > 0$ keeps all
non-negative trajectories starting within $\delta$ of $X^2_0$ inside the $r$-ball around
$X^2_0$ for all $t \ge 0$. -/
theorem not_lyapunovStable_vsvOnlyX0 (p : NondimParams) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ δ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vsvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        (∀ t ∈ Set.Ici (0 : ℝ), ∀ i, 0 ≤ x t i) →
        ‖x 0 - vsvOnlyX0‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - vsvOnlyX0‖ < r := by
  rintro ⟨δ, hδ, hstab⟩
  obtain ⟨x, hderiv, hfeas, _, hx0, _, T, hT0, hT⟩ := exists_trajectory_escape_vsvOnlyX0 p hδ hr
  have hcont : ContinuousOn x (Set.Ici 0) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  have hderivWithin : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt x (vsvOnlyVectorField p (x t)) (Set.Ici 0) t :=
    fun t _ ↦ (hderiv t).hasDerivWithinAt
  have hnn : ∀ t ∈ Set.Ici (0 : ℝ), ∀ i, 0 ≤ x t i := fun t _ ↦ (hfeas t).1
  have hlt := hstab x hcont hderivWithin hnn hx0 T hT0
  exact absurd (hT T le_rfl) (not_le_of_gt hlt)

/-- Jacobian matrix of `vsvOnlyVectorField` at the tumor-dominant equilibrium
$X^2_1 = (1, 0, 0)$. -/
@[expose]
noncomputable def vsvOnlyJacobianX1 (p : NondimParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-1, -1, -p.β₂ / (p.κ₂ + 1)],
      ![0, -p.a₂, p.β₂ / (p.κ₂ + 1)],
      ![0, p.b₂, -p.β₂ / (p.κ₂ + 1) - p.δ₂]]

/-- At $X^2_1 = (1, 0, 0)$, the general Jacobian `vsvOnlyJacobianAt` reduces to
`vsvOnlyJacobianX1`. -/
@[simp, grind =] theorem vsvOnlyJacobianAt_vsvOnlyX1 (p : NondimParams) :
    vsvOnlyJacobianAt p vsvOnlyX1 = vsvOnlyJacobianX1 p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vsvOnlyJacobianAt, vsvOnlyJacobianX1, vsvOnlyX1, neg_div]; ring

/-- Fréchet derivative of `vsvOnlyVectorField p` at the tumor-dominant equilibrium
$X^2_1 = (1, 0, 0)$ when $\kappa_2 + 1 \neq 0$. -/
theorem hasFDerivAt_vsvOnlyVectorField_vsvOnlyX1 (p : NondimParams) (hκ : p.κ₂ + 1 ≠ 0) :
    HasFDerivAt (vsvOnlyVectorField p)
      (LinearMap.toContinuousLinearMap (vsvOnlyJacobianX1 p).mulVecLin) vsvOnlyX1 := by
  rw [← vsvOnlyJacobianAt_vsvOnlyX1]
  exact hasFDerivAt_vsvOnlyVectorField_at p vsvOnlyX1
    (by simp [vsvOnlyX1]) (by simpa [vsvOnlyX1] using hκ)

/-- Factored characteristic polynomial of `vsvOnlyJacobianX1 p` at the tumor-dominant equilibrium
$X^2_1 = (1, 0, 0)$. -/
theorem charpoly_vsvOnlyJacobianX1 (p : NondimParams) (hκ : p.κ₂ + 1 ≠ 0) :
    (vsvOnlyJacobianX1 p).charpoly =
      (Polynomial.X + 1) *
        (Polynomial.X ^ 2 +
          C ((p.δ₂ + p.β₂ + p.a₂ + p.δ₂ * p.κ₂ + p.a₂ * p.κ₂) / (p.κ₂ + 1)) * Polynomial.X +
          C ((p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) - p.b₂ * p.β₂) / (p.κ₂ + 1))) :=
  charpoly_monoJacobianX1Aux hκ

/-- Necessary and sufficient condition for Hurwitz stability of the tumor-dominant VSV equilibrium
$X^2_1 = (1, 0, 0)$: for positive parameters, `vsvOnlyJacobianX1 p` is Hurwitz stable if and only
if $b_2 \beta_2 < a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2)$. -/
theorem isHurwitzStable_vsvOnlyJacobianX1_iff {p : NondimParams} (hp : p.IsPositive) :
    (vsvOnlyJacobianX1 p).IsHurwitzStable ↔ p.b₂ * p.β₂ < p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) :=
  isHurwitzStable_monoJacobianX1Aux_iff hp.β₂_pos hp.κ₂_pos hp.a₂_pos hp.δ₂_pos

/-- Nonlinear local exponential stability of the tumor-dominant VSV equilibrium $X^2_1 = (1, 0, 0)$
when $b_2 \beta_2 < a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2)$. -/
theorem exists_ball_localExpDecay_vsvOnlyX1 {p : NondimParams} (hp : p.IsPositive)
    (hstab : p.b₂ * p.β₂ < p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂)) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vsvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - vsvOnlyX1‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - vsvOnlyX1‖ < r ∧
          ‖x t - vsvOnlyX1‖ ≤ K * Real.exp (-α * t) * ‖x 0 - vsvOnlyX1‖ := by
  have hκ : p.κ₂ + 1 ≠ 0 := by have := hp.κ₂_pos; linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    (vsvOnlyVectorField_vsvOnlyX1 p) (hasFDerivAt_vsvOnlyVectorField_vsvOnlyX1 p hκ)
    ((isHurwitzStable_vsvOnlyJacobianX1_iff hp).mpr hstab)

/-! ### Section 5: VSV Monotherapy Positive Coexistence Equilibrium $X^2_c$ -/

/-- Exact algebraic characterization of any positive VSV monotherapy coexistence equilibrium
$X = (y_u, y_2, x_2)$: under positive parameters and $X_0, X_1 > 0$,
`vsvOnlyVectorField p X = 0` holds if and only if $X_1 = X_0 (1 - X_0) / (X_0 + a_2)$,
$X_2 = ((b_2 - a_2) / \delta_2) X_1$, and
$(b_2 - a_2) \beta_2 X_0 = a_2 \delta_2 (1 + (\theta_1 / \theta_2) X_1) (\kappa_2 + X_0 + X_1)$. -/
theorem isPosVSVOnlyEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) {X : Fin 3 → ℝ}
    (h0 : 0 < X 0) (h1 : 0 < X 1) :
    vsvOnlyVectorField p X = 0 ↔
      X 1 = X 0 * (1 - X 0) / (X 0 + p.a₂) ∧
      X 2 = (p.b₂ - p.a₂) / p.δ₂ * X 1 ∧
      (p.b₂ - p.a₂) * p.β₂ * X 0 =
        p.a₂ * p.δ₂ * (1 + (p.θ₁ / p.θ₂) * X 1) * (p.κ₂ + X 0 + X 1) := by
  have ha₂ : 0 < p.a₂ := hp.a₂_pos; have hδ₂ : 0 < p.δ₂ := hp.δ₂_pos
  have hκ₂ : 0 < p.κ₂ := hp.κ₂_pos; have hθ₁ : 0 ≤ p.θ₁ := hp.θ₁_nonneg
  have hθ₂ : 0 < p.θ₂ := hp.θ₂_pos
  have hS : 0 < 1 + (p.θ₁ / p.θ₂) * X 1 := by positivity
  have hD : 0 < p.κ₂ + X 0 + X 1 := by linarith
  have hua : 0 < X 0 + p.a₂ := by linarith
  constructor
  · intro hF
    have hF0 :
        X 0 * (1 - X 0 - X 1) -
          (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) = 0 := by
      simpa using congrFun hF 0
    have hF1 :
        (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) -
          p.a₂ * X 1 = 0 := by
      simpa using congrFun hF 1
    have hF2 :
        p.b₂ * X 1 -
          (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) -
          p.δ₂ * X 2 = 0 := by
      simpa using congrFun hF 2
    have hy2_rel : X 1 * (X 0 + p.a₂) = X 0 * (1 - X 0) := by linear_combination -(hF0 + hF1)
    have hy2 : X 1 = X 0 * (1 - X 0) / (X 0 + p.a₂) := (eq_div_iff hua.ne').mpr hy2_rel
    have hx2_rel : X 2 * p.δ₂ = (p.b₂ - p.a₂) * X 1 := by linear_combination -(hF1 + hF2)
    have hx2 : X 2 = (p.b₂ - p.a₂) / p.δ₂ * X 1 := by
      rw [div_mul_eq_mul_div, eq_div_iff hδ₂.ne']; exact hx2_rel
    have hinf1 :
        (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) =
          p.a₂ * X 1 * (p.κ₂ + X 0 + X 1) :=
      (div_eq_iff hD.ne').mp (sub_eq_zero.mp hF1)
    have hinf2 :
        p.β₂ * (X 0 * X 2) =
          p.a₂ * X 1 * (1 + (p.θ₁ / p.θ₂) * X 1) * (p.κ₂ + X 0 + X 1) := by
      have : p.β₂ * (X 0 * X 2) / (1 + (p.θ₁ / p.θ₂) * X 1) =
          p.a₂ * X 1 * (p.κ₂ + X 0 + X 1) := by simpa [div_mul_eq_mul_div] using hinf1
      rw [div_eq_iff hS.ne'] at this; linear_combination this
    have hrel_mul :
        X 1 * ((p.b₂ - p.a₂) * p.β₂ * X 0 -
          p.a₂ * p.δ₂ * (1 + (p.θ₁ / p.θ₂) * X 1) * (p.κ₂ + X 0 + X 1)) = 0 := by
      linear_combination p.δ₂ * hinf2 - p.β₂ * X 0 * hx2_rel
    exact ⟨hy2, hx2, sub_eq_zero.mp ((mul_eq_zero.mp hrel_mul).resolve_left h1.ne')⟩
  · rintro ⟨hy2, hx2, hrel⟩
    have hy2_rel : X 1 * (X 0 + p.a₂) = X 0 * (1 - X 0) := (eq_div_iff hua.ne').mp hy2
    have hx2_rel : X 2 * p.δ₂ = (p.b₂ - p.a₂) * X 1 := by
      have : X 2 = (p.b₂ - p.a₂) * X 1 / p.δ₂ := by rw [hx2, div_mul_eq_mul_div]
      exact (eq_div_iff hδ₂.ne').mp this
    have hinf_mul :
        p.δ₂ * (p.β₂ * (X 0 * X 2) -
          p.a₂ * X 1 * (1 + (p.θ₁ / p.θ₂) * X 1) * (p.κ₂ + X 0 + X 1)) = 0 := by
      linear_combination X 1 * hrel + p.β₂ * X 0 * hx2_rel
    have hinf2 :
        p.β₂ * (X 0 * X 2) =
          p.a₂ * X 1 * (1 + (p.θ₁ / p.θ₂) * X 1) * (p.κ₂ + X 0 + X 1) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hinf_mul).resolve_left hδ₂.ne')
    have hdiv :
        (p.β₂ / (1 + (p.θ₁ / p.θ₂) * X 1)) * (X 0 * X 2) / (p.κ₂ + X 0 + X 1) =
          p.a₂ * X 1 := by
      rw [div_mul_eq_mul_div, div_div, div_eq_iff (mul_ne_zero hS.ne' hD.ne')]
      linear_combination hinf2
    ext i; fin_cases i
    · change vsvOnlyVectorField p X 0 = 0
      rw [vsvOnlyVectorField_apply_zero, hdiv]; linear_combination -hy2_rel
    · change vsvOnlyVectorField p X 1 = 0
      rw [vsvOnlyVectorField_apply_one, hdiv, sub_self]
    · change vsvOnlyVectorField p X 2 = 0
      rw [vsvOnlyVectorField_apply_two, hdiv]; linear_combination -hx2_rel

/-- Existence of a positive VSV monotherapy coexistence equilibrium $X^2_c = (y_u^*, y_2^*, x_2^*)$
whenever $a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$. -/
theorem exists_pos_vsvOnlyEquilibrium_of_lt {p : NondimParams} (hp : p.IsPositive)
    (h : p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂) :
    ∃ X : Fin 3 → ℝ,
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X ∧ X 0 ∈ Set.Ioo 0 1 := by
  have hβ₂ : 0 < p.β₂ := hp.β₂_pos; have hκ₂ : 0 < p.κ₂ := hp.κ₂_pos
  have ha₂ : 0 < p.a₂ := hp.a₂_pos; have hδ₂ : 0 < p.δ₂ := hp.δ₂_pos
  have hab : p.a₂ < p.b₂ := by
    have h1 : 0 < p.a₂ * p.δ₂ := mul_pos ha₂ hδ₂
    have h2 : 0 < p.a₂ * p.δ₂ * p.κ₂ := by positivity
    exact lt_of_mul_lt_mul_right (by linarith : p.a₂ * p.β₂ < p.b₂ * p.β₂) hβ₂.le
  let y₂ : ℝ → ℝ := fun u ↦ u * (1 - u) / (u + p.a₂)
  let g : ℝ → ℝ := fun u ↦
    (p.b₂ - p.a₂) * p.β₂ * u -
      p.a₂ * p.δ₂ * (1 + (p.θ₁ / p.θ₂) * y₂ u) * (p.κ₂ + u + y₂ u)
  have hy₂_cont : ContinuousOn y₂ (Set.Icc 0 1) :=
    ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_id.add continuousOn_const) fun _ hu ↦ by linarith [hu.1])
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (continuousOn_const.mul continuousOn_id).sub
      ((continuousOn_const.mul
        (continuousOn_const.add (continuousOn_const.mul hy₂_cont))).mul
        ((continuousOn_const.add continuousOn_id).add hy₂_cont))
  have hy₂0 : y₂ 0 = 0 := by simp [y₂]
  have hy₂1 : y₂ 1 = 0 := by simp [y₂]
  have hg0 : g 0 < 0 := by
    have : g 0 = -(p.a₂ * p.δ₂ * p.κ₂) := by simp [g, hy₂0]
    rw [this]; linarith [show 0 < p.a₂ * p.δ₂ * p.κ₂ by positivity]
  have hg1 : 0 < g 1 := by
    have : g 1 = p.b₂ * p.β₂ - p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) := by simp [g, hy₂1]; ring
    rw [this]; linarith
  obtain ⟨u, hu_mem, hgu⟩ := intermediate_value_Icc zero_le_one hg_cont ⟨hg0.le, hg1.le⟩
  have hu0 : u ≠ 0 := fun h0 ↦ by subst h0; linarith
  have hu1 : u ≠ 1 := fun h1 ↦ by subst h1; linarith
  have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 hu0.symm
  have hu_lt_one : u < 1 := lt_of_le_of_ne hu_mem.2 hu1
  have hy_pos : 0 < y₂ u := by
    dsimp [y₂]; have : 0 < 1 - u := sub_pos.mpr hu_lt_one; positivity
  let x₂ : ℝ := (p.b₂ - p.a₂) / p.δ₂ * y₂ u
  have hx_pos : 0 < x₂ := by
    dsimp [x₂]; have : 0 < p.b₂ - p.a₂ := sub_pos.mpr hab; positivity
  refine ⟨mkMonoState u (y₂ u) x₂, ⟨hu_pos, hy_pos, hx_pos, ?_⟩, ⟨hu_pos, hu_lt_one⟩⟩
  rw [isPosVSVOnlyEquilibrium_iff hp hu_pos hy_pos]
  exact ⟨rfl, rfl, sub_eq_zero.mp hgu⟩

/-- Necessary and sufficient condition for the existence of a positive VSV monotherapy coexistence
equilibrium: a positive equilibrium exists if and only if
$a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$. -/
theorem exists_pos_vsvOnlyEquilibrium_iff {p : NondimParams} (hp : p.IsPositive) :
    (∃ X : Fin 3 → ℝ, IsPosMonoEquilibrium (vsvOnlyVectorField p) X) ↔
      p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ := by
  constructor
  · rintro ⟨X, h0, h1, h2, hF⟩
    obtain ⟨hy2, hx2, hrel⟩ := (isPosVSVOnlyEquilibrium_iff hp h0 h1).mp hF
    have ha₂ : 0 < p.a₂ := hp.a₂_pos; have hδ₂ : 0 < p.δ₂ := hp.δ₂_pos
    have hκ₂ : 0 < p.κ₂ := hp.κ₂_pos; have hθ₁ : 0 ≤ p.θ₁ := hp.θ₁_nonneg
    have hθ₂ : 0 < p.θ₂ := hp.θ₂_pos
    have hab : p.a₂ < p.b₂ := by
      have hdiv : 0 < (p.b₂ - p.a₂) / p.δ₂ := pos_of_mul_pos_left (hx2 ▸ h2) h1.le
      linarith [(div_pos_iff_of_pos_right hδ₂).mp hdiv]
    have hua : 0 < X 0 + p.a₂ := by linarith
    have hy2_rel : X 1 * (X 0 + p.a₂) = X 0 * (1 - X 0) := (eq_div_iff hua.ne').mp hy2
    have hu_lt_one : X 0 < 1 := by
      have hnum : 0 < X 0 * (1 - X 0) := by linarith [mul_pos h1 hua]
      linarith [pos_of_mul_pos_right hnum h0.le]
    have hD_pos : 0 < p.κ₂ + X 0 + X 1 := by linarith
    have hS_ge : 1 ≤ 1 + (p.θ₁ / p.θ₂) * X 1 := by
      linarith [show 0 ≤ (p.θ₁ / p.θ₂) * X 1 by positivity]
    have hrel_ge : (p.b₂ - p.a₂) * p.β₂ * X 0 ≥ p.a₂ * p.δ₂ * (p.κ₂ + X 0 + X 1) := by
      rw [hrel]
      linarith [mul_le_mul_of_nonneg_left hS_ge (show 0 ≤ p.a₂ * p.δ₂ * (p.κ₂ + X 0 + X 1) by
        positivity)]
    have hquad_ge :
        0 ≤ (p.b₂ - p.a₂) * p.β₂ * X 0 * (X 0 + p.a₂) -
          p.a₂ * p.δ₂ * ((p.κ₂ + p.a₂ + 1) * X 0 + p.a₂ * p.κ₂) := by
      have hmul := mul_le_mul_of_nonneg_right hrel_ge hua.le
      have hId :
          p.a₂ * p.δ₂ * (p.κ₂ + X 0 + X 1) * (X 0 + p.a₂) =
            p.a₂ * p.δ₂ * ((p.κ₂ + p.a₂ + 1) * X 0 + p.a₂ * p.κ₂) := by
        linear_combination p.a₂ * p.δ₂ * hy2_rel
      linarith
    have hid :
        X 0 * (1 + p.a₂) * (p.b₂ * p.β₂ - p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂)) =
          ((p.b₂ - p.a₂) * p.β₂ * X 0 * (X 0 + p.a₂) -
            p.a₂ * p.δ₂ * ((p.κ₂ + p.a₂ + 1) * X 0 + p.a₂ * p.κ₂)) +
          (1 - X 0) * ((p.b₂ - p.a₂) * p.β₂ * X 0 + p.a₂ ^ 2 * p.δ₂ * p.κ₂) := by ring
    have hrem_pos :
        0 < (1 - X 0) * ((p.b₂ - p.a₂) * p.β₂ * X 0 + p.a₂ ^ 2 * p.δ₂ * p.κ₂) := by
      have : 0 < 1 - X 0 := by linarith
      have : 0 < p.b₂ - p.a₂ := by linarith
      have := hp.β₂_pos; positivity
    have hlhs_pos :
        0 < X 0 * (1 + p.a₂) * (p.b₂ * p.β₂ - p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂)) := by
      linarith
    have h1a : 0 < X 0 * (1 + p.a₂) := by positivity
    have hdiff : 0 < p.b₂ * p.β₂ - p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) :=
      pos_of_mul_pos_right hlhs_pos h1a.le
    linarith
  · intro h
    obtain ⟨X, hX, _⟩ := exists_pos_vsvOnlyEquilibrium_of_lt hp h
    exact ⟨X, hX⟩

/-- Routh–Hurwitz local stability characterization for the VSV monotherapy Jacobian at any state
$X$: `vsvOnlyJacobianAt p X` is Hurwitz stable if and only if $-\mathrm{tr}(J(X)) > 0$,
$\Sigma_2(J(X)) > 0$, $-\det(J(X)) > 0$, and
$-\det(J(X)) < (-\mathrm{tr}(J(X))) \cdot \Sigma_2(J(X))$. -/
theorem isHurwitzStable_vsvOnlyJacobianAt_iff (p : NondimParams) (X : Fin 3 → ℝ) :
    (vsvOnlyJacobianAt p X).IsHurwitzStable ↔
      0 < -(vsvOnlyJacobianAt p X).trace ∧
      0 < (vsvOnlyJacobianAt p X).principalMinorSum 2 ∧
      0 < -(vsvOnlyJacobianAt p X).det ∧
      -(vsvOnlyJacobianAt p X).det <
        -(vsvOnlyJacobianAt p X).trace * (vsvOnlyJacobianAt p X).principalMinorSum 2 :=
  Matrix.isHurwitzStable_fin_three_iff_charpoly (vsvOnlyJacobianAt p X)

/-- Nonlinear local exponential stability of a positive VSV coexistence equilibrium $X^2_c$
satisfying the Routh–Hurwitz criteria. -/
theorem exists_ball_localExpDecay_vsvOnly_coexistence {p : NondimParams} (hp : p.IsPositive)
    {X : Fin 3 → ℝ} (hX : IsPosMonoEquilibrium (vsvOnlyVectorField p) X)
    (htr : 0 < -(vsvOnlyJacobianAt p X).trace)
    (hdet : 0 < -(vsvOnlyJacobianAt p X).det)
    (hhopf :
      -(vsvOnlyJacobianAt p X).det <
        -(vsvOnlyJacobianAt p X).trace * (vsvOnlyJacobianAt p X).principalMinorSum 2)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (vsvOnlyVectorField p (x t)) (Set.Ici 0) t) →
        ‖x 0 - X‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - X‖ < r ∧
          ‖x t - X‖ ≤ K * Real.exp (-α * t) * ‖x 0 - X‖ := by
  have hJ : (vsvOnlyJacobianAt p X).IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_three_iff_minimal]
    exact ⟨by linarith, by linarith, by linarith⟩
  rcases hX with ⟨h0, h1, _, hF⟩
  have hS : 1 + (p.θ₁ / p.θ₂) * X 1 ≠ 0 := by
    have := hp.θ₁_nonneg; have := hp.θ₂_pos
    have : 0 ≤ (p.θ₁ / p.θ₂) * X 1 := by positivity
    linarith
  have hD : p.κ₂ + X 0 + X 1 ≠ 0 := by have := hp.κ₂_pos; linarith
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hF
    (hasFDerivAt_vsvOnlyVectorField_at p X hS hD) hJ

/-- Positive Hurwitz-stable witness for the VSV monotherapy coexistence equilibrium $X^2_c$: there
exist strictly positive dimensionless parameters `p` (`p.IsStrictlyPositive`,
$a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$) and a positive coexistence
equilibrium $X = (1/2, 1/4, 15/32)$ at which `vsvOnlyJacobianAt p X` is Hurwitz stable. -/
theorem exists_pos_vsvOnlyEquilibrium_isHurwitzStable :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ ∧
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X ∧
      (vsvOnlyJacobianAt p X).IsHurwitzStable := by
  let p : NondimParams :=
    { β₁ := 1, β₂ := 1, κ₁ := 3 / 4, κ₂ := 3 / 4, a₁ := 1 / 2, a₂ := 1 / 2,
      b₁ := 2, b₂ := 19 / 8, δ₁ := 1, δ₂ := 1, θ₁ := 1, θ₂ := 1 }
  let X₀ : Fin 3 → ℝ := mkMonoState (1 / 2) (1 / 4) (15 / 32)
  refine ⟨p, X₀, ?_, by norm_num [p], ?_, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]; norm_num [p]
  · rw [isPosMonoEquilibrium_iff]
    refine ⟨by norm_num [X₀], by norm_num [X₀], by norm_num [X₀], ?_⟩
    ext i; fin_cases i <;> simp [vsvOnlyVectorField, p, X₀] <;> norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff, Matrix.trace_fin_three,
      Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
    simp only [vsvOnlyJacobianAt, p, X₀, mkMonoState_zero, mkMonoState_one, mkMonoState_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- Counterexample to unconditional local asymptotic stability of the positive VSV monotherapy
coexistence equilibrium $X^2_c$: there exist strictly positive dimensionless parameters `p`
(`p.IsStrictlyPositive`, $a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$) and a
positive coexistence equilibrium $X$ satisfying `IsPosMonoEquilibrium (vsvOnlyVectorField p) X`
for which `(vsvOnlyJacobianAt p X).principalMinorSum 2 < 0` and therefore
`¬ (vsvOnlyJacobianAt p X).IsHurwitzStable`. -/
theorem exists_pos_vsvOnlyEquilibrium_not_isHurwitzStable :
    ∃ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive ∧ p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ ∧
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X ∧
      (vsvOnlyJacobianAt p X).principalMinorSum 2 < 0 ∧
      ¬ (vsvOnlyJacobianAt p X).IsHurwitzStable := by
  let u : ℝ := 1 / 100; let a₂ : ℝ := 1 / 20; let κ₂ : ℝ := 1 / 10
  let δ₂ : ℝ := 1 / 100; let β₂ : ℝ := 1 / 50; let θ₁ : ℝ := 1 / 100; let θ₂ : ℝ := 1
  let y₂ : ℝ := u * (1 - u) / (u + a₂); let D : ℝ := κ₂ + u + y₂
  let S : ℝ := 1 + (θ₁ / θ₂) * y₂; let x₂ : ℝ := a₂ * y₂ * S * D / (β₂ * u)
  let b₂ : ℝ := a₂ + δ₂ * x₂ / y₂
  let p : NondimParams :=
    { baselineNondimParams with
      a₂ := a₂, κ₂ := κ₂, δ₂ := δ₂, β₂ := β₂, b₂ := b₂, θ₁ := θ₁, θ₂ := θ₂ }
  let X₀ : Fin 3 → ℝ := mkMonoState u y₂ x₂
  have hm2 : (vsvOnlyJacobianAt p X₀).principalMinorSum 2 < 0 := by
    rw [Matrix.principalMinorSum_two_fin_three]
    simp only [vsvOnlyJacobianAt, p, X₀, u, a₂, κ₂, δ₂, β₂, θ₁, θ₂, y₂, D, S, x₂, b₂,
      mkMonoState_zero, mkMonoState_one, mkMonoState_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num
  refine ⟨p, X₀, ?_, by norm_num [p, u, a₂, κ₂, δ₂, β₂, θ₁, θ₂, y₂, D, S, x₂, b₂], ?_, hm2, ?_⟩
  · rw [NondimParams.isStrictlyPositive_iff, NondimParams.isPositive_iff]
    simp only [p, baselineNondimParams_β₁, baselineNondimParams_κ₁, baselineNondimParams_a₁,
      baselineNondimParams_b₁, baselineNondimParams_δ₁]
    norm_num [u, a₂, κ₂, δ₂, β₂, θ₁, θ₂, y₂, D, S, x₂, b₂]
  · rw [isPosMonoEquilibrium_iff]
    refine ⟨by norm_num [X₀, u], by norm_num [X₀, u, a₂, y₂],
      by norm_num [X₀, u, a₂, κ₂, β₂, θ₁, θ₂, y₂, D, S, x₂], ?_⟩
    ext i; fin_cases i <;>
      simp [vsvOnlyVectorField, p, X₀, u, a₂, κ₂, δ₂, β₂, θ₁, θ₂, y₂, D, S, x₂, b₂] <;>
      norm_num
  · rw [Matrix.isHurwitzStable_fin_three_iff]; rintro ⟨_, hm2_pos, _, _⟩; linarith

/-- Universal disproof of Theorem 3(3) (`Main_file.tex:481`): it is
false that every positive VSV monotherapy coexistence equilibrium $X^2_c$ under
$a_2 (\delta_2 + \beta_2 + \delta_2 \kappa_2) < b_2 \beta_2$ is Hurwitz stable. -/
theorem not_forall_pos_vsvOnlyEquilibrium_isHurwitzStable :
    ¬ ∀ (p : NondimParams) (X : Fin 3 → ℝ),
      p.IsStrictlyPositive → p.a₂ * (p.δ₂ + p.β₂ + p.δ₂ * p.κ₂) < p.b₂ * p.β₂ →
      IsPosMonoEquilibrium (vsvOnlyVectorField p) X →
      (vsvOnlyJacobianAt p X).IsHurwitzStable := by
  intro h
  obtain ⟨p, X, hp, hlt, hX, _, hnot⟩ := exists_pos_vsvOnlyEquilibrium_not_isHurwitzStable
  exact hnot (h p X hp hlt hX)

end Papers.arxiv_2601_10405

end
