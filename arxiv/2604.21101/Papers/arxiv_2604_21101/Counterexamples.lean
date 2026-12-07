module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Xiaozhe Hu, Yilong Huang,
   Martine Dyring Hansen, Sunniva Meltzer, Nathaniel Donald Hamlin, David Sirajuddin, Eric C.
   Cyr, Nathaniel Trask, "A Hybridizable Neural Time Integrator for Stable Autoregressive
   Forecasting", arXiv:2604.21101 (v1), https://arxiv.org/abs/2604.21101v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21101.BlockJacobian
public import Papers.arxiv_2604_21101.EnergyStability

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples for Source Formula Discrepancies

Compiling counterexamples on genuine `UniformGrid`, `IsMixedGalerkinStep`, `RolloutTrajectory`,
and `Matrix` carriers demonstrating why six printed formulas or unstated hypotheses in
`arXiv:2604.21101v1` require the exact formulations formalized in `MixedFEM.lean`,
`EnergyStability.lean`, `BlockJacobian.lean`, and `GradientStability.lean`.

## Main declarations

* `Papers.arxiv_2604_21101.primalZeroFormLaplacian`,
  `Papers.arxiv_2604_21101.discrepancy_hodgetheory_laplacian`:
  for all `M`, `M ≠ M + 1` so the literal printed `delta^T M_V⁻¹ delta` and RHS
  `M_Q f + M_V⁻¹ M_M u_D` (`main_ncs.tex:348`) are dimensionally non-conformable; for `M = 1`,
  `h = 1`, `hodgeLaplacian 1 1` is `1 × 1` positive definite (`= [12]`), the conformable
  0-form product `primalZeroFormLaplacian 1 1 = delta^T M_Q⁻¹ delta` is `2 × 2` singular
  (annihilating `(1, 1)^T`), and on a genuine mixed Poisson solution the printed `+ M_Q f` RHS
  sign fails (`2 ≠ 0`).
* `Papers.arxiv_2604_21101.sbpCounterexampleStep`,
  `Papers.arxiv_2604_21101.discrepancy_sbp_boundary_term`:
  for a genuine `M = 2`, `h = 1` mixed Galerkin step, the literal RHS `u_{M-1} v_M - u_0 v_0` in
  Eq. (4) equals `0 ≠ 3`, while `lambdaRight * v_M - lambdaLeft * v_0 = 3`.
* `Papers.arxiv_2604_21101.discrepancy_energy_potential_work`:
  for a genuine conservative `RolloutTrajectory` (`N = 1`, `M = 2`, `h = 1`, `V'(u) = u`), the
  printed potential increment `∑ V'(u_k)(u_{k+1} - u_k)` equals `114 ≠ 144` and the quadratic
  endpoint difference `V(37/2) - V(11/2)` equals `156 ≠ 144`, whereas the exact integral work
  `∑ V'(u_k) ∫ J dt` equals the kinetic energy increment `144`.
* `Papers.arxiv_2604_21101.discrepancy_invJ_printed_not_inv`:
  for `M = 1`, `h = 1`, the printed inverse in Lemma 6 (with `-h/6` and `1 + 2h/3`)
  fails `J * J_printed⁻¹ = I` (entry `(0, 2)` equals `-1/3 ≠ 0`).
* `Papers.arxiv_2604_21101.discrepancy_perturbed_jacobian_large_h`:
  for `M = 1`, `h = 1`, a unit-norm block-`(1, 0)` perturbation `largeHPerturbMat` makes
  `jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat` singular (`det = 0`), illustrating why a
  small-step condition `h ≤ h₀` (or invertibility of `J_i`) is needed in Lemma 8.
* `Papers.arxiv_2604_21101.dissipativeCounterexampleTraj`,
  `Papers.arxiv_2604_21101.discrepancy_dissipative_ansatz_sign`:
  for a genuine `N = 1`, `M = 1`, `h = 1` `RolloutTrajectory` and elliptic `L^2` bilinear form
  `a(p, q) = (p, q)_{L^2}`, the literal printed ansatz `(N, q) = +a_i(π J, q) + (V'(u), q)`
  (`main_ncs.tex:253`, with `V'(u) = u`) yields strict energy growth `∑ δE_i = 1 > 0`, and
  `(N, q) = +a_i(π J, q) - (V'(u), q)` (`main_ncs.tex:672`, with `V'(u) = -u`) yields `3 > 0`.

## Source notes

* `main_ncs.tex` (`arXiv:2604.21101v1`):
  * Appendix A (Theorem 5, line 348): `discrepancy_hodgetheory_laplacian`.
  * Section 4 (Lemma 1, Eq. (4), line 214): `discrepancy_sbp_boundary_term`.
  * Section 4 & Appendix C.2 (Theorem 2, lines 236, 628, 654–662):
    `discrepancy_energy_potential_work`.
  * Appendix C.1 (Lemma 6, lines 490, 534, 544, 557, 563):
    `discrepancy_invJ_printed_not_inv`.
  * Appendix C.1 (Lemma 8, line 576): `discrepancy_perturbed_jacobian_large_h`.
  * Section 4 & Appendix C.3 (Theorem 3, lines 253, 672):
    `discrepancy_dissipative_ansatz_sign`.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21101

open MeasureTheory Matrix Finset
open scoped BigOperators

/-! ### 1. Hodge Laplacian Transpose Order and RHS Sign (Theorem 5) -/

/-- Conformable primal 0-form Laplacian `delta^T * M_Q⁻¹ * delta ∈ ℝ^{(M+1) × (M+1)}`.
In Theorem 5 (`arXiv:2604.21101v1`, line 348), the literal printed expression
`delta^T * M_V⁻¹ * delta` has incompatible inner dimensions `M ≠ M + 1` (`δ` is `M × (M + 1)` and
`M_V⁻¹` is `(M + 1) × (M + 1)`); swapping `M_V⁻¹` to the conformable `M × M` inverse `M_Q⁻¹`
gives this singular 0-form operator. -/
def primalZeroFormLaplacian (M : ℕ) (h : ℝ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  (incidenceMatrix M)ᵀ * (massQMatrix M h)⁻¹ * incidenceMatrix M

theorem primalZeroFormLaplacian_def (M : ℕ) (h : ℝ) :
    primalZeroFormLaplacian M h =
      (incidenceMatrix M)ᵀ * (massQMatrix M h)⁻¹ * incidenceMatrix M := by
  unfold primalZeroFormLaplacian; rfl

/-- Counterexample for Theorem 5 (`arXiv:2604.21101v1`, line 348):
1. For every `M`, `M ≠ M + 1`, so literal `δ^T M_V⁻¹ δ` and `M_Q f + M_V⁻¹ M_M u_D` fail to
   conform dimensionally.
2. For `M = 1`, `h = 1`, the true Schur complement Hodge Laplacian `L = δ M_V⁻¹ δ^T` is
   the `1 × 1` positive definite matrix `[12]`, whereas `primalZeroFormLaplacian 1 1` is `2 × 2`
   and singular (annihilating `(1, 1)^T`).
3. On a genuine mixed Poisson solution (`heq1`, `heq2`) at `M = 1, h = 1`, the Schur solve
   satisfies `L u = δ (M_V⁻¹ b) - M_Q f` (`= 0`), whereas the printed `+ M_Q f` sign fails. -/
theorem discrepancy_hodgetheory_laplacian :
    (∀ M : ℕ, M ≠ M + 1) ∧
    hodgeLaplacian 1 1 0 0 = 12 ∧
    (primalZeroFormLaplacian 1 1 *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) = 0 ∧
    (let jHat : Fin 2 → ℝ := ![1, 2]
     let uHat : Fin 1 → ℝ := ![0]
     let fHat : Fin 1 → ℝ := ![1]
     let b : Fin 2 → ℝ := ![2 / 3, 5 / 6]
     massVMatrix 1 1 *ᵥ jHat + (incidenceMatrix 1)ᵀ *ᵥ uHat = b ∧
     incidenceMatrix 1 *ᵥ jHat = massQMatrix 1 1 *ᵥ fHat ∧
     hodgeLaplacian 1 1 *ᵥ uHat =
       incidenceMatrix 1 *ᵥ ((massVMatrix 1 1)⁻¹ *ᵥ b) - massQMatrix 1 1 *ᵥ fHat ∧
     hodgeLaplacian 1 1 *ᵥ uHat ≠
       incidenceMatrix 1 *ᵥ ((massVMatrix 1 1)⁻¹ *ᵥ b) + massQMatrix 1 1 *ᵥ fHat) := by
  have hinv_eq : (massVMatrix 1 1)⁻¹ =
      Matrix.of fun r c : Fin 2 ↦ if r = c then (4 : ℝ) else -2 := by
    apply Matrix.inv_eq_right_inv; ext r c
    fin_cases r <;> fin_cases c <;>
      simp [FiniteElement.WhitneyDeRham.massVMatrix_apply, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
  refine ⟨fun M ↦ Nat.ne_of_lt (Nat.lt_succ_self M), ?_, ?_, ?_⟩
  · change (incidenceMatrix 1 * (massVMatrix 1 1)⁻¹ * (incidenceMatrix 1)ᵀ) 0 0 = 12
    rw [hinv_eq]
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      FiniteElement.WhitneyDeRham.incidenceMatrix_apply, of_apply,
      Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]; norm_num
  · have hker : incidenceMatrix 1 *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
      ext a; fin_cases a
      simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, Pi.zero_apply]; norm_num
    rw [primalZeroFormLaplacian, ← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  · dsimp only
    have heq1 : massVMatrix 1 1 *ᵥ (![1, 2] : Fin 2 → ℝ) +
        (incidenceMatrix 1)ᵀ *ᵥ (![0] : Fin 1 → ℝ) = ![2 / 3, 5 / 6] := by
      ext r; fin_cases r <;>
        (simp only [Pi.add_apply, mulVec, dotProduct, Matrix.transpose_apply,
          FiniteElement.WhitneyDeRham.massVMatrix_apply,
          FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
          Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]; norm_num)
    have heq2 : incidenceMatrix 1 *ᵥ (![1, 2] : Fin 2 → ℝ) =
        massQMatrix 1 1 *ᵥ (![1] : Fin 1 → ℝ) := by
      ext a; fin_cases a
      simp only [mulVec, dotProduct, FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
        FiniteElement.WhitneyDeRham.massQMatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.isValue]; norm_num
    have hschur := hodgeLaplacian_schur_solve (M := 1) (by omega) (h := 1) (by norm_num)
      ![1, 2] ![0] ![1] ![2 / 3, 5 / 6] heq1 heq2
    refine ⟨heq1, heq2, hschur, fun hbad ↦ ?_⟩
    have hq_ne : massQMatrix 1 1 *ᵥ (![1] : Fin 1 → ℝ) ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [mulVec, dotProduct, FiniteElement.WhitneyDeRham.massQMatrix_apply] at h00
    have hdiff : (2 : ℝ) • (massQMatrix 1 1 *ᵥ (![1] : Fin 1 → ℝ)) = 0 := by
      have heq' : incidenceMatrix 1 *ᵥ ((massVMatrix 1 1)⁻¹ *ᵥ ![2 / 3, 5 / 6]) -
            massQMatrix 1 1 *ᵥ ![1] =
          incidenceMatrix 1 *ᵥ ((massVMatrix 1 1)⁻¹ *ᵥ ![2 / 3, 5 / 6]) +
            massQMatrix 1 1 *ᵥ ![1] := hschur.symm.trans hbad
      ext a
      have ha := congrFun heq' a
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha ⊢
      linarith
    exact hq_ne (by simpa using smul_eq_zero.mp hdiff |>.resolve_left (by norm_num))

/-! ### 2. Printed Boundary Term in Discrete Summation by Parts (Lemma 1) -/

/-- Genuine `M = 2`, `h = 1` mixed Galerkin rollout step with `J = (6, -3, 6)`, `u = (0, 0)`,
`lambdaLeft = -3/2`, `lambdaRight = 3/2`, and `nHat = (-9, 9)`. -/
theorem sbpCounterexampleStep :
    IsMixedGalerkinStep 2 1 (![6, -3, 6] : Fin 3 → ℝ) (![0, 0] : Fin 2 → ℝ)
      (-(3 / 2 : ℝ)) (3 / 2 : ℝ) (![-9, 9] : Fin 2 → ℝ) where
  flux_eq := by
    ext r; fin_cases r <;>
      (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply,
        FiniteElement.WhitneyDeRham.massVMatrix_apply,
        FiniteElement.WhitneyDeRham.incidenceMatrix_apply, eLast_apply, eFirst_apply]; norm_num)
  momentum_eq := by
    ext a; fin_cases a <;>
      (simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
        FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
        FiniteElement.WhitneyDeRham.massQMatrix_apply]; norm_num)

/-- Counterexample for Lemma 1 (Eq. (4), `arXiv:2604.21101v1`, line 214):
on `sbpCounterexampleStep` with constant test function `v = (1, 1, 1)`, the left-hand side of
the discrete summation-by-parts formula equals `3 = lambdaRight * v_2 - lambdaLeft * v_0`,
whereas the printed right-hand side `u_{M-1} * v_M - u_0 * v_0` equals `0`. -/
theorem discrepancy_sbp_boundary_term :
    let jHat : Fin 3 → ℝ := ![6, -3, 6]
    let uHat : Fin 2 → ℝ := ![0, 0]
    let vHat : Fin 3 → ℝ := fun _ ↦ 1
    dotProduct vHat (massVMatrix 2 1 *ᵥ jHat) +
      (∑ k : Fin (2 - 1),
        (uHat ⟨(k : ℕ), by omega⟩ - uHat ⟨(k : ℕ) + 1, by omega⟩) *
          vHat ⟨(k : ℕ) + 1, by omega⟩) +
      uHat ⟨2 - 1, by omega⟩ * vHat (Fin.last 2) - uHat ⟨0, by omega⟩ * vHat 0 = 3 ∧
    uHat ⟨2 - 1, by omega⟩ * vHat (Fin.last 2) - uHat ⟨0, by omega⟩ * vHat 0 = 0 := by
  dsimp only
  refine ⟨?_, by simp⟩
  have hsbp := discrete_sbp_single (by omega : 0 < 2) sbpCounterexampleStep (fun _ ↦ 1)
  linarith

/-! ### 3. Printed Potential Work in Discrete Energy Preservation (Theorem 2) -/

/-- Uniform grid `[0, 2]` with `M = 2` cells of step `h = 1`. -/
abbrev energyCounterexampleGrid : UniformGrid :=
  { a := 0, b := 2, hab := by norm_num, M := 2, hM := by omega }

private lemma energyCounterexampleGrid_step : energyCounterexampleGrid.step = 1 := by
  have h := energyCounterexampleGrid.step_mul_M
  norm_num at h
  linarith

private theorem energyCounterexampleStep :
    IsMixedGalerkinStep 2 1 (![-1, 5, 17] : Fin 3 → ℝ) (![6, 12] : Fin 2 → ℝ)
      (11 / 2 : ℝ) (37 / 2 : ℝ) (![6, 12] : Fin 2 → ℝ) where
  flux_eq := by
    ext r; fin_cases r <;>
      (simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.transpose_apply,
        FiniteElement.WhitneyDeRham.massVMatrix_apply,
        FiniteElement.WhitneyDeRham.incidenceMatrix_apply, eLast_apply, eFirst_apply]; norm_num)
  momentum_eq := by
    ext a; fin_cases a <;>
      (simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero,
        FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
        FiniteElement.WhitneyDeRham.massQMatrix_apply]; norm_num)

/-- Genuine single-rollout (`N = 1`, `M = 2`, `h = 1`) conservative trajectory for `V'(u) = u`
with `u = (6, 12)`, `J = (-1, 5, 17)`, `lambdaLeft = 11/2`, `lambdaRight = 37/2`. -/
def energyCounterexampleTraj : RolloutTrajectory :=
  { N := 1, hN := by omega, grid := energyCounterexampleGrid
    jHat := fun _ ↦ ![-1, 5, 17], uHat := fun _ ↦ ![6, 12]
    lambdaLeft := fun _ ↦ 11 / 2, lambdaRight := fun _ ↦ 37 / 2, nHat := fun _ ↦ ![6, 12]
    step_eq := fun i ↦ by
      fin_cases i; rw [energyCounterexampleGrid_step]; exact energyCounterexampleStep
    j_cont := fun _ hi ↦ by omega, lambda_cont := fun _ hi ↦ by omega }

theorem energyCounterexampleTraj_def :
    energyCounterexampleTraj.N = 1 ∧
    energyCounterexampleTraj.grid = energyCounterexampleGrid ∧
    (∀ i j, energyCounterexampleTraj.jHat i j = (![-1, 5, 17] : Fin 3 → ℝ)
      ⟨j.1, by have h := j.2; unfold energyCounterexampleTraj at h; exact h⟩) ∧
    (∀ i k, energyCounterexampleTraj.uHat i k = (![6, 12] : Fin 2 → ℝ)
      ⟨k.1, by have h := k.2; unfold energyCounterexampleTraj at h; exact h⟩) ∧
    (∀ i, energyCounterexampleTraj.lambdaLeft i = (11 / 2 : ℝ)) ∧
    (∀ i, energyCounterexampleTraj.lambdaRight i = (37 / 2 : ℝ)) := by
  unfold energyCounterexampleTraj
  exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Counterexample for Theorem 2 (Eq. (6), `arXiv:2604.21101v1`, lines 236, 628, and Remark 3 at
654–662): on `energyCounterexampleTraj` with `V(u) = u^2 / 2` (`V'(u) = u`),
1. `∫_{t_0}^{t_1} J(t) dt = 2 ≠ 6 = u_1 - u_0` (disproving line 628),
2. the kinetic energy increment is `144`, matching the exact integral work `∑ V'(u_k) ∫ J dt = 144`,
3. the printed potential sum `∑ V'(u_k) (u_{k+1} - u_k)` (even with `u_2 := lambdaRight = 37/2`)
   equals `114 ≠ 144` (and `36 ≠ 144` if summed over `k = 0 .. M - 2`),
4. the quadratic potential endpoint difference `V(λ_R) - V(λ_L)` equals `156 ≠ 144` (showing
   Remark 3 at lines 654–662 holds for linear `V`, not quadratic `V`). -/
theorem discrepancy_energy_potential_work :
    let g := energyCounterexampleGrid
    let jHat : Fin 3 → ℝ := ![-1, 5, 17]
    let uHat : Fin 2 → ℝ := ![6, 12]
    let lamL : ℝ := 11 / 2
    let lamR : ℝ := 37 / 2
    (∫ t in g.node (0 : Fin 2).castSucc..g.node (0 : Fin 2).succ, g.evalP1 jHat t) = 2 ∧
    uHat 1 - uHat 0 = 6 ∧
    (jHat (Fin.last 2) ^ 2 / 2 - jHat 0 ^ 2 / 2) = 144 ∧
    (∑ k : Fin 2, uHat k * ∫ t in g.node k.castSucc..g.node k.succ, g.evalP1 jHat t) = 144 ∧
    uHat 0 * (uHat 1 - uHat 0) + uHat 1 * (lamR - uHat 1) = 114 ∧
    (lamR ^ 2 / 2 - lamL ^ 2 / 2) = 156 := by
  dsimp only
  have hstep := energyCounterexampleGrid_step
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  · rw [energyCounterexampleGrid.intervalIntegral_evalP1_cell (![-1, 5, 17]) (0 : Fin 2), hstep]
    norm_num
  · rw [Fin.sum_univ_two,
      energyCounterexampleGrid.intervalIntegral_evalP1_cell (![-1, 5, 17]) (0 : Fin 2),
      energyCounterexampleGrid.intervalIntegral_evalP1_cell (![-1, 5, 17]) (1 : Fin 2), hstep]
    norm_num

/-! ### 4. Printed Block Inverse Entries in Lemma 6 -/

/-- Column vector `h_1` with `-h/6` offset as printed in Lemma 6
(`arXiv:2604.21101v1`, line 534). -/
def printedVecH1 (M : ℕ) (h : ℝ) : Matrix (Fin M) Unit ℝ :=
  Matrix.of fun a _ ↦ (((a : ℕ) + 1 : ℕ) : ℝ) * h - h / 6

theorem printedVecH1_def (M : ℕ) (h : ℝ) :
    printedVecH1 M h =
      Matrix.of fun (a : Fin M) (_ : Unit) ↦ (((a : ℕ) + 1 : ℕ) : ℝ) * h - h / 6 := by
  unfold printedVecH1; rfl

/-- Column vector `h_2` with `-h/6` offset as printed in Lemma 6
(`arXiv:2604.21101v1`, line 544). -/
def printedVecH2 (M : ℕ) (h : ℝ) : Matrix (Fin M) Unit ℝ :=
  Matrix.of fun c _ ↦ ((M - (c : ℕ) : ℕ) : ℝ) * h - h / 6

theorem printedVecH2_def (M : ℕ) (h : ℝ) :
    printedVecH2 M h =
      Matrix.of fun (c : Fin M) (_ : Unit) ↦ ((M - (c : ℕ) : ℕ) : ℝ) * h - h / 6 := by
  unfold printedVecH2; rfl

/-- Printed candidate inverse matrix in Lemma 6 (`arXiv:2604.21101v1`, line 490),
with `-h/6` in `h_1, h_2` and `1 + (2/3) h` in the `(3, 3)` block. -/
def printedJacobianBaseInv (M : ℕ) (h : ℝ) : Matrix (BlockIdx M) (BlockIdx M) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks 0 (lowerCumSum M) (negPrefixSum M) (lowerStepMat M h))
    (Matrix.fromBlocks (onesCol (M + 1)) 0 (printedVecH1 M h) (onesCol M))
    (Matrix.fromBlocks (-(onesCol (M + 1))ᵀ) (printedVecH2 M h)ᵀ 0 0)
    (Matrix.fromBlocks ((1 + 2 * h / 3) • (1 : Matrix Unit Unit ℝ)) (1 : Matrix Unit Unit ℝ) 0
      (1 : Matrix Unit Unit ℝ))

theorem printedJacobianBaseInv_def (M : ℕ) (h : ℝ) :
    printedJacobianBaseInv M h = Matrix.fromBlocks
      (Matrix.fromBlocks 0 (lowerCumSum M) (negPrefixSum M) (lowerStepMat M h))
      (Matrix.fromBlocks (onesCol (M + 1)) 0 (printedVecH1 M h) (onesCol M))
      (Matrix.fromBlocks (-(onesCol (M + 1))ᵀ) (printedVecH2 M h)ᵀ 0 0)
      (Matrix.fromBlocks ((1 + 2 * h / 3) • (1 : Matrix Unit Unit ℝ)) (1 : Matrix Unit Unit ℝ) 0
        (1 : Matrix Unit Unit ℝ)) := by
  unfold printedJacobianBaseInv; rfl

/-- Counterexample for Lemma 6 (`arXiv:2604.21101v1`, line 490):
for `M = 1`, `h = 1`, multiplying `jacobianBase 1 1` by `printedJacobianBaseInv 1 1` produces
`-1/3 ≠ 0` in the `(0, 2)` node-mortar entry instead of the identity matrix. -/
theorem discrepancy_invJ_printed_not_inv :
    (jacobianBase 1 1 * printedJacobianBaseInv 1 1)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl ())) = -(1 / 3 : ℝ) ∧
    jacobianBase 1 1 * printedJacobianBaseInv 1 1 ≠ 1 := by
  have hentry : (jacobianBase 1 1 * printedJacobianBaseInv 1 1)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl ())) = -(1 / 3 : ℝ) := by
    rw [jacobianBase_def, printedJacobianBaseInv]
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      FiniteElement.WhitneyDeRham.massVMatrix_apply,
      FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
      lastNodeVec_apply, firstNodeVec_apply, onesCol_apply, printedVecH1]; norm_num
  refine ⟨hentry, fun h1 ↦ ?_⟩
  have h0 : (jacobianBase 1 1 * printedJacobianBaseInv 1 1)
      (Sum.inl (Sum.inl 0)) (Sum.inr (Sum.inl ())) = 0 := by rw [h1]; simp
  linarith

/-! ### 5. Perturbed Rollout Jacobian Singularity at Large Step Size (Lemma 8) -/

/-- Perturbation matrix for `M = 1` with a single nonzero entry `-1` in the `(1, 0)` block
`∂_{J_hat} N_hat` at row `Sum.inl (Sum.inr 0)` (cell `0`) and column `Sum.inl (Sum.inl 1)`
(node `1`). -/
def largeHPerturbMat : Matrix (BlockIdx 1) (BlockIdx 1) ℝ :=
  Matrix.of fun r c ↦
    if r = Sum.inl (Sum.inr 0) ∧ c = Sum.inl (Sum.inl 1) then (-1 : ℝ) else 0

theorem largeHPerturbMat_def :
    largeHPerturbMat = Matrix.of fun r c ↦
      if r = Sum.inl (Sum.inr 0) ∧ c = Sum.inl (Sum.inl 1) then (-1 : ℝ) else 0 := by
  unfold largeHPerturbMat; rfl

/-- Counterexample for Lemma 8 (`arXiv:2604.21101v1`, line 576):
for `M = 1`, `h = 1`, the block-`(1, 0)` perturbation `largeHPerturbMat` has unit Euclidean
operator norm (`= 1`), yet `jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat` is singular
(non-invertible with zero determinant). Thus a small-step condition `h ≤ h₀` (or explicit
invertibility of `J_i`) is necessary in Lemma 8 and Theorem 4. -/
theorem discrepancy_perturbed_jacobian_large_h :
    ‖largeHPerturbMat.toEuclideanLin.toContinuousLinearMap‖ = 1 ∧
    ¬ IsUnit (jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat) ∧
    (jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat).det = 0 := by
  have hnorm_le : ‖largeHPerturbMat.toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
    have hsum : ∑ i : BlockIdx 1, ∑ j : BlockIdx 1, (largeHPerturbMat i j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (Sum.inl (Sum.inr 0))
        (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [largeHPerturbMat, hi])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (Sum.inl (Sum.inl 1))
        (fun j _ hj ↦ by simp [largeHPerturbMat, hj]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [largeHPerturbMat]
    exact (opNorm_toEuclideanLin_le_sqrt_sum_sq largeHPerturbMat).trans_eq (by rw [hsum]; norm_num)
  have hnorm_ge : 1 ≤ ‖largeHPerturbMat.toEuclideanLin.toContinuousLinearMap‖ := by
    let e : EuclideanSpace ℝ (BlockIdx 1) :=
      WithLp.toLp 2 (fun i : BlockIdx 1 ↦ if i = Sum.inl (Sum.inl 1) then (1 : ℝ) else 0)
    have he : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
    have hTe : ‖largeHPerturbMat.toEuclideanLin.toContinuousLinearMap e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e, largeHPerturbMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mulVec, dotProduct]
    have hle := ContinuousLinearMap.le_opNorm
      largeHPerturbMat.toEuclideanLin.toContinuousLinearMap e
    rw [he, hTe, mul_one] at hle; exact hle
  let v : BlockIdx 1 → ℝ :=
    Sum.elim (Sum.elim ![0, 1] ![1 / 6]) (Sum.elim (fun _ ↦ 1 / 2) (fun _ ↦ 0))
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 (Sum.inl (Sum.inl 1)); simp [v] at h1
  have hv_ker : (jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat) *ᵥ v = 0 := by
    rw [jacobianBase_def]; ext i
    rcases i with (r | a) | (⟨⟩ | ⟨⟩)
    · fin_cases r <;>
        simp [largeHPerturbMat, FiniteElement.WhitneyDeRham.massVMatrix_apply,
          FiniteElement.WhitneyDeRham.incidenceMatrix_apply, lastNodeVec_apply, firstNodeVec_apply,
          v, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]; norm_num
    · fin_cases a
      simp [largeHPerturbMat, FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
        v, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
    · simp [largeHPerturbMat, firstNodeVec_apply, v, mulVec, dotProduct, Fintype.sum_sum_type]
    · simp [largeHPerturbMat, v, mulVec, dotProduct, Fintype.sum_sum_type]
  have hdet : (jacobianBase 1 1 + (1 : ℝ) • largeHPerturbMat).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hv_ker⟩
  refine ⟨le_antisymm hnorm_le hnorm_ge, ?_, hdet⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero

/-! ### 6. Printed Ansatz Signs in Discrete Energy Dissipation (Theorem 3) -/

/-- Uniform grid `[0, 1]` with `M = 1` cell of step `h = 1`. -/
abbrev dissipativeCounterexampleGrid : UniformGrid :=
  { a := 0, b := 1, hab := by norm_num, M := 1, hM := by omega }

private lemma dissipativeCounterexampleGrid_step : dissipativeCounterexampleGrid.step = 1 := by
  have h := dissipativeCounterexampleGrid.step_mul_M
  norm_num at h
  linarith

private theorem dissipativeCounterexampleStep :
    IsMixedGalerkinStep 1 1 (![0, 2] : Fin 2 → ℝ) (![1] : Fin 1 → ℝ)
      (2 / 3 : ℝ) (5 / 3 : ℝ) (![2] : Fin 1 → ℝ) where
  flux_eq := by
    ext r; fin_cases r <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two,
        FiniteElement.WhitneyDeRham.massVMatrix_apply,
        FiniteElement.WhitneyDeRham.incidenceMatrix_apply] <;> norm_num
  momentum_eq := by
    ext a; fin_cases a
    simp [mulVec, dotProduct, FiniteElement.WhitneyDeRham.incidenceMatrix_apply,
      FiniteElement.WhitneyDeRham.massQMatrix_apply]

/-- Genuine single-rollout (`N = 1`, `M = 1`, `h = 1`) trajectory with `u = (1)`, `J = (0, 2)`,
`lambdaLeft = 2/3`, `lambdaRight = 5/3`, and `nHat = (2)`. -/
def dissipativeCounterexampleTraj : RolloutTrajectory :=
  { N := 1, hN := by omega, grid := dissipativeCounterexampleGrid
    jHat := fun _ ↦ ![0, 2], uHat := fun _ ↦ ![1]
    lambdaLeft := fun _ ↦ 2 / 3, lambdaRight := fun _ ↦ 5 / 3, nHat := fun _ ↦ ![2]
    step_eq := fun i ↦ by
      fin_cases i; rw [dissipativeCounterexampleGrid_step]; exact dissipativeCounterexampleStep
    j_cont := fun _ hi ↦ by omega, lambda_cont := fun _ hi ↦ by omega }

theorem dissipativeCounterexampleTraj_def :
    dissipativeCounterexampleTraj.N = 1 ∧
    dissipativeCounterexampleTraj.grid = dissipativeCounterexampleGrid ∧
    (∀ i j, dissipativeCounterexampleTraj.jHat i j = (![0, 2] : Fin 2 → ℝ)
      ⟨j.1, by have h := j.2; unfold dissipativeCounterexampleTraj at h; exact h⟩) ∧
    (∀ i k, dissipativeCounterexampleTraj.uHat i k = (![1] : Fin 1 → ℝ)
      ⟨k.1, by have h := k.2; unfold dissipativeCounterexampleTraj at h; exact h⟩) ∧
    (∀ i, dissipativeCounterexampleTraj.lambdaLeft i = (2 / 3 : ℝ)) ∧
    (∀ i, dissipativeCounterexampleTraj.lambdaRight i = (5 / 3 : ℝ)) ∧
    (∀ i k, dissipativeCounterexampleTraj.nHat i k = (![2] : Fin 1 → ℝ)
      ⟨k.1, by have h := k.2; unfold dissipativeCounterexampleTraj at h; exact h⟩) := by
  unfold dissipativeCounterexampleTraj
  exact ⟨rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Counterexample for the printed ansatz signs in Theorem 3 (`arXiv:2604.21101v1`, lines 253
and 672): on `dissipativeCounterexampleTraj` with the strictly elliptic `L^2` inner product
`a i p q = dotProduct q (massQMatrix 1 1 *ᵥ p)`,
1. under `V'(u) = u`, the literal ansatz `(N, q) = +a_i(π J, q) + (V'(u), q)` (`line 253`) holds
   yet produces strict energy growth `∑ δE_i = 1 > 0` (violating `∑ δE_i ≤ 0`);
2. under `V'(u) = -u`, the literal ansatz `(N, q) = +a_i(π J, q) - (V'(u), q)` (`line 672`) holds
   yet produces strict energy growth `∑ δE_i = 3 > 0` (violating `∑ δE_i ≤ 0`). -/
theorem discrepancy_dissipative_ansatz_sign :
    let traj := dissipativeCounterexampleTraj
    let a : Fin traj.N → (Fin traj.grid.M → ℝ) → (Fin traj.grid.M → ℝ) → ℝ :=
      fun _ p q ↦ dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ p)
    (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), 0 ≤ a i q q) ∧
    (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ), q ≠ 0 → 0 < a i q q) ∧
    (let dV : ℝ → ℝ := id
     (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
       dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ traj.nHat i) =
         a i (traj.grid.l2ProjToP0 (traj.jHat i)) q +
           dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k)))) ∧
     ∑ i : Fin traj.N,
       ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
         ∑ k : Fin traj.grid.M,
           dV (traj.uHat i k) *
             ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
               traj.grid.evalP1 (traj.jHat i) t) = 1 ∧
     ¬ (∑ i : Fin traj.N,
       ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
         ∑ k : Fin traj.grid.M,
           dV (traj.uHat i k) *
             ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
               traj.grid.evalP1 (traj.jHat i) t) ≤ 0)) ∧
    (let dV : ℝ → ℝ := fun u ↦ -u
     (∀ (i : Fin traj.N) (q : Fin traj.grid.M → ℝ),
       dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ traj.nHat i) =
         a i (traj.grid.l2ProjToP0 (traj.jHat i)) q -
           dotProduct q (massQMatrix traj.grid.M traj.grid.step *ᵥ (fun k ↦ dV (traj.uHat i k)))) ∧
     ∑ i : Fin traj.N,
       ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
         ∑ k : Fin traj.grid.M,
           dV (traj.uHat i k) *
             ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
               traj.grid.evalP1 (traj.jHat i) t) = 3 ∧
     ¬ (∑ i : Fin traj.N,
       ((traj.jHat i (Fin.last traj.grid.M) ^ 2 / 2 - traj.jHat i 0 ^ 2 / 2) -
         ∑ k : Fin traj.grid.M,
           dV (traj.uHat i k) *
             ∫ t in traj.grid.node k.castSucc..traj.grid.node k.succ,
               traj.grid.evalP1 (traj.jHat i) t) ≤ 0)) := by
  dsimp only [dissipativeCounterexampleTraj]
  have hstep := dissipativeCounterexampleGrid_step
  have hproj : dissipativeCounterexampleGrid.l2ProjToP0 (![0, 2] : Fin 2 → ℝ) = ![1] := by
    ext k; fin_cases k
    rw [UniformGrid.l2ProjToP0_apply]
    norm_num
  have ha_eq : ∀ (p q : Fin 1 → ℝ),
      dotProduct q (massQMatrix 1 dissipativeCounterexampleGrid.step *ᵥ p) = q 0 * p 0 := by
    intro p q
    rw [hstep]
    simp [dotProduct, mulVec, FiniteElement.WhitneyDeRham.massQMatrix_apply]
  have hint :
      (∫ t in dissipativeCounterexampleGrid.node (0 : Fin 1).castSucc..
        dissipativeCounterexampleGrid.node (0 : Fin 1).succ,
        dissipativeCounterexampleGrid.evalP1 (![0, 2] : Fin 2 → ℝ) t) = 1 := by
    rw [dissipativeCounterexampleGrid.intervalIntegral_evalP1_cell (![0, 2]) (0 : Fin 1), hstep]
    norm_num
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro _ q
    rw [ha_eq]
    exact mul_self_nonneg (q 0)
  · intro _ q hq
    rw [ha_eq]
    have hq0 : q 0 ≠ 0 := fun h0 ↦ hq (funext fun k ↦ by fin_cases k; exact h0)
    exact mul_self_pos.mpr hq0
  · intro _ q
    rw [hproj, ha_eq, ha_eq, ha_eq]
    simp only [Matrix.cons_val_zero, id_eq]
    ring
  · simp only [Fin.sum_univ_one, Fin.isValue, id_eq]
    rw [hint]
    norm_num
  · simp only [Fin.sum_univ_one, Fin.isValue, id_eq]
    rw [hint]
    norm_num
  · intro _ q
    rw [hproj, ha_eq, ha_eq, ha_eq]
    simp only [Matrix.cons_val_zero]
    ring
  · simp only [Fin.sum_univ_one, Fin.isValue]
    rw [hint]
    norm_num
  · simp only [Fin.sum_univ_one, Fin.isValue]
    rw [hint]
    norm_num

end Papers.arxiv_2604_21101
