module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2605_04660.CellEvolutionAndHLLC
public import Papers.arxiv_2605_04660.DeltaVelocityAsymptotics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2605_04660.MeshAsymptotics
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Fourth-Order Augmented Nodal Flux Accuracy (Theorem 2 and Appendix B Lemma 3)

Formalization of the Lagrangian moving-frame Simpson reference flux $\mathbf{F}_S$ (`eq. 2570`),
the augmented nodal solver edge flux $\mathbf{F}_M$ (`eq. 2578`), Lemma 3
("Flux accuracy from $\delta\tilde{\mathbf{v}}$", Appendix B, lines 2717–2812), Section 4.4
Theorem 2 (lines 1465–1469) across all four edges of `meshCell φ p k l h`, and a
non-orthogonal curved diffeomorphism witness via `warpDiffeo` from Zhang, Wang, Shen, and Yang,
*"A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D
nodal solver"* (`main.tex`).

## Main declarations

- **Reference & numerical edge fluxes (`eqs. 796, 2570, 2578`)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.lagrangianMovingFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.simpsonEdgeFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEdgeFlux`,
  `Papers.arxiv_2605_04660.LagrangianMCV.lagrangianMovingFlux_eq_eulerFluxNormal_sub_smul`,
  `Papers.arxiv_2605_04660.LagrangianMCV.simpsonEdgeFlux_eq_weighted`,
  `Papers.arxiv_2605_04660.LagrangianMCV.simpsonEdgeFlux_swap`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEdgeFlux_swap_endpoints`,
  `Papers.arxiv_2605_04660.LagrangianMCV.sum_ansEdgeFlux_eq_neg_viaRHS`.
- **Lemma 3 (Appendix B, `lines 2717–2812`)**:
  `Papers.arxiv_2605_04660.LagrangianMCV.flux_accuracy_from_deltaV`.
- **Section 4.4 Theorem 2 (`lines 1465–1469`) & curved witness**:
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeSimpsonFluxX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeAnsFluxX`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeSimpsonFluxY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshEdgeAnsFluxY`,
  `Papers.arxiv_2605_04660.LagrangianMCV.meshCellStarNodalVel`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEdgeFlux_sub_simpsonEdgeFlux_X_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.ansEdgeFlux_sub_simpsonEdgeFlux_Y_isBigO`,
  `Papers.arxiv_2605_04660.LagrangianMCV.theorem_flux_accuracy_meshCell`,
  `Papers.arxiv_2605_04660.LagrangianMCV.warpDiffeo_flux_accuracy_witness`,
  `Papers.arxiv_2605_04660.LagrangianMCV.not_isBigO_meshDeltaVel_alpha_zero`,
  `Papers.arxiv_2605_04660.LagrangianMCV.not_isBigO_theorem_flux_accuracy_alpha_zero`.

## Source correspondence

- `main.tex`: Sec. 4.3 (`eq. 796`), Sec. 4.4 (Theorem 2, lines 1465–1469), and Appendix B
  (`eqs. 2569–2588`, Lemma 3 lines 2717–2812).

## Formalization Notes

- `main.tex` lines 2783–2786 print `\delta\tilde{\mathbf{v}}^i_r` twice instead of
  `\delta\tilde{\mathbf{v}}^i_r + \delta\tilde{\mathbf{v}}^i_{r+1}` and `\tilde{\mathbf{v}}^i_r`
  twice instead of `\tilde{\mathbf{v}}^i_r + \tilde{\mathbf{v}}^i_{r+1}`, and lines 2762–2763 and
  2797 write multiplicative `(1 + O(h^2))` factors around `w` and `P` (which require `w ≠ 0` and
  `P ≠ 0`); `flux_accuracy_from_deltaV` uses an additive midpoint-remainder factorization holding
  unconditionally even where `P = 0` or `w = 0`, and accounts explicitly for the antisymmetric
  energy remainder `(A_r a - A_{r+1} b)(ṽ_r - ṽ_{r+1}) = O(h^3) * O(h) = O(h^4)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

open Asymptotics Euler2D EuclideanGeometry Filter IsoparametricMCV Topology
open scoped ContDiff Matrix

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma inner_e2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-! ### Section 1: Lagrangian Moving Flux, Simpson Reference Flux, and ANS Flux -/

section FluxDefinitions

/-- Lagrangian moving-frame normal flux vector `[-⟪v, n⟫, P n₀, P n₁, P ⟪v, n⟫]` (`eq. 796`). -/
def lagrangianMovingFlux (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![-inner ℝ v n, P * n 0, P * n 1, P * inner ℝ v n]

theorem lagrangianMovingFlux_def (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    lagrangianMovingFlux v P n = ![-inner ℝ v n, P * n 0, P * n 1, P * inner ℝ v n] := by rfl

@[simp, grind =] theorem lagrangianMovingFlux_zero (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : lagrangianMovingFlux v P n 0 = -inner ℝ v n := by rfl
@[simp, grind =] theorem lagrangianMovingFlux_one (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : lagrangianMovingFlux v P n 1 = P * n 0 := by rfl
@[simp, grind =] theorem lagrangianMovingFlux_two (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : lagrangianMovingFlux v P n 2 = P * n 1 := by rfl
@[simp, grind =] theorem lagrangianMovingFlux_three (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) : lagrangianMovingFlux v P n 3 = P * inner ℝ v n := by rfl

/-- Compatibility of `lagrangianMovingFlux` with
`Euler2D.eulerFluxNormal_sub_smul_eulerConservative` in the momentum (`1, 2`) and energy (`3`)
components (`γ ≠ 1`, `ρ ≠ 0`). -/
theorem lagrangianMovingFlux_eq_eulerFluxNormal_sub_smul {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (P : ℝ) (n : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : Fin 3,
      lagrangianMovingFlux v P n k.succ =
        (eulerFluxNormal γ (eulerConservative γ ρ v P) n -
          (inner ℝ v n) • eulerConservative γ ρ v P) k.succ := fun k ↦ by
  rw [eulerFluxNormal_sub_smul_eulerConservative hγ hρ v P n]
  fin_cases k <;> rfl

/-- Fourth-order Simpson reference edge flux $\mathbf{F}_S$ (`eq. 2570`) along an edge with
endpoints `r, r+1`, midpoint `m`, pressures `P_r, P_m, P_r1`, velocities `v_r, v_m, v_r1`, and
unit outward normal `n`. -/
def simpsonEdgeFlux (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  ![-inner ℝ ((1 / 6 : ℝ) • v_r + (2 / 3 : ℝ) • v_m + (1 / 6 : ℝ) • v_r1) n,
    ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 0,
    ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 1,
    inner ℝ ((1 / 6 : ℝ) • (P_r • v_r) + (2 / 3 : ℝ) • (P_m • v_m) +
      (1 / 6 : ℝ) • (P_r1 • v_r1)) n]

theorem simpsonEdgeFlux_def (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n =
      ![-inner ℝ ((1 / 6 : ℝ) • v_r + (2 / 3 : ℝ) • v_m + (1 / 6 : ℝ) • v_r1) n,
        ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 0,
        ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 1,
        inner ℝ ((1 / 6 : ℝ) • (P_r • v_r) + (2 / 3 : ℝ) • (P_m • v_m) +
          (1 / 6 : ℝ) • (P_r1 • v_r1)) n] := by rfl

@[simp, grind =] theorem simpsonEdgeFlux_zero (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n 0 =
      -inner ℝ ((1 / 6 : ℝ) • v_r + (2 / 3 : ℝ) • v_m + (1 / 6 : ℝ) • v_r1) n := by rfl
@[simp, grind =] theorem simpsonEdgeFlux_one (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n 1 =
      ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 0 := by rfl
@[simp, grind =] theorem simpsonEdgeFlux_two (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n 2 =
      ((1 / 6 : ℝ) * P_r + (2 / 3 : ℝ) * P_m + (1 / 6 : ℝ) * P_r1) * n 1 := by rfl
@[simp, grind =] theorem simpsonEdgeFlux_three (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n 3 =
      inner ℝ ((1 / 6 : ℝ) • (P_r • v_r) + (2 / 3 : ℝ) • (P_m • v_m) +
        (1 / 6 : ℝ) • (P_r1 • v_r1)) n := by rfl

/-- `simpsonEdgeFlux` equals the Simpson-weighted combination
`(1/6) F_r + (2/3) F_m + (1/6) F_{r+1}` of `lagrangianMovingFlux`. -/
theorem simpsonEdgeFlux_eq_weighted (P_r P_m P_r1 : ℝ)
    (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n =
      (1 / 6 : ℝ) • lagrangianMovingFlux v_r P_r n +
        (2 / 3 : ℝ) • lagrangianMovingFlux v_m P_m n +
        (1 / 6 : ℝ) • lagrangianMovingFlux v_r1 P_r1 n := by
  ext i; fin_cases i <;>
    simp [lagrangianMovingFlux_def, inner_add_left, real_inner_smul_left] <;> ring

/-- Augmented nodal solver edge flux $\mathbf{F}_M$ (`eq. 2578`) constructed from the half-edge
pressures `ansHalfPressureLeft` and `ansHalfPressureRight` and nodal velocities `v_tilde_r`,
`v_tilde_r1`. -/
def ansEdgeFlux (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) : Fin 4 → ℝ :=
  let P_L := ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n
  let P_R := ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n
  ![-(1 / 2 : ℝ) * inner ℝ (v_tilde_r + v_tilde_r1) n,
    (1 / 2 : ℝ) * (P_L + P_R) * n 0,
    (1 / 2 : ℝ) * (P_L + P_R) * n 1,
    (1 / 2 : ℝ) * inner ℝ (P_L • v_tilde_r + P_R • v_tilde_r1) n]

theorem ansEdgeFlux_def (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n =
      let P_L := ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n
      let P_R := ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n
      ![-(1 / 2 : ℝ) * inner ℝ (v_tilde_r + v_tilde_r1) n,
        (1 / 2 : ℝ) * (P_L + P_R) * n 0,
        (1 / 2 : ℝ) * (P_L + P_R) * n 1,
        (1 / 2 : ℝ) * inner ℝ (P_L • v_tilde_r + P_R • v_tilde_r1) n] := by rfl

@[simp, grind =] theorem ansEdgeFlux_zero (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n 0 =
      -(1 / 2 : ℝ) * inner ℝ (v_tilde_r + v_tilde_r1) n := by rfl
@[simp, grind =] theorem ansEdgeFlux_one (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n 1 =
      (1 / 2 : ℝ) * (ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n +
        ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n) * n 0 := by rfl
@[simp, grind =] theorem ansEdgeFlux_two (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n 2 =
      (1 / 2 : ℝ) * (ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n +
        ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n) * n 1 := by rfl
@[simp, grind =] theorem ansEdgeFlux_three (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n 3 =
      (1 / 2 : ℝ) * inner ℝ
        (ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n • v_tilde_r +
          ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n • v_tilde_r1) n := by rfl

/-- Orientation reversal identity for `simpsonEdgeFlux`: swapping edge endpoints `(r ↔ r+1)` and
negating the normal `n ↦ -n` negates `simpsonEdgeFlux`. -/
theorem simpsonEdgeFlux_swap (P_r P_m P_r1 : ℝ) (v_r v_m v_r1 n : EuclideanSpace ℝ (Fin 2)) :
    simpsonEdgeFlux P_r1 P_m P_r v_r1 v_m v_r (-n) =
      -simpsonEdgeFlux P_r P_m P_r1 v_r v_m v_r1 n := by
  ext i
  match i with
  | 0 => simp only [simpsonEdgeFlux_zero, Pi.neg_apply, inner_neg_right, inner_add_left,
      real_inner_smul_left]; ring
  | 1 => simp only [simpsonEdgeFlux_one, Pi.neg_apply, PiLp.neg_apply]; ring
  | 2 => simp only [simpsonEdgeFlux_two, Pi.neg_apply, PiLp.neg_apply]; ring
  | 3 => simp only [simpsonEdgeFlux_three, Pi.neg_apply, inner_neg_right, inner_add_left,
      real_inner_smul_left]; ring

/-- Endpoint-swap symmetry of `ansEdgeFlux`: swapping edge endpoints `(r ↔ r+1)` while keeping
the outward normal `n` unchanged leaves `ansEdgeFlux` unchanged. -/
theorem ansEdgeFlux_swap_endpoints (P_r P_m P_r1 α_r α_m α_r1 : ℝ)
    (v_r v_m v_r1 v_tilde_r v_tilde_r1 n : EuclideanSpace ℝ (Fin 2)) :
    ansEdgeFlux P_r1 P_m P_r α_r1 α_m α_r v_r1 v_m v_r v_tilde_r1 v_tilde_r n =
      ansEdgeFlux P_r P_m P_r1 α_r α_m α_r1 v_r v_m v_r1 v_tilde_r v_tilde_r1 n := by
  have hL : ansHalfPressureLeft P_r1 P_m α_r1 α_m v_r1 v_m v_r v_tilde_r1 n =
      ansHalfPressureRight P_m P_r1 α_m α_r1 v_r v_m v_r1 v_tilde_r1 n := by
    simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def,
      inner_sub_left, real_inner_smul_left]; ring
  have hR : ansHalfPressureRight P_m P_r α_m α_r v_r1 v_m v_r v_tilde_r n =
      ansHalfPressureLeft P_r P_m α_r α_m v_r v_m v_r1 v_tilde_r n := by
    simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def, ansVelCorrection_def,
      inner_sub_left, real_inner_smul_left]; ring
  rw [ansEdgeFlux_def, ansEdgeFlux_def, hL, hR]
  ext i; fin_cases i
  · simp [add_comm v_tilde_r1 v_tilde_r]
  · simp [add_comm]
  · simp [add_comm]
  · simp [add_comm (_ • v_tilde_r1)]

/-- Semi-discrete VIA bridge (`eqs. 559–572, 788, 2578`): summing `L_r • ansEdgeFlux` over the
four edges of a cell gives `-viaVolRHS`, `-(viaMomRHS 0)`, `-(viaMomRHS 1)`, and
`-viaEnergyRHS`. -/
theorem sum_ansEdgeFlux_eq_neg_viaRHS (L_edge : Fin 4 → ℝ)
    (n_edge v_tilde v_m v_c : Fin 4 → EuclideanSpace ℝ (Fin 2)) (P_v P_m α_v α_m : Fin 4 → ℝ) :
    let P_L := fun r ↦ ansHalfPressureLeft (P_v r) (P_m r) (α_v r) (α_m r)
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde r) (n_edge r)
    let P_R := fun r ↦ ansHalfPressureRight (P_m r) (P_v (r + 1)) (α_m r) (α_v (r + 1))
      (v_c r) (v_m r) (v_c (r + 1)) (v_tilde (r + 1)) (n_edge r)
    let F_edge := fun r ↦ ansEdgeFlux (P_v r) (P_m r) (P_v (r + 1)) (α_v r) (α_m r)
      (α_v (r + 1)) (v_c r) (v_m r) (v_c (r + 1)) (v_tilde r) (v_tilde (r + 1)) (n_edge r)
    (∑ r : Fin 4, L_edge r * F_edge r 0) = -viaVolRHS L_edge n_edge v_tilde ∧
    (∑ r : Fin 4, L_edge r * F_edge r 1) = -viaMomRHS L_edge n_edge P_L P_R 0 ∧
    (∑ r : Fin 4, L_edge r * F_edge r 2) = -viaMomRHS L_edge n_edge P_L P_R 1 ∧
    (∑ r : Fin 4, L_edge r * F_edge r 3) = -viaEnergyRHS L_edge n_edge v_tilde P_L P_R := by
  intro P_L P_R F_edge
  have hsum : ∀ (g : Fin 4 → E2) (k : Fin 2), (∑ r : Fin 4, g r) k = ∑ r : Fin 4, g r k := by
    intro g k; rw [Fin.sum_univ_four, Fin.sum_univ_four]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [F_edge, ansEdgeFlux_zero, viaVolRHS_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [F_edge, P_L, P_R, ansEdgeFlux_one, viaMomRHS_def, PiLp.smul_apply, smul_eq_mul,
      hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [F_edge, P_L, P_R, ansEdgeFlux_two, viaMomRHS_def, PiLp.smul_apply, smul_eq_mul,
      hsum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · simp only [F_edge, P_L, P_R, ansEdgeFlux_three, viaEnergyRHS_def, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring

end FluxDefinitions

/-! ### Section 2: Asymptotic Helpers and Appendix B Lemma 3 -/

section FluxAccuracyLemma

private lemma isBigO_inner_of {l : Filter ℝ} {u v : ℝ → E2} {f g : ℝ → ℝ}
    (hu : u =O[l] f) (hv : v =O[l] g) :
    (fun h ↦ inner ℝ (u h) (v h)) =O[l] (fun h ↦ f h * g h) := by
  obtain ⟨Cu, hCu⟩ := hu.bound; obtain ⟨Cv, hCv⟩ := hv.bound
  refine isBigO_iff.2 ⟨max Cu 0 * max Cv 0, ?_⟩
  filter_upwards [hCu, hCv] with h h1 h2
  have ha := h1.trans (mul_le_mul_of_nonneg_right (le_max_left Cu 0) (norm_nonneg _))
  have hb := h2.trans (mul_le_mul_of_nonneg_right (le_max_left Cv 0) (norm_nonneg _))
  simp only [Real.norm_eq_abs] at ha hb ⊢; rw [abs_mul]
  exact ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) (by positivity))).trans_eq (by ring)

private lemma contDiffAt_one_comp_sub_isBigO {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ)) {f : E2 → F} {y₀ : E2} (hf : ContDiffAt ℝ 1 f y₀)
    {a b : ℝ → E2} (ha : Tendsto a l (𝓝 y₀)) (hba : (fun h ↦ b h - a h) =O[l] id) :
    (fun h ↦ f (b h) - f (a h)) =O[l] id := by
  obtain ⟨r, hr, hball⟩ := contDiffAt_nbhd_ball hf
  let S := Metric.closedBall y₀ (r / 2)
  have hS_sub : S ⊆ Metric.ball y₀ r := Metric.closedBall_subset_ball (half_lt_self hr)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall y₀ (r / 2)).exists_bound_of_continuousOn
    ((hball.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).norm.mono hS_sub)
  let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ S, ‖fderiv ℝ f z‖ ≤ M := fun z hz ↦
    calc ‖fderiv ℝ f z‖ = ‖‖fderiv ℝ f z‖‖ := (Real.norm_of_nonneg (norm_nonneg _)).symm
      _ ≤ M₀ := hM₀ z hz
      _ ≤ M := le_max_left M₀ 0
  have hb : Tendsto b l (𝓝 y₀) := by
    have hsum : (fun h ↦ a h + (b h - a h)) = b := funext fun _ ↦ add_sub_cancel _ _
    simpa [hsum] using ha.add (hba.trans_tendsto ((continuous_id.tendsto 0).mono_left hl))
  obtain ⟨C, hC⟩ := hba.bound
  refine isBigO_iff.2 ⟨M * max C 0, ?_⟩
  filter_upwards [ha.eventually (Metric.closedBall_mem_nhds y₀ (half_pos hr)),
    hb.eventually (Metric.closedBall_mem_nhds y₀ (half_pos hr)), hC] with h haS hbS hCh
  have hmvt := (convex_closedBall y₀ (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ (hball.differentiableOn one_ne_zero _ (hS_sub hz)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hS_sub hz))) hM haS hbS
  have hC' : ‖b h - a h‖ ≤ max C 0 * ‖id h‖ :=
    hCh.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc ‖f (b h) - f (a h)‖ ≤ M * ‖b h - a h‖ := hmvt
    _ ≤ M * (max C 0 * ‖id h‖) := mul_le_mul_of_nonneg_left hC' hM_nn
    _ = M * max C 0 * ‖id h‖ := by ring

private lemma symm_second_diff_edge_isBigO {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ))
    {q : E2 → ℝ} {y₀ : E2} (hq : ContDiffAt ℝ 2 q y₀) {x_r x_r1 : ℝ → E2}
    (hx_r : Tendsto x_r l (𝓝 y₀)) (hx_diff : (fun h ↦ x_r1 h - x_r h) =O[l] id) :
    (fun h ↦ q (x_r h) + q (x_r1 h) - 2 * q ((1 / 2 : ℝ) • (x_r h + x_r1 h))) =O[l]
      (· ^ 2) := by
  obtain ⟨r₀, hr₀, hb⟩ := contDiffAt_nbhd_ball hq
  let r := r₀ / 2; have hr : 0 < r := half_pos hr₀
  have hcd := hb.mono (Metric.ball_subset_ball (half_lt_self hr₀).le)
  have hDq := hcd.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (((hb.fderiv_of_isOpen Metric.isOpen_ball (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
      Metric.isOpen_ball le_rfl).norm.mono (Metric.closedBall_subset_ball (half_lt_self hr₀)))
  let M := max M₀ 0
  have hbd : ∀ y ∈ Metric.ball y₀ r, ‖fderiv ℝ (fderiv ℝ q) y‖ ≤ M := fun y hy ↦
    (le_abs_self _).trans <| by simpa only [Real.norm_eq_abs] using
      (hM₀ y (Metric.ball_subset_closedBall hy)).trans (le_max_left M₀ 0)
  let c : ℝ → E2 := fun h ↦ (1 / 2 : ℝ) • (x_r h + x_r1 h)
  let u : ℝ → E2 := fun h ↦ (1 / 2 : ℝ) • (x_r1 h - x_r h)
  have hc_lim : Tendsto c l (𝓝 y₀) := by
    have hsum : (fun h ↦ x_r h + (1 / 2 : ℝ) • (x_r1 h - x_r h)) = c := funext fun h ↦ by
      dsimp [c]; module
    rw [← hsum]
    simpa using hx_r.add
      ((hx_diff.const_smul_left (1 / 2 : ℝ)).trans_tendsto ((continuous_id.tendsto 0).mono_left hl))
  have hu_O : u =O[l] id := hx_diff.const_smul_left (1 / 2 : ℝ)
  have hu_lim : Tendsto u l (𝓝 (0 : E2)) :=
    hu_O.trans_tendsto ((continuous_id.tendsto 0).mono_left hl)
  obtain ⟨C, hC⟩ := hu_O.bound
  let C' := max C 0
  refine isBigO_iff.2 ⟨2 * M * C' ^ 2, ?_⟩
  filter_upwards [hc_lim.eventually (Metric.ball_mem_nhds y₀ (half_pos hr)),
    hu_lim.eventually (Metric.ball_mem_nhds (0 : E2) (half_pos hr)), hC] with h hcm hum hCh
  have hsu : ∀ {t : ℝ}, |t| ≤ 1 → c h + t • u h ∈ Metric.ball y₀ r := fun {t} ht ↦ by
    have hcd0 : ‖c h - y₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hcm
    have hud0 : ‖u h‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hum
    have h1 : |t| * ‖u h‖ ≤ 1 * ‖u h‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg _)
    have hna := norm_add_le (c h - y₀) (t • u h); simp only [norm_smul, Real.norm_eq_abs] at hna
    rw [Metric.mem_ball, dist_eq_norm, show c h + t • u h - y₀ = (c h - y₀) + t • u h by abel]
    linarith
  have hpm : ∀ s ∈ Set.Icc (0 : ℝ) 1, c h + s • u h ∈ Metric.ball y₀ r ∧
      c h - s • u h ∈ Metric.ball y₀ r := fun s hs ↦
    ⟨hsu (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩), by
      rw [sub_eq_add_neg, ← neg_smul]
      exact hsu (abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)⟩
  let ψ : ℝ → ℝ := fun s ↦ q (c h + s • u h) + q (c h - s • u h) - 2 * q (c h)
  have hdq : ∀ y ∈ Metric.ball y₀ r, HasFDerivAt q (fderiv ℝ q y) y := fun y hy ↦
    ((hcd.differentiableOn (by norm_num) _ hy).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt
  have hψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ
      (fderiv ℝ q (c h + s • u h) (u h) - fderiv ℝ q (c h - s • u h) (u h)) s := fun s hs ↦ by
    simpa [ψ, sub_eq_add_neg, two_mul] using ((hdq _ (hpm s hs).1).comp_hasDerivAt s (by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const (u h)).const_add (c h)) |>.add
      (((hdq _ (hpm s hs).2).comp_hasDerivAt s (by
        simpa [sub_eq_add_neg, one_smul] using
          (((hasDerivAt_id s).smul_const (u h)).neg).const_add (c h))).congr_deriv
        (map_neg _ _))).sub_const (2 * q (c h))
  have hψ_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv ψ s‖ ≤ 2 * M * ‖u h‖ ^ 2 := fun s hs ↦ by
    rw [(hψ' s hs).deriv]
    have hmvt := (convex_ball y₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hDq.differentiableOn one_ne_zero _ hy).differentiableAt
        (Metric.isOpen_ball.mem_nhds hy)) hbd (hpm s hs).2 (hpm s hs).1
    have hdx : ‖(c h + s • u h) - (c h - s • u h)‖ ≤ 2 * ‖u h‖ := by
      rw [show (c h + s • u h) - (c h - s • u h) = (2 * s) • u h by module, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.1])]
      exact mul_le_mul_of_nonneg_right (by linarith [hs.2]) (norm_nonneg _)
    calc ‖fderiv ℝ q (c h + s • u h) (u h) - fderiv ℝ q (c h - s • u h) (u h)‖
        ≤ ‖fderiv ℝ q (c h + s • u h) - fderiv ℝ q (c h - s • u h)‖ * ‖u h‖ :=
          (fderiv ℝ q (c h + s • u h) - fderiv ℝ q (c h - s • u h)).le_opNorm (u h)
      _ ≤ (M * (2 * ‖u h‖)) * ‖u h‖ := by gcongr; exact hmvt.trans (by gcongr)
      _ = 2 * M * ‖u h‖ ^ 2 := by ring
  have hsym := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun s hs ↦ (hψ' s hs).differentiableAt) hψ_bd (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one)
  have hadd : c h + (1 : ℝ) • u h = x_r1 h := by dsimp [c, u]; module
  have hsub : c h - (1 : ℝ) • u h = x_r h := by dsimp [c, u]; module
  simp only [ψ, zero_smul, add_zero, sub_zero, ← two_mul, sub_self, hadd, hsub, norm_one,
    mul_one] at hsym
  have huC' : ‖u h‖ ≤ C' * |h| := by
    simpa [Real.norm_eq_abs] using hCh.trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
  calc ‖q (x_r h) + q (x_r1 h) - 2 * q (c h)‖ = ‖q (x_r1 h) + q (x_r h) - 2 * q (c h)‖ := by
        rw [add_comm (q (x_r h)) (q (x_r1 h))]
    _ ≤ 2 * M * ‖u h‖ ^ 2 := hsym
    _ ≤ 2 * M * (C' * |h|) ^ 2 := by gcongr
    _ = 2 * M * C' ^ 2 * ‖h ^ 2‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), mul_pow, sq_abs]; ring

private lemma pow_three_isBigO_pow_two {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ)) :
    (fun h : ℝ ↦ h ^ 3) =O[l] (· ^ 2) :=
  (isBigO_iff.2 ⟨1, Filter.Eventually.filter_mono hl
    (Filter.Eventually.mono (Metric.ball_mem_nhds 0 one_pos) fun h hh ↦ by
      rw [Real.dist_eq, sub_zero] at hh
      simp only [one_mul, Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg h) hh.le (by decide))⟩)

private lemma weighted_mid_scalar_diff_isBigO {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ))
    {x_r x_r1 v_tilde_r v_tilde_r1 n : ℝ → E2} {v : E2 → E2} {q : E2 → ℝ} {y₀ : E2}
    (hx_r : Tendsto x_r l (𝓝 y₀)) (hx_diff : (fun h ↦ x_r1 h - x_r h) =O[l] id)
    (hn_norm : ∀ᶠ h in l, ‖n h‖ ≤ 1) (hq : ContDiffAt ℝ 2 q y₀)
    (hδ0 : (fun h ↦ v_tilde_r h - v (x_r h)) =O[l] (· ^ 2))
    (hδ_diff : (fun h ↦ (v_tilde_r1 h - v (x_r1 h)) - (v_tilde_r h - v (x_r h))) =O[l] (· ^ 3))
    (hδ_sum : (fun h ↦ inner ℝ ((v_tilde_r h - v (x_r h)) + (v_tilde_r1 h - v (x_r1 h))) (n h) -
      2 * ansVelCorrection (v (x_r h)) (v ((1 / 2 : ℝ) • (x_r h + x_r1 h))) (v (x_r1 h))
        (n h)) =O[l] (· ^ 4)) :
    (fun h ↦ (1 / 2 : ℝ) * (((1 / 3 : ℝ) * q (x_r h) +
        (2 / 3 : ℝ) * q ((1 / 2 : ℝ) • (x_r h + x_r1 h))) *
          inner ℝ (v_tilde_r h - v (x_r h)) (n h) +
        ((1 / 3 : ℝ) * q (x_r1 h) + (2 / 3 : ℝ) * q ((1 / 2 : ℝ) • (x_r h + x_r1 h))) *
          inner ℝ (v_tilde_r1 h - v (x_r1 h)) (n h)) -
      q ((1 / 2 : ℝ) • (x_r h + x_r1 h)) *
        ansVelCorrection (v (x_r h)) (v ((1 / 2 : ℝ) • (x_r h + x_r1 h))) (v (x_r1 h))
          (n h)) =O[l] (· ^ 4) := by
  let x_m : ℝ → E2 := fun h ↦ (1 / 2 : ℝ) • (x_r h + x_r1 h)
  let δ0 : ℝ → E2 := fun h ↦ v_tilde_r h - v (x_r h)
  let δ1 : ℝ → E2 := fun h ↦ v_tilde_r1 h - v (x_r1 h)
  have hn_O1 : n =O[l] fun _ ↦ (1 : ℝ) :=
    isBigO_iff.2 ⟨1, hn_norm.mono fun h hh ↦ by simpa using hh⟩
  have hδ1 : δ1 =O[l] (· ^ 2) := by
    have heq : (fun h ↦ (δ1 h - δ0 h) + δ0 h) = δ1 := funext fun _ ↦ sub_add_cancel _ _
    rw [← heq]
    exact (hδ_diff.trans (pow_three_isBigO_pow_two hl)).add hδ0
  have ha_sub_b : (fun h ↦ inner ℝ (δ0 h) (n h) - inner ℝ (δ1 h) (n h)) =O[l] (· ^ 3) :=
    (isBigO_inner_of hδ_diff.neg_left hn_O1).congr'
      (Eventually.of_forall fun h ↦ by dsimp [δ0, δ1]; rw [← inner_sub_left]; congr 1; abel)
      (Eventually.of_forall fun _ ↦ mul_one _)
  have hb : (fun h ↦ inner ℝ (δ1 h) (n h)) =O[l] (· ^ 2) :=
    (isBigO_inner_of hδ1 hn_O1).congr_right fun _ ↦ mul_one _
  have hx_m : Tendsto x_m l (𝓝 y₀) := by
    have hsum : (fun h ↦ x_r h + (1 / 2 : ℝ) • (x_r1 h - x_r h)) = x_m := funext fun h ↦ by
      dsimp [x_m]; module
    rw [← hsum]
    simpa using hx_r.add
      ((hx_diff.const_smul_left (1 / 2 : ℝ)).trans_tendsto ((continuous_id.tendsto 0).mono_left hl))
  have hq1 : ContDiffAt ℝ 1 q y₀ := hq.of_le (by norm_num)
  have hq_diff : (fun h ↦ q (x_r h) - q (x_m h)) =O[l] id :=
    contDiffAt_one_comp_sub_isBigO hl hq1 hx_m
      ((hx_diff.const_smul_left (-(1 / 2 : ℝ))).congr_left fun h ↦ by dsimp [x_m]; module)
  have hq_symm : (fun h ↦ q (x_r h) + q (x_r1 h) - 2 * q (x_m h)) =O[l] (· ^ 2) :=
    symm_second_diff_edge_isBigO hl hq hx_r hx_diff
  have hqm_O1 : (fun h ↦ q (x_m h)) =O[l] fun _ ↦ (1 : ℝ) :=
    (hq1.continuousAt.tendsto.comp hx_m).isBigO_one ℝ
  have hterm1 : (fun h ↦ (1 / 6 : ℝ) * (q (x_r h) - q (x_m h)) *
      (inner ℝ (δ0 h) (n h) - inner ℝ (δ1 h) (n h))) =O[l] (· ^ 4) :=
    (((hq_diff.const_mul_left (1 / 6 : ℝ)).mul ha_sub_b).congr_right fun h ↦ by
      dsimp; ring)
  have hterm2 : (fun h ↦ (1 / 6 : ℝ) * (q (x_r h) + q (x_r1 h) - 2 * q (x_m h)) *
      inner ℝ (δ1 h) (n h)) =O[l] (· ^ 4) :=
    (((hq_symm.const_mul_left (1 / 6 : ℝ)).mul hb).congr_right fun h ↦ by ring)
  have hterm3 : (fun h ↦ (1 / 2 : ℝ) * q (x_m h) *
      (inner ℝ (δ0 h + δ1 h) (n h) -
        2 * ansVelCorrection (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h))) =O[l] (· ^ 4) :=
    (((hqm_O1.const_mul_left (1 / 2 : ℝ)).mul hδ_sum).congr_right fun h ↦ by ring)
  refine ((hterm1.add hterm2).add hterm3).congr_left fun h ↦ ?_
  dsimp only [δ0, δ1, x_m]
  have hsum : inner ℝ ((v_tilde_r h - v (x_r h)) + (v_tilde_r1 h - v (x_r1 h))) (n h) =
      inner ℝ (v_tilde_r h - v (x_r h)) (n h) + inner ℝ (v_tilde_r1 h - v (x_r1 h)) (n h) :=
    inner_add_left _ _ _
  rw [hsum]; ring

/-- Lemma 3 (Appendix B, "Flux accuracy from $\delta\tilde{\mathbf{v}}$", `main.tex` lines
2717–2812, whose proof heading at line 2727 prints "Proof of Lemma 2"): along any filter
`l ≤ 𝓝 0` on a smooth edge family `[x_r h, x_r1 h]` with midpoint
`x_m h = (1/2) • (x_r h + x_r1 h)` converging to `y₀` (`x_r1 - x_r = O(h)`, `‖n h‖ ≤ 1`), if
`v` is `C^1` and `P, α` are `C^2` at `y₀`, and `δṽ` satisfies the three properties of
`lem_deltaV_properties`, then `ansEdgeFlux - simpsonEdgeFlux = O(h^4)`. -/
theorem flux_accuracy_from_deltaV {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ))
    {x_r x_r1 v_tilde_r v_tilde_r1 n : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P α : EuclideanSpace ℝ (Fin 2) → ℝ} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (hx_r : Tendsto x_r l (𝓝 y₀)) (hx_diff : (fun h ↦ x_r1 h - x_r h) =O[l] id)
    (hn_norm : ∀ᶠ h in l, ‖n h‖ ≤ 1)
    (hv : ContDiffAt ℝ 1 v y₀) (hP : ContDiffAt ℝ 2 P y₀) (hα : ContDiffAt ℝ 2 α y₀)
    (hδ0 : (fun h ↦ v_tilde_r h - v (x_r h)) =O[l] (· ^ 2))
    (hδ_diff : (fun h ↦ (v_tilde_r1 h - v (x_r1 h)) - (v_tilde_r h - v (x_r h))) =O[l] (· ^ 3))
    (hδ_sum : (fun h ↦ inner ℝ ((v_tilde_r h - v (x_r h)) + (v_tilde_r1 h - v (x_r1 h))) (n h) -
      2 * ansVelCorrection (v (x_r h)) (v ((1 / 2 : ℝ) • (x_r h + x_r1 h))) (v (x_r1 h))
        (n h)) =O[l] (· ^ 4)) :
    (fun h ↦ let x_m := (1 / 2 : ℝ) • (x_r h + x_r1 h)
      ansEdgeFlux (P (x_r h)) (P x_m) (P (x_r1 h)) (α (x_r h)) (α x_m) (α (x_r1 h))
        (v (x_r h)) (v x_m) (v (x_r1 h)) (v_tilde_r h) (v_tilde_r1 h) (n h) -
      simpsonEdgeFlux (P (x_r h)) (P x_m) (P (x_r1 h))
        (v (x_r h)) (v x_m) (v (x_r1 h)) (n h)) =O[l] (· ^ 4) := by
  let x_m : ℝ → E2 := fun h ↦ (1 / 2 : ℝ) • (x_r h + x_r1 h)
  let δ0 : ℝ → E2 := fun h ↦ v_tilde_r h - v (x_r h)
  let δ1 : ℝ → E2 := fun h ↦ v_tilde_r1 h - v (x_r1 h)
  have hx_r1 : Tendsto x_r1 l (𝓝 y₀) := by
    have hsum : (fun h ↦ x_r h + (x_r1 h - x_r h)) = x_r1 := funext fun _ ↦ add_sub_cancel _ _
    simpa [hsum] using hx_r.add (hx_diff.trans_tendsto ((continuous_id.tendsto 0).mono_left hl))
  have hx_m : Tendsto x_m l (𝓝 y₀) := by
    have hsum : (fun h ↦ x_r h + (1 / 2 : ℝ) • (x_r1 h - x_r h)) = x_m := funext fun h ↦ by
      dsimp [x_m]; module
    rw [← hsum]
    simpa using hx_r.add
      ((hx_diff.const_smul_left (1 / 2 : ℝ)).trans_tendsto ((continuous_id.tendsto 0).mono_left hl))
  have hn_O1 : n =O[l] fun _ ↦ (1 : ℝ) :=
    isBigO_iff.2 ⟨1, hn_norm.mono fun h hh ↦ by simpa using hh⟩
  have hn_coord_O1 : ∀ j : Fin 2, (fun h ↦ n h j) =O[l] fun _ ↦ (1 : ℝ) := fun j ↦
    isBigO_iff.2 ⟨1, hn_norm.mono fun h hh ↦ by
      simpa using (PiLp.norm_apply_le (n h) j).trans hh⟩
  have hα_err := weighted_mid_scalar_diff_isBigO hl hx_r hx_diff hn_norm hα hδ0 hδ_diff hδ_sum
  have hP_err := weighted_mid_scalar_diff_isBigO hl hx_r hx_diff hn_norm hP hδ0 hδ_diff hδ_sum
  have h0 : (fun h ↦ (ansEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (α (x_r h)) (α (x_m h)) (α (x_r1 h)) (v (x_r h)) (v (x_m h)) (v (x_r1 h))
        (v_tilde_r h) (v_tilde_r1 h) (n h) -
      simpsonEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h)) 0) =O[l] (· ^ 4) := by
    refine (hδ_sum.const_mul_left (-(1 / 2 : ℝ))).congr_left fun h ↦ ?_
    simp only [Pi.sub_apply, ansEdgeFlux_zero, simpsonEdgeFlux_zero, ansVelCorrection_def,
      inner_add_left, inner_sub_left, real_inner_smul_left]
    have hvr : v_tilde_r h = v (x_r h) + δ0 h := by dsimp [δ0]; abel
    have hvr1 : v_tilde_r1 h = v (x_r1 h) + δ1 h := by dsimp [δ1]; abel
    dsimp [x_m]; rw [hvr, hvr1, inner_add_left, inner_add_left]; ring
  have hmom_sc : (fun h ↦ (1 / 2 : ℝ) *
      (ansHalfPressureLeft (P (x_r h)) (P (x_m h)) (α (x_r h)) (α (x_m h))
          (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (v_tilde_r h) (n h) +
        ansHalfPressureRight (P (x_m h)) (P (x_r1 h)) (α (x_m h)) (α (x_r1 h))
          (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (v_tilde_r1 h) (n h)) -
      ((1 / 6 : ℝ) * P (x_r h) + (2 / 3 : ℝ) * P (x_m h) + (1 / 6 : ℝ) * P (x_r1 h))) =O[l]
        (· ^ 4) := by
    refine hα_err.neg_left.congr_left fun h ↦ ?_
    simp only [ansHalfPressureLeft_def, ansHalfPressureRight_def]; ring
  have h1 : (fun h ↦ (ansEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (α (x_r h)) (α (x_m h)) (α (x_r1 h)) (v (x_r h)) (v (x_m h)) (v (x_r1 h))
        (v_tilde_r h) (v_tilde_r1 h) (n h) -
      simpsonEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h)) 1) =O[l] (· ^ 4) :=
    ((hmom_sc.mul (hn_coord_O1 0)).congr_right fun _ ↦ mul_one _).congr_left fun h ↦ by
      simp only [Pi.sub_apply, ansEdgeFlux_one, simpsonEdgeFlux_one]; dsimp [x_m]; ring
  have h2 : (fun h ↦ (ansEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (α (x_r h)) (α (x_m h)) (α (x_r1 h)) (v (x_r h)) (v (x_m h)) (v (x_r1 h))
        (v_tilde_r h) (v_tilde_r1 h) (n h) -
      simpsonEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h)) 2) =O[l] (· ^ 4) :=
    ((hmom_sc.mul (hn_coord_O1 1)).congr_right fun _ ↦ mul_one _).congr_left fun h ↦ by
      simp only [Pi.sub_apply, ansEdgeFlux_two, simpsonEdgeFlux_two]; dsimp [x_m]; ring
  have h3 : (fun h ↦ (ansEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (α (x_r h)) (α (x_m h)) (α (x_r1 h)) (v (x_r h)) (v (x_m h)) (v (x_r1 h))
        (v_tilde_r h) (v_tilde_r1 h) (n h) -
      simpsonEdgeFlux (P (x_r h)) (P (x_m h)) (P (x_r1 h))
        (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h)) 3) =O[l] (· ^ 4) := by
    have hδ1 : δ1 =O[l] (· ^ 2) := by
      have heq : (fun h ↦ (δ1 h - δ0 h) + δ0 h) = δ1 := funext fun _ ↦ sub_add_cancel _ _
      rw [← heq]; exact (hδ_diff.trans (pow_three_isBigO_pow_two hl)).add hδ0
    have hδ0_O1 : δ0 =O[l] fun _ ↦ (1 : ℝ) :=
      (hδ0.trans_tendsto (by simpa using (continuous_pow 2).tendsto 0 |>.mono_left hl)).isBigO_one ℝ
    have hδ1_O1 : δ1 =O[l] fun _ ↦ (1 : ℝ) :=
      (hδ1.trans_tendsto (by simpa using (continuous_pow 2).tendsto 0 |>.mono_left hl)).isBigO_one ℝ
    have hvr_O1 : (fun h ↦ v (x_r h)) =O[l] fun _ ↦ (1 : ℝ) :=
      (hv.continuousAt.tendsto.comp hx_r).isBigO_one ℝ
    have hvr1_O1 : (fun h ↦ v (x_r1 h)) =O[l] fun _ ↦ (1 : ℝ) :=
      (hv.continuousAt.tendsto.comp hx_r1).isBigO_one ℝ
    have htv_sum : (fun h ↦ inner ℝ (v_tilde_r h + v_tilde_r1 h) (n h)) =O[l] fun _ ↦ (1 : ℝ) :=
      ((isBigO_inner_of (((hvr_O1.add hδ0_O1).add (hvr1_O1.add hδ1_O1))) hn_O1).congr_right
        fun _ ↦ mul_one _).congr_left fun h ↦ by dsimp [δ0, δ1]; congr 1; abel
    have htv_diff : (fun h ↦ inner ℝ (v_tilde_r h - v_tilde_r1 h) (n h)) =O[l] id := by
      have hv_d : (fun h ↦ v (x_r h) - v (x_r1 h)) =O[l] id :=
        contDiffAt_one_comp_sub_isBigO hl hv hx_r1 (hx_diff.neg_left.congr_left fun _ ↦ by abel)
      have hδ_d_1 : (fun h ↦ δ0 h - δ1 h) =O[l] id :=
        (hδ_diff.neg_left.trans (pow_three_isBigO_pow_two hl)).trans (isBigO_iff.2 ⟨1,
          Filter.Eventually.filter_mono hl (Filter.Eventually.mono (Metric.ball_mem_nhds 0 one_pos)
            fun h hh ↦ by
              rw [Real.dist_eq, sub_zero] at hh
              simpa only [sq, Real.norm_eq_abs, abs_mul, one_mul, id_eq] using
                mul_le_mul_of_nonneg_right hh.le (abs_nonneg h))⟩) |>.congr_left fun h ↦ by
          dsimp [δ0, δ1]; abel
      exact ((isBigO_inner_of (hv_d.add hδ_d_1) hn_O1).congr_right
        fun _ ↦ mul_one _).congr_left fun h ↦ by dsimp [δ0, δ1]; congr 1; abel
    have hα_1 : ContDiffAt ℝ 1 α y₀ := hα.of_le (by norm_num)
    have hα_diff : (fun h ↦ α (x_r h) - α (x_r1 h)) =O[l] id :=
      contDiffAt_one_comp_sub_isBigO hl hα_1 hx_r1 (hx_diff.neg_left.congr_left fun _ ↦ by abel)
    have hα_m_O1 : (fun h ↦ α (x_m h)) =O[l] fun _ ↦ (1 : ℝ) :=
      (hα_1.continuousAt.tendsto.comp hx_m).isBigO_one ℝ
    have hα_r1_O1 : (fun h ↦ α (x_r1 h)) =O[l] fun _ ↦ (1 : ℝ) :=
      (hα_1.continuousAt.tendsto.comp hx_r1).isBigO_one ℝ
    have ha_O2 : (fun h ↦ inner ℝ (δ0 h) (n h)) =O[l] (· ^ 2) :=
      (isBigO_inner_of hδ0 hn_O1).congr_right fun _ ↦ mul_one _
    have ha_sub_b : (fun h ↦ inner ℝ (δ0 h) (n h) - inner ℝ (δ1 h) (n h)) =O[l] (· ^ 3) :=
      (isBigO_inner_of hδ_diff.neg_left hn_O1).congr'
        (Eventually.of_forall fun h ↦ by dsimp [δ0, δ1]; rw [← inner_sub_left]; congr 1; abel)
        (Eventually.of_forall fun _ ↦ mul_one _)
    have hA_diff_a : (fun h ↦ (1 / 3 : ℝ) * (α (x_r h) - α (x_r1 h)) *
        inner ℝ (δ0 h) (n h)) =O[l] (· ^ 3) :=
      (((hα_diff.const_mul_left (1 / 3 : ℝ)).mul ha_O2).congr_right fun _ ↦ by
        dsimp; ring)
    have hAr1_ab : (fun h ↦ ((1 / 3 : ℝ) * α (x_r1 h) + (2 / 3 : ℝ) * α (x_m h)) *
        (inner ℝ (δ0 h) (n h) - inner ℝ (δ1 h) (n h))) =O[l] (· ^ 3) :=
      ((((hα_r1_O1.const_mul_left (1 / 3 : ℝ)).add (hα_m_O1.const_mul_left (2 / 3 : ℝ))).mul
        ha_sub_b).congr_right fun _ ↦ one_mul _)
    have hp1 : (fun h ↦ (1 / 2 : ℝ) * (
        (1 / 2 : ℝ) * (((1 / 3 : ℝ) * α (x_r h) + (2 / 3 : ℝ) * α (x_m h)) *
            inner ℝ (δ0 h) (n h) +
          ((1 / 3 : ℝ) * α (x_r1 h) + (2 / 3 : ℝ) * α (x_m h)) * inner ℝ (δ1 h) (n h)) -
        α (x_m h) * ansVelCorrection (v (x_r h)) (v (x_m h)) (v (x_r1 h)) (n h)) *
        inner ℝ (v_tilde_r h + v_tilde_r1 h) (n h)) =O[l] (· ^ 4) :=
      (((hα_err.const_mul_left (1 / 2 : ℝ)).mul htv_sum).congr_right fun _ ↦ mul_one _)
    have hp2 : (fun h ↦ (1 / 4 : ℝ) * ((1 / 3 : ℝ) * (α (x_r h) - α (x_r1 h)) *
          inner ℝ (δ0 h) (n h) +
        ((1 / 3 : ℝ) * α (x_r1 h) + (2 / 3 : ℝ) * α (x_m h)) *
          (inner ℝ (δ0 h) (n h) - inner ℝ (δ1 h) (n h))) *
        inner ℝ (v_tilde_r h - v_tilde_r1 h) (n h)) =O[l] (· ^ 4) :=
      ((((hA_diff_a.add hAr1_ab).const_mul_left (1 / 4 : ℝ)).mul htv_diff).congr_right
        fun h ↦ by dsimp; ring)
    refine ((hP_err.sub hp1).sub hp2).congr_left fun h ↦ ?_
    simp only [Pi.sub_apply, ansEdgeFlux_three, simpsonEdgeFlux_three, ansHalfPressureLeft_def,
      ansHalfPressureRight_def, ansVelCorrection_def, inner_add_left, inner_sub_left,
      real_inner_smul_left]
    have hvr : v_tilde_r h = v (x_r h) + δ0 h := by dsimp [δ0]; abel
    have hvr1 : v_tilde_r1 h = v (x_r1 h) + δ1 h := by dsimp [δ1]; abel
    dsimp [x_m]; rw [hvr, hvr1]
    simp only [inner_add_left]; ring
  rw [Asymptotics.isBigO_pi]
  intro i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

end FluxAccuracyLemma

/-! ### Section 3: Theorem 2 on Uniformly Refined Quadrilateral Meshes -/

section TheoremTwo

variable (φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
variable (P α : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2))

/-- Simpson reference edge flux on the horizontal mesh edge `(k, l) → (k + 1, l)`. -/
def meshEdgeSimpsonFluxX (k l : ℤ) (h : ℝ) : Fin 4 → ℝ :=
  simpsonEdgeFlux (P (meshNode φ p k l h)) (P (meshEdgeMidX φ p k l h))
    (P (meshNode φ p (k + 1) l h)) (v (meshNode φ p k l h))
    (v (meshEdgeMidX φ p k l h)) (v (meshNode φ p (k + 1) l h)) (meshEdgeNormalX φ p k l h)

/-- Augmented nodal solver edge flux on the horizontal mesh edge `(k, l) → (k + 1, l)`. -/
def meshEdgeAnsFluxX (k l : ℤ) (h : ℝ) : Fin 4 → ℝ :=
  ansEdgeFlux (P (meshNode φ p k l h)) (P (meshEdgeMidX φ p k l h))
    (P (meshNode φ p (k + 1) l h)) (α (meshNode φ p k l h)) (α (meshEdgeMidX φ p k l h))
    (α (meshNode φ p (k + 1) l h)) (v (meshNode φ p k l h)) (v (meshEdgeMidX φ p k l h))
    (v (meshNode φ p (k + 1) l h)) (meshStarNodalVel φ v P α p k l h)
    (meshStarNodalVel φ v P α p (k + 1) l h) (meshEdgeNormalX φ p k l h)

/-- Simpson reference edge flux on the vertical mesh edge `(k, l) → (k, l + 1)`. -/
def meshEdgeSimpsonFluxY (k l : ℤ) (h : ℝ) : Fin 4 → ℝ :=
  simpsonEdgeFlux (P (meshNode φ p k l h)) (P (meshEdgeMidY φ p k l h))
    (P (meshNode φ p k (l + 1) h)) (v (meshNode φ p k l h))
    (v (meshEdgeMidY φ p k l h)) (v (meshNode φ p k (l + 1) h)) (meshEdgeNormalY φ p k l h)

/-- Augmented nodal solver edge flux on the vertical mesh edge `(k, l) → (k, l + 1)`. -/
def meshEdgeAnsFluxY (k l : ℤ) (h : ℝ) : Fin 4 → ℝ :=
  ansEdgeFlux (P (meshNode φ p k l h)) (P (meshEdgeMidY φ p k l h))
    (P (meshNode φ p k (l + 1) h)) (α (meshNode φ p k l h)) (α (meshEdgeMidY φ p k l h))
    (α (meshNode φ p k (l + 1) h)) (v (meshNode φ p k l h)) (v (meshEdgeMidY φ p k l h))
    (v (meshNode φ p k (l + 1) h)) (meshStarNodalVel φ v P α p k l h)
    (meshStarNodalVel φ v P α p k (l + 1) h) (meshEdgeNormalY φ p k l h)

private lemma tendsto_meshNode_nhdsWithin {φ : E2 → E2} {p : E2} (hφ : ContDiffAt ℝ 3 φ p)
    (k l : ℤ) : Tendsto (meshNode φ p k l) (𝓝[≠] (0 : ℝ)) (𝓝 (φ p)) := by
  have hsub : (fun h ↦ φ p + (meshNode φ p k l h - φ p)) = meshNode φ p k l :=
    funext fun _ ↦ add_sub_cancel _ _
  rw [← hsub]
  simpa using (tendsto_const_nhds (x := φ p)).add
    (((meshNode_isBigO_sub (hφ.of_le (by norm_num)) k l).mono
      nhdsWithin_le_nhds).trans_tendsto
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds))

/-- Theorem 2 (horizontal edge): `meshEdgeAnsFluxX - meshEdgeSimpsonFluxX
= O(h^4)` along `𝓝[≠] (0 : ℝ)`. -/
theorem ansEdgeFlux_sub_simpsonEdgeFlux_X_isBigO {φ v P α p} (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hP : ContDiffAt ℝ 2 P (φ p))
    (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ meshEdgeAnsFluxX φ v P α p k l h - meshEdgeSimpsonFluxX φ v P p k l h) =O[𝓝[≠] 0]
      (· ^ 4) := by
  simp only [meshEdgeAnsFluxX, meshEdgeSimpsonFluxX, meshEdgeMidX_def]
  refine flux_accuracy_from_deltaV nhdsWithin_le_nhds (tendsto_meshNode_nhdsWithin hφ k l)
    ((mesh_edgeVecX_isBigO (hφ.of_le (by norm_num)) k l).mono nhdsWithin_le_nhds)
    (Eventually.of_forall (norm_meshEdgeNormalX_le_one φ p k l))
    (hv.of_le (by norm_num)) hP hα
    ((meshDeltaVel_isBigO P hφ hdet hv hα hα_pos k l).congr_left fun h ↦
      meshDeltaVel_def φ v P α p k l h)
    ((meshDeltaVel_diffX_isBigO P hφ hdet hv hα hα_pos k l).congr_left fun h ↦ by
      simp only [meshDeltaVel_def]) ?_
  simpa only [real_inner_comm, meshDeltaVel_def, meshEdgeMidX_def] using
    meshDeltaVel_sumX_isBigO P hφ hdet hv hα hα_pos k l

/-- Theorem 2 (vertical edge): `meshEdgeAnsFluxY - meshEdgeSimpsonFluxY
= O(h^4)` along `𝓝[≠] (0 : ℝ)`. -/
theorem ansEdgeFlux_sub_simpsonEdgeFlux_Y_isBigO {φ v P α p} (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hP : ContDiffAt ℝ 2 P (φ p))
    (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) :
    (fun h ↦ meshEdgeAnsFluxY φ v P α p k l h - meshEdgeSimpsonFluxY φ v P p k l h) =O[𝓝[≠] 0]
      (· ^ 4) := by
  simp only [meshEdgeAnsFluxY, meshEdgeSimpsonFluxY, meshEdgeMidY_def]
  refine flux_accuracy_from_deltaV nhdsWithin_le_nhds (tendsto_meshNode_nhdsWithin hφ k l)
    ((mesh_edgeVecY_isBigO (hφ.of_le (by norm_num)) k l).mono nhdsWithin_le_nhds)
    (Eventually.of_forall (norm_meshEdgeNormalY_le_one φ p k l))
    (hv.of_le (by norm_num)) hP hα
    ((meshDeltaVel_isBigO P hφ hdet hv hα hα_pos k l).congr_left fun h ↦
      meshDeltaVel_def φ v P α p k l h)
    ((meshDeltaVel_diffY_isBigO P hφ hdet hv hα hα_pos k l).congr_left fun h ↦ by
      simp only [meshDeltaVel_def]) ?_
  simpa only [real_inner_comm, meshDeltaVel_def, meshEdgeMidY_def] using
    meshDeltaVel_sumY_isBigO P hφ hdet hv hα hα_pos k l

/-- Augmented nodal velocities at the four counter-clockwise corners of `meshCell φ p k l h`. -/
def meshCellStarNodalVel (φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P α : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![meshStarNodalVel φ v P α p k l h, meshStarNodalVel φ v P α p (k + 1) l h,
    meshStarNodalVel φ v P α p (k + 1) (l + 1) h, meshStarNodalVel φ v P α p k (l + 1) h]

theorem meshCellStarNodalVel_def (φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (P α : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) (k l : ℤ) (h : ℝ) :
    meshCellStarNodalVel φ v P α p k l h =
      ![meshStarNodalVel φ v P α p k l h, meshStarNodalVel φ v P α p (k + 1) l h,
        meshStarNodalVel φ v P α p (k + 1) (l + 1) h,
        meshStarNodalVel φ v P α p k (l + 1) h] := by rfl

/-- Theorem 2 (`main.tex` lines 1465–1469): for every edge `r : Fin 4` of
`c := meshCell φ p k l h`, the augmented nodal solver flux `ansEdgeFlux` approximates
`simpsonEdgeFlux` to fourth order `O(h^4)` along `𝓝[≠] (0 : ℝ)`. -/
theorem theorem_flux_accuracy_meshCell {φ v P α p} (hφ : ContDiffAt ℝ 3 φ p)
    (hdet : (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ φ p (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ φ p (EuclideanSpace.single 1 1)) 0 ≠ 0)
    (hv : ContDiffAt ℝ 4 v (φ p)) (hP : ContDiffAt ℝ 2 P (φ p))
    (hα : ContDiffAt ℝ 2 α (φ p)) (hα_pos : 0 < α (φ p)) (k l : ℤ) (r : Fin 4) :
    (fun h ↦
      let c := meshCell φ p k l h
      let xr := c r; let xm := c.midpointPolygon ℝ r; let xr1 := c (r + 1)
      let nr := quadOutwardNormal c r
      let vStar := meshCellStarNodalVel φ v P α p k l h
      ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
        (v xr) (v xm) (v xr1) (vStar r) (vStar (r + 1)) nr -
      simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr) =O[𝓝[≠] (0 : ℝ)]
        (· ^ 4) := by
  have h01 : (0 : Fin 4) + 1 = 1 := rfl; have h12 : (1 : Fin 4) + 1 = 2 := rfl
  have h23 : (2 : Fin 4) + 1 = 3 := rfl; have h30 : (3 : Fin 4) + 1 = 0 := rfl
  fin_cases r
  · simpa only [meshCell_vertex_zero, meshCell_vertex_one, meshCell_edgeMidpoint_zero,
      meshCell_outwardNormal_zero, meshCellStarNodalVel_def, h01, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, meshEdgeAnsFluxX, meshEdgeSimpsonFluxX] using
      ansEdgeFlux_sub_simpsonEdgeFlux_X_isBigO hφ hdet hv hP hα hα_pos k l
  · simpa only [meshCell_vertex_one, meshCell_vertex_two, meshCell_edgeMidpoint_one,
      meshCell_outwardNormal_one, meshCellStarNodalVel_def, h12, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_one, Matrix.cons_val, meshEdgeAnsFluxY, meshEdgeSimpsonFluxY] using
      ansEdgeFlux_sub_simpsonEdgeFlux_Y_isBigO hφ hdet hv hP hα hα_pos (k + 1) l
  · simp only [meshCell_vertex_two, meshCell_vertex_three, meshCell_edgeMidpoint_two,
      meshCell_outwardNormal_two, meshCellStarNodalVel_def, h23, Fin.reduceFinMk, Matrix.cons_val]
    have hmid : ∀ h, meshEdgeMidX φ p k (l + 1) h =
        (1 / 2 : ℝ) • (meshNode φ p (k + 1) (l + 1) h + meshNode φ p k (l + 1) h) := fun h ↦ by
      rw [meshEdgeMidX_def, add_comm (meshNode φ p k (l + 1) h)]
    simp_rw [hmid]
    refine flux_accuracy_from_deltaV nhdsWithin_le_nhds
      (tendsto_meshNode_nhdsWithin hφ (k + 1) (l + 1)) ?_ ?_
      (hv.of_le (by norm_num)) hP hα
      ((meshDeltaVel_isBigO P hφ hdet hv hα hα_pos (k + 1) (l + 1)).congr_left fun h ↦
        meshDeltaVel_def φ v P α p (k + 1) (l + 1) h) ?_ ?_
    · exact ((mesh_edgeVecX_isBigO (hφ.of_le (by norm_num)) k (l + 1)).neg_left.mono
        nhdsWithin_le_nhds).congr_left fun h ↦ by simp only [meshEdgeVecX_def]; abel
    · exact Eventually.of_forall fun h ↦ by
        simpa only [norm_neg] using norm_meshEdgeNormalX_le_one φ p k (l + 1) h
    · exact (meshDeltaVel_diffX_isBigO P hφ hdet hv hα hα_pos k (l + 1)).neg_left.congr_left
        fun h ↦ by simp only [meshDeltaVel_def]; abel
    · refine (meshDeltaVel_sumX_isBigO P hφ hdet hv hα hα_pos k (l + 1)).neg_left.congr_left
        fun h ↦ ?_
      simp only [meshDeltaVel_def, meshEdgeMidX_def, ansVelCorrection_def, inner_neg_right,
        real_inner_comm (meshEdgeNormalX φ p k (l + 1) h), inner_add_right, inner_sub_right,
        real_inner_smul_right]
      rw [add_comm (meshNode φ p k (l + 1) h) (meshNode φ p (k + 1) (l + 1) h)]; ring
  · simp only [meshCell_vertex_three, meshCell_vertex_zero, meshCell_edgeMidpoint_three,
      meshCell_outwardNormal_three, meshCellStarNodalVel_def, h30, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero]
    have hmid : ∀ h, meshEdgeMidY φ p k l h =
        (1 / 2 : ℝ) • (meshNode φ p k (l + 1) h + meshNode φ p k l h) := fun h ↦ by
      rw [meshEdgeMidY_def, add_comm (meshNode φ p k l h)]
    simp_rw [hmid]
    refine flux_accuracy_from_deltaV nhdsWithin_le_nhds
      (tendsto_meshNode_nhdsWithin hφ k (l + 1)) ?_ ?_
      (hv.of_le (by norm_num)) hP hα
      ((meshDeltaVel_isBigO P hφ hdet hv hα hα_pos k (l + 1)).congr_left fun h ↦
        meshDeltaVel_def φ v P α p k (l + 1) h) ?_ ?_
    · exact ((mesh_edgeVecY_isBigO (hφ.of_le (by norm_num)) k l).neg_left.mono
        nhdsWithin_le_nhds).congr_left fun h ↦ by simp only [meshEdgeVecY_def]; abel
    · exact Eventually.of_forall fun h ↦ by
        simpa only [norm_neg] using norm_meshEdgeNormalY_le_one φ p k l h
    · exact (meshDeltaVel_diffY_isBigO P hφ hdet hv hα hα_pos k l).neg_left.congr_left
        fun h ↦ by simp only [meshDeltaVel_def]; abel
    · refine (meshDeltaVel_sumY_isBigO P hφ hdet hv hα hα_pos k l).neg_left.congr_left
        fun h ↦ ?_
      simp only [meshDeltaVel_def, meshEdgeMidY_def, ansVelCorrection_def, inner_neg_right,
        real_inner_comm (meshEdgeNormalY φ p k l h), inner_add_right, inner_sub_right,
        real_inner_smul_right]
      rw [add_comm (meshNode φ p k l h) (meshNode φ p k (l + 1) h)]; ring

/-- Concrete non-orthogonal curved diffeomorphism witness for Theorem 2 (`warpDiffeo` at `p = 0`,
with `v(x, y) = (x^2 + y^2, x * y)` and non-constant `P(x, y) = α(x, y) = 1 + x^2 + y^2`): every
edge `r : Fin 4` of `meshCell warpDiffeo 0 k l h` satisfies fourth-order flux accuracy `O(h^4)`.
-/
theorem warpDiffeo_flux_accuracy_witness (k l : ℤ) (r : Fin 4) :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2, x 0 * x 1]
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 0 ^ 2 + x 1 ^ 2
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 + x 0 ^ 2 + x 1 ^ 2
    (fun h ↦
      let c := meshCell warpDiffeo 0 k l h
      let xr := c r; let xm := c.midpointPolygon ℝ r; let xr1 := c (r + 1)
      let nr := quadOutwardNormal c r
      let vStar := meshCellStarNodalVel warpDiffeo v P α 0 k l h
      ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
        (v xr) (v xm) (v xr1) (vStar r) (vStar (r + 1)) nr -
      simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr) =O[𝓝[≠] (0 : ℝ)]
        (· ^ 4) := by
  intro v P α
  let d0 : E2 →L[ℝ] ℝ := (coordCLM 0) + (1 / 2 : ℝ) • (coordCLM 1)
  let d1 : E2 →L[ℝ] ℝ := (coordCLM 1) + (1 / 2 : ℝ) • d0
  have hu : HasFDerivAt (fun x : E2 ↦ x 0 + (1 / 2 : ℝ) * Real.sin (x 1)) d0 0 := by
    simpa [d0, coordCLM_apply] using (coordCLM 0).hasFDerivAt.fun_add
      (((Real.hasDerivAt_sin (coordCLM 1 0)).comp_hasFDerivAt 0
        (coordCLM 1).hasFDerivAt).const_mul (1 / 2 : ℝ))
  have hv_m : HasFDerivAt (fun x : E2 ↦
      x 1 + (1 / 2 : ℝ) * Real.sin (x 0 + (1 / 2 : ℝ) * Real.sin (x 1))) d1 0 := by
    simpa [d1, coordCLM_apply] using (coordCLM 1).hasFDerivAt.fun_add
      (((Real.hasDerivAt_sin _).comp_hasFDerivAt 0 hu).const_mul (1 / 2 : ℝ))
  have hL : HasFDerivAt warpDiffeo
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ if i = 0 then d0 else d1)) 0 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.hasFDerivAt.comp 0
      (hasFDerivAt_pi.2 fun i ↦ by
        fin_cases i
        · exact hu.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ warpDiffeo_zero y)
        · exact hv_m.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ warpDiffeo_one y))
  have hdet : (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 0 1)) 0 *
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 0 1)) 1 *
      (fderiv ℝ warpDiffeo 0 (EuclideanSpace.single 1 1)) 0 ≠ 0 := by
    rw [hL.fderiv]; simp [d0, d1]
  have hv4 : ContDiffAt ℝ 4 v (warpDiffeo 0) :=
    ((contDiff_toLp2 (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2))
      ((contDiff_coord 0).mul (contDiff_coord 1))).of_le (by simp)).contDiffAt
  have hP2 : ContDiffAt ℝ 2 P (warpDiffeo 0) :=
    (((contDiff_const.add ((contDiff_coord 0).pow 2)).add
      ((contDiff_coord 1).pow 2)).of_le (by simp)).contDiffAt
  have hα_pos : 0 < α (warpDiffeo 0) := by dsimp [α]; positivity
  exact theorem_flux_accuracy_meshCell (contDiff_warpDiffeo.of_le (by simp)).contDiffAt hdet
    hv4 hP2 hP2 hα_pos k l r

/-- Whenever `φ` is continuous at `p`, `v` is continuous at `φ p`, and `v (φ p) ≠ 0`, taking
zero acoustic impedance `α = 0` causes `meshDeltaVel =O[𝓝[≠] 0] (· ^ 2)` to fail, confirming
that positive acoustic impedance `0 < α (φ p)` in `lem_deltaV_properties` and
`theorem_flux_accuracy_meshCell` cannot be omitted. -/
theorem not_isBigO_meshDeltaVel_alpha_zero
    {φ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {P : EuclideanSpace ℝ (Fin 2) → ℝ} {p : EuclideanSpace ℝ (Fin 2)} (k l : ℤ)
    (hφ : ContinuousAt φ p) (hv : ContinuousAt v (φ p)) (hv0 : v (φ p) ≠ 0) :
    ¬ meshDeltaVel φ v P (fun _ ↦ 0) p k l =O[𝓝[≠] (0 : ℝ)] (· ^ 2) := by
  intro hO
  have hp2 : Tendsto (fun h : ℝ ↦ h ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
  have hlim_zero : Tendsto (fun h ↦ ‖meshDeltaVel φ v P (fun _ ↦ 0) p k l h‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (hO.trans_tendsto hp2).norm
  have hlin : Tendsto (fun h : ℝ ↦ p + ((k : ℝ) * h) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      ((l : ℝ) * h) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (𝓝 (0 : ℝ)) (𝓝 p) := by
    have hc : Continuous (fun h : ℝ ↦
        p + ((k : ℝ) * h) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((l : ℝ) * h) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by fun_prop
    simpa using hc.tendsto 0
  have hnode : Tendsto (fun h ↦ meshNode φ p k l h) (𝓝[≠] (0 : ℝ)) (𝓝 (φ p)) := by
    have hcomp : Tendsto (fun h ↦ φ (p +
        ((k : ℝ) * h) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((l : ℝ) * h) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) (𝓝 (0 : ℝ)) (𝓝 (φ p)) :=
      hφ.tendsto.comp hlin
    have heq : (fun h ↦ φ (p +
        ((k : ℝ) * h) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        ((l : ℝ) * h) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) = meshNode φ p k l :=
      funext fun h ↦ (meshNode_def φ p k l h).symm
    exact (heq ▸ hcomp).mono_left nhdsWithin_le_nhds
  have hlim_v : Tendsto (fun h ↦ ‖meshDeltaVel φ v P (fun _ ↦ 0) p k l h‖)
      (𝓝[≠] (0 : ℝ)) (𝓝 ‖v (φ p)‖) := by
    have hcongr : (fun h ↦ ‖meshDeltaVel φ v P (fun _ ↦ 0) p k l h‖) =
        fun h ↦ ‖v (meshNode φ p k l h)‖ := by
      ext h; simp [meshDeltaVel_def, meshStarNodalVel_alpha_zero]
    rw [hcongr]
    exact (hv.tendsto.comp hnode).norm
  exact hv0 (norm_eq_zero.mp (tendsto_nhds_unique hlim_v hlim_zero))

/-- For constant velocity `v(x) = e₀`, `P ≡ 1`, `φ = id`, and `α ≡ 0`, the Theorem 2 flux
error `ansEdgeFlux - simpsonEdgeFlux` on edge `r = 1` of `meshCell id 0 0 0 h` has norm at least
`1` for every `h > 0`, confirming `0 < α (φ p)` cannot be omitted from
`theorem_flux_accuracy_meshCell`. -/
theorem not_isBigO_theorem_flux_accuracy_alpha_zero :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ EuclideanSpace.single 0 1
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let α : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    ¬ (fun h ↦
        let c := meshCell id 0 0 0 h
        let xr := c 1; let xm := c.midpointPolygon ℝ 1; let xr1 := c 2
        let nr := quadOutwardNormal c 1
        let vStar := meshCellStarNodalVel id v P α 0 0 0 h
        ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
          (v xr) (v xm) (v xr1) (vStar 1) (vStar 2) nr -
        simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr) =O[𝓝[≠] (0 : ℝ)]
          (· ^ 4) := by
  intro v P α hO
  have hp4 : Tendsto (fun h : ℝ ↦ h ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_pow 4).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
  have hO' := hO.mono (nhdsWithin_mono (0 : ℝ) fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
  have hlim_zero : Tendsto (fun h ↦
      ‖let c := meshCell id 0 0 0 h
        let xr := c 1; let xm := c.midpointPolygon ℝ 1; let xr1 := c 2
        let nr := quadOutwardNormal c 1
        let vStar := meshCellStarNodalVel id v P α 0 0 0 h
        ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
          (v xr) (v xm) (v xr1) (vStar 1) (vStar 2) nr -
        simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hO'.trans_tendsto hp4).norm
  have hge : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      (1 : ℝ) ≤ ‖let c := meshCell id 0 0 0 h
        let xr := c 1; let xm := c.midpointPolygon ℝ 1; let xr1 := c 2
        let nr := quadOutwardNormal c 1
        let vStar := meshCellStarNodalVel id v P α 0 0 0 h
        ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
          (v xr) (v xm) (v xr1) (vStar 1) (vStar 2) nr -
        simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr‖ := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    change (0 : ℝ) < h at hh
    have hnode : ∀ a b : ℤ,
        meshNode id 0 a b h = WithLp.toLp 2 ![(a : ℝ) * h, (b : ℝ) * h] := fun a b ↦ by
      ext i; fin_cases i <;> simp [meshNode_def, EuclideanSpace.single]
    have hn1 : quadOutwardNormal (meshCell id 0 0 0 h) 1 = EuclideanSpace.single 0 1 := by
      rw [meshCell_outwardNormal_one, meshEdgeNormalY_def, meshEdgeLenY_def, meshEdgeVecY_def,
        hnode, hnode]
      have hvec : WithLp.toLp 2 ![((0 + 1 : ℤ) : ℝ) * h, ((0 + 1 : ℤ) : ℝ) * h] -
          WithLp.toLp 2 ![((0 + 1 : ℤ) : ℝ) * h, ((0 : ℤ) : ℝ) * h] =
          WithLp.toLp 2 ![0, h] := by
        ext i; fin_cases i <;> simp
      rw [hvec]
      have hnorm : ‖WithLp.toLp 2 ![(0 : ℝ), h]‖ = h := by
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), h]‖ ^ 2 = h ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), h]), hh]
      rw [hnorm, rotNeg90_def]
      ext i; fin_cases i <;> simp [EuclideanSpace.single, hh.ne']
    have hv1 : meshCellStarNodalVel id v P α 0 0 0 h 1 = 0 := by
      simp [meshCellStarNodalVel_def, α, meshStarNodalVel_alpha_zero]
    have hv2 : meshCellStarNodalVel id v P α 0 0 0 h 2 = 0 := by
      simp [meshCellStarNodalVel_def, α, meshStarNodalVel_alpha_zero]
    let err : Fin 4 → ℝ :=
      let c := meshCell id 0 0 0 h
      let xr := c 1; let xm := c.midpointPolygon ℝ 1; let xr1 := c 2
      let nr := quadOutwardNormal c 1
      let vStar := meshCellStarNodalVel id v P α 0 0 0 h
      ansEdgeFlux (P xr) (P xm) (P xr1) (α xr) (α xm) (α xr1)
        (v xr) (v xm) (v xr1) (vStar 1) (vStar 2) nr -
      simpsonEdgeFlux (P xr) (P xm) (P xr1) (v xr) (v xm) (v xr1) nr
    have hcomp0 : err 0 = 1 := by
      dsimp only [err]
      rw [Pi.sub_apply, ansEdgeFlux_zero, simpsonEdgeFlux_zero, hv1, hv2, hn1]
      have hvsum : (1 / 6 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (2 / 3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (1 / 6 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> norm_num
      simp only [v, add_zero, inner_zero_left, mul_zero, zero_sub, neg_neg]
      rw [hvsum, inner_e2]
      simp [EuclideanSpace.single]
    calc (1 : ℝ) = |err 0| := by rw [hcomp0, abs_one]
      _ ≤ ‖err‖ := (Real.norm_eq_abs (err 0)).symm.trans_le (norm_le_pi_norm err 0)
  exact absurd (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero hge) (by norm_num)

end TheoremTwo

end LagrangianMCV

end Papers.arxiv_2605_04660

end
