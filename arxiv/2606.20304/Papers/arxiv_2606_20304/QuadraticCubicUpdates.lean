module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Kimiaei, Saman Babaie-Kafaki,
   "Diagonal Hessian Approximation Based on Conjugacy Condition for Noisy Derivative-Free
   Optimization Problems in High Dimensions", arXiv:2606.20304,
   https://arxiv.org/abs/2606.20304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_20304.Defs
public import Papers.arxiv_2606_20304.OperationalCost

import Papers.arxiv_2606_20304.ConjugacyModel
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Quadratic and Cubic Penalized Conjugacy Diagonal Updates

Exact analytical updates, optimality characterizations, well-conditioning, conjugacy shrinkage,
operational `OpProg` implementations, and concrete `Fin 2` witnesses for the quadratic
`(p, z) = (1, 0)` and cubic `(p, z) = (1, 1)` penalized diagonal Hessian conjugacy models
(`arXiv:2606.20304`, Sections 1–2).

## Main declarations

* `Papers.arxiv_2606_20304.quasiNewtonDir`, `Papers.arxiv_2606_20304.quasiNewtonDir_def`,
  `quasiNewtonDir_apply`, `quasiNewtonDir_descent`: quasi-Newton search
  direction `-P⁻¹ g` and its descent property for positive definite curvature surrogates `P`.
* `psiFrob_eq_phiFrob_of_orthogonal`: when a diagonal matrix `diag(pCurr)` is
  orthogonal (`D * Dᵀ = 1`), every diagonal entry is nonzero, `invVec pCurr = pCurr`, and
  `psiFrob pCurr pNext = phiFrob pCurr pNext`.
* `Papers.arxiv_2606_20304.quadCoeffMatrix`, `Papers.arxiv_2606_20304.quadCoeffMatrix_def`,
  `Papers.arxiv_2606_20304.quadCoeffMatrix_apply`, `Papers.arxiv_2606_20304.isSymm_quadCoeffMatrix`,
  `quadCoeffMatrix_posDef`, `quadCoeffMatrix_isUnit`,
  `Papers.arxiv_2606_20304.quadCoeffMatrix_inv_eq`: rank-one quadratic optimality coefficient matrix
  `I + (mu / (1 + rho)) τ τᵀ`, symmetry, positive definiteness, invertibility, and explicit
  Sherman–Morrison inverse.
* `Papers.arxiv_2606_20304.quadUpdateVec`, `Papers.arxiv_2606_20304.quadUpdateVec_def`,
  `quadUpdateVec_apply`, `quadUpdateVec_eq_inv_mulVec`,
  `quadUpdateVec_solves_system2`, `quadUpdateVec_solves_system1`,
  `quadCoeffMatrix_mulVec_foc_iff`, `isMinOn_penaltyObj_quad_iff`,
  `isMinOn_penaltyObj_quadUpdateVec`, `quadUpdateMat`,
  `Papers.arxiv_2606_20304.quadUpdateMat_def`, `Papers.arxiv_2606_20304.quadUpdateMat_eq_diagonal`,
  `Papers.arxiv_2606_20304.isDiag_quadUpdateMat`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_quadUpdateMat`,
  `eq_quadUpdateMat_of_isDiag_isMinOn`: analytical quadratic update vector and
  diagonal matrix, optimality system equivalence, and unique global diagonal minimality.
* `inner_tau_quadUpdateVec`, `abs_inner_tau_quadUpdateVec_le`,
  `tendsto_inner_tau_quadUpdateVec_atTop`: exact conjugacy residual, shrinkage bound,
  and vanishing limit as `mu → ∞`.
* `cubicEta`, `cubicEta_def`, `cubicEta_nonneg`,
  `cubicDisc`, `cubicDisc_def`, `one_le_cubicDisc`,
  `Papers.arxiv_2606_20304.cubicGammaSol`, `Papers.arxiv_2606_20304.cubicGammaSol_def`,
  `cubicGammaSol_eq_zero_iff`, `cubicScalarResidual`,
  `cubicScalarResidual_def`, `strictMono_cubicScalarResidual`,
  `sign_cubicGammaSol_eq`, `cubicGammaSol_solves_equation`,
  `Papers.arxiv_2606_20304.eq_cubicGammaSol_of_cubicScalarResidual_eq_zero`,
  `existsUnique_cubicGammaSol`: scalar cubic-penalty conjugacy residual, strict
  monotonicity, sign preservation, and numerically stable unique root.
* `Papers.arxiv_2606_20304.cubicUpdateVec`, `Papers.arxiv_2606_20304.cubicUpdateVec_def`,
  `Papers.arxiv_2606_20304.cubicUpdateVec_apply`, `Papers.arxiv_2606_20304.cubicUpdateMat`,
  `cubicUpdateMat_def`, `cubicUpdateMat_eq_diagonal`,
  `isDiag_cubicUpdateMat`, `inner_tau_cubicUpdateVec_eq`,
  `cubicUpdateVec_solves_cubicFOC`, `isMinOn_penaltyObj_cubicUpdateVec`,
  `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_cubicUpdateMat`,
  `Papers.arxiv_2606_20304.eq_cubicUpdateMat_of_isDiag_isMinOn`: analytical cubic update vector and
  two-branch diagonal matrix, first-order optimality satisfaction, and unique global diagonal
  minimality.
* `quadUpdateCoreProg`, `quadUpdateCoreProg_run`, `cubicUpdateCoreProg`,
  `cubicUpdateCoreProg_run`: operational `OpProg` implementations of `quadUpdateVec` and
  `cubicUpdateVec` with exact operation, storage, and oracle counts.
* `finTwo_quadUpdateMat_witness`, `finTwo_cubicUpdateMat_witness`:
  concrete non-degenerate `Fin 2` witnesses verifying the closed-form updates, optimality
  equations, positivity, and unique diagonal minimality.

## Source correspondence

* `DMADFO.tex`, Section 1 (Eq. (1.1), lines 359, 374) and Section 2 (lines 519–520, 574–642):
  - `DMADFO.tex:359, 374` (`d_k = -P_k^{-1} g_k`, `d_k^T g_k < 0`) ->
    `Papers.arxiv_2606_20304.quasiNewtonDir`, `Papers.arxiv_2606_20304.quasiNewtonDir_descent`
  - `DMADFO.tex:519-520` (symmetric orthogonal matrix inverse equals itself) ->
    `Papers.arxiv_2606_20304.psiFrob_eq_phiFrob_of_orthogonal`
  - Eq. (2.12)–Eq. (2.14) (lines 574–592) ->
    `Papers.arxiv_2606_20304.quadCoeffMatrix`, `Papers.arxiv_2606_20304.quadCoeffMatrix_posDef`,
    `Papers.arxiv_2606_20304.quadCoeffMatrix_inv_eq`, `Papers.arxiv_2606_20304.quadUpdateVec`,
    `quadUpdateVec_solves_system2`, `quadUpdateVec_solves_system1`,
    `quadCoeffMatrix_mulVec_foc_iff`, `quadUpdateMat`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_quadUpdateMat`,
    `Papers.arxiv_2606_20304.eq_quadUpdateMat_of_isDiag_isMinOn`
  - `DMADFO.tex:545` (conjugacy shrinkage as `μ → ∞` in the quadratic model) ->
    `inner_tau_quadUpdateVec`, `abs_inner_tau_quadUpdateVec_le`,
    `Papers.arxiv_2606_20304.tendsto_inner_tau_quadUpdateVec_atTop`
  - Eq. (2.15)–Eq. (2.21) (lines 595–639) ->
    `cubicEta`, `cubicDisc`, `cubicGammaSol`,
    `cubicScalarResidual`, `strictMono_cubicScalarResidual`,
    `sign_cubicGammaSol_eq`, `cubicGammaSol_solves_equation`,
    `Papers.arxiv_2606_20304.existsUnique_cubicGammaSol`, `Papers.arxiv_2606_20304.cubicUpdateVec`,
    `Papers.arxiv_2606_20304.cubicUpdateMat`, `Papers.arxiv_2606_20304.inner_tau_cubicUpdateVec_eq`,
    `Papers.arxiv_2606_20304.cubicUpdateVec_solves_cubicFOC`,
    `Papers.arxiv_2606_20304.isMinOn_matrixPenaltyObj_diag_cubicUpdateMat`,
    `Papers.arxiv_2606_20304.eq_cubicUpdateMat_of_isDiag_isMinOn`
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_20304

private lemma inner_eq_dotProduct {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_self_eq_norm_sq {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
  rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq]

private lemma ofLp_ne_zero_of_ne_zero {ι : Type*} {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    x.ofLp ≠ 0 := by
  intro h
  exact hx (WithLp.ofLp_injective 2 h)

/-! ### Quasi-Newton descent and symmetric-orthogonal conditioning -/

section QuasiNewtonAndOrthogonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quasi-Newton search direction `d = -P⁻¹ g` on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def quasiNewtonDir (P : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (-(P⁻¹ *ᵥ g.ofLp))

/-- Definitional unfolding of `quasiNewtonDir`. -/
theorem quasiNewtonDir_def (P : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quasiNewtonDir P g = WithLp.toLp 2 (-(P⁻¹ *ᵥ g.ofLp)) :=
  rfl

/-- Evaluates the `i`-th coordinate of `quasiNewtonDir P g`. -/
@[simp, grind =]
theorem quasiNewtonDir_apply (P : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (i : ι) :
    quasiNewtonDir P g i = -((P⁻¹ *ᵥ g.ofLp) i) :=
  rfl

/-- When `P` is positive definite and `g ≠ 0`, the quasi-Newton direction `quasiNewtonDir P g` is
a strict descent direction: `⟪quasiNewtonDir P g, g⟫_ℝ < 0`. -/
theorem quasiNewtonDir_descent {P : Matrix ι ι ℝ} (hP : P.PosDef) {g : EuclideanSpace ℝ ι}
    (hg : g ≠ 0) :
    ⟪quasiNewtonDir P g, g⟫_ℝ < 0 := by
  rw [inner_eq_dotProduct, quasiNewtonDir_def, WithLp.ofLp_toLp, dotProduct_comm,
    dotProduct_neg]
  have hpos : 0 < star g.ofLp ⬝ᵥ (P⁻¹ *ᵥ g.ofLp) :=
    hP.inv.dotProduct_mulVec_pos (ofLp_ne_zero_of_ne_zero hg)
  rw [star_trivial] at hpos
  linarith

/-- If a diagonal matrix `D = diag(pCurr)` is orthogonal (`D * Dᵀ = 1`), then every entry of
`pCurr` is nonzero, `invVec pCurr = pCurr`, and the conditioning measure `psiFrob pCurr pNext`
coincides with the least-change measure `phiFrob pCurr pNext`. -/
theorem psiFrob_eq_phiFrob_of_orthogonal {pCurr : EuclideanSpace ℝ ι}
    (hOrth : Matrix.diagonal (fun i ↦ pCurr i) * (Matrix.diagonal (fun i ↦ pCurr i))ᵀ = 1)
    (pNext : EuclideanSpace ℝ ι) :
    (∀ i, pCurr i ≠ 0) ∧ invVec pCurr = pCurr ∧ psiFrob pCurr pNext = phiFrob pCurr pNext := by
  have hdiagMul : Matrix.diagonal (fun i ↦ pCurr i * pCurr i) = 1 := by
    simpa [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] using hOrth
  have hsq : ∀ i, pCurr i * pCurr i = 1 := by
    intro i
    have hi := congr_arg (fun M : Matrix ι ι ℝ ↦ M i i) hdiagMul
    simpa using hi
  have hp : ∀ i, pCurr i ≠ 0 := by
    intro i hi0
    have hi := hsq i
    rw [hi0, zero_mul] at hi
    exact zero_ne_one hi
  have hinv : invVec pCurr = pCurr := by
    ext i
    rw [invVec_apply]
    exact inv_eq_of_mul_eq_one_right (hsq i)
  have hpsi : psiFrob pCurr pNext = phiFrob pCurr pNext := by
    rw [psiFrob_eq_phiFrob_invVec hp, hinv]
  exact ⟨hp, hinv, hpsi⟩

end QuasiNewtonAndOrthogonal

/-! ### Section 2.1: Quadratic conjugacy form `(p, z) = (1, 0)` -/

section QuadMatrix

variable {ι : Type*} [DecidableEq ι]

/-- Quadratic-model first-order optimality coefficient matrix
`I + (mu / (1 + rho)) * (τ ⊗ τ)` for `tau : EuclideanSpace ℝ ι`. -/
@[expose]
noncomputable def quadCoeffMatrix (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  1 + (mu / (1 + rho)) • Matrix.vecMulVec tau.ofLp tau.ofLp

/-- Definitional unfolding of `quadCoeffMatrix`. -/
theorem quadCoeffMatrix_def (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) :
    quadCoeffMatrix rho mu tau =
      1 + (mu / (1 + rho)) • Matrix.vecMulVec tau.ofLp tau.ofLp :=
  rfl

/-- Evaluates the `(i, j)`-entry of `quadCoeffMatrix rho mu tau`. -/
@[simp, grind =]
theorem quadCoeffMatrix_apply (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) (i j : ι) :
    quadCoeffMatrix rho mu tau i j =
      (if i = j then (1 : ℝ) else 0) + (mu / (1 + rho)) * (tau i * tau j) := by
  simp [quadCoeffMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Symmetry of `quadCoeffMatrix rho mu tau` for all `rho`, `mu`, and `tau`. -/
theorem isSymm_quadCoeffMatrix (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) :
    (quadCoeffMatrix rho mu tau).IsSymm := by
  ext i j
  simp [eq_comm, mul_comm]

/-- When `0 ≤ rho` and `0 ≤ mu`, `quadCoeffMatrix rho mu tau` is positive definite for any index
type `ι` with `DecidableEq ι`. -/
theorem quadCoeffMatrix_posDef {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau : EuclideanSpace ℝ ι) :
    (quadCoeffMatrix rho mu tau).PosDef := by
  rw [quadCoeffMatrix_def]
  have hcoeff : 0 ≤ mu / (1 + rho) := div_nonneg hmu (by linarith)
  have hpsd : (Matrix.vecMulVec tau.ofLp tau.ofLp).PosSemidef := by
    simpa [star_trivial] using Matrix.posSemidef_vecMulVec_self_star tau.ofLp
  exact Matrix.PosDef.one.add_posSemidef (hpsd.smul hcoeff)

end QuadMatrix

section QuadUpdate

variable {ι : Type*}

private lemma one_add_rho_pos_of_nonneg {rho : ℝ} (hrho : 0 ≤ rho) : 0 < 1 + rho := by
  linarith

private lemma quadDenom_pos [Fintype ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau : EuclideanSpace ℝ ι) :
    0 < mu * ‖tau‖ ^ 2 + rho + 1 := by
  have h1 : 0 ≤ mu * ‖tau‖ ^ 2 := mul_nonneg hmu (sq_nonneg _)
  linarith

/-- When `0 ≤ rho` and `0 ≤ mu`, `quadCoeffMatrix rho mu tau` is invertible (`IsUnit`). -/
theorem quadCoeffMatrix_isUnit [Fintype ι] [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 ≤ mu) (tau : EuclideanSpace ℝ ι) :
    IsUnit (quadCoeffMatrix rho mu tau) :=
  (quadCoeffMatrix_posDef hrho hmu tau).isUnit

/-- Sherman–Morrison inverse formula for `quadCoeffMatrix rho mu tau` when `0 ≤ rho` and
`0 ≤ mu`. -/
theorem quadCoeffMatrix_inv_eq [Fintype ι] [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 ≤ mu) (tau : EuclideanSpace ℝ ι) :
    (quadCoeffMatrix rho mu tau)⁻¹ =
      1 - (mu / (mu * ‖tau‖ ^ 2 + rho + 1)) • Matrix.vecMulVec tau.ofLp tau.ofLp := by
  let c : ℝ := mu / (1 + rho)
  let u : ι → ℝ := c • tau.ofLp
  have hsplit : quadCoeffMatrix rho mu tau = 1 + Matrix.vecMulVec u tau.ofLp := by
    rw [quadCoeffMatrix_def, Matrix.smul_vecMulVec]
  have hdot : 1 + tau.ofLp ⬝ᵥ u = (mu * ‖tau‖ ^ 2 + rho + 1) / (1 + rho) := by
    change 1 + tau.ofLp ⬝ᵥ (c • tau.ofLp) = _
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_norm_sq]
    have hrho1 : 1 + rho ≠ 0 := (one_add_rho_pos_of_nonneg hrho).ne'
    dsimp only [c]
    field_simp
    ring
  have hden_pos : 0 < mu * ‖tau‖ ^ 2 + rho + 1 := quadDenom_pos hrho hmu tau
  have hrho_pos : 0 < 1 + rho := one_add_rho_pos_of_nonneg hrho
  have hd_unit : IsUnit (1 + tau.ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ)⁻¹ *ᵥ u)) := by
    rw [inv_one, Matrix.one_mulVec, hdot]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero hden_pos.ne' hrho_pos.ne')
  have hsm := Matrix.inv_add_vecMulVec (1 : Matrix ι ι ℝ) isUnit_one u tau.ofLp hd_unit
  rw [inv_one, Matrix.one_mulVec, Matrix.vecMul_one, hdot, Ring.inverse_eq_inv'] at hsm
  rw [hsplit, hsm]
  have hvec : Matrix.vecMulVec u tau.ofLp = c • Matrix.vecMulVec tau.ofLp tau.ofLp :=
    Matrix.smul_vecMulVec c tau.ofLp tau.ofLp
  rw [hvec, smul_smul]
  have hcoeff : ((mu * ‖tau‖ ^ 2 + rho + 1) / (1 + rho))⁻¹ * c =
      mu / (mu * ‖tau‖ ^ 2 + rho + 1) := by
    have hrho1 : 1 + rho ≠ 0 := hrho_pos.ne'
    have hden : mu * ‖tau‖ ^ 2 + rho + 1 ≠ 0 := hden_pos.ne'
    dsimp only [c]
    field_simp
  rw [hcoeff]

/-- Analytical quadratic conjugacy update vector `p_{k+1}^{(2)}` for `(p, z) = (1, 0)`. -/
@[expose]
noncomputable def quadUpdateVec [Fintype ι] (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  bVec rho pCurr - ((mu * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1)) • tau

/-- Definitional unfolding of `quadUpdateVec`. -/
theorem quadUpdateVec_def [Fintype ι] (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    quadUpdateVec rho mu pCurr tau =
      bVec rho pCurr - ((mu * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1)) • tau :=
  rfl

/-- Evaluates the `i`-th coordinate of `quadUpdateVec rho mu pCurr tau`. -/
@[simp, grind =]
theorem quadUpdateVec_apply [Fintype ι] (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) (i : ι) :
    quadUpdateVec rho mu pCurr tau i =
      bVec rho pCurr i - ((mu * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1)) * tau i :=
  rfl

/-- Sherman–Morrison matrix-inverse representation of `quadUpdateVec` for `0 ≤ rho` and `0 ≤ mu`. -/
theorem quadUpdateVec_eq_inv_mulVec [Fintype ι] [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 ≤ mu) (pCurr tau : EuclideanSpace ℝ ι) :
    (quadUpdateVec rho mu pCurr tau).ofLp =
      (quadCoeffMatrix rho mu tau)⁻¹ *ᵥ (bVec rho pCurr).ofLp := by
  rw [quadCoeffMatrix_inv_eq hrho hmu, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  ext i
  have hinner : tau.ofLp ⬝ᵥ (bVec rho pCurr).ofLp = ⟪tau, bVec rho pCurr⟫_ℝ :=
    (inner_eq_dotProduct tau (bVec rho pCurr)).symm
  simp only [quadUpdateVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
    hinner]
  ring

/-- `quadUpdateVec rho mu pCurr tau` solves the quadratic-model matrix system
`quadCoeffMatrix rho mu tau *ᵥ pNext = bVec rho pCurr` when `0 ≤ rho` and `0 ≤ mu`. -/
theorem quadUpdateVec_solves_system2 [Fintype ι] [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 ≤ mu) (pCurr tau : EuclideanSpace ℝ ι) :
    quadCoeffMatrix rho mu tau *ᵥ (quadUpdateVec rho mu pCurr tau).ofLp =
      (bVec rho pCurr).ofLp := by
  rw [quadUpdateVec_eq_inv_mulVec hrho hmu, Matrix.mulVec_mulVec]
  have hdet : IsUnit (quadCoeffMatrix rho mu tau).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (quadCoeffMatrix_isUnit hrho hmu tau)
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- `quadUpdateVec rho mu pCurr tau` satisfies the componentwise quadratic first-order optimality
system for every coordinate `j : ι` when `0 ≤ rho` and `0 ≤ mu`. -/
theorem quadUpdateVec_solves_system1 [Fintype ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (pCurr tau : EuclideanSpace ℝ ι) (j : ι) :
    quadUpdateVec rho mu pCurr tau j +
        (mu / (1 + rho)) * tau j * ∑ i, tau i * quadUpdateVec rho mu pCurr tau i =
      (pCurr j + rho / pCurr j) / (1 + rho) := by
  classical
  have hsys := congr_fun (quadUpdateVec_solves_system2 hrho hmu pCurr tau) j
  rw [Matrix.mulVec, dotProduct] at hsys
  have hsum :
      ∑ i, quadCoeffMatrix rho mu tau j i * (quadUpdateVec rho mu pCurr tau).ofLp i =
        quadUpdateVec rho mu pCurr tau j +
          (mu / (1 + rho)) * tau j * ∑ i, tau i * quadUpdateVec rho mu pCurr tau i := by
    calc
      ∑ i, quadCoeffMatrix rho mu tau j i * (quadUpdateVec rho mu pCurr tau).ofLp i
          = ∑ i, ((if j = i then (1 : ℝ) else 0) * quadUpdateVec rho mu pCurr tau i +
              (mu / (1 + rho)) * tau j * (tau i * quadUpdateVec rho mu pCurr tau i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [quadCoeffMatrix_apply]
            ring
      _ = (∑ i, (if j = i then (1 : ℝ) else 0) * quadUpdateVec rho mu pCurr tau i) +
            ∑ i, (mu / (1 + rho)) * tau j * (tau i * quadUpdateVec rho mu pCurr tau i) :=
          Finset.sum_add_distrib
      _ = quadUpdateVec rho mu pCurr tau j +
            (mu / (1 + rho)) * tau j * ∑ i, tau i * quadUpdateVec rho mu pCurr tau i := by
          simp [Finset.mul_sum]
  rw [hsum] at hsys
  change _ = bVec rho pCurr j at hsys
  rwa [bVec_apply] at hsys

/-- Equivalence between the matrix system
`quadCoeffMatrix rho mu tau *ᵥ pNext.ofLp = (bVec rho pCurr).ofLp` and the quadratic first-order
optimality equation `pNext + ((mu / (1 + rho)) * ⟪tau, pNext⟫_ℝ) • tau = bVec rho pCurr`. -/
theorem quadCoeffMatrix_mulVec_foc_iff [Fintype ι] [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau pNext : EuclideanSpace ℝ ι) :
    quadCoeffMatrix rho mu tau *ᵥ pNext.ofLp = (bVec rho pCurr).ofLp ↔
      pNext + ((mu / (1 + rho)) * ⟪tau, pNext⟫_ℝ) • tau = bVec rho pCurr := by
  have hmul :
      quadCoeffMatrix rho mu tau *ᵥ pNext.ofLp =
        (pNext + ((mu / (1 + rho)) * ⟪tau, pNext⟫_ℝ) • tau).ofLp := by
    rw [quadCoeffMatrix_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    ext i
    have hinner : tau.ofLp ⬝ᵥ pNext.ofLp = ⟪tau, pNext⟫_ℝ := (inner_eq_dotProduct tau pNext).symm
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, hinner]
    ring
  rw [hmul]
  exact (WithLp.ofLp_injective 2).eq_iff

/-- For `0 ≤ rho` and `0 < mu`, global minimization of the quadratic penalty model
`penaltyObj ⟨rho, mu, 1, 0⟩ pCurr tau` is equivalent to the linear system
`quadCoeffMatrix rho mu tau *ᵥ pNext.ofLp = (bVec rho pCurr).ofLp`. -/
theorem isMinOn_penaltyObj_quad_iff [Fintype ι] [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 < mu) (pCurr tau pNext : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj ⟨rho, mu, 1, 0⟩ pCurr tau) Set.univ pNext ↔
      quadCoeffMatrix rho mu tau *ᵥ pNext.ofLp = (bVec rho pCurr).ofLp := by
  rw [isMinOn_penaltyObj_iff_foc (PenaltyParams.isAdmissible_quad hrho hmu),
    PenaltyParams.order_def]
  simp only [Nat.add_zero, Nat.sub_self, pow_zero, mul_one]
  exact (quadCoeffMatrix_mulVec_foc_iff rho mu pCurr tau pNext).symm

/-- For `0 ≤ rho` and `0 < mu`, `quadUpdateVec rho mu pCurr tau` globally minimizes
`penaltyObj ⟨rho, mu, 1, 0⟩ pCurr tau`. -/
theorem isMinOn_penaltyObj_quadUpdateVec [Fintype ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj ⟨rho, mu, 1, 0⟩ pCurr tau) Set.univ (quadUpdateVec rho mu pCurr tau) := by
  classical
  exact (isMinOn_penaltyObj_quad_iff hrho hmu pCurr tau _).mpr
    (quadUpdateVec_solves_system2 hrho hmu.le pCurr tau)

/-- Analytical quadratic conjugacy diagonal matrix update `P_{k+1}^{(2)}` for `(p, z) = (1, 0)`. -/
@[expose] noncomputable def quadUpdateMat [Fintype ι] [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  bDiag rho pCurr - ((mu * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1)) • tDiag tau

/-- Definitional unfolding of `quadUpdateMat`. -/
theorem quadUpdateMat_def [Fintype ι] [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) :
    quadUpdateMat rho mu pCurr tau =
      bDiag rho pCurr -
        ((mu * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1)) • tDiag tau :=
  rfl

/-- `quadUpdateMat rho mu pCurr tau` is the diagonal matrix with entries
`quadUpdateVec rho mu pCurr tau`. -/
theorem quadUpdateMat_eq_diagonal [Fintype ι] [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) :
    quadUpdateMat rho mu pCurr tau =
      Matrix.diagonal (fun i ↦ quadUpdateVec rho mu pCurr tau i) := by
  rw [quadUpdateMat_def, bDiag_def, tDiag_def]
  ext i j
  by_cases hij : i = j <;> simp [hij, quadUpdateVec_apply]

/-- `quadUpdateMat rho mu pCurr tau` is always a diagonal matrix. -/
theorem isDiag_quadUpdateMat [Fintype ι] [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) :
    (quadUpdateMat rho mu pCurr tau).IsDiag := by
  rw [quadUpdateMat_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- When `0 ≤ rho`, `0 < mu`, and every entry of `pCurr` is nonzero, `quadUpdateMat` globally
minimizes `matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr` over all diagonal matrices. -/
theorem isMinOn_matrixPenaltyObj_diag_quadUpdateMat [Fintype ι] [DecidableEq ι] {rho mu : ℝ}
    (hrho : 0 ≤ rho) (hmu : 0 < mu) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
      (quadUpdateMat rho mu pCurr (hadamardProd dPrev dCurr)) := by
  rw [quadUpdateMat_eq_diagonal]
  exact (isMinOn_matrixPenaltyObj_diag_iff ⟨rho, mu, 1, 0⟩ hp dPrev dCurr _).mpr
    (isMinOn_penaltyObj_quadUpdateVec hrho hmu pCurr (hadamardProd dPrev dCurr))

/-- Any diagonal minimizer of `matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr` over diagonal
matrices equals `quadUpdateMat rho mu pCurr (hadamardProd dPrev dCurr)`. -/
theorem eq_quadUpdateMat_of_isDiag_isMinOn [Fintype ι] [DecidableEq ι] {rho mu : ℝ}
    (hrho : 0 ≤ rho) (hmu : 0 < mu) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) {Q : Matrix ι ι ℝ} (hQ_diag : Q.IsDiag)
    (hQ_min : IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr)
      {R : Matrix ι ι ℝ | R.IsDiag} Q) :
    Q = quadUpdateMat rho mu pCurr (hadamardProd dPrev dCurr) := by
  obtain ⟨P0, _, hP0_uniq⟩ :=
    existsUnique_isDiag_isMinOn_matrixPenaltyObj (PenaltyParams.isAdmissible_quad hrho hmu) hp
      dPrev dCurr
  have hQ_eq : Q = P0 := hP0_uniq Q ⟨hQ_diag, hQ_min⟩
  have hU_eq : quadUpdateMat rho mu pCurr (hadamardProd dPrev dCurr) = P0 :=
    hP0_uniq _ ⟨isDiag_quadUpdateMat rho mu pCurr (hadamardProd dPrev dCurr),
      isMinOn_matrixPenaltyObj_diag_quadUpdateMat hrho hmu hp dPrev dCurr⟩
  exact hQ_eq.trans hU_eq.symm

/-- Exact conjugacy residual `⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ` for `0 ≤ rho` and
`0 ≤ mu`. -/
theorem inner_tau_quadUpdateVec [Fintype ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    ⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ =
      ((rho + 1) * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1) := by
  have hden : mu * ‖tau‖ ^ 2 + rho + 1 ≠ 0 := (quadDenom_pos hrho hmu tau).ne'
  rw [quadUpdateVec_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Conjugacy shrinkage bound for `0 ≤ rho` and `0 ≤ mu`:
`|⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ| ≤ |⟪tau, bVec rho pCurr⟫_ℝ|`. -/
theorem abs_inner_tau_quadUpdateVec_le [Fintype ι] {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    |⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ| ≤ |⟪tau, bVec rho pCurr⟫_ℝ| := by
  rw [inner_tau_quadUpdateVec hrho hmu]
  have hden_pos : 0 < mu * ‖tau‖ ^ 2 + rho + 1 := quadDenom_pos hrho hmu tau
  have hnum_pos : 0 < rho + 1 := by linarith
  have hnum_le : rho + 1 ≤ mu * ‖tau‖ ^ 2 + rho + 1 := by
    have hnonneg : 0 ≤ mu * ‖tau‖ ^ 2 := mul_nonneg hmu (sq_nonneg _)
    linarith
  rw [abs_div, abs_mul, abs_of_pos hnum_pos, abs_of_pos hden_pos]
  calc
    (rho + 1) * |⟪tau, bVec rho pCurr⟫_ℝ| / (mu * ‖tau‖ ^ 2 + rho + 1)
        = ((rho + 1) / (mu * ‖tau‖ ^ 2 + rho + 1)) * |⟪tau, bVec rho pCurr⟫_ℝ| := by ring
    _ ≤ 1 * |⟪tau, bVec rho pCurr⟫_ℝ| := by
        gcongr
        exact (div_le_one hden_pos).mpr hnum_le
    _ = |⟪tau, bVec rho pCurr⟫_ℝ| := one_mul _

/-- As `mu → ∞`, the conjugacy residual `⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ` converges to
`0` whenever `tau ≠ 0` and `0 ≤ rho`. -/
theorem tendsto_inner_tau_quadUpdateVec_atTop [Fintype ι] {rho : ℝ} (hrho : 0 ≤ rho)
    (pCurr : EuclideanSpace ℝ ι) {tau : EuclideanSpace ℝ ι} (htau : tau ≠ 0) :
    Filter.Tendsto (fun mu ↦ ⟪tau, quadUpdateVec rho mu pCurr tau⟫_ℝ)
      Filter.atTop (nhds 0) := by
  have hnorm_pos : 0 < ‖tau‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr htau)
  have hden_atTop :
      Filter.Tendsto (fun mu : ℝ ↦ mu * ‖tau‖ ^ 2 + rho + 1) Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun mu : ℝ ↦ mu * ‖tau‖ ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hnorm_pos
    simpa [add_assoc] using hmul.atTop_add tendsto_const_nhds
  have hlim :
      Filter.Tendsto
        (fun mu : ℝ ↦ ((rho + 1) * ⟪tau, bVec rho pCurr⟫_ℝ) / (mu * ‖tau‖ ^ 2 + rho + 1))
        Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hden_atTop
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with mu hmu
  exact (inner_tau_quadUpdateVec hrho hmu pCurr tau).symm

end QuadUpdate

/-! ### Section 2.2: Cubic conjugacy form `(p, z) = (1, 1)` -/

section CubicScalar

/-- Scalar cubic-model residual function `η |γ| γ + γ - s`. -/
@[expose] noncomputable def cubicScalarResidual (eta s gamma : ℝ) : ℝ :=
  eta * |gamma| * gamma + gamma - s

/-- Definitional unfolding of `cubicScalarResidual`. -/
theorem cubicScalarResidual_def (eta s gamma : ℝ) :
    cubicScalarResidual eta s gamma = eta * |gamma| * gamma + gamma - s :=
  rfl

/-- For `0 ≤ eta`, the map `gamma ↦ cubicScalarResidual eta s gamma` is strictly increasing on
`ℝ`. -/
theorem strictMono_cubicScalarResidual {eta : ℝ} (heta : 0 ≤ eta) (s : ℝ) :
    StrictMono (cubicScalarResidual eta s) := by
  have hmono : Monotone fun gamma : ℝ ↦ eta * (|gamma| ^ (3 - 2) * gamma) :=
    (strictMono_abs_pow_deriv 3 (by decide)).monotone.const_mul heta
  have hlin : StrictMono fun gamma : ℝ ↦ gamma - s := fun _ _ hab ↦ sub_lt_sub_right hab s
  have heq : cubicScalarResidual eta s =
      (fun gamma : ℝ ↦ eta * (|gamma| ^ (3 - 2) * gamma)) + fun gamma : ℝ ↦ gamma - s := by
    ext gamma
    rw [cubicScalarResidual_def, Pi.add_apply]
    norm_num
    ring
  rw [heq]
  exact hmono.add_strictMono hlin

end CubicScalar

section CubicModel

variable {ι : Type*} [Fintype ι]

/-- Scalar cubic parameter `η_k = (mu / (1 + rho)) * ‖tau‖ ^ 2`. -/
@[expose] noncomputable def cubicEta (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) : ℝ :=
  (mu / (1 + rho)) * ‖tau‖ ^ 2

/-- Definitional unfolding of `cubicEta`. -/
theorem cubicEta_def (rho mu : ℝ) (tau : EuclideanSpace ℝ ι) :
    cubicEta rho mu tau = (mu / (1 + rho)) * ‖tau‖ ^ 2 :=
  rfl

/-- Nonnegativity of `cubicEta` when `0 ≤ rho` and `0 ≤ mu`. -/
theorem cubicEta_nonneg {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau : EuclideanSpace ℝ ι) :
    0 ≤ cubicEta rho mu tau := by
  rw [cubicEta_def]
  exact mul_nonneg (div_nonneg hmu (by linarith)) (sq_nonneg _)

/-- Cubic-model discriminant `Δ_k = 1 + 4 * cubicEta rho mu tau * |⟪tau, b⟫_ℝ|`. -/
@[expose] noncomputable def cubicDisc (rho mu : ℝ) (tau b : EuclideanSpace ℝ ι) : ℝ :=
  1 + 4 * cubicEta rho mu tau * |⟪tau, b⟫_ℝ|

/-- Definitional unfolding of `cubicDisc`. -/
theorem cubicDisc_def (rho mu : ℝ) (tau b : EuclideanSpace ℝ ι) :
    cubicDisc rho mu tau b = 1 + 4 * cubicEta rho mu tau * |⟪tau, b⟫_ℝ| :=
  rfl

/-- Lower bound `1 ≤ cubicDisc rho mu tau b` when `0 ≤ rho` and `0 ≤ mu`. -/
theorem one_le_cubicDisc {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    1 ≤ cubicDisc rho mu tau b := by
  rw [cubicDisc_def]
  have heta : 0 ≤ cubicEta rho mu tau := cubicEta_nonneg hrho hmu tau
  have hnonneg : 0 ≤ 4 * cubicEta rho mu tau * |⟪tau, b⟫_ℝ| :=
    mul_nonneg (mul_nonneg (by norm_num) heta) (abs_nonneg _)
  linarith

private lemma one_add_sqrt_cubicDisc_pos {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    0 < 1 + Real.sqrt (cubicDisc rho mu tau b) := by
  have h1 : 1 ≤ Real.sqrt (cubicDisc rho mu tau b) :=
    Real.one_le_sqrt.mpr (one_le_cubicDisc hrho hmu tau b)
  linarith

/-- Numerically stable closed-form root
`γ_k^{sol} = Real.sign ⟪tau, b⟫_ℝ * (2 * |⟪tau, b⟫_ℝ| / (1 + √Δ_k))`
of the cubic-penalty scalar conjugacy equation. -/
@[expose] noncomputable def cubicGammaSol (rho mu : ℝ) (tau b : EuclideanSpace ℝ ι) : ℝ :=
  Real.sign ⟪tau, b⟫_ℝ * (2 * |⟪tau, b⟫_ℝ| / (1 + Real.sqrt (cubicDisc rho mu tau b)))

/-- Definitional unfolding of `cubicGammaSol`. -/
theorem cubicGammaSol_def (rho mu : ℝ) (tau b : EuclideanSpace ℝ ι) :
    cubicGammaSol rho mu tau b =
      Real.sign ⟪tau, b⟫_ℝ * (2 * |⟪tau, b⟫_ℝ| / (1 + Real.sqrt (cubicDisc rho mu tau b))) :=
  rfl

/-- Characterization `cubicGammaSol rho mu tau b = 0 ↔ ⟪tau, b⟫_ℝ = 0` for `0 ≤ rho` and
`0 ≤ mu`. -/
theorem cubicGammaSol_eq_zero_iff {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    cubicGammaSol rho mu tau b = 0 ↔ ⟪tau, b⟫_ℝ = 0 := by
  rw [cubicGammaSol_def]
  have hden : 1 + Real.sqrt (cubicDisc rho mu tau b) ≠ 0 :=
    (one_add_sqrt_cubicDisc_pos hrho hmu tau b).ne'
  simp [mul_eq_zero, div_eq_zero_iff, hden]

/-- Sign preservation `Real.sign (cubicGammaSol rho mu tau b) = Real.sign ⟪tau, b⟫_ℝ` for `0 ≤ rho`
and `0 ≤ mu`. -/
theorem sign_cubicGammaSol_eq {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    Real.sign (cubicGammaSol rho mu tau b) = Real.sign ⟪tau, b⟫_ℝ := by
  have hden_pos : 0 < 1 + Real.sqrt (cubicDisc rho mu tau b) :=
    one_add_sqrt_cubicDisc_pos hrho hmu tau b
  rcases lt_trichotomy ⟪tau, b⟫_ℝ 0 with hs | hs | hs
  · have hq_pos : 0 < 2 * |⟪tau, b⟫_ℝ| / (1 + Real.sqrt (cubicDisc rho mu tau b)) :=
      div_pos (mul_pos (by norm_num) (abs_pos.mpr hs.ne)) hden_pos
    have hgamma_neg : cubicGammaSol rho mu tau b < 0 := by
      rw [cubicGammaSol_def, Real.sign_of_neg hs, neg_one_mul]
      linarith
    rw [Real.sign_of_neg hgamma_neg, Real.sign_of_neg hs]
  · have hgamma0 : cubicGammaSol rho mu tau b = 0 :=
      (cubicGammaSol_eq_zero_iff hrho hmu tau b).mpr hs
    rw [hgamma0, hs, Real.sign_zero]
  · have hq_pos : 0 < 2 * |⟪tau, b⟫_ℝ| / (1 + Real.sqrt (cubicDisc rho mu tau b)) :=
      div_pos (mul_pos (by norm_num) (abs_pos.mpr hs.ne')) hden_pos
    have hgamma_pos : 0 < cubicGammaSol rho mu tau b := by
      rw [cubicGammaSol_def, Real.sign_of_pos hs, one_mul]
      exact hq_pos
    rw [Real.sign_of_pos hgamma_pos, Real.sign_of_pos hs]

/-- For `0 ≤ rho` and `0 ≤ mu`, `cubicGammaSol rho mu tau b` solves the cubic-model scalar
equation `cubicEta rho mu tau * |γ| * γ + γ - ⟪tau, b⟫_ℝ = 0`. -/
theorem cubicGammaSol_solves_equation {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    cubicScalarResidual (cubicEta rho mu tau) ⟪tau, b⟫_ℝ (cubicGammaSol rho mu tau b) = 0 := by
  let s : ℝ := ⟪tau, b⟫_ℝ
  let eta : ℝ := cubicEta rho mu tau
  let d : ℝ := Real.sqrt (cubicDisc rho mu tau b)
  let u : ℝ := 2 * |s| / (1 + d)
  have hdisc_ge : 1 ≤ cubicDisc rho mu tau b := one_le_cubicDisc hrho hmu tau b
  have hd_sq : d ^ 2 = 1 + 4 * eta * |s| := by
    dsimp only [d]
    rw [Real.sq_sqrt (by linarith), cubicDisc_def]
  have hd_pos : 0 < 1 + d := one_add_sqrt_cubicDisc_pos hrho hmu tau b
  have hu_nonneg : 0 ≤ u := div_nonneg (mul_nonneg (by norm_num) (abs_nonneg s)) hd_pos.le
  have hres_u : eta * u ^ 2 + u - |s| = 0 := by
    have hd_ne : 1 + d ≠ 0 := hd_pos.ne'
    dsimp only [u]
    have h4 : 4 * eta * |s| = d ^ 2 - 1 := by linarith
    calc
      eta * (2 * |s| / (1 + d)) ^ 2 + 2 * |s| / (1 + d) - |s|
          = |s| * (4 * eta * |s| + 2 * (1 + d) - (1 + d) ^ 2) / (1 + d) ^ 2 := by
            field_simp
            ring
      _ = |s| * ((d ^ 2 - 1) + 2 * (1 + d) - (1 + d) ^ 2) / (1 + d) ^ 2 := by rw [h4]
      _ = 0 := by ring
  rw [cubicScalarResidual_def, cubicGammaSol_def]
  change eta * |Real.sign s * u| * (Real.sign s * u) + (Real.sign s * u) - s = 0
  rcases lt_trichotomy s 0 with hs | hs | hs
  · have hsign : Real.sign s = -1 := Real.sign_of_neg hs
    rw [abs_of_neg hs] at hres_u
    rw [hsign, neg_one_mul, abs_neg, abs_of_nonneg hu_nonneg]
    linarith
  · rw [hs, Real.sign_zero, zero_mul, abs_zero]
    ring
  · have hsign : Real.sign s = 1 := Real.sign_of_pos hs
    rw [abs_of_pos hs] at hres_u
    rw [hsign, one_mul, abs_of_nonneg hu_nonneg]
    linarith

/-- Uniqueness characterization: for `0 ≤ rho` and `0 ≤ mu`, any root `gamma` of
`cubicScalarResidual (cubicEta rho mu tau) ⟪tau, b⟫_ℝ gamma = 0` equals
`cubicGammaSol rho mu tau b`. -/
theorem eq_cubicGammaSol_of_cubicScalarResidual_eq_zero {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 ≤ mu) {tau b : EuclideanSpace ℝ ι} {gamma : ℝ}
    (hres : cubicScalarResidual (cubicEta rho mu tau) ⟪tau, b⟫_ℝ gamma = 0) :
    gamma = cubicGammaSol rho mu tau b :=
  (strictMono_cubicScalarResidual (cubicEta_nonneg hrho hmu tau) ⟪tau, b⟫_ℝ).injective
    (hres.trans (cubicGammaSol_solves_equation hrho hmu tau b).symm)

/-- For `0 ≤ rho` and `0 ≤ mu`, there exists a unique solution `gamma` to the cubic-model
scalar equation `cubicScalarResidual (cubicEta rho mu tau) ⟪tau, b⟫_ℝ gamma = 0`. -/
theorem existsUnique_cubicGammaSol {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (tau b : EuclideanSpace ℝ ι) :
    ∃! gamma : ℝ, cubicScalarResidual (cubicEta rho mu tau) ⟪tau, b⟫_ℝ gamma = 0 :=
  ⟨cubicGammaSol rho mu tau b, cubicGammaSol_solves_equation hrho hmu tau b,
    fun _ hgamma ↦ eq_cubicGammaSol_of_cubicScalarResidual_eq_zero hrho hmu hgamma⟩

/-- Analytical cubic conjugacy update vector `p_{k+1}^{(3)}` for `(p, z) = (1, 1)`. -/
@[expose] noncomputable def cubicUpdateVec (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  bVec rho pCurr -
    ((mu / (1 + rho)) * |cubicGammaSol rho mu tau (bVec rho pCurr)| *
      cubicGammaSol rho mu tau (bVec rho pCurr)) • tau

/-- Definitional unfolding of `cubicUpdateVec`. -/
theorem cubicUpdateVec_def (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    cubicUpdateVec rho mu pCurr tau =
      bVec rho pCurr -
        ((mu / (1 + rho)) * |cubicGammaSol rho mu tau (bVec rho pCurr)| *
          cubicGammaSol rho mu tau (bVec rho pCurr)) • tau :=
  rfl

/-- Evaluates the `i`-th coordinate of `cubicUpdateVec rho mu pCurr tau`. -/
@[simp, grind =]
theorem cubicUpdateVec_apply (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) (i : ι) :
    cubicUpdateVec rho mu pCurr tau i =
      bVec rho pCurr i -
        ((mu / (1 + rho)) * |cubicGammaSol rho mu tau (bVec rho pCurr)| *
          cubicGammaSol rho mu tau (bVec rho pCurr)) * tau i :=
  rfl

/-- Exact conjugacy inner product
`⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ = cubicGammaSol rho mu tau (bVec rho pCurr)`
when `0 ≤ rho` and `0 ≤ mu`. -/
theorem inner_tau_cubicUpdateVec_eq {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    ⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ = cubicGammaSol rho mu tau (bVec rho pCurr) := by
  have heq := cubicGammaSol_solves_equation hrho hmu tau (bVec rho pCurr)
  rw [cubicScalarResidual_def, cubicEta_def] at heq
  rw [cubicUpdateVec_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

/-- For `0 ≤ rho` and `0 ≤ mu`, `cubicUpdateVec rho mu pCurr tau` solves the cubic first-order
optimality equation
`pNext + ((mu / (1 + rho)) * |⟪tau, pNext⟫_ℝ| * ⟪tau, pNext⟫_ℝ) • tau = bVec rho pCurr`. -/
theorem cubicUpdateVec_solves_cubicFOC {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 ≤ mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    cubicUpdateVec rho mu pCurr tau +
        ((mu / (1 + rho)) * |⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ| *
          ⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ) • tau =
      bVec rho pCurr := by
  rw [inner_tau_cubicUpdateVec_eq hrho hmu pCurr tau, cubicUpdateVec_def, sub_add_cancel]

/-- For `0 ≤ rho` and `0 < mu`, `cubicUpdateVec rho mu pCurr tau` globally minimizes
`penaltyObj ⟨rho, mu, 1, 1⟩ pCurr tau`. -/
theorem isMinOn_penaltyObj_cubicUpdateVec {rho mu : ℝ} (hrho : 0 ≤ rho) (hmu : 0 < mu)
    (pCurr tau : EuclideanSpace ℝ ι) :
    IsMinOn (penaltyObj ⟨rho, mu, 1, 1⟩ pCurr tau) Set.univ (cubicUpdateVec rho mu pCurr tau) := by
  rw [isMinOn_penaltyObj_iff_foc (PenaltyParams.isAdmissible_cubic hrho hmu),
    PenaltyParams.order_def]
  simpa [mul_assoc] using cubicUpdateVec_solves_cubicFOC hrho hmu.le pCurr tau

/-- Two-branch analytical cubic conjugacy diagonal matrix update `P_{k+1}^{(3)}` for
`(p, z) = (1, 1)`. -/
@[expose] noncomputable def cubicUpdateMat [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  if ⟪tau, bVec rho pCurr⟫_ℝ ≠ 0 then
    bDiag rho pCurr -
      ((mu / (1 + rho)) * |cubicGammaSol rho mu tau (bVec rho pCurr)| *
        cubicGammaSol rho mu tau (bVec rho pCurr)) • tDiag tau
  else
    bDiag rho pCurr

/-- Definitional unfolding of `cubicUpdateMat`. -/
theorem cubicUpdateMat_def [DecidableEq ι] (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    cubicUpdateMat rho mu pCurr tau =
      if ⟪tau, bVec rho pCurr⟫_ℝ ≠ 0 then
        bDiag rho pCurr -
          ((mu / (1 + rho)) * |cubicGammaSol rho mu tau (bVec rho pCurr)| *
            cubicGammaSol rho mu tau (bVec rho pCurr)) • tDiag tau
      else
        bDiag rho pCurr :=
  rfl

/-- `cubicUpdateMat rho mu pCurr tau` agrees with
`Matrix.diagonal (fun i ↦ cubicUpdateVec rho mu pCurr tau i)` across both branches. -/
theorem cubicUpdateMat_eq_diagonal [DecidableEq ι] (rho mu : ℝ)
    (pCurr tau : EuclideanSpace ℝ ι) :
    cubicUpdateMat rho mu pCurr tau =
      Matrix.diagonal (fun i ↦ cubicUpdateVec rho mu pCurr tau i) := by
  classical
  rw [cubicUpdateMat_def]
  split_ifs with hne
  · rw [bDiag_def, tDiag_def]
    ext i j
    by_cases hij : i = j <;> simp [hij, cubicUpdateVec_apply]
  · have hs0 : ⟪tau, bVec rho pCurr⟫_ℝ = 0 := not_ne_iff.mp hne
    have hgamma0 : cubicGammaSol rho mu tau (bVec rho pCurr) = 0 := by
      rw [cubicGammaSol_def, hs0, Real.sign_zero, zero_mul]
    rw [bDiag_def]
    ext i j
    by_cases hij : i = j <;> simp [hij, cubicUpdateVec_apply, hgamma0]

/-- `cubicUpdateMat rho mu pCurr tau` is always a diagonal matrix. -/
theorem isDiag_cubicUpdateMat [DecidableEq ι] (rho mu : ℝ) (pCurr tau : EuclideanSpace ℝ ι) :
    (cubicUpdateMat rho mu pCurr tau).IsDiag := by
  rw [cubicUpdateMat_eq_diagonal]
  exact Matrix.isDiag_diagonal _

/-- When `0 ≤ rho`, `0 < mu`, and every entry of `pCurr` is nonzero, `cubicUpdateMat` globally
minimizes `matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr` over all diagonal matrices. -/
theorem isMinOn_matrixPenaltyObj_diag_cubicUpdateMat [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 < mu) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) :
    IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr) {Q : Matrix ι ι ℝ | Q.IsDiag}
      (cubicUpdateMat rho mu pCurr (hadamardProd dPrev dCurr)) := by
  rw [cubicUpdateMat_eq_diagonal]
  exact (isMinOn_matrixPenaltyObj_diag_iff ⟨rho, mu, 1, 1⟩ hp dPrev dCurr _).mpr
    (isMinOn_penaltyObj_cubicUpdateVec hrho hmu pCurr (hadamardProd dPrev dCurr))

/-- Any diagonal minimizer of `matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr` over diagonal
matrices equals `cubicUpdateMat rho mu pCurr (hadamardProd dPrev dCurr)`. -/
theorem eq_cubicUpdateMat_of_isDiag_isMinOn [DecidableEq ι] {rho mu : ℝ} (hrho : 0 ≤ rho)
    (hmu : 0 < mu) {pCurr : EuclideanSpace ℝ ι} (hp : ∀ i, pCurr i ≠ 0)
    (dPrev dCurr : EuclideanSpace ℝ ι) {Q : Matrix ι ι ℝ} (hQ_diag : Q.IsDiag)
    (hQ_min : IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr)
      {R : Matrix ι ι ℝ | R.IsDiag} Q) :
    Q = cubicUpdateMat rho mu pCurr (hadamardProd dPrev dCurr) := by
  obtain ⟨P0, _, hP0_uniq⟩ :=
    existsUnique_isDiag_isMinOn_matrixPenaltyObj (PenaltyParams.isAdmissible_cubic hrho hmu) hp
      dPrev dCurr
  have hQ_eq : Q = P0 := hP0_uniq Q ⟨hQ_diag, hQ_min⟩
  have hU_eq : cubicUpdateMat rho mu pCurr (hadamardProd dPrev dCurr) = P0 :=
    hP0_uniq _ ⟨isDiag_cubicUpdateMat rho mu pCurr (hadamardProd dPrev dCurr),
      isMinOn_matrixPenaltyObj_diag_cubicUpdateMat hrho hmu hp dPrev dCurr⟩
  exact hQ_eq.trans hU_eq.symm

end CubicModel

/-! ### Operational `OpProg` implementations of quadratic and cubic updates -/

section OperationalUpdates

/-- Operational `OpProg` core for the closed-form quadratic conjugacy update `quadUpdateVec`
(without re-allocating inputs `(pCurr, dPrev, dCurr)`). -/
@[expose] noncomputable def quadUpdateCoreProg (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) :
    OpProg (EuclideanSpace ℝ (Fin n)) :=
  .step (.vecMap2 (.mul (.arg 0) (.arg 1)) dPrev dCurr) fun tau ↦
  .step (.scalarEval (.add (.lit 1) (.lit rho)) Fin.elim0) fun onePlusRho ↦
  .step (.vecMap1 (.div (.add (.arg 0) (.div (.lit rho) (.arg 0))) (.lit onePlusRho)) pCurr)
    fun b ↦
  .step (.vecDot tau b) fun tb ↦
  .step (.vecDot tau tau) fun tauNormSq ↦
  .step (.scalarEval
    (.div (.mul (.lit mu) (.arg 0)) (.add (.add (.mul (.lit mu) (.arg 1)) (.lit rho)) (.lit 1)))
    ![tb, tauNormSq]) fun coeff ↦
  .step (.vecMap2 (.sub (.arg 0) (.mul (.lit coeff) (.arg 1))) b tau) fun pNext ↦
  .pure pNext

/-- Exact operational execution semantics of `quadUpdateCoreProg`: computes
`quadUpdateVec rho mu pCurr (hadamardProd dPrev dCurr)` in `10 * n + 6` arithmetic operations,
`3 * n + 4` storage entries, and `0` oracle calls. -/
theorem quadUpdateCoreProg_run (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) :
    (quadUpdateCoreProg rho mu pCurr dPrev dCurr).run =
      (quadUpdateVec rho mu pCurr (hadamardProd dPrev dCurr), 10 * n + 6, 3 * n + 4, 0) := by
  have htau : WithLp.toLp 2 (fun i : Fin n ↦ dPrev i * dCurr i) = hadamardProd dPrev dCurr := rfl
  have hb : WithLp.toLp 2 (fun i : Fin n ↦ (pCurr i + rho / pCurr i) / (1 + rho)) =
      bVec rho pCurr := rfl
  have hnorm : ⟪hadamardProd dPrev dCurr, hadamardProd dPrev dCurr⟫_ℝ =
      ‖hadamardProd dPrev dCurr‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [quadUpdateCoreProg, OpProg.run_step, OpProg.run_pure, BaseOp.run_vecMap2,
    BaseOp.run_scalarEval, BaseOp.run_vecMap1, BaseOp.run_vecDot, ScalarTerm.eval_arg,
    ScalarTerm.eval_lit, ScalarTerm.eval_add, ScalarTerm.eval_sub, ScalarTerm.eval_mul,
    ScalarTerm.eval_div, ScalarTerm.ops_arg, ScalarTerm.ops_lit, ScalarTerm.ops_add,
    ScalarTerm.ops_sub, ScalarTerm.ops_mul, ScalarTerm.ops_div, Matrix.cons_val_zero,
    Matrix.cons_val_one, htau, hb, hnorm, quadUpdateVec_def]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · dsimp only; omega
  · dsimp only; omega

/-- Operational `OpProg` core for the closed-form cubic conjugacy update `cubicUpdateVec`
(without re-allocating inputs `(pCurr, dPrev, dCurr)`). -/
@[expose] noncomputable def cubicUpdateCoreProg (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) :
    OpProg (EuclideanSpace ℝ (Fin n)) :=
  .step (.vecMap2 (.mul (.arg 0) (.arg 1)) dPrev dCurr) fun tau ↦
  .step (.scalarEval (.add (.lit 1) (.lit rho)) Fin.elim0) fun onePlusRho ↦
  .step (.vecMap1 (.div (.add (.arg 0) (.div (.lit rho) (.arg 0))) (.lit onePlusRho)) pCurr)
    fun b ↦
  .step (.vecDot tau b) fun tb ↦
  .step (.vecDot tau tau) fun tauNormSq ↦
  .step (.scalarEval (.mul (.div (.lit mu) (.lit onePlusRho)) (.arg 0)) ![tauNormSq])
    fun eta ↦
  .step (.scalarEval
    (.mul (.sign (.arg 0))
      (.div (.mul (.lit 2) (.abs (.arg 0)))
        (.add (.lit 1)
          (.sqrt (.add (.lit 1) (.mul (.mul (.lit 4) (.lit eta)) (.abs (.arg 0))))))))
    ![tb]) fun gamma ↦
  .step (.scalarEval
    (.mul (.mul (.div (.lit mu) (.lit onePlusRho)) (.abs (.arg 0))) (.arg 0))
    ![gamma]) fun coeff ↦
  .step (.vecMap2 (.sub (.arg 0) (.mul (.lit coeff) (.arg 1))) b tau) fun pNext ↦
  .pure pNext

/-- Exact operational execution semantics of `cubicUpdateCoreProg`: computes
`cubicUpdateVec rho mu pCurr (hadamardProd dPrev dCurr)` in `10 * n + 18` arithmetic operations,
`3 * n + 6` storage entries, and `0` oracle calls. -/
theorem cubicUpdateCoreProg_run (rho mu : ℝ) {n : ℕ}
    (pCurr dPrev dCurr : EuclideanSpace ℝ (Fin n)) :
    (cubicUpdateCoreProg rho mu pCurr dPrev dCurr).run =
      (cubicUpdateVec rho mu pCurr (hadamardProd dPrev dCurr), 10 * n + 18, 3 * n + 6, 0) := by
  have htau : WithLp.toLp 2 (fun i : Fin n ↦ dPrev i * dCurr i) = hadamardProd dPrev dCurr := rfl
  have hb : WithLp.toLp 2 (fun i : Fin n ↦ (pCurr i + rho / pCurr i) / (1 + rho)) =
      bVec rho pCurr := rfl
  have hnorm : ⟪hadamardProd dPrev dCurr, hadamardProd dPrev dCurr⟫_ℝ =
      ‖hadamardProd dPrev dCurr‖ ^ 2 := real_inner_self_eq_norm_sq _
  simp only [cubicUpdateCoreProg, OpProg.run_step, OpProg.run_pure, BaseOp.run_vecMap2,
    BaseOp.run_scalarEval, BaseOp.run_vecMap1, BaseOp.run_vecDot, ScalarTerm.eval_arg,
    ScalarTerm.eval_lit, ScalarTerm.eval_add, ScalarTerm.eval_sub, ScalarTerm.eval_mul,
    ScalarTerm.eval_div, ScalarTerm.eval_abs, ScalarTerm.eval_sqrt, ScalarTerm.eval_sign,
    ScalarTerm.ops_arg, ScalarTerm.ops_lit, ScalarTerm.ops_add, ScalarTerm.ops_sub,
    ScalarTerm.ops_mul, ScalarTerm.ops_div, ScalarTerm.ops_abs, ScalarTerm.ops_sqrt,
    ScalarTerm.ops_sign, Matrix.cons_val_zero, Matrix.cons_val_one, htau, hb, hnorm]
  change (WithLp.toLp 2 (fun i ↦ bVec rho pCurr i -
      (mu / (1 + rho) * |cubicGammaSol rho mu (hadamardProd dPrev dCurr) (bVec rho pCurr)| *
        cubicGammaSol rho mu (hadamardProd dPrev dCurr) (bVec rho pCurr)) *
        hadamardProd dPrev dCurr i),
    _, _, 0) = _
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · dsimp only; omega
  · dsimp only; omega

end OperationalUpdates

/-! ### Concrete non-degenerate `Fin 2` witnesses -/

section Witnesses

/-- Concrete non-degenerate `Fin 2` witness for the quadratic (`p = 1, z = 0`) analytical update
with `rho = 1 / 2`, `mu = 3 / 2`, `pCurr = ![2, 4]`, `dPrev = ![1, -1]`, and `dCurr = ![2, 3]`:
proves `quadUpdateMat = Matrix.diagonal ![9 / 4, 13 / 8]`, verification of the quadratic system,
and unique global diagonal minimality. -/
theorem finTwo_quadUpdateMat_witness :
    let rho : ℝ := 1 / 2
    let mu : ℝ := 3 / 2
    let pCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 4]
    let dPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let dCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 3]
    let tau : EuclideanSpace ℝ (Fin 2) := hadamardProd dPrev dCurr
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9 / 4, 13 / 8]
    quadUpdateMat rho mu pCurr tau = PStar ∧
      quadCoeffMatrix rho mu tau *ᵥ (quadUpdateVec rho mu pCurr tau).ofLp =
        (bVec rho pCurr).ofLp ∧
      IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr)
          {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
        Q = PStar) := by
  intro rho mu pCurr dPrev dCurr tau PStar
  have hrho : 0 ≤ rho := by norm_num [rho]
  have hmu : 0 < mu := by norm_num [mu]
  have hp : ∀ i : Fin 2, pCurr i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [pCurr]
  have htau0 : tau 0 = 2 := by
    simp [tau, hadamardProd_apply, dPrev, dCurr]
  have htau1 : tau 1 = -3 := by
    simp [tau, hadamardProd_apply, dPrev, dCurr]
  have hb0 : bVec rho pCurr 0 = 3 / 2 := by
    rw [bVec_apply]
    norm_num [rho, pCurr]
  have hb1 : bVec rho pCurr 1 = 11 / 4 := by
    rw [bVec_apply]
    norm_num [rho, pCurr]
  have hinner : ⟪tau, bVec rho pCurr⟫_ℝ = -21 / 4 := by
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    change tau 0 * bVec rho pCurr 0 + tau 1 * bVec rho pCurr 1 = -21 / 4
    rw [htau0, htau1, hb0, hb1]
    norm_num
  have hnorm : ‖tau‖ ^ 2 = 13 := by
    rw [← dotProduct_self_eq_norm_sq, dotProduct, Fin.sum_univ_two]
    change tau 0 * tau 0 + tau 1 * tau 1 = 13
    rw [htau0, htau1]
    norm_num
  have hvec : quadUpdateVec rho mu pCurr tau = WithLp.toLp 2 ![9 / 4, 13 / 8] := by
    ext i
    rw [quadUpdateVec_apply, hinner, hnorm]
    fin_cases i
    · change bVec rho pCurr 0 - mu * (-21 / 4) / (mu * 13 + rho + 1) * tau 0 = 9 / 4
      rw [hb0, htau0]
      norm_num [mu, rho]
    · change bVec rho pCurr 1 - mu * (-21 / 4) / (mu * 13 + rho + 1) * tau 1 = 13 / 8
      rw [hb1, htau1]
      norm_num [mu, rho]
  have hmat : quadUpdateMat rho mu pCurr tau = PStar := by
    rw [quadUpdateMat_eq_diagonal, hvec]
  have hsys : quadCoeffMatrix rho mu tau *ᵥ (quadUpdateVec rho mu pCurr tau).ofLp =
      (bVec rho pCurr).ofLp :=
    quadUpdateVec_solves_system2 hrho hmu.le pCurr tau
  have hmin : IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 0⟩ pCurr dPrev dCurr)
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar := by
    rw [← hmat]
    exact isMinOn_matrixPenaltyObj_diag_quadUpdateMat hrho hmu hp dPrev dCurr
  refine ⟨hmat, hsys, hmin, fun Q hQ_diag hQ_min ↦ ?_⟩
  rw [← hmat]
  exact eq_quadUpdateMat_of_isDiag_isMinOn hrho hmu hp dPrev dCurr hQ_diag hQ_min

/-- Concrete non-degenerate `Fin 2` witness for the cubic (`p = 1, z = 1`) analytical update with
`rho = 2`, `mu = 9 / 10`, `pCurr = ![4, 2]`, `dPrev = ![2, -1]`, and `dCurr = ![1, -2]`: proves
`cubicDisc = 49 = 7 ^ 2`, `cubicGammaSol = 5 / 4`,
`cubicUpdateMat = Matrix.diagonal ![9 / 16, 1 / 16]`, verification of the scalar equation and
cubic first-order optimality condition, strict positivity of diagonal entries, and unique global
diagonal minimality. -/
theorem finTwo_cubicUpdateMat_witness :
    let rho : ℝ := 2
    let mu : ℝ := 9 / 10
    let pCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 2]
    let dPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let dCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
    let tau : EuclideanSpace ℝ (Fin 2) := hadamardProd dPrev dCurr
    let PStar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![9 / 16, 1 / 16]
    cubicDisc rho mu tau (bVec rho pCurr) = 49 ∧
      cubicGammaSol rho mu tau (bVec rho pCurr) = 5 / 4 ∧
      cubicScalarResidual (cubicEta rho mu tau) ⟪tau, bVec rho pCurr⟫_ℝ (5 / 4) = 0 ∧
      cubicUpdateMat rho mu pCurr tau = PStar ∧
      cubicUpdateVec rho mu pCurr tau +
          ((mu / (1 + rho)) * |⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ| *
            ⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ) • tau =
        bVec rho pCurr ∧
      (∀ i : Fin 2, 0 < PStar i i) ∧
      IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr)
        {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar ∧
      (∀ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsDiag →
        IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr)
          {R : Matrix (Fin 2) (Fin 2) ℝ | R.IsDiag} Q →
        Q = PStar) := by
  intro rho mu pCurr dPrev dCurr tau PStar
  have hrho : 0 ≤ rho := by norm_num [rho]
  have hmu : 0 < mu := by norm_num [mu]
  have hp : ∀ i : Fin 2, pCurr i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num [pCurr]
  have htau0 : tau 0 = 2 := by
    simp [tau, hadamardProd_apply, dPrev, dCurr]
  have htau1 : tau 1 = 2 := by
    simp [tau, hadamardProd_apply, dPrev, dCurr]
  have hb0 : bVec rho pCurr 0 = 3 / 2 := by
    rw [bVec_apply]
    norm_num [rho, pCurr]
  have hb1 : bVec rho pCurr 1 = 1 := by
    rw [bVec_apply]
    norm_num [rho, pCurr]
  have hinner : ⟪tau, bVec rho pCurr⟫_ℝ = 5 := by
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_two]
    change tau 0 * bVec rho pCurr 0 + tau 1 * bVec rho pCurr 1 = 5
    rw [htau0, htau1, hb0, hb1]
    norm_num
  have hnorm : ‖tau‖ ^ 2 = 8 := by
    rw [← dotProduct_self_eq_norm_sq, dotProduct, Fin.sum_univ_two]
    change tau 0 * tau 0 + tau 1 * tau 1 = 8
    rw [htau0, htau1]
    norm_num
  have heta : cubicEta rho mu tau = 12 / 5 := by
    rw [cubicEta_def, hnorm]
    norm_num [rho, mu]
  have hdisc : cubicDisc rho mu tau (bVec rho pCurr) = 49 := by
    rw [cubicDisc_def, heta, hinner]
    norm_num
  have hsqrt : Real.sqrt (cubicDisc rho mu tau (bVec rho pCurr)) = 7 := by
    rw [hdisc, show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hgamma : cubicGammaSol rho mu tau (bVec rho pCurr) = 5 / 4 := by
    rw [cubicGammaSol_def, hsqrt, hinner, Real.sign_of_pos (by norm_num)]
    norm_num
  have hres : cubicScalarResidual (cubicEta rho mu tau) ⟪tau, bVec rho pCurr⟫_ℝ (5 / 4) = 0 := by
    rw [← hgamma]
    exact cubicGammaSol_solves_equation hrho hmu.le tau (bVec rho pCurr)
  have hvec : cubicUpdateVec rho mu pCurr tau = WithLp.toLp 2 ![9 / 16, 1 / 16] := by
    ext i
    rw [cubicUpdateVec_apply, hgamma]
    fin_cases i
    · change bVec rho pCurr 0 - mu / (1 + rho) * |5 / 4| * (5 / 4) * tau 0 = 9 / 16
      rw [hb0, htau0]
      norm_num [rho, mu]
    · change bVec rho pCurr 1 - mu / (1 + rho) * |5 / 4| * (5 / 4) * tau 1 = 1 / 16
      rw [hb1, htau1]
      norm_num [rho, mu]
  have hmat : cubicUpdateMat rho mu pCurr tau = PStar := by
    rw [cubicUpdateMat_eq_diagonal, hvec]
  have hfoc :
      cubicUpdateVec rho mu pCurr tau +
          ((mu / (1 + rho)) * |⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ| *
            ⟪tau, cubicUpdateVec rho mu pCurr tau⟫_ℝ) • tau =
        bVec rho pCurr :=
    cubicUpdateVec_solves_cubicFOC hrho hmu.le pCurr tau
  have hpos : ∀ i : Fin 2, 0 < PStar i i := by
    intro i
    fin_cases i <;> simp [PStar]
  have hmin : IsMinOn (matrixPenaltyObj ⟨rho, mu, 1, 1⟩ pCurr dPrev dCurr)
      {Q : Matrix (Fin 2) (Fin 2) ℝ | Q.IsDiag} PStar := by
    rw [← hmat]
    exact isMinOn_matrixPenaltyObj_diag_cubicUpdateMat hrho hmu hp dPrev dCurr
  refine ⟨hdisc, hgamma, hres, hmat, hfoc, hpos, hmin, fun Q hQ_diag hQ_min ↦ ?_⟩
  rw [← hmat]
  exact eq_cubicUpdateMat_of_isDiag_isMinOn hrho hmu hp dPrev dCurr hQ_diag hQ_min

end Witnesses

end Papers.arxiv_2606_20304
