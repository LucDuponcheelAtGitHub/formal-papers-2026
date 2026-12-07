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

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2604_21101.BlockJacobian
public import Papers.arxiv_2604_21101.EnergyStability

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Rollout Differentiation and Uniform Gradient Stability

Formalization of the nonlinear mixed Galerkin rollout residual $H(X; Z, \theta) = 0$
(Eqs. (7)–(8)), implicit differentiation of the
interface map $\Phi(y_{i-1}, \theta) = \mathbf{P}^\top F(\mathbf{P} y_{i-1}, \theta)$, recursive
sensitivity unrolling (Eq. (9)), Neumann-series invertibility and
interface bounds for $\mathbf{J}_i = \mathbf{J} + h \mathbf{N}_i$ (Lemma 8),
uniform gradient boundedness (Theorem 4 and Remark 1), and a
concrete non-degenerate rollout witness.

## Main declarations

* `RolloutState`, `InterfaceState`, `rolloutResidual`, `perturbMat`:
  rollout state/interface spaces, residual $H(X; Z, \theta)$, and Jacobian perturbation block.
* `rolloutResidual_eq_affine_add_nonlinear`, `rolloutResidual_eq_zero_iff_isMixedGalerkinStep`,
  `hasStrictFDerivAt_rolloutResidual`, `implicit_rollout_step_fderiv`:
  Fréchet derivative of $H$, equivalence with `IsMixedGalerkinStep` under `nHat ↦ -nHat`, and
  implicit step differentiation.
* `rolloutSensitivity`, `suffixProd`, `rollout_sensitivity_unroll`, `norm_rolloutSensitivity_le`:
  recursive parameter sensitivity (Eq. (9)) and operator norm bound.
* `perturbed_jacobian_isUnit`, `perturbed_interface_bounds`:
  invertibility and interface norm bounds for $\mathbf{J}_i = \mathbf{J} + h \mathbf{N}_i$.
* `rollout_hasFDerivAt_sensitivity`, `uniform_bounded_jacobian`,
  `uniform_bounded_jacobian_fixed_step`, `uniform_bounded_jacobian_end_to_end`,
  `uniform_bounded_jacobian_fixed_step_end_to_end`, `exists_nonvacuous_rollout_witness`:
  rollout sensitivity derivative, uniform gradient stability across $N$ rollouts (small-step
  and fixed-step), end-to-end rollout theorems, and concrete non-degenerate witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21101

open Matrix Finset Filter Topology
open scoped BigOperators

/-! ### Euclidean Matrix Operator Helpers -/

/-- Euclidean $\ell^2$ continuous linear map induced by a real matrix `A : Matrix m n ℝ`. -/
abbrev matCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
  A.toEuclideanLin.toContinuousLinearMap

private lemma matCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (matCLM A x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private lemma matCLM_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) := by
  ext x i; simp [Matrix.mulVec_mulVec]

private lemma matCLM_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : matCLM (A + B) = matCLM A + matCLM B := by
  ext x i; simp

private lemma matCLM_neg {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : matCLM (-A) = -matCLM A := by
  ext x i; simp

private lemma matCLM_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (c : ℝ) (A : Matrix m n ℝ) : matCLM (c • A) = c • matCLM A := by
  ext x i; simp

private lemma matCLM_one {m : Type*} [Fintype m] [DecidableEq m] :
    matCLM (1 : Matrix m m ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
  ext x i; simp

private lemma matCLM_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    Function.Injective (matCLM (m := m) (n := n)) := by
  intro A B hAB
  exact Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <|
    funext fun i ↦ congrArg (fun f : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m ↦ (f x).ofLp i) hAB

private lemma isUnit_of_matCLM_unit {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (u : (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m)ˣ)
    (hu : matCLM A = u.val) : IsUnit A ∧ matCLM A⁻¹ = u.inv := by
  set B : Matrix m m ℝ := Matrix.toEuclideanLin.symm u.inv.toLinearMap
  have hB : matCLM B = u.inv := by
    ext x i; change ((Matrix.toEuclideanLin B) x).ofLp i = _; simp [B]
  have hAB : A * B = 1 := matCLM_injective <| by
    rw [matCLM_mul, hu, hB, matCLM_one]; exact u.val_inv
  have hBA : B * A = 1 := matCLM_injective <| by
    rw [matCLM_mul, hB, hu, matCLM_one]; exact u.inv_val
  exact ⟨⟨⟨A, B, hAB, hBA⟩, rfl⟩, by rw [Matrix.inv_eq_right_inv hAB, hB]⟩

private lemma matCLM_isInvertible_of_isUnit {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : IsUnit A) :
    (matCLM A).IsInvertible ∧ (matCLM A).inverse = matCLM A⁻¹ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have h1 : (matCLM A).comp (matCLM A⁻¹) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
    rw [← matCLM_mul, Matrix.mul_nonsing_inv A hdet, matCLM_one]
  have h2 : (matCLM A⁻¹).comp (matCLM A) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ m) := by
    rw [← matCLM_mul, Matrix.nonsing_inv_mul A hdet, matCLM_one]
  exact ⟨.of_inverse h1 h2, ContinuousLinearMap.inverse_eq h1 h2⟩

/-- Exact factorization `K = - Q Pᵀ`: the coupling matrix depends on the previous state only
through the interface projection `Pᵀ Z`. -/
theorem couplingMat_eq_neg_mortarLift_mul_interfaceProj_transpose (M : ℕ) :
    couplingMat M = -(mortarLift M * (interfaceProj M)ᵀ) := by
  ext i j
  rw [couplingMat_def, mortarLift_def, interfaceProj_def]
  rcases i with (r | a) | (⟨⟩ | ⟨⟩) <;> rcases j with (r' | a') | (⟨⟩ | ⟨⟩) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-! ### Nonlinear Rollout Residual and Implicit Differentiation -/

/-- Discrete rollout state space `Y_i = (J_hat, u_hat, lambda_{i,i+1}, lambda_{i,i}) ∈ ℝ^{2M+3}`. -/
abbrev RolloutState (M : ℕ) : Type := EuclideanSpace ℝ (BlockIdx M)

/-- Interface trace space `y_i = (J_{i,M}, lambda_{i,i+1}) ∈ ℝ²`. -/
abbrev InterfaceState : Type := EuclideanSpace ℝ InterfaceIdx

/-- Linear projection extracting the nodal flux block `J_hat ∈ ℝ^{M+1}` from a rollout state. -/
def projJ (M : ℕ) : RolloutState M →L[ℝ] EuclideanSpace ℝ (Fin (M + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun r ↦ X.ofLp (Sum.inl (Sum.inl r))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Linear projection extracting the cell state block `u_hat ∈ ℝ^M` from a rollout state. -/
def projU (M : ℕ) : RolloutState M →L[ℝ] EuclideanSpace ℝ (Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ WithLp.toLp 2 fun a ↦ X.ofLp (Sum.inl (Sum.inr a))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Linear embedding placing a cell-space vector into block 1 (`Fin M`) of `RolloutState M`. -/
def nlEmbed (M : ℕ) : EuclideanSpace ℝ (Fin M) →L[ℝ] RolloutState M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 <| Sum.elim (Sum.elim (fun _ ↦ 0) v.ofLp) (fun _ ↦ 0)
      map_add' := fun x y ↦ by ext i; rcases i with (r | a) | (⟨⟩ | ⟨⟩) <;> simp
      map_smul' := fun c x ↦ by ext i; rcases i with (r | a) | (⟨⟩ | ⟨⟩) <;> simp }

theorem nlEmbed_apply (M : ℕ) (v : EuclideanSpace ℝ (Fin M)) :
    nlEmbed M v = WithLp.toLp 2 (Sum.elim (Sum.elim (fun _ ↦ 0) v.ofLp) (fun _ ↦ 0)) := by
  unfold nlEmbed; rfl

/-- Mass-weighted nonlinear embedding `v ↦ (0, M_Q v, 0, 0) = h • nlEmbed M v`. -/
def nlLift (M : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin M) →L[ℝ] RolloutState M :=
  h • nlEmbed M

theorem nlLift_def (M : ℕ) (h : ℝ) : nlLift M h = h • nlEmbed M := by
  unfold nlLift; rfl

private lemma projJ_apply (M : ℕ) (X : RolloutState M) (r : Fin (M + 1)) :
    (projJ M X).ofLp r = X.ofLp (Sum.inl (Sum.inl r)) := rfl

private lemma projU_apply (M : ℕ) (X : RolloutState M) (a : Fin M) :
    (projU M X).ofLp a = X.ofLp (Sum.inl (Sum.inr a)) := rfl

private lemma norm_projJ_le (M : ℕ) : ‖projJ M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦
    le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg X))
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [projJ_apply, Fintype.sum_sum_type]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (a : Fin M) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inl (Sum.inr a))‖,
    Finset.sum_nonneg (s := Finset.univ) fun (u : Unit) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inr (Sum.inl u))‖,
    Finset.sum_nonneg (s := Finset.univ) fun (u : Unit) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inr (Sum.inr u))‖]

private lemma norm_projU_le (M : ℕ) : ‖projU M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦
    le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg X))
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [projU_apply, Fintype.sum_sum_type]
  linarith [Finset.sum_nonneg (s := Finset.univ) fun (r : Fin (M + 1)) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inl (Sum.inl r))‖,
    Finset.sum_nonneg (s := Finset.univ) fun (u : Unit) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inr (Sum.inl u))‖,
    Finset.sum_nonneg (s := Finset.univ) fun (u : Unit) _ ↦
      sq_nonneg ‖X.ofLp (Sum.inr (Sum.inr u))‖]

private lemma norm_nlEmbed_le (M : ℕ) : ‖nlEmbed M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
    le_of_sq_le_sq ?_ (mul_nonneg zero_le_one (norm_nonneg v))
  rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [nlEmbed, Fintype.sum_sum_type]

/-- Nonlinear Jacobian perturbation block $\mathbf{N}_i$ (`main_ncs.tex:414-420`) with
`∂_J N_hat` in block `(1, 0)` and `∂_u N_hat` in block `(1, 1)`. -/
def perturbMat {M : ℕ} (dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ)
    (dNdu : Matrix (Fin M) (Fin M) ℝ) : Matrix (BlockIdx M) (BlockIdx M) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 0 0 dNdJ dNdu) 0 0 0

theorem perturbMat_def {M : ℕ} (dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ)
    (dNdu : Matrix (Fin M) (Fin M) ℝ) :
    perturbMat dNdJ dNdu = Matrix.fromBlocks (Matrix.fromBlocks 0 0 dNdJ dNdu) 0 0 0 := by
  unfold perturbMat; rfl

private lemma matCLM_perturbMat {M : ℕ} (dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ)
    (dNdu : Matrix (Fin M) (Fin M) ℝ) :
    matCLM (perturbMat dNdJ dNdu) =
      (nlEmbed M).comp ((matCLM dNdJ).comp (projJ M) + (matCLM dNdu).comp (projU M)) := by
  ext X i
  rcases i with (r | a) | (⟨⟩ | ⟨⟩) <;>
    simp [perturbMat, nlEmbed, projJ_apply, projU_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]

/-- Euclidean $\ell^2$ operator norm bound on the perturbation block $\mathbf{N}_i$:
`‖N_i‖ ≤ ‖∂_J N_hat‖ + ‖∂_u N_hat‖`. -/
theorem norm_matCLM_perturbMat_le {M : ℕ} (dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ)
    (dNdu : Matrix (Fin M) (Fin M) ℝ) :
    ‖matCLM (perturbMat dNdJ dNdu)‖ ≤ ‖matCLM dNdJ‖ + ‖matCLM dNdu‖ := by
  rw [matCLM_perturbMat]
  calc ‖(nlEmbed M).comp ((matCLM dNdJ).comp (projJ M) + (matCLM dNdu).comp (projU M))‖
      ≤ ‖nlEmbed M‖ * ‖(matCLM dNdJ).comp (projJ M) + (matCLM dNdu).comp (projU M)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖(matCLM dNdJ).comp (projJ M)‖ + ‖(matCLM dNdu).comp (projU M)‖) := by
        gcongr
        · exact norm_nlEmbed_le M
        · exact norm_add_le _ _
    _ ≤ 1 * (‖matCLM dNdJ‖ * ‖projJ M‖ + ‖matCLM dNdu‖ * ‖projU M‖) := by
        gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖matCLM dNdJ‖ * 1 + ‖matCLM dNdu‖ * 1) := by
        gcongr
        · exact norm_projJ_le M
        · exact norm_projU_le M
    _ = ‖matCLM dNdJ‖ + ‖matCLM dNdu‖ := by ring

/-- Nonlinear single-step rollout residual `H(X; Z, θ) ∈ ℝ^{2M+3}` encoding the four block
equations of Eqs. (7)–(8) (Appendix B writes
`δ J_i + M_Q N_hat = 0`, matching `nHat ↦ -nHat` relative to `IsMixedGalerkinStep`). -/
def rolloutResidual (M : ℕ) (h : ℝ) {P : Type*}
    (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M))
    (X Z : RolloutState M) (θ : P) : RolloutState M :=
  WithLp.toLp 2 <| Sum.elim
    (Sum.elim
      (fun r ↦
        (massVMatrix M h *ᵥ (projJ M X).ofLp) r +
        ((incidenceMatrix M)ᵀ *ᵥ (projU M X).ofLp) r -
        (if (r : ℕ) = M then 1 else 0) * X.ofLp (Sum.inr (Sum.inl ())) +
        (if (r : ℕ) = 0 then 1 else 0) * X.ofLp (Sum.inr (Sum.inr ())))
      (fun a ↦
        (incidenceMatrix M *ᵥ (projJ M X).ofLp) a +
        (massQMatrix M h *ᵥ (nHat (projU M X) (projJ M X) θ).ofLp) a))
    (Sum.elim
      (fun _ ↦ X.ofLp (Sum.inl (Sum.inl ⟨0, Nat.succ_pos M⟩)) -
        Z.ofLp (Sum.inl (Sum.inl ⟨M, Nat.lt_succ_self M⟩)))
      (fun _ ↦ X.ofLp (Sum.inr (Sum.inr ())) - Z.ofLp (Sum.inr (Sum.inl ()))))

/-- Affine-plus-nonlinear decomposition of the single-step rollout residual
`H(X; Z, θ) = J X + K Z + h • nlEmbed (N_hat(u_X, J_X, θ))`. -/
theorem rolloutResidual_eq_affine_add_nonlinear (M : ℕ) (h : ℝ) {P : Type*}
    (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M))
    (X Z : RolloutState M) (θ : P) :
    rolloutResidual M h nHat X Z θ =
      matCLM (jacobianBase M h) X + matCLM (couplingMat M) Z +
        nlLift M h (nHat (projU M X) (projJ M X) θ) := by
  ext i
  rw [jacobianBase_def, couplingMat_def]
  rcases i with (r | a) | (⟨⟩ | ⟨⟩)
  · simp [rolloutResidual, nlLift, nlEmbed, projJ_apply, projU_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type]; ring
  · simp [rolloutResidual, nlLift, nlEmbed, projJ_apply, projU_apply, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, FiniteElement.WhitneyDeRham.massQMatrix_apply]
  · have h0 : ∑ x : Fin (M + 1), (if (x : ℕ) = 0 then (1 : ℝ) else 0) *
        X.ofLp (Sum.inl (Sum.inl x)) = X.ofLp (Sum.inl (Sum.inl ⟨0, Nat.succ_pos M⟩)) := by
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos M⟩]
      · simp
      · intro x _ hx; simp [show (x : ℕ) ≠ 0 from fun h0 ↦ hx (Fin.ext h0)]
      · simp
    have hM : ∑ x : Fin (M + 1), -(if (x : ℕ) = M then (1 : ℝ) else 0) *
        Z.ofLp (Sum.inl (Sum.inl x)) = -Z.ofLp (Sum.inl (Sum.inl ⟨M, Nat.lt_succ_self M⟩)) := by
      rw [Finset.sum_eq_single ⟨M, Nat.lt_succ_self M⟩]
      · simp
      · intro x _ hx; simp [show (x : ℕ) ≠ M from fun h0 ↦ hx (Fin.ext h0)]
      · simp
    simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inr, Sum.elim_inl, WithLp.ofLp_add,
      Pi.add_apply, nlLift, nlEmbed, FunLike.coe_smul, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      Matrix.transpose_apply, Matrix.neg_apply, firstNodeVec_apply,
      lastNodeVec_apply, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
    rw [h0, hM]; ring
  · simp [rolloutResidual, nlLift, nlEmbed, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type]; ring

/-- The rollout residual depends on the previous state `Z` only through `Pᵀ Z`. -/
theorem rolloutResidual_eq_of_interface (M : ℕ) (h : ℝ) {P : Type*}
    (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M))
    (X Z : RolloutState M) (θ : P) :
    rolloutResidual M h nHat X Z θ =
      matCLM (jacobianBase M h) X -
        matCLM (mortarLift M) (matCLM (interfaceProj M)ᵀ Z) +
        nlLift M h (nHat (projU M X) (projJ M X) θ) := by
  rw [rolloutResidual_eq_affine_add_nonlinear,
    couplingMat_eq_neg_mortarLift_mul_interfaceProj_transpose, matCLM_neg, matCLM_mul]
  simp [sub_eq_add_neg]

/-- Exact equivalence between the Appendix B rollout residual `rolloutResidual M h nHat X Z θ = 0`
and the Section 4 mixed Galerkin system `IsMixedGalerkinStep` with negated forcing `-nHat`
together with nodal flux and mortar interface continuity. -/
theorem rolloutResidual_eq_zero_iff_isMixedGalerkinStep (M : ℕ) (h : ℝ) {P : Type*}
    (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M))
    (X Z : RolloutState M) (θ : P) :
    rolloutResidual M h nHat X Z θ = 0 ↔
      IsMixedGalerkinStep M h (projJ M X).ofLp (projU M X).ofLp
        (X.ofLp (Sum.inr (Sum.inr ()))) (X.ofLp (Sum.inr (Sum.inl ())))
        (-(nHat (projU M X) (projJ M X) θ).ofLp) ∧
      (projJ M X).ofLp ⟨0, Nat.succ_pos M⟩ = (projJ M Z).ofLp ⟨M, Nat.lt_succ_self M⟩ ∧
      X.ofLp (Sum.inr (Sum.inr ())) = Z.ofLp (Sum.inr (Sum.inl ())) := by
  constructor
  · intro hzero
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · ext r
      have hr := congrArg (fun v : RolloutState M ↦ v.ofLp (Sum.inl (Sum.inl r))) hzero
      simpa [rolloutResidual, eLast_apply, eFirst_apply] using hr
    · ext a
      have ha := congrArg (fun v : RolloutState M ↦ v.ofLp (Sum.inl (Sum.inr a))) hzero
      simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr,
        WithLp.ofLp_zero, Pi.zero_apply] at ha
      rw [Matrix.mulVec_neg]
      simp only [Pi.neg_apply]
      linarith
    · have hj := congrArg (fun v : RolloutState M ↦ v.ofLp (Sum.inr (Sum.inl ()))) hzero
      simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inr, Sum.elim_inl,
        WithLp.ofLp_zero, Pi.zero_apply] at hj
      exact sub_eq_zero.mp hj
    · have hl := congrArg (fun v : RolloutState M ↦ v.ofLp (Sum.inr (Sum.inr ()))) hzero
      simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inr,
        WithLp.ofLp_zero, Pi.zero_apply] at hl
      exact sub_eq_zero.mp hl
  · rintro ⟨⟨hflux, hmom⟩, hj, hl⟩
    ext i
    rcases i with (r | a) | (⟨⟩ | ⟨⟩)
    · have hr := congrArg (fun v ↦ v r) hflux
      simpa [rolloutResidual, eLast_apply, eFirst_apply] using hr
    · have ha := congrArg (fun v ↦ v a) hmom
      simp only [Matrix.mulVec_neg, Pi.neg_apply] at ha
      simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr,
        WithLp.ofLp_zero, Pi.zero_apply]
      linarith
    · simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inr, Sum.elim_inl,
        WithLp.ofLp_zero, Pi.zero_apply]
      exact sub_eq_zero.mpr hj
    · simp only [rolloutResidual, WithLp.ofLp_toLp, Sum.elim_inr,
        WithLp.ofLp_zero, Pi.zero_apply]
      exact sub_eq_zero.mpr hl

/-- Exact strict Fréchet derivative of `((Z, θ), X) ↦ H(X; Z, θ)` with
`∂_X H = J + h N_i`, `∂_Z H = K`, and `∂_θ H = R_i`. -/
theorem hasStrictFDerivAt_rolloutResidual {M : ℕ} (h : ℝ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M)}
    {X₀ Z₀ : RolloutState M} {θ₀ : P}
    {dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ} {dNdu : Matrix (Fin M) (Fin M) ℝ}
    {dNdθ : P →L[ℝ] EuclideanSpace ℝ (Fin M)}
    (hnHat : HasStrictFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1))) × P ↦
        nHat p.1.1 p.1.2 p.2)
      (((matCLM dNdu).coprod (matCLM dNdJ)).coprod dNdθ)
      ((projU M X₀, projJ M X₀), θ₀)) :
    HasStrictFDerivAt
      (fun p : (RolloutState M × P) × RolloutState M ↦ rolloutResidual M h nHat p.2 p.1.1 p.1.2)
      (((matCLM (couplingMat M)).coprod ((nlLift M h).comp dNdθ)).coprod
        (matCLM (jacobianBase M h + h • perturbMat dNdJ dNdu)))
      ((Z₀, θ₀), X₀) := by
  have heq : (fun p : (RolloutState M × P) × RolloutState M ↦
        rolloutResidual M h nHat p.2 p.1.1 p.1.2) =
      (fun p ↦ matCLM (jacobianBase M h) p.2 + matCLM (couplingMat M) p.1.1 +
        nlLift M h (nHat (projU M p.2) (projJ M p.2) p.1.2)) := by
    ext p i; rw [rolloutResidual_eq_affine_add_nonlinear]
  rw [heq]
  set pSnd := ContinuousLinearMap.snd ℝ (RolloutState M × P) (RolloutState M)
  set pFst := ContinuousLinearMap.fst ℝ (RolloutState M × P) (RolloutState M)
  set gCLM := (((projU M).comp pSnd).prod ((projJ M).comp pSnd)).prod
    ((ContinuousLinearMap.snd ℝ (RolloutState M) P).comp pFst)
  have h1 := ((matCLM (jacobianBase M h)).comp pSnd).hasStrictFDerivAt (x := ((Z₀, θ₀), X₀))
  have h2 := ((matCLM (couplingMat M)).comp
    ((ContinuousLinearMap.fst ℝ (RolloutState M) P).comp pFst)).hasStrictFDerivAt
      (x := ((Z₀, θ₀), X₀))
  have h3 := (nlLift M h).hasStrictFDerivAt.comp ((Z₀, θ₀), X₀)
    (hnHat.comp ((Z₀, θ₀), X₀) gCLM.hasStrictFDerivAt)
  have hadd := (h1.add h2).add h3
  have hderiv_eq :
      ((matCLM (couplingMat M)).coprod ((nlLift M h).comp dNdθ)).coprod
        (matCLM (jacobianBase M h + h • perturbMat dNdJ dNdu)) =
      (matCLM (jacobianBase M h)).comp pSnd +
        (matCLM (couplingMat M)).comp
          ((ContinuousLinearMap.fst ℝ (RolloutState M) P).comp pFst) +
        (nlLift M h).comp ((((matCLM dNdu).coprod (matCLM dNdJ)).coprod dNdθ).comp gCLM) :=
    ContinuousLinearMap.ext fun ⟨⟨dZ, dθ⟩, dX⟩ ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
      simp [pSnd, pFst, gCLM, matCLM_add, matCLM_smul, matCLM_perturbMat, nlLift]; ring
  rw [hderiv_eq]
  exact hadd

/-- Implicit differentiation of a single rollout step (`main_ncs.tex:458-480`):
when `J_i = J + h N_i` is invertible, `H(X; Z, θ) = 0` implicitly defines a strictly
differentiable map `F(Z, θ)` near `(Z₀, θ₀)` whose interface restriction
`Φ(y, θ) = Pᵀ F(P y, θ)` has derivative `∂_y Φ = Pᵀ J_i⁻¹ Q` and `∂_θ Φ = - Pᵀ J_i⁻¹ R_i`. -/
theorem implicit_rollout_step_fderiv {M : ℕ} (h : ℝ)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M)}
    {X₀ Z₀ : RolloutState M} {θ₀ : P}
    {dNdJ : Matrix (Fin M) (Fin (M + 1)) ℝ} {dNdu : Matrix (Fin M) (Fin M) ℝ}
    {dNdθ : P →L[ℝ] EuclideanSpace ℝ (Fin M)}
    (hres : rolloutResidual M h nHat X₀ Z₀ θ₀ = 0)
    (hnHat : HasStrictFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1))) × P ↦
        nHat p.1.1 p.1.2 p.2)
      (((matCLM dNdu).coprod (matCLM dNdJ)).coprod dNdθ)
      ((projU M X₀, projJ M X₀), θ₀))
    (hJi : IsUnit (jacobianBase M h + h • perturbMat dNdJ dNdu)) :
    let J_i := jacobianBase M h + h • perturbMat dNdJ dNdu
    let R_i := (nlLift M h).comp dNdθ
    ∃ F : RolloutState M × P → RolloutState M,
      F (Z₀, θ₀) = X₀ ∧
      (∀ᶠ p in 𝓝 ((Z₀, θ₀), X₀),
        rolloutResidual M h nHat p.2 p.1.1 p.1.2 = 0 ↔ F p.1 = p.2) ∧
      (∀ᶠ zθ in 𝓝 (Z₀, θ₀), rolloutResidual M h nHat (F zθ) zθ.1 zθ.2 = 0) ∧
      HasStrictFDerivAt F
        (-((matCLM J_i⁻¹).comp ((matCLM (couplingMat M)).coprod R_i))) (Z₀, θ₀) ∧
      ∀ y₀ : InterfaceState, Z₀ = matCLM (interfaceProj M) y₀ →
        HasStrictFDerivAt
          (fun p : InterfaceState × P ↦
            matCLM (interfaceProj M)ᵀ (F (matCLM (interfaceProj M) p.1, p.2)))
          ((matCLM ((interfaceProj M)ᵀ * J_i⁻¹ * mortarLift M)).coprod
            (-((matCLM ((interfaceProj M)ᵀ * J_i⁻¹)).comp R_i)))
          (y₀, θ₀) := by
  intro J_i R_i
  have hH := hasStrictFDerivAt_rolloutResidual (Z₀ := Z₀) h hnHat
  set f' := ((matCLM (couplingMat M)).coprod R_i).coprod (matCLM J_i)
  have hinr : f'.comp (ContinuousLinearMap.inr ℝ (RolloutState M × P) (RolloutState M)) =
      matCLM J_i := by ext x i; simp [f']
  have hinl : f'.comp (ContinuousLinearMap.inl ℝ (RolloutState M × P) (RolloutState M)) =
      (matCLM (couplingMat M)).coprod R_i := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by simp [f']
  have ⟨hinv, hinv_eq⟩ := matCLM_isInvertible_of_isUnit hJi
  have hif₂ :
      (f'.comp (ContinuousLinearMap.inr ℝ (RolloutState M × P) (RolloutState M))).IsInvertible := by
    rwa [hinr]
  have hderiv := hH.hasStrictFDerivAt_implicitFunctionOfProdDomain hif₂
  rw [hinr, hinl, hinv_eq] at hderiv
  refine ⟨hH.implicitFunctionOfProdDomain hif₂,
    (hH.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂).self_of_nhds.mp rfl,
    ?_, ?_, hderiv, ?_⟩
  · filter_upwards [hH.eventually_apply_eq_iff_implicitFunctionOfProdDomain hif₂] with p hp
    simpa [hres] using hp
  · filter_upwards [hH.eventually_apply_implicitFunctionOfProdDomain hif₂] with zθ hzθ
    simpa [hres] using hzθ
  · intro y₀ hy₀
    set liftCLM := ((matCLM (interfaceProj M)).comp
      (ContinuousLinearMap.fst ℝ InterfaceState P)).prod
      (ContinuousLinearMap.snd ℝ InterfaceState P)
    have hderiv' : HasStrictFDerivAt (hH.implicitFunctionOfProdDomain hif₂)
        (-((matCLM J_i⁻¹).comp ((matCLM (couplingMat M)).coprod R_i)))
        (matCLM (interfaceProj M) y₀, θ₀) := by rwa [← hy₀]
    have hcomp := (matCLM (interfaceProj M)ᵀ).hasStrictFDerivAt.comp (y₀, θ₀)
      (hderiv'.comp (y₀, θ₀) liftCLM.hasStrictFDerivAt)
    have hD_eq :
        (matCLM ((interfaceProj M)ᵀ * J_i⁻¹ * mortarLift M)).coprod
          (-((matCLM ((interfaceProj M)ᵀ * J_i⁻¹)).comp R_i)) =
        (matCLM (interfaceProj M)ᵀ).comp
          ((-((matCLM J_i⁻¹).comp ((matCLM (couplingMat M)).coprod R_i))).comp liftCLM) :=
      ContinuousLinearMap.ext fun ⟨dy, dθ⟩ ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        have hmul1 : (interfaceProj M)ᵀ * J_i⁻¹ * mortarLift M =
            -((interfaceProj M)ᵀ * (J_i⁻¹ * (couplingMat M * interfaceProj M))) := by
          rw [couplingMat_mul_interfaceProj M, Matrix.mul_neg, Matrix.mul_neg, neg_neg,
            Matrix.mul_assoc]
        simp [liftCLM, hmul1, matCLM_neg, matCLM_mul]; ring
    rw [hD_eq]
    exact hcomp

/-! ### Recursive Parameter Sensitivity Unrolling (Eq. (9)) -/

/-- Recursive parameter sensitivity `∂y_N / ∂θ`:
`S 0 = 0` and `S (i + 1) = A (i + 1) ∘L S i - B (i + 1)`. -/
def rolloutSensitivity {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] :
    ℕ → (ℕ → (InterfaceState →L[ℝ] InterfaceState)) →
      (ℕ → (P →L[ℝ] InterfaceState)) → (P →L[ℝ] InterfaceState)
  | 0, _, _ => 0
  | i + 1, A, B => (A (i + 1)).comp (rolloutSensitivity i A B) - B (i + 1)

theorem rolloutSensitivity_eq_zero {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : ℕ → (InterfaceState →L[ℝ] InterfaceState)) (B : ℕ → (P →L[ℝ] InterfaceState)) :
    rolloutSensitivity 0 A B = 0 := by
  unfold rolloutSensitivity; rfl

theorem rolloutSensitivity_eq_succ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (i : ℕ) (A : ℕ → (InterfaceState →L[ℝ] InterfaceState))
    (B : ℕ → (P →L[ℝ] InterfaceState)) :
    rolloutSensitivity (i + 1) A B =
      (A (i + 1)).comp (rolloutSensitivity i A B) - B (i + 1) := by
  simp only [rolloutSensitivity]

/-- Ordered propagator product `A N ∘L ... ∘L A (k + 1)` (identity for `N ≤ k`). -/
def suffixProd (A : ℕ → (InterfaceState →L[ℝ] InterfaceState)) (k : ℕ) :
    ℕ → (InterfaceState →L[ℝ] InterfaceState)
  | 0 => ContinuousLinearMap.id ℝ InterfaceState
  | n + 1 =>
    if k ≤ n then (A (n + 1)).comp (suffixProd A k n) else ContinuousLinearMap.id ℝ InterfaceState

theorem suffixProd_eq_zero (A : ℕ → (InterfaceState →L[ℝ] InterfaceState)) (k : ℕ) :
    suffixProd A k 0 = ContinuousLinearMap.id ℝ InterfaceState := by
  unfold suffixProd; rfl

theorem suffixProd_eq_succ (A : ℕ → (InterfaceState →L[ℝ] InterfaceState)) (k n : ℕ) :
    suffixProd A k (n + 1) =
      if k ≤ n then (A (n + 1)).comp (suffixProd A k n)
      else ContinuousLinearMap.id ℝ InterfaceState := by
  simp only [suffixProd]

/-- Exact unrolling of the recursive parameter sensitivity (Eq. (9)). -/
theorem rollout_sensitivity_unroll {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (N : ℕ) (A : ℕ → (InterfaceState →L[ℝ] InterfaceState))
    (B : ℕ → (P →L[ℝ] InterfaceState)) :
    rolloutSensitivity N A B =
      -∑ i ∈ Finset.range N, (suffixProd A (i + 1) N).comp (B (i + 1)) := by
  induction N with
  | zero => simp [rolloutSensitivity]
  | succ N ih =>
    rw [rolloutSensitivity, ih, Finset.sum_range_succ, neg_add_rev, add_comm]
    have htop : suffixProd A (N + 1) (N + 1) = ContinuousLinearMap.id ℝ InterfaceState := by
      simp [suffixProd]
    have htop' : suffixProd A (1 + N) (1 + N) = ContinuousLinearMap.id ℝ InterfaceState := by
      simpa [add_comm] using htop
    rw [htop', ContinuousLinearMap.id_comp, sub_eq_add_neg, add_comm]
    congr 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, neg_apply, sum_apply, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
    have hsp : suffixProd A (j + 1) (1 + N) = (A (1 + N)).comp (suffixProd A (j + 1) N) := by
      rw [add_comm 1 N]; simp [suffixProd, hjN]
    rw [hsp]; rfl

/-- Operator norm bound for the recursive sensitivity under uniform step bounds `α, β`. -/
theorem norm_rolloutSensitivity_le {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (N : ℕ) {α β : ℝ} (hα : 0 ≤ α)
    (A : ℕ → (InterfaceState →L[ℝ] InterfaceState)) (B : ℕ → (P →L[ℝ] InterfaceState))
    (hA : ∀ i < N, ‖A (i + 1)‖ ≤ α) (hB : ∀ i < N, ‖B (i + 1)‖ ≤ β) :
    ‖rolloutSensitivity N A B‖ ≤ β * ∑ k ∈ Finset.range N, α ^ k := by
  induction N with
  | zero => simp [rolloutSensitivity]
  | succ N ih =>
    have ihN := ih (fun i hi ↦ hA i (Nat.lt_succ_of_lt hi)) (fun i hi ↦ hB i (Nat.lt_succ_of_lt hi))
    have hAN := hA N (Nat.lt_succ_self N); have hBN := hB N (Nat.lt_succ_self N)
    rw [rolloutSensitivity, Finset.sum_range_succ']
    calc ‖(A (N + 1)).comp (rolloutSensitivity N A B) - B (N + 1)‖
        ≤ ‖(A (N + 1)).comp (rolloutSensitivity N A B)‖ + ‖B (N + 1)‖ := norm_sub_le _ _
      _ ≤ ‖A (N + 1)‖ * ‖rolloutSensitivity N A B‖ + ‖B (N + 1)‖ := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ α * (β * ∑ k ∈ Finset.range N, α ^ k) + β := by gcongr
      _ = β * ((∑ k ∈ Finset.range N, α ^ (k + 1)) + α ^ 0) := by
          simp only [pow_succ', ← Finset.mul_sum, pow_zero]; ring

/-! ### Perturbed Jacobian Invertibility and Interface Norm Bounds (Lemma 8) -/

/-- Explicit upper bound constant `K_J(M) = (2M + 3)(M + 1)` on `‖J⁻¹‖` for `0 ≤ h ≤ 1`. -/
def jacobianBaseInvBound (M : ℕ) : ℝ := (2 * (M : ℝ) + 3) * ((M : ℝ) + 1)

theorem jacobianBaseInvBound_def (M : ℕ) :
    jacobianBaseInvBound M = (2 * (M : ℝ) + 3) * ((M : ℝ) + 1) := by
  unfold jacobianBaseInvBound; rfl

private lemma jacobianBaseInvBound_pos (M : ℕ) : 0 < jacobianBaseInvBound M := by
  unfold jacobianBaseInvBound; positivity

/-- Perturbation-size threshold `h_0(M, B_N) = min 1 (1 / (2 K_J(M) B_N + 1)) > 0`. -/
def perturbStepThreshold (M : ℕ) (B_N : ℝ) : ℝ :=
  min 1 (1 / (2 * jacobianBaseInvBound M * B_N + 1))

theorem perturbStepThreshold_def (M : ℕ) (B_N : ℝ) :
    perturbStepThreshold M B_N = min 1 (1 / (2 * jacobianBaseInvBound M * B_N + 1)) := by
  unfold perturbStepThreshold; rfl

theorem perturbStepThreshold_pos (M : ℕ) {B_N : ℝ} (hBN : 0 ≤ B_N) :
    0 < perturbStepThreshold M B_N := by
  have hKJ := jacobianBaseInvBound_pos M
  unfold perturbStepThreshold; exact lt_min zero_lt_one (by positivity)

private lemma one_add_unit_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1 / 2) :
    let hlt : ‖-T‖ < 1 := by rw [norm_neg]; linarith
    let u := Units.oneSub (-T) hlt
    u.val = 1 + T ∧ ‖u.inv‖ ≤ 2 ∧ ‖u.inv - 1‖ ≤ 2 * ‖T‖ := by
  intro hlt u
  have hu_val : u.val = 1 + T := by simp [u, Units.val_oneSub]
  have hinv_eq : u.inv = 1 - T * u.inv := by
    have hmul : (1 + T) * u.inv = 1 := by rw [← hu_val]; exact u.val_inv
    rw [add_mul, one_mul] at hmul; exact eq_sub_of_add_eq hmul
  have hnorm_inv : ‖u.inv‖ ≤ 2 := by
    have h1 : ‖u.inv‖ ≤ 1 + ‖T‖ * ‖u.inv‖ := by
      calc ‖u.inv‖ = ‖1 - T * u.inv‖ := by conv_lhs => rw [hinv_eq]
        _ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖T * u.inv‖ := norm_sub_le _ _
        _ ≤ 1 + ‖T‖ * ‖u.inv‖ := by
            gcongr
            · exact ContinuousLinearMap.norm_id_le
            · exact norm_mul_le _ _
    linarith [mul_le_mul_of_nonneg_right hT (norm_nonneg u.inv)]
  have hnorm_diff : ‖u.inv - 1‖ ≤ 2 * ‖T‖ := by
    have hdiff : u.inv - 1 = -(T * u.inv) := by
      conv_lhs => rw [hinv_eq]
      abel
    calc ‖u.inv - 1‖ = ‖T * u.inv‖ := by rw [hdiff, norm_neg]
      _ ≤ ‖T‖ * ‖u.inv‖ := norm_mul_le _ _
      _ ≤ ‖T‖ * 2 := mul_le_mul_of_nonneg_left hnorm_inv (norm_nonneg _)
      _ = 2 * ‖T‖ := by ring
  exact ⟨hu_val, hnorm_inv, hnorm_diff⟩

private lemma perturbed_jacobian_factorization (M : ℕ) {B_N h : ℝ} (hBN : 0 ≤ B_N) (hh0 : 0 < h)
    (hh : h ≤ perturbStepThreshold M B_N)
    {N_i : Matrix (BlockIdx M) (BlockIdx M) ℝ} (hN : ‖matCLM N_i‖ ≤ B_N) :
    let J_i := jacobianBase M h + h • N_i
    IsUnit J_i ∧ ∃ u : (RolloutState M →L[ℝ] RolloutState M)ˣ,
      matCLM J_i⁻¹ = (matCLM (jacobianBaseInv M h)).comp u.inv ∧
      ‖u.inv‖ ≤ 2 ∧ ‖u.inv - 1‖ ≤ 2 * (h * (B_N * jacobianBaseInvBound M)) := by
  intro J_i
  have hh1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have hh2 : h ≤ 1 / (2 * jacobianBaseInvBound M * B_N + 1) := hh.trans (min_le_right _ _)
  have hKJ_pos := jacobianBaseInvBound_pos M
  set E_mat : Matrix (BlockIdx M) (BlockIdx M) ℝ := h • (N_i * jacobianBaseInv M h)
  have hE_bound : ‖matCLM E_mat‖ ≤ h * (B_N * jacobianBaseInvBound M) := by
    rw [matCLM_smul, norm_smul, Real.norm_of_nonneg hh0.le, matCLM_mul]
    calc h * ‖(matCLM N_i).comp (matCLM (jacobianBaseInv M h))‖
        ≤ h * (‖matCLM N_i‖ * ‖matCLM (jacobianBaseInv M h)‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ h * (B_N * jacobianBaseInvBound M) := by
          gcongr; exact norm_jacobianBaseInv_le M hh0.le hh1
  have hE_half : ‖matCLM E_mat‖ ≤ 1 / 2 := by
    have hden : 0 < 2 * jacobianBaseInvBound M * B_N + 1 := by positivity
    linarith [(le_div_iff₀ hden).mp hh2]
  obtain ⟨hu_val, hu_inv, hu_diff⟩ := one_add_unit_bounds hE_half
  set hlt : ‖-matCLM E_mat‖ < 1 := by rw [norm_neg]; linarith
  set u := Units.oneSub (-matCLM E_mat) hlt
  have ⟨h1E_unit, h1E_inv⟩ :=
    isUnit_of_matCLM_unit (A := 1 + E_mat) u (by rw [matCLM_add, matCLM_one]; exact hu_val.symm)
  have hfac : J_i = (1 + E_mat) * jacobianBase M h := by
    simp only [J_i, E_mat, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      jacobianBaseInv_mul, Matrix.mul_one]
  have hJi_unit : IsUnit J_i := by rw [hfac]; exact h1E_unit.mul (isUnit_jacobianBase M h)
  have hJi_inv : J_i⁻¹ = jacobianBaseInv M h * (1 + E_mat)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    have hdet : IsUnit (1 + E_mat).det := (Matrix.isUnit_iff_isUnit_det _).mp h1E_unit
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc (jacobianBase M h), jacobianBase_mul_inv,
      one_mul, Matrix.mul_nonsing_inv _ hdet]
  exact ⟨hJi_unit, u, by rw [hJi_inv, matCLM_mul, h1E_inv], hu_inv,
    hu_diff.trans (mul_le_mul_of_nonneg_left hE_bound zero_le_two)⟩

/-- Invertibility of the perturbed Jacobian `J_i = J + h N_i` for `0 < h ≤ h_0(M, B_N)`. -/
theorem perturbed_jacobian_isUnit (M : ℕ) {B_N h : ℝ} (hBN : 0 ≤ B_N) (hh0 : 0 < h)
    (hh : h ≤ perturbStepThreshold M B_N)
    {N_i : Matrix (BlockIdx M) (BlockIdx M) ℝ} (hN : ‖matCLM N_i‖ ≤ B_N) :
    IsUnit (jacobianBase M h + h • N_i) :=
  (perturbed_jacobian_factorization M hBN hh0 hh hN).1

/-- Perturbed interface operator norm bounds (Lemma 8, `main_ncs.tex:576-581`):
`‖Pᵀ J_i⁻¹‖ ≤ C_1 h^{-1/2}` and `‖Pᵀ J_i⁻¹ Q‖ ≤ 1 + c h` with `C_1, c > 0` independent of `h, N`. -/
theorem perturbed_interface_bounds {M : ℕ} (hM : 0 < M) {B_N : ℝ} (hBN : 0 ≤ B_N) :
    let h_0 := perturbStepThreshold M B_N
    let C_1 := 2 * Real.sqrt (2 * (M : ℝ) + 3 + (M : ℝ) ^ 3 + (M : ℝ) ^ 2)
    let c := (M : ℝ) + 2 * (jacobianBaseInvBound M) ^ 2 * B_N
    0 < h_0 ∧ 0 < C_1 ∧ 0 < c ∧
    ∀ {h : ℝ}, 0 < h → h ≤ h_0 →
      ∀ (N_i : Matrix (BlockIdx M) (BlockIdx M) ℝ), ‖matCLM N_i‖ ≤ B_N →
        let J_i := jacobianBase M h + h • N_i
        IsUnit J_i ∧
        ‖matCLM ((interfaceProj M)ᵀ * J_i⁻¹)‖ ≤ C_1 * h ^ (-(1 / 2 : ℝ)) ∧
        ‖matCLM ((interfaceProj M)ᵀ * J_i⁻¹ * mortarLift M)‖ ≤ 1 + c * h := by
  intro h_0 C_1 c
  have hKJ_pos := jacobianBaseInvBound_pos M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨perturbStepThreshold_pos M hBN, by positivity, by positivity, fun {h} hh0 hh N_i hN ↦ ?_⟩
  intro J_i
  have hh1 : h ≤ 1 := hh.trans (min_le_left _ _)
  obtain ⟨hJi_unit, u, hJi_inv, hu_inv, hu_diff⟩ :=
    perturbed_jacobian_factorization M hBN hh0 hh hN
  have hPtJinv : matCLM ((interfaceProj M)ᵀ * J_i⁻¹) =
      (matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)).comp u.inv := by
    rw [matCLM_mul, hJi_inv, ← ContinuousLinearMap.comp_assoc, ← matCLM_mul]
  refine ⟨hJi_unit, ?_, ?_⟩
  · rw [hPtJinv]
    calc ‖(matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)).comp u.inv‖
        ≤ ‖matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)‖ * ‖u.inv‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (Real.sqrt (2 * (M : ℝ) + 3 + (M : ℝ) ^ 3 + (M : ℝ) ^ 2) * h ^ (-(1 / 2 : ℝ))) * 2 := by
          gcongr; exact norm_interfaceProj_mul_inv_le M hh0 hh1
      _ = C_1 * h ^ (-(1 / 2 : ℝ)) := by dsimp [C_1]; ring
  · have hsplit : matCLM ((interfaceProj M)ᵀ * J_i⁻¹ * mortarLift M) =
        matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M) +
        (matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)).comp
          ((u.inv - 1).comp (matCLM (mortarLift M))) := by
      rw [matCLM_mul, hPtJinv]; ext x i
      simp [matCLM_mul, sub_eq_add_neg]
    have hPJinv : ‖matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)‖ ≤ jacobianBaseInvBound M := by
      rw [matCLM_mul]; unfold jacobianBaseInvBound
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
        simpa [one_mul] using mul_le_mul (norm_interfaceProj_transpose_le M)
          (norm_jacobianBaseInv_le M hh0.le hh1) (norm_nonneg _) zero_le_one
    rw [hsplit]
    calc ‖matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M) +
            (matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)).comp
              ((u.inv - 1).comp (matCLM (mortarLift M)))‖
        ≤ ‖matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h * mortarLift M)‖ +
            ‖(matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)).comp
              ((u.inv - 1).comp (matCLM (mortarLift M)))‖ := norm_add_le _ _
      _ ≤ (1 + (M : ℝ) * h) + ‖matCLM ((interfaceProj M)ᵀ * jacobianBaseInv M h)‖ *
            (‖u.inv - 1‖ * ‖matCLM (mortarLift M)‖) := by
          gcongr
          · exact norm_interfacePropagator_le M hh0.le
          · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (1 + (M : ℝ) * h) +
            jacobianBaseInvBound M * ((2 * (h * (B_N * jacobianBaseInvBound M))) * 1) := by
          gcongr; exact norm_mortarLift_le M
      _ = 1 + c * h := by dsimp [c]; ring

/-! ### Uniform Boundedness of Transformer Gradients (Theorem 4) -/

private lemma geom_sum_one_add_mul_le_exp {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 + c * h) ^ k ≤
      (c * h)⁻¹ * (Real.exp (c * ((N : ℝ) * h)) - 1) := by
  have hch : 0 < c * h := mul_pos hc hh
  rw [geom_sum_eq (by linarith : 1 + c * h ≠ 1)]
  have hpow : (1 + c * h) ^ N ≤ Real.exp (c * ((N : ℝ) * h)) := by
    calc (1 + c * h) ^ N ≤ (Real.exp (c * h)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (c * h)]) N
      _ = Real.exp ((N : ℝ) * (c * h)) := (Real.exp_nat_mul (c * h) N).symm
      _ = Real.exp (c * ((N : ℝ) * h)) := by ring_nf
  rw [show 1 + c * h - 1 = c * h by ring, div_eq_inv_mul]; gcongr

private lemma sensitivity_exp_bound {C_1 c h R_max T : ℝ} {M N : ℕ}
    (hC1 : 0 ≤ C_1) (hc : 0 < c) (hh : 0 < h) (hR : 0 ≤ R_max) (hM : 0 < M)
    (hT : T = (N : ℝ) * ((M : ℝ) * h)) :
    C_1 * h ^ (-(1 / 2 : ℝ)) * R_max * ∑ k ∈ Finset.range N, (1 + c * h) ^ k ≤
      (C_1 / c) * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hNh : c * ((N : ℝ) * h) = c * T / (M : ℝ) := by rw [hT]; field_simp [hM_ne]
  have hrpow : h ^ (-(1 / 2 : ℝ)) * h⁻¹ = h ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; norm_num
  calc C_1 * h ^ (-(1 / 2 : ℝ)) * R_max * ∑ k ∈ Finset.range N, (1 + c * h) ^ k
      ≤ C_1 * h ^ (-(1 / 2 : ℝ)) * R_max * ((c * h)⁻¹ * (Real.exp (c * ((N : ℝ) * h)) - 1)) := by
        gcongr; exact geom_sum_one_add_mul_le_exp hc hh N
    _ = (C_1 / c) * (h ^ (-(1 / 2 : ℝ)) * h⁻¹) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
        rw [hNh, mul_inv, div_eq_mul_inv]; ring
    _ = (C_1 / c) * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by rw [hrpow]

/-- Uniform boundedness of transformer gradients under long rollouts (Theorem 4,
`main_ncs.tex:264-276`):
for the inf-sup stable `(dgP_0, P_1)` pair (`discrete_inf_sup_1d`) and uniformly bounded state
partials `(∂_J N_hat, ∂_u N_hat)`, there exist `C, c > 0` independent of `h`, `N`, `R_max` with
`‖∂y_N / ∂θ‖ ≤ C h^{-3/2} R_max (exp(c T / M) - 1)` for `T = N * (M * h)`. -/
theorem uniform_bounded_jacobian {M : ℕ} (hM : 0 < M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {B_J B_u : ℝ} (hBJ : 0 ≤ B_J) (hBu : 0 ≤ B_u) :
    ∃ C > 0, ∃ c > 0,
      ∀ {h : ℝ}, 0 < h → h ≤ perturbStepThreshold M (B_J + B_u) →
        ∀ (N : ℕ) {R_max : ℝ}, 0 ≤ R_max →
          ∀ (dNdJ : ℕ → Matrix (Fin M) (Fin (M + 1)) ℝ)
            (dNdu : ℕ → Matrix (Fin M) (Fin M) ℝ) (R_i : ℕ → (P →L[ℝ] RolloutState M)),
            (∀ i < N, ‖matCLM (dNdJ (i + 1))‖ ≤ B_J) →
            (∀ i < N, ‖matCLM (dNdu (i + 1))‖ ≤ B_u) →
            (∀ i < N, ‖R_i (i + 1)‖ ≤ R_max) →
            let J_i := fun k ↦ jacobianBase M h + h • perturbMat (dNdJ k) (dNdu k)
            let T := (N : ℝ) * ((M : ℝ) * h)
            (∀ i < N, IsUnit (J_i (i + 1))) ∧
            ‖rolloutSensitivity N
              (fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M))
              (fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k))‖ ≤
              C * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
  obtain ⟨_, hC1_pos, hc_pos, hbounds⟩ := perturbed_interface_bounds hM (add_nonneg hBJ hBu)
  set C_1 := 2 * Real.sqrt (2 * (M : ℝ) + 3 + (M : ℝ) ^ 3 + (M : ℝ) ^ 2)
  set c := (M : ℝ) + 2 * (jacobianBaseInvBound M) ^ 2 * (B_J + B_u)
  refine ⟨C_1 / c, div_pos hC1_pos hc_pos, c, hc_pos, ?_⟩
  intro h hh0 hh N R_max hR dNdJ dNdu R_i hJ hU hRi J_i T
  have hstep : ∀ i < N, IsUnit (J_i (i + 1)) ∧
      ‖matCLM ((interfaceProj M)ᵀ * (J_i (i + 1))⁻¹)‖ ≤ C_1 * h ^ (-(1 / 2 : ℝ)) ∧
      ‖matCLM ((interfaceProj M)ᵀ * (J_i (i + 1))⁻¹ * mortarLift M)‖ ≤ 1 + c * h := fun i hi ↦
    hbounds hh0 hh _ ((norm_matCLM_perturbMat_le _ _).trans (add_le_add (hJ i hi) (hU i hi)))
  refine ⟨fun i hi ↦ (hstep i hi).1, ?_⟩
  have hsens := norm_rolloutSensitivity_le N (α := 1 + c * h)
    (β := C_1 * h ^ (-(1 / 2 : ℝ)) * R_max) (by positivity)
    (fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M))
    (fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k))
    (fun i hi ↦ (hstep i hi).2.2)
    (fun i hi ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hstep i hi).2.1 (hRi i hi) (norm_nonneg _) (by positivity)))
  exact hsens.trans (sensitivity_exp_bound hC1_pos.le hc_pos hh0 hR hM rfl)

/-- Fixed-step gradient bound (`main_ncs.tex:278-280`, Remark 1 after Theorem 4):
for any fixed finite `h > 0`, explicit invertibility of each `J_i`, and uniform inverse bounds
`B_1, B_2`, there exist `C, c > 0` independent of `N` and `R_max` satisfying the same exponential
bound (with verified non-singular matrix inverses `J_i * J_i⁻¹ = 1`). -/
theorem uniform_bounded_jacobian_fixed_step {M : ℕ} (hM : 0 < M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {h B_1 B_2 : ℝ} (hh : 0 < h) (hB1 : 0 ≤ B_1) :
    ∃ C > 0, ∃ c > 0,
      ∀ (N : ℕ) {R_max : ℝ}, 0 ≤ R_max →
        ∀ (J_i : ℕ → Matrix (BlockIdx M) (BlockIdx M) ℝ) (R_i : ℕ → (P →L[ℝ] RolloutState M)),
          (∀ i < N, IsUnit (J_i (i + 1))) →
          (∀ i < N, ‖matCLM ((interfaceProj M)ᵀ * (J_i (i + 1))⁻¹)‖ ≤ B_1) →
          (∀ i < N, ‖matCLM ((interfaceProj M)ᵀ * (J_i (i + 1))⁻¹ * mortarLift M)‖ ≤ B_2) →
          (∀ i < N, ‖R_i (i + 1)‖ ≤ R_max) →
          let T := (N : ℝ) * ((M : ℝ) * h)
          (∀ i < N, J_i (i + 1) * (J_i (i + 1))⁻¹ = 1) ∧
          ‖rolloutSensitivity N
            (fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M))
            (fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k))‖ ≤
            C * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
  set c : ℝ := max 1 ((B_2 - 1) / h)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C_1 : ℝ := (B_1 + 1) * h ^ (1 / 2 : ℝ)
  have hC1_pos : 0 < C_1 := by positivity
  refine ⟨C_1 / c, div_pos hC1_pos hc_pos, c, hc_pos, ?_⟩
  intro N R_max hR J_i R_i hinv h1 h2 hRi T
  have hB2_le : B_2 ≤ 1 + c * h := by
    linarith [(div_le_iff₀ hh).mp (le_max_right 1 ((B_2 - 1) / h))]
  have hB1_le : B_1 ≤ C_1 * h ^ (-(1 / 2 : ℝ)) := by
    have hrpow : h ^ (1 / 2 : ℝ) * h ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hh]; norm_num
    have : C_1 * h ^ (-(1 / 2 : ℝ)) = B_1 + 1 := by dsimp [C_1]; rw [mul_assoc, hrpow, mul_one]
    linarith
  refine ⟨fun i hi ↦ Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hinv i hi)),
    ?_⟩
  have hsens := norm_rolloutSensitivity_le N (α := 1 + c * h)
    (β := C_1 * h ^ (-(1 / 2 : ℝ)) * R_max) (by positivity)
    (fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M))
    (fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k))
    (fun i hi ↦ (h2 i hi).trans hB2_le)
    (fun i hi ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((h1 i hi).trans hB1_le) (hRi i hi) (norm_nonneg _) (by positivity)))
  exact hsens.trans (sensitivity_exp_bound hC1_pos.le hc_pos hh hR hM rfl)

/-- Implicit differentiation across `N` rollout steps: whenever `H(Y_{i+1}(θ); Y_i(θ), θ) = 0`
and each `J_i = J + h N_i` is invertible at `θ₀`, the interface trace `y_N(θ) = Pᵀ Y_N(θ)`
has Fréchet derivative equal to `rolloutSensitivity N A_i B_i`. -/
theorem rollout_hasFDerivAt_sensitivity {M : ℕ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    (h : ℝ) (N : ℕ)
    {nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
      EuclideanSpace ℝ (Fin M)}
    {Y : ℕ → P → RolloutState M} {θ₀ : P}
    {dNdJ : ℕ → Matrix (Fin M) (Fin (M + 1)) ℝ}
    {dNdu : ℕ → Matrix (Fin M) (Fin M) ℝ}
    {dNdθ : ℕ → (P →L[ℝ] EuclideanSpace ℝ (Fin M))}
    (hy0 : HasFDerivAt (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y 0 θ))
      (0 : P →L[ℝ] InterfaceState) θ₀)
    (hcont : ∀ i < N, ContinuousAt (Y (i + 1)) θ₀)
    (hres : ∀ i < N, ∀ᶠ θ in 𝓝 θ₀,
      rolloutResidual M h nHat (Y (i + 1) θ) (Y i θ) θ = 0)
    (hnHat : ∀ i < N, HasStrictFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1))) × P ↦
        nHat p.1.1 p.1.2 p.2)
      (((matCLM (dNdu (i + 1))).coprod (matCLM (dNdJ (i + 1)))).coprod (dNdθ (i + 1)))
      ((projU M (Y (i + 1) θ₀), projJ M (Y (i + 1) θ₀)), θ₀))
    (hJi_unit : ∀ i < N,
      IsUnit (jacobianBase M h + h • perturbMat (dNdJ (i + 1)) (dNdu (i + 1)))) :
    let J_i := fun k ↦ jacobianBase M h + h • perturbMat (dNdJ k) (dNdu k)
    let R_i := fun k ↦ (nlLift M h).comp (dNdθ k)
    HasFDerivAt (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y N θ))
      (rolloutSensitivity N
        (fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M))
        (fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k))) θ₀ := by
  intro J_i R_i
  set A_i := fun k ↦ matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹ * mortarLift M)
  set B_i := fun k ↦ (matCLM ((interfaceProj M)ᵀ * (J_i k)⁻¹)).comp (R_i k)
  have hPtP : (interfaceProj M)ᵀ * interfaceProj M = 1 := by
    ext a b; rw [interfaceProj_def]
    rcases a with ⟨⟩ | ⟨⟩ <;> rcases b with ⟨⟩ | ⟨⟩
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply,
        Matrix.one_apply, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, lastNodeVec_apply]
      rw [Finset.sum_eq_single ⟨M, Nat.lt_succ_self M⟩]
      · simp
      · intro x _ hx; simp [show (x : ℕ) ≠ M from fun h0 ↦ hx (Fin.ext h0)]
      · simp
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hderiv : ∀ k ≤ N,
      HasFDerivAt (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y k θ))
        (rolloutSensitivity k A_i B_i) θ₀ := by
    intro k hk
    induction k with
    | zero => exact hy0
    | succ k ih =>
      have hkN : k < N := hk
      have ihk := ih (Nat.le_of_lt hkN)
      set yk : P → InterfaceState := fun θ ↦ matCLM (interfaceProj M)ᵀ (Y k θ)
      have hres_eq : ∀ᶠ θ in 𝓝 θ₀,
          rolloutResidual M h nHat (Y (k + 1) θ) (matCLM (interfaceProj M) (yk θ)) θ = 0 := by
        filter_upwards [hres k hkN] with θ hθ
        have hproj : matCLM (interfaceProj M)ᵀ (matCLM (interfaceProj M) (yk θ)) = yk θ := by
          rw [← ContinuousLinearMap.comp_apply, ← matCLM_mul, hPtP, matCLM_one]; rfl
        rw [rolloutResidual_eq_of_interface, hproj, ← rolloutResidual_eq_of_interface]; exact hθ
      obtain ⟨F, _, hF_iff, _, _, hΦ_deriv⟩ :=
        implicit_rollout_step_fderiv h hres_eq.self_of_nhds (hnHat k hkN) (hJi_unit k hkN)
      have hpair_cont : ContinuousAt
          (fun θ ↦ ((matCLM (interfaceProj M) (yk θ), θ), Y (k + 1) θ)) θ₀ :=
        (((matCLM (interfaceProj M)).continuous.continuousAt.comp ihk.continuousAt).prodMk
          continuousAt_id).prodMk (hcont k hkN)
      have hy_eq : (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y (k + 1) θ)) =ᶠ[𝓝 θ₀]
          (fun θ ↦ matCLM (interfaceProj M)ᵀ (F (matCLM (interfaceProj M) (yk θ), θ))) := by
        filter_upwards [hpair_cont.eventually hF_iff, hres_eq] with θ hiff h0
        rw [(hiff.mp h0).symm]
      have hcomp := (HasFDerivAt.comp (f := fun θ ↦ (yk θ, θ)) θ₀
        (hΦ_deriv (yk θ₀) rfl).hasFDerivAt
        (ihk.prodMk (hasFDerivAt_id θ₀))).congr_of_eventuallyEq hy_eq
      have hD_eq : rolloutSensitivity (k + 1) A_i B_i =
          ((matCLM ((interfaceProj M)ᵀ * (J_i (k + 1))⁻¹ * mortarLift M)).coprod
            (-((matCLM ((interfaceProj M)ᵀ * (J_i (k + 1))⁻¹)).comp (R_i (k + 1))))).comp
            ((rolloutSensitivity k A_i B_i).prod (ContinuousLinearMap.id ℝ P)) := by
        ext v i; simp [rolloutSensitivity, A_i, B_i, sub_eq_add_neg]
      rw [hD_eq]
      exact hcomp
  exact hderiv N le_rfl

/-- End-to-end uniform gradient bound for a genuine `N`-step rollout trajectory
`H(Y_i(θ); Y_{i-1}(θ), θ) = 0`, bounding `fderiv ℝ (fun θ ↦ Pᵀ Y_N(θ)) θ₀` directly. -/
theorem uniform_bounded_jacobian_end_to_end {M : ℕ} (hM : 0 < M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {B_J B_u : ℝ} (hBJ : 0 ≤ B_J) (hBu : 0 ≤ B_u) :
    ∃ C > 0, ∃ c > 0,
      ∀ {h : ℝ}, 0 < h → h ≤ perturbStepThreshold M (B_J + B_u) →
        ∀ (N : ℕ) {R_max : ℝ}, 0 ≤ R_max →
          ∀ (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
              EuclideanSpace ℝ (Fin M))
            (Y : ℕ → P → RolloutState M) (θ₀ : P)
            (dNdJ : ℕ → Matrix (Fin M) (Fin (M + 1)) ℝ)
            (dNdu : ℕ → Matrix (Fin M) (Fin M) ℝ)
            (dNdθ : ℕ → (P →L[ℝ] EuclideanSpace ℝ (Fin M))),
            (HasFDerivAt (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y 0 θ))
              (0 : P →L[ℝ] InterfaceState) θ₀) →
            (∀ i < N, ContinuousAt (Y (i + 1)) θ₀) →
            (∀ i < N, ∀ᶠ θ in 𝓝 θ₀,
              rolloutResidual M h nHat (Y (i + 1) θ) (Y i θ) θ = 0) →
            (∀ i < N, HasStrictFDerivAt
              (fun p : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1))) × P ↦
                nHat p.1.1 p.1.2 p.2)
              (((matCLM (dNdu (i + 1))).coprod (matCLM (dNdJ (i + 1)))).coprod (dNdθ (i + 1)))
              ((projU M (Y (i + 1) θ₀), projJ M (Y (i + 1) θ₀)), θ₀)) →
            (∀ i < N, ‖matCLM (dNdJ (i + 1))‖ ≤ B_J) →
            (∀ i < N, ‖matCLM (dNdu (i + 1))‖ ≤ B_u) →
            (∀ i < N, ‖(nlLift M h).comp (dNdθ (i + 1))‖ ≤ R_max) →
            let yN : P → InterfaceState := fun θ ↦ matCLM (interfaceProj M)ᵀ (Y N θ)
            let T := (N : ℝ) * ((M : ℝ) * h)
            DifferentiableAt ℝ yN θ₀ ∧
            ‖fderiv ℝ yN θ₀‖ ≤
              C * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
  obtain ⟨C, hC_pos, c, hc_pos, hmain⟩ := uniform_bounded_jacobian hM (P := P) hBJ hBu
  refine ⟨C, hC_pos, c, hc_pos, ?_⟩
  intro h hh0 hh N R_max hR nHat Y θ₀ dNdJ dNdu dNdθ hy0 hcont hres hnHat hJ hU hRi yN T
  set R_i := fun k ↦ (nlLift M h).comp (dNdθ k)
  obtain ⟨hJi_unit, hbound⟩ := hmain hh0 hh N hR dNdJ dNdu R_i hJ hU hRi
  have hN_deriv := rollout_hasFDerivAt_sensitivity h N hy0 hcont hres hnHat hJi_unit
  exact ⟨hN_deriv.differentiableAt, by rw [hN_deriv.fderiv]; exact hbound⟩

/-- End-to-end fixed-step uniform gradient bound (`main_ncs.tex:278-280`, Remark after
Theorem 4): for any fixed finite `h > 0`, explicit invertibility of each `J_i`, and
uniform inverse bounds `B_1, B_2`, there exist `C, c > 0` independent of `N` and `R_max` such that
`y_N(θ) = Pᵀ Y_N(θ)` satisfies the same `N`-independent exponential gradient bound. -/
theorem uniform_bounded_jacobian_fixed_step_end_to_end {M : ℕ} (hM : 0 < M)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {h B_1 B_2 : ℝ} (hh : 0 < h) (hB1 : 0 ≤ B_1) :
    ∃ C > 0, ∃ c > 0,
      ∀ (N : ℕ) {R_max : ℝ}, 0 ≤ R_max →
        ∀ (nHat : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin (M + 1)) → P →
            EuclideanSpace ℝ (Fin M))
          (Y : ℕ → P → RolloutState M) (θ₀ : P)
          (dNdJ : ℕ → Matrix (Fin M) (Fin (M + 1)) ℝ)
          (dNdu : ℕ → Matrix (Fin M) (Fin M) ℝ)
          (dNdθ : ℕ → (P →L[ℝ] EuclideanSpace ℝ (Fin M))),
          (HasFDerivAt (fun θ ↦ matCLM (interfaceProj M)ᵀ (Y 0 θ))
            (0 : P →L[ℝ] InterfaceState) θ₀) →
          (∀ i < N, ContinuousAt (Y (i + 1)) θ₀) →
          (∀ i < N, ∀ᶠ θ in 𝓝 θ₀,
            rolloutResidual M h nHat (Y (i + 1) θ) (Y i θ) θ = 0) →
          (∀ i < N, HasStrictFDerivAt
            (fun p : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin (M + 1))) × P ↦
              nHat p.1.1 p.1.2 p.2)
            (((matCLM (dNdu (i + 1))).coprod (matCLM (dNdJ (i + 1)))).coprod (dNdθ (i + 1)))
            ((projU M (Y (i + 1) θ₀), projJ M (Y (i + 1) θ₀)), θ₀)) →
          (∀ i < N,
            IsUnit (jacobianBase M h + h • perturbMat (dNdJ (i + 1)) (dNdu (i + 1)))) →
          (∀ i < N, ‖matCLM ((interfaceProj M)ᵀ *
            (jacobianBase M h + h • perturbMat (dNdJ (i + 1)) (dNdu (i + 1)))⁻¹)‖ ≤ B_1) →
          (∀ i < N, ‖matCLM ((interfaceProj M)ᵀ *
            (jacobianBase M h + h • perturbMat (dNdJ (i + 1)) (dNdu (i + 1)))⁻¹ *
            mortarLift M)‖ ≤ B_2) →
          (∀ i < N, ‖(nlLift M h).comp (dNdθ (i + 1))‖ ≤ R_max) →
          let yN : P → InterfaceState := fun θ ↦ matCLM (interfaceProj M)ᵀ (Y N θ)
          let T := (N : ℝ) * ((M : ℝ) * h)
          DifferentiableAt ℝ yN θ₀ ∧
          ‖fderiv ℝ yN θ₀‖ ≤
            C * h ^ (-(3 / 2 : ℝ)) * R_max * (Real.exp (c * T / (M : ℝ)) - 1) := by
  obtain ⟨C, hC_pos, c, hc_pos, hfixed⟩ :=
    uniform_bounded_jacobian_fixed_step hM (P := P) hh hB1
  refine ⟨C, hC_pos, c, hc_pos, ?_⟩
  intro N R_max hR nHat Y θ₀ dNdJ dNdu dNdθ hy0 hcont hres hnHat hinv h1 h2 hRi yN T
  set J_i := fun k ↦ jacobianBase M h + h • perturbMat (dNdJ k) (dNdu k)
  set R_i := fun k ↦ (nlLift M h).comp (dNdθ k)
  have hN_deriv := rollout_hasFDerivAt_sensitivity h N hy0 hcont hres hnHat hinv
  exact ⟨hN_deriv.differentiableAt,
    by rw [hN_deriv.fderiv]; exact (hfixed N hR J_i R_i hinv h1 h2 hRi).2⟩

/-! ### Unconditional Non-Degenerate Rollout Witness -/

private def witnessDNdJ : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun a r ↦ if (a : ℕ) = (r : ℕ) then (1 / 16384 : ℝ) else 0

private def witnessDNdu : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 16384 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def witnessB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private def witnessDNdθ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) witnessB

private def witnessNHat :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun u j θ ↦ matCLM witnessDNdu u + matCLM witnessDNdJ j + Real.sin θ • witnessB

private def witnessJStep : Matrix (BlockIdx 2) (BlockIdx 2) ℝ :=
  jacobianBase 2 (1 / 8 : ℝ) + (1 / 8 : ℝ) • perturbMat witnessDNdJ witnessDNdu

private def witnessY : ℕ → ℝ → RolloutState 2
  | 0, _ => WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  | k + 1, θ =>
    -matCLM witnessJStep⁻¹
      (matCLM (couplingMat 2) (witnessY k θ) + Real.sin θ • nlLift 2 (1 / 8 : ℝ) witnessB)

private lemma witness_norm_dNdJ : ‖matCLM witnessDNdJ‖ ≤ 1 / 8192 := by
  have hsum : ∑ a : Fin 2, ∑ r : Fin 3, (witnessDNdJ a r) ^ 2 ≤ (1 / 8192 : ℝ) ^ 2 := by
    simp [witnessDNdJ, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  exact (opNorm_toEuclideanLin_le_sqrt_sum_sq witnessDNdJ).trans
    ((Real.sqrt_le_sqrt hsum).trans (by rw [Real.sqrt_sq (by norm_num)]))

private lemma witness_norm_dNdu : ‖matCLM witnessDNdu‖ ≤ 1 / 16384 := by
  rw [witnessDNdu, matCLM_smul, matCLM_one, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by norm_num)).trans
    (by norm_num)

private lemma witness_h_le : (1 / 8 : ℝ) ≤ perturbStepThreshold 2 (1 / 8192 + 1 / 16384) := by
  unfold perturbStepThreshold jacobianBaseInvBound; refine le_min (by norm_num) (by norm_num)

private lemma witness_thresh_norm :
    (1 / 8 : ℝ) ≤ perturbStepThreshold 2 (‖matCLM witnessDNdJ‖ + ‖matCLM witnessDNdu‖) := by
  refine le_min (by norm_num) ?_
  have hkj : jacobianBaseInvBound 2 = 21 := by unfold jacobianBaseInvBound; norm_num
  have hden_pos : 0 < 2 * jacobianBaseInvBound 2 * (‖matCLM witnessDNdJ‖ + ‖matCLM witnessDNdu‖) +
    1 := by
    rw [hkj]; positivity
  have hden_le : 2 * jacobianBaseInvBound 2 * (‖matCLM witnessDNdJ‖ + ‖matCLM witnessDNdu‖) + 1 ≤
    8 := by
    have hsum_le : ‖matCLM witnessDNdJ‖ + ‖matCLM witnessDNdu‖ ≤ 1 / 8192 + 1 / 16384 :=
      add_le_add witness_norm_dNdJ witness_norm_dNdu
    rw [hkj]; linarith
  simpa using one_div_le_one_div_of_le hden_pos hden_le

private lemma witness_jStep_factor :
    IsUnit witnessJStep ∧ ∃ u : (RolloutState 2 →L[ℝ] RolloutState 2)ˣ,
      matCLM witnessJStep⁻¹ = (matCLM (jacobianBaseInv 2 (1 / 8 : ℝ))).comp u.inv ∧
      ‖u.inv‖ ≤ 2 ∧ ‖u.inv - 1‖ ≤
        2 * ((1 / 8 : ℝ) * ((1 / 8192 + 1 / 16384) * jacobianBaseInvBound 2)) :=
  perturbed_jacobian_factorization 2 (by norm_num) (by norm_num) witness_h_le
    ((norm_matCLM_perturbMat_le witnessDNdJ witnessDNdu).trans
      (add_le_add witness_norm_dNdJ witness_norm_dNdu))

private lemma witness_Y_cont (k : ℕ) : Continuous (witnessY k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (matCLM witnessJStep⁻¹).continuous.neg.comp
      (((matCLM (couplingMat 2)).continuous.comp ih).add
        (Real.continuous_sin.smul continuous_const))

private lemma witness_Y_res (k : ℕ) (θ : ℝ) :
    rolloutResidual 2 (1 / 8 : ℝ) witnessNHat (witnessY (k + 1) θ) (witnessY k θ) θ = 0 := by
  rw [rolloutResidual_eq_affine_add_nonlinear]
  have hnl : nlLift 2 (1 / 8 : ℝ)
      (witnessNHat (projU 2 (witnessY (k + 1) θ)) (projJ 2 (witnessY (k + 1) θ)) θ) =
      matCLM ((1 / 8 : ℝ) • perturbMat witnessDNdJ witnessDNdu) (witnessY (k + 1) θ) +
      Real.sin θ • nlLift 2 (1 / 8 : ℝ) witnessB := by
    ext i; simp [witnessNHat, matCLM_smul, matCLM_perturbMat, nlLift]; ring
  have hdet : IsUnit witnessJStep.det :=
    (Matrix.isUnit_iff_isUnit_det witnessJStep).mp witness_jStep_factor.1
  have hcancel : matCLM witnessJStep (witnessY (k + 1) θ) =
      -(matCLM (couplingMat 2) (witnessY k θ) + Real.sin θ • nlLift 2 (1 / 8 : ℝ) witnessB) := by
    change matCLM witnessJStep (-matCLM witnessJStep⁻¹ _) = _
    rw [map_neg, ← ContinuousLinearMap.comp_apply, ← matCLM_mul,
      Matrix.mul_nonsing_inv witnessJStep hdet, matCLM_one, ContinuousLinearMap.id_apply]
  rw [hnl]
  calc matCLM (jacobianBase 2 (1 / 8 : ℝ)) (witnessY (k + 1) θ) +
        matCLM (couplingMat 2) (witnessY k θ) +
        (matCLM ((1 / 8 : ℝ) • perturbMat witnessDNdJ witnessDNdu) (witnessY (k + 1) θ) +
          Real.sin θ • nlLift 2 (1 / 8 : ℝ) witnessB)
      = matCLM witnessJStep (witnessY (k + 1) θ) +
          (matCLM (couplingMat 2) (witnessY k θ) + Real.sin θ • nlLift 2 (1 / 8 : ℝ) witnessB) := by
        ext i; simp [witnessJStep, matCLM_add]; ring
    _ = 0 := by rw [hcancel, neg_add_cancel]

private lemma witness_nHat_deriv (u : EuclideanSpace ℝ (Fin 2)) (j : EuclideanSpace ℝ (Fin 3)) :
    HasStrictFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
        witnessNHat p.1.1 p.1.2 p.2)
      (((matCLM witnessDNdu).coprod (matCLM witnessDNdJ)).coprod witnessDNdθ) ((u, j),
        (0 : ℝ)) := by
  have hlin := (((matCLM witnessDNdu).coprod (matCLM witnessDNdJ)).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) ℝ))
      |>.hasStrictFDerivAt (x := ((u, j), (0 : ℝ)))
  have hsin1 : HasStrictDerivAt Real.sin 1 (0 : ℝ) := by
    simpa using Real.hasStrictDerivAt_sin (0 : ℝ)
  have hsin2 : HasStrictFDerivAt (fun t : ℝ ↦ Real.sin t • witnessB) witnessDNdθ (0 : ℝ) := by
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).smulRight witnessB =
      witnessDNdθ := by
      ext; simp [witnessDNdθ]
    simpa [heq] using hsin1.hasStrictFDerivAt.smul_const witnessB
  have hsin := hsin2.comp ((u, j), (0 : ℝ)) (ContinuousLinearMap.snd ℝ _ ℝ).hasStrictFDerivAt
  have hD_eq : (((matCLM witnessDNdu).coprod (matCLM witnessDNdJ)).coprod witnessDNdθ) =
      ((matCLM witnessDNdu).coprod (matCLM witnessDNdJ)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) ℝ) +
      witnessDNdθ.comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) ℝ) :=
    ContinuousLinearMap.ext fun ⟨⟨du, dj⟩, dθ⟩ ↦ by simp
  rw [hD_eq]
  exact hlin.add hsin

private lemma witness_base_entry :
    let v₀ : RolloutState 2 := (nlLift 2 (1 / 8 : ℝ)) (witnessDNdθ 1)
    let B_base := matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ)) v₀
    let A_base := matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ) * mortarLift 2)
    (-(A_base B_base + B_base)).ofLp (Sum.inl ()) = -(1 / 2 : ℝ) := by
  intro v₀ B_base A_base
  have hB_inl : B_base.ofLp (Sum.inl ()) = 1 / 4 := by
    simp only [B_base, v₀, matCLM_apply, nlLift, nlEmbed, witnessDNdθ, witnessB]
    rw [interfaceProj_transpose_mul_inv 2 (1 / 8 : ℝ)]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, onesCol_apply]
    norm_num
  have hA_inl : (A_base B_base).ofLp (Sum.inl ()) = B_base.ofLp (Sum.inl ()) := by
    simp only [A_base, matCLM_apply]
    rw [interfacePropagator_eq 2 (1 / 8 : ℝ)]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [WithLp.ofLp_neg, WithLp.ofLp_add, Pi.neg_apply, Pi.add_apply, hA_inl, hB_inl]
  norm_num

private lemma witness_sensitivity_ne
    (A₀ A_base : InterfaceState →L[ℝ] InterfaceState) (b₀ b_base : InterfaceState)
    (hA_diff : ‖A₀ - A_base‖ ≤ 21 / 1024) (hb_diff : ‖b₀ - b_base‖ ≤ 21 / 4096)
    (hA_base : ‖A_base‖ ≤ 5 / 4) (hb_base : ‖b_base‖ ≤ 21 / 4)
    (hbase_entry : (-(A_base b_base + b_base)).ofLp (Sum.inl ()) = -(1 / 2 : ℝ)) :
    -(A₀ b₀ + b₀) ≠ 0 := by
  have hdiff_lt : ‖-(A₀ b₀ + b₀) - (-(A_base b_base + b_base))‖ < 1 / 2 := by
    have hid : -(A₀ b₀ + b₀) - (-(A_base b_base + b_base)) =
        -((A₀ - A_base) b₀ + A_base (b₀ - b_base) + (b₀ - b_base)) := by
      simp only [sub_apply, map_sub]; abel
    rw [hid, norm_neg]
    have hb0_norm : ‖b₀‖ ≤ 21 / 4 + 21 / 4096 := by
      calc ‖b₀‖ = ‖b_base + (b₀ - b_base)‖ := by abel_nf
        _ ≤ ‖b_base‖ + ‖b₀ - b_base‖ := norm_add_le _ _
        _ ≤ 21 / 4 + 21 / 4096 := add_le_add hb_base hb_diff
    calc ‖(A₀ - A_base) b₀ + A_base (b₀ - b_base) + (b₀ - b_base)‖
        ≤ ‖(A₀ - A_base) b₀ + A_base (b₀ - b_base)‖ + ‖b₀ - b_base‖ := norm_add_le _ _
      _ ≤ (‖(A₀ - A_base) b₀‖ + ‖A_base (b₀ - b_base)‖) + ‖b₀ - b_base‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖A₀ - A_base‖ * ‖b₀‖ + ‖A_base‖ * ‖b₀ - b_base‖ + ‖b₀ - b_base‖ := by
          gcongr <;> exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (21 / 1024) * (21 / 4 + 21 / 4096) + (5 / 4) * (21 / 4096) + (21 / 4096) := by
          gcongr
      _ < 1 / 2 := by norm_num
  have hcoord_le := (PiLp.norm_apply_le
    (-(A₀ b₀ + b₀) - (-(A_base b_base + b_base))) (Sum.inl ())).trans_lt hdiff_lt
  have hcoord_val : (-(A₀ b₀ + b₀)).ofLp (Sum.inl ()) < 0 := by
    have := (abs_lt.mp hcoord_le).2
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hbase_entry] at this
    linarith
  intro h0
  have hval0 : (-(A₀ b₀ + b₀)).ofLp (Sum.inl ()) = 0 := by rw [h0]; simp
  linarith

private lemma witness_sensitivity_of_factor (Jinv : Matrix (BlockIdx 2) (BlockIdx 2) ℝ)
    (u : (RolloutState 2 →L[ℝ] RolloutState 2)ˣ)
    (hJi_inv : matCLM Jinv = (matCLM (jacobianBaseInv 2 (1 / 8 : ℝ))).comp u.inv)
    (hu_diff : ‖u.inv - 1‖ ≤ 1 / 1024) :
    rolloutSensitivity 2
      (fun _ ↦ matCLM ((interfaceProj 2)ᵀ * Jinv * mortarLift 2))
      (fun _ ↦ (matCLM ((interfaceProj 2)ᵀ * Jinv)).comp
        ((nlLift 2 (1 / 8 : ℝ)).comp witnessDNdθ)) ≠ 0 := by
  let A₀ := matCLM ((interfaceProj 2)ᵀ * Jinv * mortarLift 2)
  let B₀ := (matCLM ((interfaceProj 2)ᵀ * Jinv)).comp ((nlLift 2 (1 / 8 : ℝ)).comp witnessDNdθ)
  let A_base := matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ) * mortarLift 2)
  let v₀ : RolloutState 2 := (nlLift 2 (1 / 8 : ℝ)) (witnessDNdθ 1)
  let B_base : InterfaceState := matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ)) v₀
  have hPJinv_le : ‖matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))‖ ≤ 21 := by
    have hkj : jacobianBaseInvBound 2 = 21 := by unfold jacobianBaseInvBound; norm_num
    rw [matCLM_mul, ← hkj]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      simpa [one_mul, jacobianBaseInvBound] using mul_le_mul (norm_interfaceProj_transpose_le 2)
        (norm_jacobianBaseInv_le 2 (by norm_num) (by norm_num)) (norm_nonneg _) zero_le_one
  have hb_norm : ‖witnessB‖ ≤ 2 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [EuclideanSpace.norm_sq_eq]
    simp [witnessB]; norm_num
  have hv₀_norm : ‖v₀‖ ≤ 1 / 4 := by
    have hv_eq : v₀ = (1 / 8 : ℝ) • nlEmbed 2 witnessB := by
      simp [v₀, nlLift, witnessDNdθ]
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 8 : ℝ) * ‖nlEmbed 2 witnessB‖
        ≤ (1 / 8 : ℝ) * (‖nlEmbed 2‖ * ‖witnessB‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * (1 * 2) := by gcongr; exact norm_nlEmbed_le 2
      _ = 1 / 4 := by norm_num
  have hB_base_norm : ‖B_base‖ ≤ 21 / 4 := by
    calc ‖B_base‖ ≤ ‖matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))‖ * ‖v₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 21 * (1 / 4) := mul_le_mul hPJinv_le hv₀_norm (norm_nonneg _) (by norm_num)
      _ = 21 / 4 := by norm_num
  have hPtJinv : matCLM ((interfaceProj 2)ᵀ * Jinv) =
      (matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))).comp u.inv := by
    rw [matCLM_mul, hJi_inv, ← ContinuousLinearMap.comp_assoc, ← matCLM_mul]
  have hB_diff_le : ‖B₀ 1 - B_base‖ ≤ 21 / 4096 := by
    have hB_diff_eq : B₀ 1 - B_base =
        matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ)) ((u.inv - 1) v₀) := by
      simp only [B₀, B_base, v₀, ContinuousLinearMap.comp_apply, hPtJinv]
      rw [← map_sub, sub_apply, one_apply_eq_self]
    rw [hB_diff_eq]
    calc ‖matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ)) ((u.inv - 1) v₀)‖
        ≤ ‖matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))‖ * ‖(u.inv - 1) v₀‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 21 * (‖u.inv - 1‖ * ‖v₀‖) :=
          mul_le_mul hPJinv_le (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by norm_num)
      _ ≤ 21 * ((1 / 1024) * (1 / 4)) := by gcongr
      _ = 21 / 4096 := by norm_num
  have hA_diff_le : ‖A₀ - A_base‖ ≤ 21 / 1024 := by
    have hA_diff_eq : A₀ - A_base =
        (matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))).comp
          ((u.inv - 1).comp (matCLM (mortarLift 2))) := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp only [A₀, A_base, sub_apply, ContinuousLinearMap.comp_apply, matCLM_mul, hPtJinv,
        one_apply_eq_self, map_sub]
    rw [hA_diff_eq]
    calc ‖(matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))).comp
            ((u.inv - 1).comp (matCLM (mortarLift 2)))‖
        ≤ ‖matCLM ((interfaceProj 2)ᵀ * jacobianBaseInv 2 (1 / 8 : ℝ))‖ *
            (‖u.inv - 1‖ * ‖matCLM (mortarLift 2)‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ 21 * ((1 / 1024) * 1) := by gcongr; exact norm_mortarLift_le 2
      _ = 21 / 1024 := by norm_num
  have hA_base_le : ‖A_base‖ ≤ 5 / 4 :=
    (norm_interfacePropagator_le 2 (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans (by norm_num)
  have hS_eq : rolloutSensitivity 2 (fun _ ↦ A₀) (fun _ ↦ B₀) 1 = -(A₀ (B₀ 1) + B₀ 1) := by
    simp [rolloutSensitivity, sub_eq_add_neg]; abel
  have hne := witness_sensitivity_ne A₀ A_base (B₀ 1) B_base hA_diff_le hB_diff_le hA_base_le
    hB_base_norm witness_base_entry
  intro hf0
  have hf1 : rolloutSensitivity 2 (fun _ ↦ A₀) (fun _ ↦ B₀) 1 = 0 := by
    have h := congrFun (congrArg DFunLike.coe hf0) 1
    exact h
  rw [hS_eq] at hf1
  exact hne hf1

private lemma witness_fderiv_ne :
    fderiv ℝ (fun θ ↦ matCLM (interfaceProj 2)ᵀ (witnessY 2 θ)) 0 ≠ 0 := by
  have hy0_deriv : HasFDerivAt (fun θ ↦ matCLM (interfaceProj 2)ᵀ (witnessY 0 θ))
      (0 : ℝ →L[ℝ] InterfaceState) (0 : ℝ) :=
    hasFDerivAt_const (matCLM (interfaceProj 2)ᵀ (witnessY 0 0)) (0 : ℝ)
  have hfderiv_eq : fderiv ℝ (fun θ ↦ matCLM (interfaceProj 2)ᵀ (witnessY 2 θ)) 0 =
      rolloutSensitivity 2
        (fun _ ↦ matCLM ((interfaceProj 2)ᵀ * witnessJStep⁻¹ * mortarLift 2))
        (fun _ ↦ (matCLM ((interfaceProj 2)ᵀ * witnessJStep⁻¹)).comp
          ((nlLift 2 (1 / 8 : ℝ)).comp witnessDNdθ)) := by
    have hraw := (rollout_hasFDerivAt_sensitivity (M := 2) (1 / 8 : ℝ) 2
      (nHat := witnessNHat) (Y := witnessY) (θ₀ := (0 : ℝ))
      (dNdJ := fun _ ↦ witnessDNdJ) (dNdu := fun _ ↦ witnessDNdu)
      (dNdθ := fun _ ↦ witnessDNdθ) hy0_deriv
      (fun i _ ↦ (witness_Y_cont (i + 1)).continuousAt)
      (fun i _ ↦ Filter.Eventually.of_forall (witness_Y_res i))
      (fun i _ ↦ witness_nHat_deriv _ _) (fun _ _ ↦ witness_jStep_factor.1)).fderiv
    have hJ : jacobianBase 2 (1 / 8 : ℝ) + (1 / 8 : ℝ) •
        perturbMat witnessDNdJ witnessDNdu = witnessJStep := rfl
    rw [hJ] at hraw
    exact hraw
  obtain ⟨_, u, hJi_inv, _, hu_diff⟩ := witness_jStep_factor
  have hu_le : ‖u.inv - 1‖ ≤ 1 / 1024 := by
    have hkj : jacobianBaseInvBound 2 = 21 := by unfold jacobianBaseInvBound; norm_num
    refine hu_diff.trans ?_; rw [hkj]; norm_num
  have hne := witness_sensitivity_of_factor witnessJStep⁻¹ u hJi_inv hu_le
  intro hf0
  exact hne (hfderiv_eq.symm.trans hf0)

/-- Unconditional concrete non-degenerate witness (`N = 2, M = 2, h = 1/8`) with nonlinear `nHat`,
`N_i ≠ 0`, `R_i ≠ 0` (`R_max > 0`), `Y 0 0 ≠ 0`, nontrivial parameter sensitivity
`fderiv ℝ y_2 0 ≠ 0`, and every joint hypothesis and conclusion of
`uniform_bounded_jacobian_end_to_end` simultaneously inhabited. -/
theorem exists_nonvacuous_rollout_witness :
    ∃ (nHat : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 2))
      (Y : ℕ → ℝ → RolloutState 2)
      (dNdJ : Matrix (Fin 2) (Fin 3) ℝ) (dNdu : Matrix (Fin 2) (Fin 2) ℝ)
      (dNdθ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) (C c : ℝ),
      0 < C ∧ 0 < c ∧ perturbMat dNdJ dNdu ≠ 0 ∧ 0 < ‖(nlLift 2 (1 / 8 : ℝ)).comp dNdθ‖ ∧
      Y 0 0 ≠ 0 ∧
      HasFDerivAt (fun θ ↦ matCLM (interfaceProj 2)ᵀ (Y 0 θ)) (0 : ℝ →L[ℝ] InterfaceState) 0 ∧
      (∀ i < 2, ContinuousAt (Y (i + 1)) 0) ∧
      (∀ i < 2, ∀ θ : ℝ, rolloutResidual 2 (1 / 8 : ℝ) nHat (Y (i + 1) θ) (Y i θ) θ = 0) ∧
      (∀ i < 2, HasStrictFDerivAt
        (fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
          nHat p.1.1 p.1.2 p.2)
        (((matCLM dNdu).coprod (matCLM dNdJ)).coprod dNdθ)
        ((projU 2 (Y (i + 1) 0), projJ 2 (Y (i + 1) 0)), (0 : ℝ))) ∧
      (1 / 8 : ℝ) ≤ perturbStepThreshold 2 (‖matCLM dNdJ‖ + ‖matCLM dNdu‖) ∧
      DifferentiableAt ℝ (fun θ ↦ matCLM (interfaceProj 2)ᵀ (Y 2 θ)) 0 ∧
      fderiv ℝ (fun θ ↦ matCLM (interfaceProj 2)ᵀ (Y 2 θ)) 0 ≠ 0 ∧
      ‖fderiv ℝ (fun θ ↦ matCLM (interfaceProj 2)ᵀ (Y 2 θ)) 0‖ ≤
        C * (1 / 8 : ℝ) ^ (-(3 / 2 : ℝ)) * ‖(nlLift 2 (1 / 8 : ℝ)).comp dNdθ‖ *
          (Real.exp (c * ((2 : ℝ) * ((2 : ℝ) * (1 / 8 : ℝ))) / (2 : ℝ)) - 1) := by
  obtain ⟨C, hC_pos, c, hc_pos, hthm⟩ := uniform_bounded_jacobian_end_to_end
    (M := 2) (P := ℝ) (by omega) (B_J := 1 / 8192) (B_u := 1 / 16384) (by norm_num) (by norm_num)
  have hperturb_ne : perturbMat witnessDNdJ witnessDNdu ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M ↦ M (Sum.inl (Sum.inr 0)) (Sum.inl (Sum.inl 0))) h0
    simp [perturbMat, witnessDNdJ] at this
  have hR_pos : 0 < ‖(nlLift 2 (1 / 8 : ℝ)).comp witnessDNdθ‖ := norm_pos_iff.mpr fun h0 ↦ by
    have := congrArg (fun f : ℝ →L[ℝ] RolloutState 2 ↦ (f 1).ofLp (Sum.inl (Sum.inr 0))) h0
    simp [nlLift, nlEmbed, witnessDNdθ, witnessB] at this
  have hY0_ne : witnessY 0 0 ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : RolloutState 2 ↦ v.ofLp (Sum.inr (Sum.inl ()))) h0
    simp [witnessY] at this
  have hy0_deriv : HasFDerivAt (fun θ ↦ matCLM (interfaceProj 2)ᵀ (witnessY 0 θ))
      (0 : ℝ →L[ℝ] InterfaceState) (0 : ℝ) :=
    hasFDerivAt_const (matCLM (interfaceProj 2)ᵀ (witnessY 0 0)) (0 : ℝ)
  have ⟨hdiff, hbound⟩ := hthm (h := 1 / 8) (by norm_num) witness_h_le 2 (norm_nonneg _)
    witnessNHat witnessY 0 (fun _ ↦ witnessDNdJ) (fun _ ↦ witnessDNdu) (fun _ ↦ witnessDNdθ)
    hy0_deriv (fun i _ ↦ (witness_Y_cont (i + 1)).continuousAt)
    (fun i _ ↦ Filter.Eventually.of_forall (witness_Y_res i))
    (fun i _ ↦ witness_nHat_deriv _ _)
    (fun _ _ ↦ witness_norm_dNdJ) (fun _ _ ↦ witness_norm_dNdu) (fun _ _ ↦ le_rfl)
  exact ⟨witnessNHat, witnessY, witnessDNdJ, witnessDNdu, witnessDNdθ, C, c, hC_pos, hc_pos,
    hperturb_ne, hR_pos, hY0_ne, hy0_deriv, fun i _ ↦ (witness_Y_cont (i + 1)).continuousAt,
    fun i _ θ ↦ witness_Y_res i θ, fun i _ ↦ witness_nHat_deriv _ _, witness_thresh_norm, hdiff,
    witness_fderiv_ne, hbound⟩

end Papers.arxiv_2604_21101
