module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2605_08746.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Weight-Site Operators, Kronecker Bridges, and Lifted Weight-Based Constraints

This module formalizes the weight-site linear-algebraic core and the lifted augmented-state
constraint system of `arXiv:2605.08746v2` under standard Lean axioms.

Given a global state space $S$, task input type $X$, finite index types $\kappa, \mu, \nu$
(representing $k$ weight-site instances, $m$ input features, and $n$ output channels), a shared
weight matrix $W \in \mathbb{R}^{n \times m}$, a weight-site matrix
$V \in \mathbb{R}^{k \times m}$, and weighted outputs $Q = V W^\top \in \mathbb{R}^{k \times n}$,
we establish:

1. **Weight-site bilinear action and Frobenius Gram core**: bounded bilinearity of
   $(V, W) \mapsto V W^\top$, the continuous linear parameter-action operator `weightActionCLM`
   ($\Delta W \mapsto -V \Delta W^\top$), the state-side right-multiplication operator
   `rightMulTransposeCLM` ($\Delta V \mapsto \Delta V W^\top$), their Fréchet derivative laws,
   the Frobenius adjoint `(weightActionCLM V).adjoint Z = -(Zᵀ * V)`, the Gram core operator
   `kroneckerCoreCLM` ($Z \mapsto (V V^\top) Z$), the spatial-versus-temporal Gram rank identity
   $\mathrm{rank}(V^\top V) = \mathrm{rank}(V V^\top) = \mathrm{rank}(V)$, and the exact core rank
   $n \cdot \mathrm{rank}(V)$ together with the universal sandwich rank bound
   $\mathrm{rank}(\mathcal{P}_{\mathrm{core}} (V V^\top \otimes I_n)
   \mathcal{P}_{\mathrm{core}}^*) \le n \cdot \mathrm{rank}(V)$.
2. **Row-major and column-major Kronecker bridges**: the linear isometry `rowMajorLinearIsometry`
   identifying `Matrix κ ν ℝ` under the Frobenius norm with `EuclideanSpace ℝ (κ × ν)`, and exact
   matrix-vector identities intertwining `weightActionCLM`, `kroneckerCoreCLM`,
   $Z \mapsto V^\top Z$, and `rightMulTransposeCLM` with $-(V \otimes I_n)$,
   $(V V^\top) \otimes I_n$, $I_n \otimes (V V^\top)$, $V^\top \otimes I_n$, and $W \otimes I_k$,
   related by conjugation via `Matrix.kroneckerComm`.
3. **Augmented state space and lifted weight-based constraint**: the $\ell^2$ Hilbert direct sum
   `AugmentedState S κ μ ν` ($S \oplus \mathbb{R}^{k \times m} \oplus \mathbb{R}^{k \times n}$),
   orthogonal block inclusions `augInl₁`, `augInl₂`, `augInl₃` and projections `augFst`, `augSnd`,
   `augThd` with Hilbert adjoints, the lifted constraint `augmentedConstraint`
   ($\mathcal{F}_{\mathrm{aug}}((h, V, Q), x, W) = (\mathcal{G}_h, \mathcal{G}_V, Q - V W^\top)$),
   its parameter Jacobian $D_W \mathcal{F}_{\mathrm{aug}}$, and its $3 \times 3$ block parameter
   kernel $\mathcal{K}_{\mathrm{aug}} = \mathrm{diag}(0, 0, V V^\top \otimes I_n)$.

## Main declarations

- `Papers.arxiv_2605_08746.weightActionCLM`, `Papers.arxiv_2605_08746.rightMulTransposeCLM`,
  `Papers.arxiv_2605_08746.kroneckerCoreCLM`: continuous linear weight-site operators on
  Frobenius matrix spaces and the identity `weightActionCLM_comp_adjoint`.
- `Papers.arxiv_2605_08746.rank_transpose_mul_self_eq_rank_mul_transpose`,
  `Papers.arxiv_2605_08746.finrank_range_kroneckerCoreCLM`,
  `Papers.arxiv_2605_08746.finrank_range_comp_kroneckerCoreCLM_le`: spatial-versus-temporal Gram
  rank equality and the $n \cdot \mathrm{rank}(V)$ bottleneck.
- `Papers.arxiv_2605_08746.rowMajorLinearIsometry`,
  `Papers.arxiv_2605_08746.rowMajorLinearIsometry_weightActionCLM`,
  `Papers.arxiv_2605_08746.rowMajorLinearIsometry_kroneckerCoreCLM`,
  `Papers.arxiv_2605_08746.vec_kroneckerCoreCLM`,
  `Papers.arxiv_2605_08746.kroneckerComm_conj_kroneckerCore`,
  `Papers.arxiv_2605_08746.vec_rightMulTransposeCLM`: row-major and column-major Kronecker
  identifications.
- `Papers.arxiv_2605_08746.AugmentedState`, `Papers.arxiv_2605_08746.augmentedConstraint`,
  `Papers.arxiv_2605_08746.paramJacobian_augmentedConstraint`,
  `Papers.arxiv_2605_08746.paramKernel_augmentedConstraint`: lifted state space, augmented
  constraint, and $3 \times 3$ block parameter kernel.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`), Section 4
and Appendix A.3:
- `\label{thm:core}` and interpretation (`main_arxiv.tex:343-408`): `weightActionCLM`,
  `kroneckerCoreCLM`, `rank_transpose_mul_self_eq_rank_mul_transpose`,
  `finrank_range_kroneckerCoreCLM`, `finrank_range_comp_kroneckerCoreCLM_le`,
  `rowMajorLinearIsometry_kroneckerCoreCLM`, `vec_kroneckerCoreCLM`,
  `kroneckerComm_conj_kroneckerCore`.
- `\label{def:weighttied}` and `\label{eqn:augf}` (`main_arxiv.tex:937-960`, `1002-1013`,
  `1048-1076`): `AugmentedState`, `augmentedConstraint`, `augmentedConstraint_eq_zero_iff`,
  `hasFDerivAt_augmentedConstraint_param`, `paramJacobian_augmentedConstraint`,
  `paramKernel_augmentedConstraint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open InnerProductSpace
open scoped Kronecker Matrix RealInnerProductSpace

/-! ### 1. Weight-Site Bilinear Product, Frobenius Adjoint, and Kronecker Core -/

section WeightSiteLinearMaps

/-- Underlying linear map $\Delta W \mapsto -V \Delta W^\top$ on real matrices. -/
def weightActionLM {κ μ ν : Type*} [Fintype μ] (V : Matrix κ μ ℝ) :
    Matrix ν μ ℝ →ₗ[ℝ] Matrix κ ν ℝ where
  toFun ΔW := -(V * ΔWᵀ)
  map_add' A B := by rw [Matrix.transpose_add, Matrix.mul_add, neg_add]
  map_smul' c A := by
    simp only [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply, smul_neg]

@[simp, grind =]
theorem weightActionLM_apply {κ μ ν : Type*} [Fintype μ] (V : Matrix κ μ ℝ) (ΔW : Matrix ν μ ℝ) :
    weightActionLM V ΔW = -(V * ΔWᵀ) :=
  rfl

/-- Underlying linear map $\Delta V \mapsto \Delta V W^\top$ on real matrices. -/
def rightMulTransposeLM {κ μ ν : Type*} [Fintype μ] (W : Matrix ν μ ℝ) :
    Matrix κ μ ℝ →ₗ[ℝ] Matrix κ ν ℝ where
  toFun ΔV := ΔV * Wᵀ
  map_add' A B := Matrix.add_mul A B Wᵀ
  map_smul' c A := by simp only [Matrix.smul_mul, RingHom.id_apply]

@[simp, grind =]
theorem rightMulTransposeLM_apply {κ μ ν : Type*} [Fintype μ] (W : Matrix ν μ ℝ)
    (ΔV : Matrix κ μ ℝ) : rightMulTransposeLM W ΔV = ΔV * Wᵀ :=
  rfl

/-- Underlying linear map $Z \mapsto (V V^\top) Z$ of the Kronecker core on real matrices. -/
def kroneckerCoreLM {κ μ ν : Type*} [Fintype κ] [Fintype μ] (V : Matrix κ μ ℝ) :
    Matrix κ ν ℝ →ₗ[ℝ] Matrix κ ν ℝ where
  toFun Z := (V * Vᵀ) * Z
  map_add' A B := Matrix.mul_add (V * Vᵀ) A B
  map_smul' c A := by simp only [Matrix.mul_smul, RingHom.id_apply]

@[simp, grind =]
theorem kroneckerCoreLM_apply {κ μ ν : Type*} [Fintype κ] [Fintype μ] (V : Matrix κ μ ℝ)
    (Z : Matrix κ ν ℝ) : kroneckerCoreLM V Z = (V * Vᵀ) * Z :=
  rfl

end WeightSiteLinearMaps

section WeightSiteOperators

variable {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν]

/-- Boundedness and bilinearity of $(V, W) \mapsto V W^\top$ under the Frobenius norm. -/
theorem isBoundedBilinearMap_mul_transpose :
    IsBoundedBilinearMap ℝ (fun p : Matrix κ μ ℝ × Matrix ν μ ℝ ↦ p.1 * p.2ᵀ) where
  add_left V₁ V₂ W := Matrix.add_mul V₁ V₂ Wᵀ
  smul_left c V W := Matrix.smul_mul c V Wᵀ
  add_right V W₁ W₂ := by rw [Matrix.transpose_add, Matrix.mul_add]
  smul_right c V W := by rw [Matrix.transpose_smul, Matrix.mul_smul]
  bound := ⟨1, zero_lt_one, fun V W ↦ by
    simpa only [one_mul, Matrix.frobenius_norm_transpose] using Matrix.frobenius_norm_mul V Wᵀ⟩

/-- The continuous linear parameter-action map $\Delta W \mapsto -V \Delta W^\top$ representing
$D_W(Q - V W^\top)$ on Frobenius matrix spaces. -/
noncomputable def weightActionCLM (V : Matrix κ μ ℝ) : Matrix ν μ ℝ →L[ℝ] Matrix κ ν ℝ :=
  (weightActionLM V).mkContinuous ‖V‖ fun ΔW ↦ by
    rw [weightActionLM_apply, norm_neg, ← Matrix.frobenius_norm_transpose ΔW]
    exact Matrix.frobenius_norm_mul V ΔWᵀ

theorem weightActionCLM_def (V : Matrix κ μ ℝ) :
    weightActionCLM (ν := ν) V =
      (weightActionLM V).mkContinuous ‖V‖ (fun ΔW ↦ by
        rw [weightActionLM_apply, norm_neg, ← Matrix.frobenius_norm_transpose ΔW]
        exact Matrix.frobenius_norm_mul V ΔWᵀ) :=
  rfl

@[simp, grind =]
theorem weightActionCLM_apply (V : Matrix κ μ ℝ) (ΔW : Matrix ν μ ℝ) :
    weightActionCLM V ΔW = -(V * ΔWᵀ) :=
  rfl

/-- Continuous linear right-multiplication operator $\Delta V \mapsto \Delta V W^\top$ appearing in
the state Jacobian of $Q - V W^\top$. -/
noncomputable def rightMulTransposeCLM (W : Matrix ν μ ℝ) : Matrix κ μ ℝ →L[ℝ] Matrix κ ν ℝ :=
  (rightMulTransposeLM W).mkContinuous ‖W‖ fun ΔV ↦ by
    rw [rightMulTransposeLM_apply, mul_comm ‖W‖, ← Matrix.frobenius_norm_transpose W]
    exact Matrix.frobenius_norm_mul ΔV Wᵀ

theorem rightMulTransposeCLM_def (W : Matrix ν μ ℝ) :
    rightMulTransposeCLM (κ := κ) W =
      (rightMulTransposeLM W).mkContinuous ‖W‖ (fun ΔV ↦ by
        rw [rightMulTransposeLM_apply, mul_comm ‖W‖, ← Matrix.frobenius_norm_transpose W]
        exact Matrix.frobenius_norm_mul ΔV Wᵀ) :=
  rfl

@[simp, grind =]
theorem rightMulTransposeCLM_apply (W : Matrix ν μ ℝ) (ΔV : Matrix κ μ ℝ) :
    rightMulTransposeCLM W ΔV = ΔV * Wᵀ :=
  rfl

/-- Joint Fréchet derivative of $(V', W') \mapsto V' W'^\top$ at $(V, W)$ in terms of
`rightMulTransposeCLM` and `weightActionCLM`. -/
theorem hasFDerivAt_mul_transpose_prod (V : Matrix κ μ ℝ) (W : Matrix ν μ ℝ) :
    HasFDerivAt (fun p : Matrix κ μ ℝ × Matrix ν μ ℝ ↦ p.1 * p.2ᵀ)
      ((rightMulTransposeCLM W).comp (ContinuousLinearMap.fst ℝ _ _) -
        (weightActionCLM V).comp (ContinuousLinearMap.snd ℝ _ _)) (V, W) := by
  refine (isBoundedBilinearMap_mul_transpose.hasFDerivAt (V, W)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rcases p with ⟨ΔV, ΔW⟩
  simp only [IsBoundedBilinearMap.deriv_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', rightMulTransposeCLM_apply,
    weightActionCLM_apply, sub_neg_eq_add, add_comm]

/-- For fixed $Q$ and $V$, the Fréchet derivative of $W' \mapsto Q - V W'^\top$ at $W$ is
`weightActionCLM V`. -/
theorem hasFDerivAt_sub_mul_transpose_right (Q : Matrix κ ν ℝ) (V : Matrix κ μ ℝ)
    (W : Matrix ν μ ℝ) :
    HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ Q - V * W'ᵀ) (weightActionCLM V) W := by
  have hprod : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ V * W'ᵀ) (-weightActionCLM V) W := by
    have hinr : HasFDerivAt (fun W' : Matrix ν μ ℝ ↦ (V, W'))
        (ContinuousLinearMap.inr ℝ (Matrix κ μ ℝ) (Matrix ν μ ℝ)) W :=
      (hasFDerivAt_const V W).prodMk (hasFDerivAt_id W)
    refine ((hasFDerivAt_mul_transpose_prod V W).comp W hinr).congr_fderiv ?_
    ext ΔW
    simp
  simpa only [neg_neg] using hprod.const_sub Q

/-- For fixed $W$, the Fréchet derivative of $V' \mapsto V' W^\top$ at $V$ is
`rightMulTransposeCLM W`. -/
theorem hasFDerivAt_mul_transpose_left (V : Matrix κ μ ℝ) (W : Matrix ν μ ℝ) :
    HasFDerivAt (fun V' : Matrix κ μ ℝ ↦ V' * Wᵀ) (rightMulTransposeCLM W) V := by
  have hinl : HasFDerivAt (fun V' : Matrix κ μ ℝ ↦ (V', W))
      (ContinuousLinearMap.inl ℝ (Matrix κ μ ℝ) (Matrix ν μ ℝ)) V :=
    (hasFDerivAt_id V).prodMk (hasFDerivAt_const W V)
  refine ((hasFDerivAt_mul_transpose_prod V W).comp V hinl).congr_fderiv ?_
  ext ΔV
  simp

/-- The Frobenius adjoint of `weightActionCLM V` sends $Z \in \mathbb{R}^{k \times n}$ to
$-(Z^\top V) \in \mathbb{R}^{n \times m}$. -/
@[simp, grind =]
theorem adjoint_weightActionCLM_apply (V : Matrix κ μ ℝ) (Z : Matrix κ ν ℝ) :
    ContinuousLinearMap.adjoint (weightActionCLM V) Z = -(Zᵀ * V) := by
  refine ext_inner_left ℝ fun ΔW ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, weightActionCLM_apply,
    frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul]
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.trace_neg, neg_inj]
  rw [← Matrix.trace_transpose (ΔWᵀ * (Zᵀ * V))]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.trace_mul_cycle Vᵀ Z ΔW, Matrix.mul_assoc]

/-- The universal Kronecker-core operator $Z \mapsto (V V^\top) Z$ on $\mathbb{R}^{k \times n}$. -/
noncomputable def kroneckerCoreCLM (V : Matrix κ μ ℝ) : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ :=
  (kroneckerCoreLM V).mkContinuous ‖V * Vᵀ‖ fun Z ↦ Matrix.frobenius_norm_mul (V * Vᵀ) Z

theorem kroneckerCoreCLM_def (V : Matrix κ μ ℝ) :
    kroneckerCoreCLM (ν := ν) V =
      (kroneckerCoreLM V).mkContinuous ‖V * Vᵀ‖ (fun Z ↦ Matrix.frobenius_norm_mul (V * Vᵀ) Z) :=
  rfl

@[simp, grind =]
theorem kroneckerCoreCLM_apply (V : Matrix κ μ ℝ) (Z : Matrix κ ν ℝ) :
    kroneckerCoreCLM V Z = (V * Vᵀ) * Z :=
  rfl

/-- Composing `weightActionCLM V` with its Frobenius adjoint yields `kroneckerCoreCLM V`. -/
@[simp, grind =]
theorem weightActionCLM_comp_adjoint (V : Matrix κ μ ℝ) :
    (weightActionCLM (ν := ν) V).comp (ContinuousLinearMap.adjoint (weightActionCLM V)) =
      kroneckerCoreCLM V := by
  ext Z i a
  simp only [ContinuousLinearMap.comp_apply, adjoint_weightActionCLM_apply, weightActionCLM_apply,
    Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_neg, neg_neg,
    Matrix.mul_assoc, kroneckerCoreCLM_apply]

/-- Self-adjointness of `kroneckerCoreCLM V` under the Frobenius inner product. -/
@[simp, grind =]
theorem adjoint_kroneckerCoreCLM (V : Matrix κ μ ℝ) :
    ContinuousLinearMap.adjoint (kroneckerCoreCLM (ν := ν) V) = kroneckerCoreCLM V := by
  rw [← weightActionCLM_comp_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Row-major uncurrying `Z ↦ ((i, a) ↦ Z i a)` as a linear isometric equivalence from the
Frobenius space `Matrix κ ν ℝ` to `EuclideanSpace ℝ (κ × ν)`. -/
noncomputable def rowMajorLinearIsometry : Matrix κ ν ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (κ × ν) where
  toFun Z := WithLp.toLp 2 (Function.uncurry Z)
  invFun v := Matrix.of fun i a ↦ v (i, a)
  map_add' A B := by ext ⟨i, a⟩; rfl
  map_smul' c A := by ext ⟨i, a⟩; rfl
  left_inv Z := by ext i a; rfl
  right_inv v := by ext ⟨i, a⟩; rfl
  norm_map' Z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, frobenius_norm_sq_eq_sum_sq]
    rfl

@[simp, grind =]
theorem rowMajorLinearIsometry_apply (Z : Matrix κ ν ℝ) (p : κ × ν) :
    rowMajorLinearIsometry Z p = Z p.1 p.2 :=
  rfl

@[simp, grind =]
theorem rowMajorLinearIsometry_symm_apply (v : EuclideanSpace ℝ (κ × ν)) (i : κ) (a : ν) :
    rowMajorLinearIsometry.symm v i a = v (i, a) :=
  rfl

omit [Fintype ν] in
/-- Spatial-versus-temporal Gram rank identity: the spatial feature Gram matrix
$V^\top V \in \mathbb{R}^{m \times m}$ and the weight-site activity Gram matrix
$V V^\top \in \mathbb{R}^{k \times k}$ share the same rank $\mathrm{rank}(V)$. -/
theorem rank_transpose_mul_self_eq_rank_mul_transpose (V : Matrix κ μ ℝ) :
    (Vᵀ * V).rank = (V * Vᵀ).rank :=
  (Matrix.rank_transpose_mul_self V).trans (Matrix.rank_self_mul_transpose V).symm

/-- Exact rank of `kroneckerCoreCLM V` as a linear endomorphism: $n \cdot \mathrm{rank}(V)$. -/
theorem finrank_range_kroneckerCoreCLM (V : Matrix κ μ ℝ) :
    Module.finrank ℝ (LinearMap.range (kroneckerCoreCLM (ν := ν) V).toLinearMap) =
      Fintype.card ν * V.rank := by
  classical
  have hcoe : ⇑(Matrix.vecLinearEquiv ℝ κ ν) = Matrix.vec := Matrix.coe_vecLinearEquiv
  have hmap :
      (LinearMap.range (kroneckerCoreCLM (ν := ν) V).toLinearMap).map
          (Matrix.vecLinearEquiv ℝ κ ν : Matrix κ ν ℝ →ₗ[ℝ] (ν × κ → ℝ)) =
        LinearMap.range ((1 : Matrix ν ν ℝ) ⊗ₖ (V * Vᵀ)).mulVecLin := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨Z, rfl⟩, rfl⟩
      refine ⟨Z.vec, ?_⟩
      change ((1 : Matrix ν ν ℝ) ⊗ₖ (V * Vᵀ)) *ᵥ Z.vec =
        Matrix.vecLinearEquiv ℝ κ ν ((V * Vᵀ) * Z)
      rw [congr_fun hcoe ((V * Vᵀ) * Z)]
      exact (Matrix.vec_mul_eq_mulVec (V * Vᵀ) Z).symm
    · rintro ⟨u, rfl⟩
      let U : Matrix κ ν ℝ := (Matrix.vecLinearEquiv ℝ κ ν).symm u
      have hUvec : U.vec = u := by
        rw [← congr_fun hcoe U]
        exact (Matrix.vecLinearEquiv ℝ κ ν).apply_symm_apply u
      refine ⟨kroneckerCoreCLM V U, ⟨U, rfl⟩, ?_⟩
      change Matrix.vecLinearEquiv ℝ κ ν ((V * Vᵀ) * U) =
        ((1 : Matrix ν ν ℝ) ⊗ₖ (V * Vᵀ)) *ᵥ u
      rw [congr_fun hcoe ((V * Vᵀ) * U), ← hUvec]
      exact Matrix.vec_mul_eq_mulVec (V * Vᵀ) U
  rw [← LinearEquiv.finrank_map_eq (Matrix.vecLinearEquiv ℝ κ ν), hmap, ← Matrix.rank,
    Matrix.rank_kronecker, Matrix.rank_one, Matrix.rank_self_mul_transpose]

/-- Universal rank bound $\mathrm{rank}(\mathcal{P}_{\mathrm{core}} (V V^\top \otimes I_n)
\mathcal{P}_{\mathrm{core}}^*) \le n \cdot \mathrm{rank}(V)$ on any real Hilbert space $S$. -/
theorem finrank_range_comp_kroneckerCoreCLM_le {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    (P_core : Matrix κ ν ℝ →L[ℝ] S) (V : Matrix κ μ ℝ) :
    Module.finrank ℝ
        (LinearMap.range
          ((P_core.comp ((kroneckerCoreCLM V).comp
            (ContinuousLinearMap.adjoint P_core))).toLinearMap)) ≤
      Fintype.card ν * V.rank := by
  let KLM : Matrix κ ν ℝ →ₗ[ℝ] Matrix κ ν ℝ := (kroneckerCoreCLM (ν := ν) V).toLinearMap
  let T : S →ₗ[ℝ] S :=
    P_core.toLinearMap.comp (KLM.comp (ContinuousLinearMap.adjoint P_core).toLinearMap)
  have hT : (P_core.comp ((kroneckerCoreCLM V).comp
      (ContinuousLinearMap.adjoint P_core))).toLinearMap = T := rfl
  rw [hT]
  have hle₁ : LinearMap.range T ≤
      Submodule.map P_core.toLinearMap (LinearMap.range KLM) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨KLM ((ContinuousLinearMap.adjoint P_core) x), ⟨_, rfl⟩, rfl⟩
  exact (Submodule.finrank_mono hle₁).trans <|
    (Submodule.finrank_map_le P_core.toLinearMap (LinearMap.range KLM)).trans_eq
      (finrank_range_kroneckerCoreCLM V)

end WeightSiteOperators

section KroneckerBridges

variable {κ μ ν : Type*} [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq ν]

/-- Row-major Kronecker representation of `weightActionCLM V`: acting on `ΔW` corresponds to
$-(V \otimes I_n) \mathrm{vec}(\Delta W)$ in `EuclideanSpace ℝ (κ × ν)`. -/
theorem rowMajorLinearIsometry_weightActionCLM (V : Matrix κ μ ℝ) (ΔW : Matrix ν μ ℝ) :
    rowMajorLinearIsometry (weightActionCLM V ΔW) =
      WithLp.toLp 2 (-((V ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ ΔW.vec)) := by
  have hvec := Matrix.kronecker_mulVec_vec (1 : Matrix ν ν ℝ) ΔW V
  rw [Matrix.one_mul] at hvec
  ext ⟨i, a⟩
  have hia := congr_fun hvec (i, a)
  change -(V * ΔWᵀ) i a = -(((V ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ ΔW.vec) (i, a))
  simpa only [neg_inj, Matrix.vec, ← Matrix.transpose_apply (V * ΔWᵀ) a i,
    Matrix.transpose_mul, Matrix.transpose_transpose] using hia.symm

/-- Row-major Kronecker representation of `kroneckerCoreCLM V`: acting on $Z$ corresponds to
$((V V^\top) \otimes I_n)$ on `rowMajorLinearIsometry Z`. -/
theorem rowMajorLinearIsometry_kroneckerCoreCLM (V : Matrix κ μ ℝ) (Z : Matrix κ ν ℝ) :
    rowMajorLinearIsometry (kroneckerCoreCLM V Z) =
      WithLp.toLp 2 (((V * Vᵀ) ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ ⇑(rowMajorLinearIsometry Z)) := by
  have hZ : (⇑(rowMajorLinearIsometry Z) : κ × ν → ℝ) = Zᵀ.vec := rfl
  have hvec := Matrix.kronecker_mulVec_vec (1 : Matrix ν ν ℝ) Zᵀ (V * Vᵀ)
  rw [Matrix.one_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at hvec
  ext ⟨i, a⟩
  have hia := congr_fun hvec (i, a)
  rw [hZ]
  change ((V * Vᵀ) * Z) i a = (((V * Vᵀ) ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ Zᵀ.vec) (i, a)
  simpa only [Matrix.vec, ← Matrix.transpose_apply ((V * Vᵀ) * Z) a i,
    Matrix.transpose_mul, Matrix.transpose_transpose] using hia.symm

/-- Column-major vectorization of `kroneckerCoreCLM V`: $\mathrm{vec}((V V^\top) Z) =
(I_n \otimes (V V^\top)) \mathrm{vec}(Z)$. -/
theorem vec_kroneckerCoreCLM (V : Matrix κ μ ℝ) (Z : Matrix κ ν ℝ) :
    (kroneckerCoreCLM V Z).vec = ((1 : Matrix ν ν ℝ) ⊗ₖ (V * Vᵀ)) *ᵥ Z.vec :=
  Matrix.vec_mul_eq_mulVec (V * Vᵀ) Z

/-- Row-major Kronecker representation of $V^\top Z$ as $(V^\top \otimes I_n)$ applied to
`rowMajorLinearIsometry Z`. -/
theorem rowMajorLinearIsometry_transpose_mul (V : Matrix κ μ ℝ) (Z : Matrix κ ν ℝ) :
    rowMajorLinearIsometry (Vᵀ * Z) =
      WithLp.toLp 2 ((Vᵀ ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ ⇑(rowMajorLinearIsometry Z)) := by
  have hZ : (⇑(rowMajorLinearIsometry Z) : κ × ν → ℝ) = Zᵀ.vec := rfl
  have hvec := Matrix.kronecker_mulVec_vec (1 : Matrix ν ν ℝ) Zᵀ Vᵀ
  rw [Matrix.one_mul, Matrix.transpose_transpose] at hvec
  ext ⟨j, a⟩
  have hja := congr_fun hvec (j, a)
  rw [hZ]
  change (Vᵀ * Z) j a = ((Vᵀ ⊗ₖ (1 : Matrix ν ν ℝ)) *ᵥ Zᵀ.vec) (j, a)
  simpa only [Matrix.vec, ← Matrix.transpose_apply (Vᵀ * Z) a j,
    Matrix.transpose_mul, Matrix.transpose_transpose] using hja.symm

/-- Conjugation by `Matrix.kroneckerComm` reorders the column-major core $I_n \otimes (V V^\top)$
into the row-major core $(V V^\top) \otimes I_n$. -/
theorem kroneckerComm_conj_kroneckerCore [DecidableEq κ] (V : Matrix κ μ ℝ) :
    Matrix.kroneckerComm ℝ κ ν * ((1 : Matrix ν ν ℝ) ⊗ₖ (V * Vᵀ)) *
        Matrix.kroneckerComm ℝ ν κ =
      (V * Vᵀ) ⊗ₖ (1 : Matrix ν ν ℝ) :=
  Matrix.kroneckerComm_mul_kronecker_mul (1 : Matrix ν ν ℝ) (V * Vᵀ)

omit [Fintype κ] [DecidableEq ν] in
/-- Column-major Kronecker representation of `rightMulTransposeCLM W`:
$\mathrm{vec}(\Delta V W^\top) = (W \otimes I_k) \mathrm{vec}(\Delta V)$. -/
theorem vec_rightMulTransposeCLM {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (W : Matrix ν μ ℝ) (ΔV : Matrix κ' μ ℝ) :
    (rightMulTransposeCLM W ΔV).vec = (W ⊗ₖ (1 : Matrix κ' κ' ℝ)) *ᵥ ΔV.vec := by
  simpa only [rightMulTransposeCLM_apply, Matrix.one_mul] using
    (Matrix.kronecker_mulVec_vec (1 : Matrix κ' κ' ℝ) ΔV W).symm

end KroneckerBridges

/-! ### 2. Augmented State Space and Lifted Weight-Based Model -/

/-- The lifted global state space $S_{\mathrm{aug}} := S \oplus \mathbb{R}^{k \times m} \oplus
\mathbb{R}^{k \times n}$ equipped with the $\ell^2$ Hilbert direct-sum norm and inner product. -/
abbrev AugmentedState (S κ μ ν : Type*) : Type _ :=
  WithLp 2 (S × WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ))

/-- Triple constructor $(h, V, Q) \mapsto (h, (V, Q))$ in `AugmentedState S κ μ ν`. -/
def mkAugmentedState {S κ μ ν : Type*} (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    AugmentedState S κ μ ν :=
  WithLp.toLp 2 (h, WithLp.toLp 2 (V, Q))

@[simp, grind =]
theorem fst_mkAugmentedState {S κ μ ν : Type*} (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    (mkAugmentedState h V Q).fst = h :=
  rfl

@[simp, grind =]
theorem snd_mkAugmentedState {S κ μ ν : Type*} (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    (mkAugmentedState h V Q).snd = WithLp.toLp 2 (V, Q) :=
  rfl

@[simp, grind =]
theorem snd_fst_mkAugmentedState {S κ μ ν : Type*} (h : S) (V : Matrix κ μ ℝ)
    (Q : Matrix κ ν ℝ) : (mkAugmentedState h V Q).snd.fst = V :=
  rfl

@[simp, grind =]
theorem snd_snd_mkAugmentedState {S κ μ ν : Type*} (h : S) (V : Matrix κ μ ℝ)
    (Q : Matrix κ ν ℝ) : (mkAugmentedState h V Q).snd.snd = Q :=
  rfl

/-- Zero-vector characterization in `AugmentedState S κ μ ν`. -/
theorem mkAugmentedState_eq_zero_iff {S κ μ ν : Type*} [AddCommGroup S]
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    mkAugmentedState h V Q = 0 ↔ h = 0 ∧ V = 0 ∧ Q = 0 := by
  refine ⟨fun h0 ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · exact congr_arg (fun z : AugmentedState S κ μ ν ↦ z.ofLp.1) h0
  · exact congr_arg (fun z : AugmentedState S κ μ ν ↦ z.ofLp.2.ofLp.1) h0
  · exact congr_arg (fun z : AugmentedState S κ μ ν ↦ z.ofLp.2.ofLp.2) h0
  · rintro ⟨rfl, rfl, rfl⟩
    exact WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

section AugmentedProjections

variable {S κ μ ν : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [Fintype κ] [Fintype μ] [Fintype ν]

/-- Orthogonal block inclusion $h \mapsto (h, 0, 0)$ into `AugmentedState S κ μ ν`. -/
noncomputable def augInl₁ : S →L[ℝ] AugmentedState S κ μ ν :=
  WithLp.inlL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ))

/-- Orthogonal block inclusion $V \mapsto (0, V, 0)$ into `AugmentedState S κ μ ν`. -/
noncomputable def augInl₂ : Matrix κ μ ℝ →L[ℝ] AugmentedState S κ μ ν :=
  (WithLp.inrL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ))).comp
    (WithLp.inlL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))

/-- Orthogonal block inclusion $Q \mapsto (0, 0, Q)$ into `AugmentedState S κ μ ν`. -/
noncomputable def augInl₃ : Matrix κ ν ℝ →L[ℝ] AugmentedState S κ μ ν :=
  (WithLp.inrL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ))).comp
    (WithLp.inrL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))

/-- Orthogonal projection $(h, V, Q) \mapsto h$ from `AugmentedState S κ μ ν` onto $S$. -/
noncomputable def augFst : AugmentedState S κ μ ν →L[ℝ] S :=
  WithLp.fstL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ))

/-- Orthogonal projection $(h, V, Q) \mapsto V$ onto the weight-site block. -/
noncomputable def augSnd : AugmentedState S κ μ ν →L[ℝ] Matrix κ μ ℝ :=
  (WithLp.fstL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ)).comp
    (WithLp.sndL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))

/-- Orthogonal projection $(h, V, Q) \mapsto Q$ onto the weighted-output block. -/
noncomputable def augThd : AugmentedState S κ μ ν →L[ℝ] Matrix κ ν ℝ :=
  (WithLp.sndL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ)).comp
    (WithLp.sndL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))

@[simp, grind =]
theorem augInl₁_apply (h : S) : augInl₁ (κ := κ) (μ := μ) (ν := ν) h = mkAugmentedState h 0 0 :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

@[simp, grind =]
theorem augInl₂_apply (V : Matrix κ μ ℝ) : augInl₂ (S := S) (ν := ν) V = mkAugmentedState 0 V 0 :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

@[simp, grind =]
theorem augInl₃_apply (Q : Matrix κ ν ℝ) : augInl₃ (S := S) (μ := μ) Q = mkAugmentedState 0 0 Q :=
  WithLp.ofLp_injective 2 <| Prod.ext rfl <| WithLp.ofLp_injective 2 <| Prod.ext rfl rfl

@[simp, grind =]
theorem augFst_apply (hAug : AugmentedState S κ μ ν) : augFst hAug = hAug.fst :=
  rfl

@[simp, grind =]
theorem augSnd_apply (hAug : AugmentedState S κ μ ν) : augSnd hAug = hAug.snd.fst :=
  rfl

@[simp, grind =]
theorem augThd_apply (hAug : AugmentedState S κ μ ν) : augThd hAug = hAug.snd.snd :=
  rfl

/-- Decomposition `mkAugmentedState h V Q = augInl₁ h + augInl₂ V + augInl₃ Q`. -/
theorem mkAugmentedState_eq_add (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) :
    mkAugmentedState h V Q = augInl₁ h + augInl₂ V + augInl₃ Q :=
  WithLp.ofLp_injective 2 <| Prod.ext (by simp) <|
    WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)

/-- Partition of the identity on `AugmentedState S κ μ ν` into the three coordinate idempotents. -/
theorem augInl_comp_augProj_sum :
    (augInl₁ (S := S) (κ := κ) (μ := μ) (ν := ν)).comp augFst +
      augInl₂.comp augSnd + augInl₃.comp augThd =
      ContinuousLinearMap.id ℝ (AugmentedState S κ μ ν) := by
  ext hAug
  exact (mkAugmentedState_eq_add hAug.fst hAug.snd.fst hAug.snd.snd).symm

end AugmentedProjections

section AugmentedAdjoints

variable {S κ μ ν : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [Fintype κ] [Fintype μ] [Fintype ν]

@[simp, grind =]
theorem adjoint_augFst :
    ContinuousLinearMap.adjoint (augFst (S := S) (κ := κ) (μ := μ) (ν := ν)) = augInl₁ :=
  WithLp.adjoint_fstL ℝ S _

@[simp, grind =]
theorem adjoint_augInl₁ :
    ContinuousLinearMap.adjoint (augInl₁ (S := S) (κ := κ) (μ := μ) (ν := ν)) = augFst :=
  WithLp.adjoint_inlL ℝ S _

@[simp, grind =]
theorem adjoint_augSnd :
    ContinuousLinearMap.adjoint (augSnd (S := S) (κ := κ) (μ := μ) (ν := ν)) = augInl₂ :=
  (ContinuousLinearMap.adjoint_comp
    (WithLp.fstL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))
    (WithLp.sndL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))).trans <|
    congrArg₂ ContinuousLinearMap.comp
      (WithLp.adjoint_sndL ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))
      (WithLp.adjoint_fstL ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))

@[simp, grind =]
theorem adjoint_augInl₂ :
    ContinuousLinearMap.adjoint (augInl₂ (S := S) (κ := κ) (μ := μ) (ν := ν)) = augSnd :=
  (congrArg ContinuousLinearMap.adjoint (adjoint_augSnd (S := S) (κ := κ) (μ := μ)
    (ν := ν)).symm).trans
    (ContinuousLinearMap.adjoint_adjoint (augSnd (S := S) (κ := κ) (μ := μ) (ν := ν)))

@[simp, grind =]
theorem adjoint_augThd :
    ContinuousLinearMap.adjoint (augThd (S := S) (κ := κ) (μ := μ) (ν := ν)) = augInl₃ :=
  (ContinuousLinearMap.adjoint_comp
    (WithLp.sndL 2 ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))
    (WithLp.sndL 2 ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))).trans <|
    congrArg₂ ContinuousLinearMap.comp
      (WithLp.adjoint_sndL ℝ S (WithLp 2 (Matrix κ μ ℝ × Matrix κ ν ℝ)))
      (WithLp.adjoint_sndL ℝ (Matrix κ μ ℝ) (Matrix κ ν ℝ))

@[simp, grind =]
theorem adjoint_augInl₃ :
    ContinuousLinearMap.adjoint (augInl₃ (S := S) (κ := κ) (μ := μ) (ν := ν)) = augThd :=
  (congrArg ContinuousLinearMap.adjoint (adjoint_augThd (S := S) (κ := κ) (μ := μ)
    (ν := ν)).symm).trans
    (ContinuousLinearMap.adjoint_adjoint (augThd (S := S) (κ := κ) (μ := μ) (ν := ν)))

end AugmentedAdjoints

section AugmentedConstraint

variable {S X κ μ ν : Type*}

/-- The lifted weight-based constraint
$\mathcal{F}_{\mathrm{aug}}((h, V, Q), x, W) = (\mathcal{G}_h(h, V, Q, x),
\mathcal{G}_V(h, V, Q, x), Q - V W^\top)$ on `AugmentedState S κ μ ν`. -/
def augmentedConstraint [Fintype μ]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (hAug : AugmentedState S κ μ ν) (x : X) (W : Matrix ν μ ℝ) :
    AugmentedState S κ μ ν :=
  mkAugmentedState
    (G_h hAug.fst hAug.snd.fst hAug.snd.snd x)
    (G_V hAug.fst hAug.snd.fst hAug.snd.snd x)
    (hAug.snd.snd - hAug.snd.fst * Wᵀ)

theorem augmentedConstraint_def [Fintype μ]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (hAug : AugmentedState S κ μ ν) (x : X) (W : Matrix ν μ ℝ) :
    augmentedConstraint G_h G_V hAug x W =
      mkAugmentedState
        (G_h hAug.fst hAug.snd.fst hAug.snd.snd x)
        (G_V hAug.fst hAug.snd.fst hAug.snd.snd x)
        (hAug.snd.snd - hAug.snd.fst * Wᵀ) :=
  rfl

@[simp, grind =]
theorem augmentedConstraint_mkAugmentedState [Fintype μ]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) (x : X) (W : Matrix ν μ ℝ) :
    augmentedConstraint G_h G_V (mkAugmentedState h V Q) x W =
      mkAugmentedState (G_h h V Q x) (G_V h V Q x) (Q - V * Wᵀ) :=
  rfl

/-- Zero-locus equivalence for the lifted system: $\mathcal{F}_{\mathrm{aug}}((h, V, Q), x, W) = 0$
holds if and only if $\mathcal{G}_h(h, V, Q, x) = 0$, $\mathcal{G}_V(h, V, Q, x) = 0$, and
$Q = V W^\top$. -/
theorem augmentedConstraint_eq_zero_iff [AddCommGroup S] [Fintype μ]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (h : S) (V : Matrix κ μ ℝ) (Q : Matrix κ ν ℝ) (x : X) (W : Matrix ν μ ℝ) :
    augmentedConstraint G_h G_V (mkAugmentedState h V Q) x W = 0 ↔
      G_h h V Q x = 0 ∧ G_V h V Q x = 0 ∧ Q = V * Wᵀ := by
  rw [augmentedConstraint_mkAugmentedState, mkAugmentedState_eq_zero_iff, sub_eq_zero]

/-- Parameter Fréchet derivative of `augmentedConstraint`: because $\mathcal{G}_h$ and
$\mathcal{G}_V$ do not depend directly on $W$, $D_W \mathcal{F}_{\mathrm{aug}} =
\mathrm{augInl}_3 \circ \mathrm{weightActionCLM}(V)$. -/
theorem hasFDerivAt_augmentedConstraint_param [NormedAddCommGroup S] [NormedSpace ℝ S]
    [Fintype κ] [Fintype μ] [Fintype ν]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (hAug : AugmentedState S κ μ ν) (x : X) (W : Matrix ν μ ℝ) :
    HasFDerivAt (fun W' ↦ augmentedConstraint G_h G_V hAug x W')
      (augInl₃.comp (weightActionCLM hAug.snd.fst)) W := by
  have hlin :
      (fun W' : Matrix ν μ ℝ ↦ augmentedConstraint G_h G_V hAug x W') =
        fun W' ↦
          (augInl₁ (G_h hAug.fst hAug.snd.fst hAug.snd.snd x) +
            augInl₂ (G_V hAug.fst hAug.snd.fst hAug.snd.snd x)) +
            augInl₃ (hAug.snd.snd - hAug.snd.fst * W'ᵀ) := by
    ext W'
    exact mkAugmentedState_eq_add _ _ _
  rw [hlin]
  exact (augInl₃.hasFDerivAt.comp W
    (hasFDerivAt_sub_mul_transpose_right hAug.snd.snd hAug.snd.fst W)).const_add _

/-- Parameter Jacobian $D_W \mathcal{F}_{\mathrm{aug}} = (0, 0, -(V \otimes I_n))^\top$. -/
@[simp, grind =]
theorem paramJacobian_augmentedConstraint [NormedAddCommGroup S] [NormedSpace ℝ S]
    [Fintype κ] [Fintype μ] [Fintype ν]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (hAug : AugmentedState S κ μ ν) (x : X) (W : Matrix ν μ ℝ) :
    paramJacobian (augmentedConstraint G_h G_V) hAug x W =
      augInl₃.comp (weightActionCLM hAug.snd.fst) := by
  rw [paramJacobian_def]
  exact (hasFDerivAt_augmentedConstraint_param G_h G_V hAug x W).fderiv

/-- The $3 \times 3$ block parameter kernel $\mathcal{K}_{\mathrm{aug}} =
\mathrm{diag}(0, 0, V V^\top \otimes I_n)$ of `augmentedConstraint`. -/
@[simp, grind =]
theorem paramKernel_augmentedConstraint
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
    [Fintype κ] [Fintype μ] [Fintype ν]
    (G_h : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → S)
    (G_V : S → Matrix κ μ ℝ → Matrix κ ν ℝ → X → Matrix κ μ ℝ)
    (hAug : AugmentedState S κ μ ν) (x : X) (W : Matrix ν μ ℝ) :
    paramKernel (augmentedConstraint G_h G_V) hAug x W =
      augInl₃.comp ((kroneckerCoreCLM hAug.snd.fst).comp augThd) := by
  rw [paramKernel_def, paramJacobian_augmentedConstraint, ContinuousLinearMap.adjoint_comp,
    adjoint_augInl₃]
  ext u
  simp only [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
    (weightActionCLM hAug.snd.fst), weightActionCLM_comp_adjoint]

end AugmentedConstraint

end Papers.arxiv_2605_08746
