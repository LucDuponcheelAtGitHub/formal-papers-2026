module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, "Calculations for a
   general maximum principle: 1993 notes on the normalized parabolic $p$-Laplacian",
   arXiv:2609.13209, https://arxiv.org/abs/2609.13209. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace

/-!
# Quasilinear Diffusion Operators, Structure Function, and Normalized $p$-Laplacian

This module formalizes the differential operators and algebraic structure identities from Section 1
and equations (1)--(4), (9), (15), and (34) of Garofalo's 1993 notes on the normalized parabolic
$p$-Laplacian (`arXiv:2609.13209`).

## Main declarations

* `Papers.arxiv_2609_13209.structureFn`: the radial eigenvalue structure function
  $\Lambda(s) = 2s\,\Phi''(s) + \Phi'(s)$.
* `Papers.arxiv_2609_13209.diffusionOp`: the quasilinear diffusion operator
  $A(\Phi, v)(w) = 2\Phi''(\|v\|^2)\langle v, w\rangle v + \Phi'(\|v\|^2)w$ corresponding to
  $a_{ij}(Du) = 2\Phi''(|Du|^2)u_i u_j + \Phi'(|Du|^2)\delta_{ij}$.
* `Papers.arxiv_2609_13209.normalizedDiffusionOp`: the normalized diffusion operator
  $D(\Phi, v) = \Lambda(\|v\|^2)^{-1} A(\Phi, v)$ corresponding to $d_{ij} = a_{ij}/\Lambda$.
* `Papers.arxiv_2609_13209.diffusionOp_self`,
  `Papers.arxiv_2609_13209.diffusionOp_of_inner_eq_zero`,
  `Papers.arxiv_2609_13209.inner_diffusionOp_nonneg`: spectral action of $A(\Phi, v)$ on $v$
  and $v^\perp$, and positive semidefiniteness for $\Phi' \ge 0$ and $\Lambda \ge 0$.
* `Papers.arxiv_2609_13209.inner_normalizedDiffusionOp_self`: the contraction identity
  $d_{ij} u_i u_j = \|Du\|^2$.
* `Papers.arxiv_2609_13209.trace_fderiv_deriv_smul_gradient_eq`,
  `Papers.arxiv_2609_13209.trace_diffusionOp_comp_hessianOperator`: equivalence between the
  divergence form $\mathrm{div}(\Phi'(\|\nabla u\|^2)\nabla u)$ and the non-divergence trace
  $\mathrm{tr}(A(\Phi, \nabla u) \circ H_u) = 2\Phi''(\|\nabla u\|^2)\Delta_\infty u +
  \Phi'(\|\nabla u\|^2)\Delta u$.
* `Papers.arxiv_2609_13209.pLaplacianPotential`,
  `Papers.arxiv_2609_13209.trace_diffusionOp_pLaplacianPotential_eq_classicalPLaplacian`,
  `Papers.arxiv_2609_13209.normalizedPLaplacianOp`,
  `Papers.arxiv_2609_13209.normalizedPLaplacianOp_self`,
  `Papers.arxiv_2609_13209.normalizedPLaplacianOp_of_inner_eq_zero`: specialization to the
  parabolic $p$-Laplacian and normalized parabolic $p$-Laplacian.

## Source correspondence

* `Garofalo-1993-notes-arxiv.tex`, equations (1), (2), (3),
  and $\Lambda(s) := 2s\Phi''(s) + \Phi'(s)$:
  `structureFn`, `diffusionOp`, `pLaplacianPotential`,
  `trace_diffusionOp_pLaplacianPotential_eq_classicalPLaplacian`, `normalizedPLaplacianOp`.
* `garofalo-1993-notes-scan.pdf`, equations (1)--(4), (9), (15),
  and (34): `trace_fderiv_deriv_smul_gradient_eq`, `trace_diffusionOp_comp_hessianOperator`,
  `orthonormalBasis_inner_diffusionOp`, `normalizedDiffusionOp`,
  `inner_normalizedDiffusionOp_self`.

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Laplacian TauCeti TauCeti.PDE
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2609_13209

/-! ### Structure function and diffusion operators -/

/-- The scalar **structure function** $\Lambda(s) = 2s\,\Phi''(s) + \Phi'(s)$ associated with a
scalar nonlinearity $\Phi : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def structureFn (Φ : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * s * deriv (deriv Φ) s + deriv Φ s

/-- Definitional unfolding of `structureFn`. -/
theorem structureFn_def (Φ : ℝ → ℝ) (s : ℝ) :
    structureFn Φ s = 2 * s * deriv (deriv Φ) s + deriv Φ s :=
  rfl

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **quasilinear diffusion operator** $A(\Phi, v) : E \to_L[\mathbb{R}] E$ given by
$A(\Phi, v)(w) = 2\Phi''(\|v\|^2)\langle v, w\rangle v + \Phi'(\|v\|^2)w$, representing the
coefficient matrix $a_{ij}(Du) = 2\Phi''(|Du|^2)u_i u_j + \Phi'(|Du|^2)\delta_{ij}$. -/
@[expose] def diffusionOp (Φ : ℝ → ℝ) (v : E) : E →L[ℝ] E :=
  (2 * deriv (deriv Φ) (‖v‖ ^ 2)) • (innerSL ℝ v).smulRight v +
    (deriv Φ (‖v‖ ^ 2)) • ContinuousLinearMap.id ℝ E

/-- Evaluation formula for `diffusionOp`. -/
@[simp]
theorem diffusionOp_apply (Φ : ℝ → ℝ) (v w : E) :
    diffusionOp Φ v w =
      (2 * deriv (deriv Φ) (‖v‖ ^ 2) * ⟪v, w⟫_ℝ) • v + deriv Φ (‖v‖ ^ 2) • w := by
  simp only [diffusionOp, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_smul]

/-- Action of `diffusionOp Φ v` along $v$: $v$ is an eigenvector with eigenvalue
$\Lambda(\|v\|^2)$. -/
theorem diffusionOp_self (Φ : ℝ → ℝ) (v : E) :
    diffusionOp Φ v v = structureFn Φ (‖v‖ ^ 2) • v := by
  rw [diffusionOp_apply, real_inner_self_eq_norm_sq, structureFn_def, add_smul]
  congr 1
  congr 1
  ring

/-- Action of `diffusionOp Φ v` on any vector $w \perp v$: $w$ is an eigenvector with eigenvalue
$\Phi'(\|v\|^2)$. -/
theorem diffusionOp_of_inner_eq_zero {Φ : ℝ → ℝ} {v w : E} (hvw : ⟪v, w⟫_ℝ = 0) :
    diffusionOp Φ v w = deriv Φ (‖v‖ ^ 2) • w := by
  simp [diffusionOp_apply, hvw]

/-- Inner product of `diffusionOp Φ v` with two vectors. -/
theorem inner_diffusionOp (Φ : ℝ → ℝ) (v w₁ w₂ : E) :
    ⟪diffusionOp Φ v w₁, w₂⟫_ℝ =
      2 * deriv (deriv Φ) (‖v‖ ^ 2) * ⟪v, w₁⟫_ℝ * ⟪v, w₂⟫_ℝ +
        deriv Φ (‖v‖ ^ 2) * ⟪w₁, w₂⟫_ℝ := by
  rw [diffusionOp_apply, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real]

/-- Symmetry of `diffusionOp Φ v` as a linear endomorphism of $E$. -/
theorem isSymmetric_diffusionOp (Φ : ℝ → ℝ) (v : E) :
    (diffusionOp Φ v).toLinearMap.IsSymmetric := by
  intro w₁ w₂
  simp only [ContinuousLinearMap.coe_coe]
  rw [real_inner_comm ((diffusionOp Φ v) w₂) w₁, inner_diffusionOp, inner_diffusionOp,
    real_inner_comm w₂ w₁]
  ring

/-- Quadratic form of `diffusionOp Φ v`: $\langle A(\Phi, v)v, v\rangle =
\Lambda(\|v\|^2)\|v\|^2$. -/
theorem inner_diffusionOp_self (Φ : ℝ → ℝ) (v : E) :
    ⟪diffusionOp Φ v v, v⟫_ℝ = structureFn Φ (‖v‖ ^ 2) * ‖v‖ ^ 2 := by
  rw [diffusionOp_self, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `diffusionOp Φ v` whenever $\Phi'(\|v\|^2) \ge 0$ and
$\Lambda(\|v\|^2) \ge 0$. -/
theorem inner_diffusionOp_nonneg {Φ : ℝ → ℝ} {v : E}
    (hΦ' : 0 ≤ deriv Φ (‖v‖ ^ 2)) (hΛ : 0 ≤ structureFn Φ (‖v‖ ^ 2)) (w : E) :
    0 ≤ ⟪diffusionOp Φ v w, w⟫_ℝ := by
  by_cases hv : v = 0
  · subst hv
    rw [inner_diffusionOp]
    simp only [inner_zero_left, mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add] at hΦ' ⊢
    exact mul_nonneg hΦ' real_inner_self_nonneg
  · have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hcs : ⟪v, w⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
      have h1 : |⟪v, w⟫_ℝ| ≤ ‖v‖ * ‖w‖ := abs_real_inner_le_norm v w
      calc
        ⟪v, w⟫_ℝ ^ 2 = |⟪v, w⟫_ℝ| ^ 2 := (sq_abs _).symm
        _ ≤ (‖v‖ * ‖w‖) ^ 2 := by gcongr
        _ = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by ring
    have hid : ‖v‖ ^ 2 * ⟪diffusionOp Φ v w, w⟫_ℝ =
        structureFn Φ (‖v‖ ^ 2) * ⟪v, w⟫_ℝ ^ 2 +
          deriv Φ (‖v‖ ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) := by
      rw [inner_diffusionOp, real_inner_self_eq_norm_sq, structureFn_def]
      ring
    have hrhs : 0 ≤ structureFn Φ (‖v‖ ^ 2) * ⟪v, w⟫_ℝ ^ 2 +
        deriv Φ (‖v‖ ^ 2) * (‖v‖ ^ 2 * ‖w‖ ^ 2 - ⟪v, w⟫_ℝ ^ 2) :=
      add_nonneg (mul_nonneg hΛ (sq_nonneg _)) (mul_nonneg hΦ' (sub_nonneg.mpr hcs))
    rw [← hid] at hrhs
    exact nonneg_of_mul_nonneg_right hrhs hv2

/-- Matrix entries of `diffusionOp Φ v` in any orthonormal basis `b`, matching
$a_{ij}(Du) = 2\Phi''(|Du|^2)u_i u_j + \Phi'(|Du|^2)\delta_{ij}$. -/
theorem orthonormalBasis_inner_diffusionOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) (Φ : ℝ → ℝ) (v : E) (i j : ι) :
    ⟪diffusionOp Φ v (b j), b i⟫_ℝ =
      2 * deriv (deriv Φ) (‖v‖ ^ 2) * ⟪v, b i⟫_ℝ * ⟪v, b j⟫_ℝ +
        deriv Φ (‖v‖ ^ 2) * (if i = j then 1 else 0) := by
  rw [inner_diffusionOp, b.inner_eq_ite]
  congr 1
  · ring
  · simp [eq_comm]

/-- The **normalized diffusion operator** $D(\Phi, v) = \Lambda(\|v\|^2)^{-1} A(\Phi, v)$,
corresponding to $d_{ij} = a_{ij} / \Lambda$. -/
@[expose] def normalizedDiffusionOp (Φ : ℝ → ℝ) (v : E) : E →L[ℝ] E :=
  (structureFn Φ (‖v‖ ^ 2))⁻¹ • diffusionOp Φ v

/-- Evaluation formula for `normalizedDiffusionOp`. -/
@[simp]
theorem normalizedDiffusionOp_apply (Φ : ℝ → ℝ) (v w : E) :
    normalizedDiffusionOp Φ v w = (structureFn Φ (‖v‖ ^ 2))⁻¹ • diffusionOp Φ v w :=
  rfl

/-- Fixed-vector property $D(\Phi, v)(v) = v$ when $\Lambda(\|v\|^2) \ne 0$. -/
theorem normalizedDiffusionOp_self {Φ : ℝ → ℝ} {v : E}
    (hΛ : structureFn Φ (‖v‖ ^ 2) ≠ 0) :
    normalizedDiffusionOp Φ v v = v := by
  rw [normalizedDiffusionOp_apply, diffusionOp_self, smul_smul, inv_mul_cancel₀ hΛ, one_smul]

/-- The quadratic contraction identity $d_{ij} u_i u_j = \|Du\|^2$ (equations (9) and (34)) when
$\Lambda(\|v\|^2) \ne 0$. -/
theorem inner_normalizedDiffusionOp_self {Φ : ℝ → ℝ} {v : E}
    (hΛ : structureFn Φ (‖v‖ ^ 2) ≠ 0) :
    ⟪normalizedDiffusionOp Φ v v, v⟫_ℝ = ‖v‖ ^ 2 := by
  rw [normalizedDiffusionOp_self hΛ, real_inner_self_eq_norm_sq]

/-- Matrix entries of `normalizedDiffusionOp Φ v` in any orthonormal basis `b`. -/
theorem orthonormalBasis_inner_normalizedDiffusionOp {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (Φ : ℝ → ℝ) (v : E) (i j : ι) :
    ⟪normalizedDiffusionOp Φ v (b j), b i⟫_ℝ =
      ⟪diffusionOp Φ v (b j), b i⟫_ℝ / structureFn Φ (‖v‖ ^ 2) := by
  rw [normalizedDiffusionOp_apply, inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]

/-- The **normalized $p$-Laplacian coefficient operator**
$I + (p - 2)\xi \otimes \xi$ ($\xi = v / \|v\|$) appearing on the right-hand side of the
normalized parabolic $p$-Laplacian $u_t = \Delta u + (p - 2)|\nabla u|^{-2}\nabla^2 u(\nabla u,
\nabla u)$. -/
@[expose] def normalizedPLaplacianOp (p : ℝ) (v : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E + ((p - 2) / ‖v‖ ^ 2) • (innerSL ℝ v).smulRight v

/-- Evaluation formula for `normalizedPLaplacianOp`. -/
@[simp]
theorem normalizedPLaplacianOp_apply (p : ℝ) (v w : E) :
    normalizedPLaplacianOp p v w = w + (((p - 2) / ‖v‖ ^ 2) * ⟪v, w⟫_ℝ) • v := by
  simp [normalizedPLaplacianOp, smul_smul]

/-- Eigenvalue $p - 1$ of `normalizedPLaplacianOp p v` along $v \ne 0$. -/
theorem normalizedPLaplacianOp_self {p : ℝ} {v : E} (hv : v ≠ 0) :
    normalizedPLaplacianOp p v v = (p - 1) • v := by
  have hn2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [normalizedPLaplacianOp_apply, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn2]
  conv_lhs => arg 1; rw [← one_smul ℝ v]
  rw [← add_smul]
  congr 1
  ring

/-- Eigenvalue $1$ of `normalizedPLaplacianOp p v` on the orthogonal complement $v^\perp$. -/
theorem normalizedPLaplacianOp_of_inner_eq_zero {p : ℝ} {v w : E} (hvw : ⟪v, w⟫_ℝ = 0) :
    normalizedPLaplacianOp p v w = w := by
  simp [normalizedPLaplacianOp_apply, hvw]

end InnerProduct

/-! ### Trace contractions and divergence equivalence -/

section FiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma trace_smulRight_innerSL_comp (v : E) (T : E →ₗ[ℝ] E) :
    LinearMap.trace ℝ E (((innerSL ℝ v).smulRight v).toLinearMap ∘ₗ T) = ⟪T v, v⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, inner_smul_right]
  have hsum : ∑ i, ⟪v, T (b i)⟫_ℝ * ⟪b i, v⟫_ℝ = ⟪T (∑ i, ⟪b i, v⟫_ℝ • b i), v⟫_ℝ := by
    rw [map_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    ring
  have hv : ∑ i, ⟪b i, v⟫_ℝ • b i = v := by
    simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr v
  rw [hsum, hv]

private lemma iterGradChain_one_eq_hess (f : E → ℝ) (y : E) :
    iteratedGradientChain f 1 y = hessianOperator f y := by
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero, fderiv_gradient]

/-- Trace contraction of `diffusionOp Φ (∇ u x)` against `hessianOperator u x`:
$\mathrm{tr}(A(\Phi, \nabla u) \circ H_u) = 2\Phi''(\|\nabla u\|^2)\Delta_\infty u +
\Phi'(\|\nabla u\|^2)\Delta u$. -/
theorem trace_diffusionOp_comp_hessianOperator (Φ : ℝ → ℝ) (u : E → ℝ) (x : E) :
    LinearMap.trace ℝ E
        ((diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) =
      2 * deriv (deriv Φ) (‖∇ u x‖ ^ 2) * infinityLaplacian u x +
        deriv Φ (‖∇ u x‖ ^ 2) * Δ u x := by
  have hop : (diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap =
      (2 * deriv (deriv Φ) (‖∇ u x‖ ^ 2)) •
        (((innerSL ℝ (∇ u x)).smulRight (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) +
      (deriv Φ (‖∇ u x‖ ^ 2)) • (hessianOperator u x).toLinearMap := by
    ext w
    simp [diffusionOp_apply, smul_smul]
  rw [hop, map_add, map_smul, map_smul, trace_smulRight_innerSL_comp, infinityLaplacian_def,
    TauCeti.laplacian_eq_trace_iteratedGradientChain_one, iterGradChain_one_eq_hess]
  simp only [smul_eq_mul, ContinuousLinearMap.coe_coe]

/-- Derivative of the flux vector field $y \mapsto \Phi'(\|\nabla u(y)\|^2)\nabla u(y)$ at $x$
for a $C^2$ function $u$ and differentiable $\Phi'$ at $\|\nabla u(x)\|^2$. -/
theorem hasFDerivAt_deriv_smul_gradient {Φ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hΦ' : DifferentiableAt ℝ (deriv Φ) (‖∇ u x‖ ^ 2)) :
    HasFDerivAt (fun y ↦ deriv Φ (‖∇ u y‖ ^ 2) • ∇ u y)
      ((diffusionOp Φ (∇ u x)).comp (hessianOperator u x)) x := by
  have hg : HasFDerivAt (∇ u) (hessianOperator u x) x := hu.hasFDerivAt_gradient
  have hnormsq : HasFDerivAt (fun y ↦ ‖∇ u y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (∇ u x)).comp (hessianOperator u x))) x := by
    have hn2 := hg.norm_sq
    convert hn2 using 1
    ext w
    simp [two_smul]
  have hscalar : HasFDerivAt (deriv Φ ∘ fun y ↦ ‖∇ u y‖ ^ 2)
      (deriv (deriv Φ) (‖∇ u x‖ ^ 2) •
        ((2 : ℝ) • ((innerSL ℝ (∇ u x)).comp (hessianOperator u x)))) x :=
    HasDerivAt.comp_hasFDerivAt x hΦ'.hasDerivAt hnormsq
  have hprod : HasFDerivAt (fun y ↦ deriv Φ (‖∇ u y‖ ^ 2) • ∇ u y)
      (deriv Φ (‖∇ u x‖ ^ 2) • hessianOperator u x +
        (deriv (deriv Φ) (‖∇ u x‖ ^ 2) •
          ((2 : ℝ) • ((innerSL ℝ (∇ u x)).comp (hessianOperator u x)))).smulRight (∇ u x)) x :=
    hscalar.smul hg
  convert hprod using 1
  ext w
  simp only [ContinuousLinearMap.comp_apply, diffusionOp_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, add_comm]
  congr 1
  congr 1
  ring

/-- Equivalence of the divergence-form and non-divergence operators (equations (1) and (2)):
$\mathrm{div}(\Phi'(\|\nabla u\|^2)\nabla u)(x) =
\mathrm{tr}(A(\Phi, \nabla u(x)) \circ H_u(x))$. -/
theorem trace_fderiv_deriv_smul_gradient_eq {Φ : ℝ → ℝ} {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hΦ' : DifferentiableAt ℝ (deriv Φ) (‖∇ u x‖ ^ 2)) :
    LinearMap.trace ℝ E
        (fderiv ℝ (fun y ↦ deriv Φ (‖∇ u y‖ ^ 2) • ∇ u y) x).toLinearMap =
      LinearMap.trace ℝ E
        ((diffusionOp Φ (∇ u x)).toLinearMap ∘ₗ (hessianOperator u x).toLinearMap) := by
  rw [(hasFDerivAt_deriv_smul_gradient hu hΦ').fderiv]
  rfl

/-! ### Specialization to the parabolic $p$-Laplacian -/

/-- The scalar potential $\Phi_p(s) = \frac{2}{p} s^{p/2}$ whose derivative
$\Phi_p'(s) = s^{(p-2)/2}$ generates the $p$-Laplacian. -/
@[expose] def pLaplacianPotential (p s : ℝ) : ℝ :=
  (2 / p) * s ^ (p / 2)

/-- First derivative $\Phi_p'(s) = s^{(p-2)/2}$ for $p \ne 0$ and $s > 0$. -/
theorem deriv_pLaplacianPotential {p s : ℝ} (hp : p ≠ 0) (hs : 0 < s) :
    deriv (pLaplacianPotential p) s = s ^ ((p - 2) / 2) := by
  have hd : HasDerivAt (pLaplacianPotential p) ((2 / p) * ((p / 2) * s ^ (p / 2 - 1))) s := by
    unfold pLaplacianPotential
    exact ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul (2 / p))
  rw [hd.deriv]
  have hcoeff : (2 / p) * (p / 2) = 1 := by field_simp [hp]
  have hexp : p / 2 - 1 = (p - 2) / 2 := by ring
  rw [← mul_assoc, hcoeff, one_mul, hexp]

/-- Second derivative $\Phi_p''(s) = \frac{p - 2}{2} s^{(p - 4)/2}$ for $p \ne 0$ and $s > 0$. -/
theorem deriv_deriv_pLaplacianPotential {p s : ℝ} (hp : p ≠ 0) (hs : 0 < s) :
    deriv (deriv (pLaplacianPotential p)) s = ((p - 2) / 2) * s ^ ((p - 4) / 2) := by
  have hev : deriv (pLaplacianPotential p) =ᶠ[nhds s] fun r ↦ r ^ ((p - 2) / 2) := by
    filter_upwards [eventually_gt_nhds hs] with r hr
    exact deriv_pLaplacianPotential hp hr
  rw [hev.deriv_eq]
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ ((p - 2) / 2))
      (((p - 2) / 2) * s ^ ((p - 2) / 2 - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  rw [hd.deriv]
  congr 2
  ring

/-- Structure function $\Lambda_p(s) = (p - 1) s^{(p - 2)/2}$ for the $p$-Laplacian ($p \ne 0$,
$s > 0$). -/
theorem structureFn_pLaplacianPotential {p s : ℝ} (hp : p ≠ 0) (hs : 0 < s) :
    structureFn (pLaplacianPotential p) s = (p - 1) * s ^ ((p - 2) / 2) := by
  rw [structureFn_def, deriv_deriv_pLaplacianPotential hp hs, deriv_pLaplacianPotential hp hs]
  have hs1 : s * s ^ ((p - 4) / 2) = s ^ ((p - 2) / 2) := by
    conv_lhs => arg 1; rw [← Real.rpow_one s]
    rw [← Real.rpow_add hs]
    congr 1
    ring
  calc
    2 * s * (((p - 2) / 2) * s ^ ((p - 4) / 2)) + s ^ ((p - 2) / 2)
      = (p - 2) * (s * s ^ ((p - 4) / 2)) + s ^ ((p - 2) / 2) := by ring
    _ = (p - 2) * s ^ ((p - 2) / 2) + s ^ ((p - 2) / 2) := by rw [hs1]
    _ = (p - 1) * s ^ ((p - 2) / 2) := by ring

/-- Identification of the quasilinear trace operator for $\Phi_p$ with
`TauCeti.PDE.classicalPLaplacian` when $p \ne 0$ and $\nabla u(x) \ne 0$. -/
theorem trace_diffusionOp_pLaplacianPotential_eq_classicalPLaplacian {p : ℝ} (hp : p ≠ 0)
    (u : E → ℝ) {x : E} (hx : ∇ u x ≠ 0) :
    LinearMap.trace ℝ E
        ((diffusionOp (pLaplacianPotential p) (∇ u x)).toLinearMap ∘ₗ
          (hessianOperator u x).toLinearMap) =
      classicalPLaplacian p u x := by
  have hn : 0 < ‖∇ u x‖ := norm_pos_iff.mpr hx
  have hs : 0 < ‖∇ u x‖ ^ 2 := sq_pos_of_pos hn
  rw [trace_diffusionOp_comp_hessianOperator, deriv_deriv_pLaplacianPotential hp hs,
    deriv_pLaplacianPotential hp hs, classicalPLaplacian_def]
  have hp4 : (‖∇ u x‖ ^ 2) ^ ((p - 4) / 2) = ‖∇ u x‖ ^ (p - 4) := by
    rw [← Real.rpow_natCast ‖∇ u x‖ 2, ← Real.rpow_mul hn.le]
    congr 1
    norm_num
    ring
  have hp2 : (‖∇ u x‖ ^ 2) ^ ((p - 2) / 2) = ‖∇ u x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖∇ u x‖ 2, ← Real.rpow_mul hn.le]
    congr 1
    norm_num
    ring
  rw [hp4, hp2]
  ring

/-- Dividing `classicalPLaplacian p u x` by $\|\nabla u(x)\|^{p - 2}$ yields the normalized
$p$-Laplacian $\Delta u(x) + (p - 2)\|\nabla u(x)\|^{-2}\Delta_\infty u(x)$
(equation (3)) whenever $\nabla u(x) \ne 0$. -/
theorem classicalPLaplacian_div_norm_rpow (p : ℝ) (u : E → ℝ) {x : E} (hx : ∇ u x ≠ 0) :
    classicalPLaplacian p u x / ‖∇ u x‖ ^ (p - 2) =
      Δ u x + (p - 2) * ‖∇ u x‖ ^ (-2 : ℝ) * infinityLaplacian u x := by
  have hn : 0 < ‖∇ u x‖ := norm_pos_iff.mpr hx
  have hp2 : ‖∇ u x‖ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hsplit : ‖∇ u x‖ ^ (p - 4) = ‖∇ u x‖ ^ (p - 2) * ‖∇ u x‖ ^ (-2 : ℝ) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  rw [classicalPLaplacian_def, hsplit]
  have hnum : ‖∇ u x‖ ^ (p - 2) * Δ u x +
      (p - 2) * (‖∇ u x‖ ^ (p - 2) * ‖∇ u x‖ ^ (-2 : ℝ)) * infinityLaplacian u x =
      ‖∇ u x‖ ^ (p - 2) * (Δ u x + (p - 2) * ‖∇ u x‖ ^ (-2 : ℝ) * infinityLaplacian u x) := by
    ring
  rw [hnum, mul_div_cancel_left₀ _ hp2]

end FiniteDim

end Papers.arxiv_2609_13209
