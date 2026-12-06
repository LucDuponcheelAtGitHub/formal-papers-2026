module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SymmetricFrobenius
public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_01034.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Module
import Papers.arxiv_2609_01034.ArbitraryCodim
import Papers.arxiv_2609_01034.MultiscaleTaylor
import TauCeti.Analysis.Calculus.Gradient

/-!
# Figure 2 Multi-Eigenvalue Persistence and Global $\mathbb{R}^2 \times \mathbb{R}^3$ Witness

This module formalizes the Figure 2 rank-one persistence obstruction (`notes.tex:154-165, 525`)
and a globally valid joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)` for Result 6.1 and Corollary 6.2 of
Raphaël Berthier, *"The Multiple Timescales of Gradient Descent on the Edge of Stability: A
Perturbative Derivation of the Central Flow"* (`arXiv:2609.01034v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_01034.fig2H`, `fig2G`, `fig2H_pert`,
  `Papers.arxiv_2609_01034.fig2_two_eigenvalues_persistence`: Figure 2 rank-one obstruction and
  rank-two PSD solvability on $\mathbb{R}^2 \times \mathbb{R}^3$.
* `Papers.arxiv_2609_01034.witnessH_mat`, `witnessG`, `witnessH`, `witnessZ₀`, `witnessZ₁`,
  `witnessZ₂`, `Papers.arxiv_2609_01034.witness_joint_nonvacuity`: globally valid non-vacuity
  witness satisfying every hypothesis of Result 6.1 and Corollary 6.2 simultaneously.

## Source correspondence (`arXiv:2609.01034v1`)

* `notes.tex`, Section 3 (Figure 2, lines 154--165).
* `notes.tex`, Section 6 (lines 493--547).
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### Figure 2 Example and Joint Multi-Eigenvalue Non-Vacuity Witness on `ℝ² × ℝ³` -/

section Figure2AndWitness

private theorem orthogonalProjectionOnto_eq_subtypeL_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Submodule ℝ E) :
    U.orthogonalProjectionOnto = U.subtypeL.adjoint := by
  rw [← U.adjoint_orthogonalProjection_eq_subtypeL, ContinuousLinearMap.adjoint_adjoint]

private theorem contDiff_valleyX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyX : ValleySpace X Y → X) :=
  (funext fun z ↦ (valleyFst_apply X Y z).symm) ▸ (valleyFst X Y).contDiff

private theorem contDiff_valleyY {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞} :
    ContDiff ℝ n (valleyY : ValleySpace X Y → Y) :=
  (funext fun z ↦ (valleySnd_apply X Y z).symm) ▸ (valleySnd X Y).contDiff

private theorem contDiff_valleyQuad {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : WithTop ℕ∞}
    {H : Y → SymmetricFrobenius X} (hH : ContDiff ℝ n H) :
    ContDiff ℝ n (fun z : ValleySpace X Y ↦ (2⁻¹ : ℝ) * ⟪valleyX z, (H (valleyY z)).toCLM
      (valleyX z)⟫_ℝ) :=
  contDiff_const.mul (contDiff_valleyX.inner ℝ (by
    simpa only [Function.comp_apply, SymmetricFrobenius.toCLMCLM_apply] using
      (SymmetricFrobenius.toCLMCLM.contDiff.comp (hH.comp contDiff_valleyY)).clm_apply
        contDiff_valleyX))

private noncomputable def e2_0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def e2_1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private theorem contDiff_eucCoord {k : ℕ} (i : Fin k) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ (Fin k) ↦ x i) := contDiff_piLp_apply 2

private theorem toCLM_symm {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (M : SymmetricFrobenius A) (u v : A) : ⟪M.toCLM u, v⟫_ℝ = ⟪M.toCLM v, u⟫_ℝ := by
  rw [← ContinuousLinearMap.coe_coe, M.isSymmetric_toCLM, ContinuousLinearMap.coe_coe,
    real_inner_comm]

private theorem hasGradientAt_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v x : E) : HasGradientAt (fun x' : E ↦ ⟪v, x'⟫_ℝ) v x := by
  rw [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E v = innerSL ℝ v by ext y; simp]
  exact (innerSL ℝ v).hasFDerivAt

private theorem hasGradientAt_eucCoord {k : ℕ} (i : Fin k) (x : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (fun x' : EuclideanSpace ℝ (Fin k) ↦ x' i)
      (EuclideanSpace.single i (1 : ℝ)) x :=
  (hasGradientAt_inner _ x).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun _ ↦ by simp [EuclideanSpace.inner_single_left]

private theorem hasGradientAt_quadratic_symmetric {A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℝ A] [CompleteSpace A] (M : SymmetricFrobenius A) (x : A) :
    HasGradientAt (fun x' : A ↦ (2⁻¹ : ℝ) * ⟪x', M.toCLM x'⟫_ℝ) (M.toCLM x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((((ContinuousLinearMap.id ℝ A).hasFDerivAt (x := x)).inner ℝ
    (M.toCLM.hasFDerivAt (x := x))).const_smul (2⁻¹ : ℝ)).congr_fderiv <|
      ContinuousLinearMap.ext fun dx ↦ by
    simp only [smul_apply, smul_eq_mul, fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, toDual_apply_apply]
    rw [real_inner_comm (M.toCLM dx) x, toCLM_symm M dx x, real_inner_comm dx (M.toCLM x)]; ring

private theorem gradY_eq_of_eq_inner {X Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : ValleySpace X Y → ℝ}
    {x : X} {y v : Y} (h : ∀ y' : Y, f (valleyPoint x y') = ⟪v, y'⟫_ℝ) : gradY f x y = v := by
  rw [gradY_def, funext h, (hasGradientAt_inner v y).gradient]

/-- Symmetric $2 \times 2$ Hessian map
$y \mapsto \begin{pmatrix} y_0 & y_2/\sqrt{2} \\ y_2/\sqrt{2} & y_1 \end{pmatrix}$ from Figure 2
(`notes.tex:158-160`). -/
noncomputable def fig2H :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)) :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
      (SymmetricFrobenius.rankOneSelf e2_0) +
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).smulRight
      (SymmetricFrobenius.rankOneSelf e2_1) +
    (innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).smulRight
      (Real.sqrt 2 • SymmetricFrobenius.symmPartCLM (InnerProductSpace.rankOne ℝ e2_0 e2_1))

/-- Definitional unfolding of `fig2H`. -/
theorem fig2H_def :
    fig2H =
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
          (SymmetricFrobenius.rankOneSelf (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
        (innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).smulRight
          (SymmetricFrobenius.rankOneSelf (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) +
        (innerSL ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).smulRight
          (Real.sqrt 2 • SymmetricFrobenius.symmPartCLM
            (InnerProductSpace.rankOne ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) := by
  rfl

private theorem fig2H_toCLM_apply_coord (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fig2H y).toCLM x 0 = y 0 * x 0 + (y 2 / Real.sqrt 2) * x 1 ∧
      (fig2H y).toCLM x 1 = (y 2 / Real.sqrt 2) * x 0 + y 1 * x 1 := by
  have hrt : Real.sqrt 2 * (2⁻¹ : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  simp only [fig2H, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, SymmetricFrobenius.toCLM_rankOneSelf,
    SymmetricFrobenius.toCLM_symmPartCLM_apply, InnerProductSpace.adjoint_rankOne,
    InnerProductSpace.rankOne_apply, e2_0, e2_1, PiLp.single_apply,
    EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  constructor <;> simp [div_eq_mul_inv, ← hrt] <;> ring

@[simp] theorem fig2H_inner_apply (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (fig2H y).toCLM x⟫_ℝ =
      y 0 * (x 0) ^ 2 + 2 * (y 2 / Real.sqrt 2) * x 0 * x 1 + y 1 * (x 1) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, (fig2H_toCLM_apply_coord y x).1,
    (fig2H_toCLM_apply_coord y x).2]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Figure 2 base loss $g(x, y) = \tfrac{1}{2} \langle x, H[y] x \rangle +
\tfrac{1}{2} (x_0^3 + x_1^3)$ on $\mathbb{R}^2 \times \mathbb{R}^3$ (`notes.tex:157`). -/
noncomputable def fig2G
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (2⁻¹ : ℝ) * ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
    (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3)

theorem fig2G_def : fig2G = fun z ↦ (2⁻¹ : ℝ) *
    ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
    (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3) := by rfl

@[simp] theorem fig2G_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    fig2G z = (2⁻¹ : ℝ) * ⟪valleyX z, (fig2H (valleyY z)).toCLM (valleyX z)⟫_ℝ +
      (2⁻¹ : ℝ) * ((valleyX z) 0 ^ 3 + (valleyX z) 1 ^ 3) := by rfl

/-- Figure 2 perturbation loss $h(x, y) = -x_0 - 2 y_0 - y_1 - y_2$ on
$\mathbb{R}^2 \times \mathbb{R}^3$ (`notes.tex:161`). -/
@[nolint defsWithUnderscore]
noncomputable def fig2H_pert
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2

theorem fig2H_pert_def : fig2H_pert =
    fun z ↦ -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2 := by rfl

@[simp] theorem fig2H_pert_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    fig2H_pert z = -(valleyX z) 0 - 2 * (valleyY z) 0 - (valleyY z) 1 - (valleyY z) 2 := by rfl

/-- Smoothness ($C^\infty$) of `fig2G`. -/
theorem contDiff_fig2G {n : WithTop ℕ∞} : ContDiff ℝ n fig2G :=
  fig2G_def ▸ (contDiff_valleyQuad fig2H.contDiff).add (contDiff_const.mul
    (((contDiff_eucCoord 0).comp contDiff_valleyX).pow 3 |>.add
      (((contDiff_eucCoord 1).comp contDiff_valleyX).pow 3)))

/-- Smoothness ($C^\infty$) of `fig2H_pert`. -/
theorem contDiff_fig2H_pert {n : WithTop ℕ∞} : ContDiff ℝ n fig2H_pert := by
  have cy (i : Fin 3) := (contDiff_eucCoord i).comp (contDiff_valleyY
    (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 3)) (n := n))
  exact fig2H_pert_def ▸ ((((contDiff_eucCoord 0).comp contDiff_valleyX).neg.sub
    (contDiff_const.mul (cy 0))).sub (cy 1)).sub (cy 2)

private theorem gradX_fig2G (y : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    gradX fig2G x y = (fig2H y).toCLM x +
      ((3 * 2⁻¹ : ℝ) * x 0 ^ 2) • e2_0 + ((3 * 2⁻¹ : ℝ) * x 1 ^ 2) • e2_1 := by
  have hc (i : Fin 2) : HasGradientAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) * (x' i) ^ 3)
      (((3 * 2⁻¹ : ℝ) * x i ^ 2) • EuclideanSpace.single i (1 : ℝ)) x :=
    (by convert (hasDerivAt_pow 3 (x i)).const_mul (2⁻¹ : ℝ) using 1; ring :
      HasDerivAt (fun t : ℝ ↦ (2⁻¹ : ℝ) * t ^ 3) ((3 * 2⁻¹ : ℝ) * x i ^ 2) (x i))
      |>.comp_hasGradientAt (f := fun t : ℝ ↦ (2⁻¹ : ℝ) * t ^ 3)
        (g := fun x' : EuclideanSpace ℝ (Fin 2) ↦ x' i) (hasGradientAt_eucCoord i x)
  have hsum : HasGradientAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ : ℝ) *
      ⟪x', (fig2H y).toCLM x'⟫_ℝ + ((2⁻¹ : ℝ) * x' 0 ^ 3 + (2⁻¹ : ℝ) * x' 1 ^ 3))
      ((fig2H y).toCLM x + (((3 * 2⁻¹ : ℝ) * x 0 ^ 2) • e2_0 +
        ((3 * 2⁻¹ : ℝ) * x 1 ^ 2) • e2_1)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add]
    exact (hasGradientAt_quadratic_symmetric (fig2H y) x).hasFDerivAt.add
      ((hc 0).hasFDerivAt.add (hc 1).hasFDerivAt)
  rw [gradX_def, show (fun x' : EuclideanSpace ℝ (Fin 2) ↦ fig2G (valleyPoint x' y)) = fun x' ↦
      (2⁻¹ : ℝ) * ⟪x', (fig2H y).toCLM x'⟫_ℝ + ((2⁻¹ : ℝ) * x' 0 ^ 3 + (2⁻¹ : ℝ) * x' 1 ^ 3) from
      funext fun _ ↦ by simp [fig2G_apply]; ring, hsum.gradient, add_assoc]

/-- Along $x = 0$, the sharp Hessian of `fig2G` equals `fig2H y` (`notes.tex:163`). -/
theorem sharpHessian_fig2G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    sharpHessian fig2G (valleyPoint 0 y) = fig2H y := by
  have hfd_term (i : Fin 2) (ei : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin 2) ↦ ((3 * 2⁻¹ : ℝ) * x' i ^ 2) • ei)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) 0 := by
    simpa [Function.comp_def] using ((by
      convert ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (3 * 2⁻¹ : ℝ)) using 1; norm_num :
      HasDerivAt (fun t : ℝ ↦ (3 * 2⁻¹ : ℝ) * t ^ 2) 0 0).comp_hasFDerivAt 0
      ((contDiff_eucCoord i (n := 1)).differentiable one_ne_zero 0).hasFDerivAt).smul_const ei
  have hfd : HasFDerivAt (fun x' ↦ gradX fig2G x' y) (fig2H y).toCLM 0 := by
    have hsum := ((fig2H y).toCLM.hasFDerivAt (x := 0)).add
      ((hfd_term 0 e2_0).add (hfd_term 1 e2_1))
    rw [add_zero, add_zero] at hsum; convert hsum using 1; ext x' i; simp [gradX_fig2G, add_assoc]
  rw [← SymmetricFrobenius.toCLM_inj,
    toCLM_sharpHessian_eq_sharpHessianOp (contDiff_fig2G (n := 2)), sharpHessianOp_def,
    valleyX_valleyPoint, valleyY_valleyPoint, hfd.fderiv]

/-- Along $x = 0$, the gradient of `fig2G` vanishes identically. -/
theorem gradient_fig2G_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    gradient fig2G (valleyPoint 0 y) = 0 := by
  rw [gradient_valleyPoint ((contDiff_fig2G (n := 1)).differentiable one_ne_zero _),
    show gradX fig2G 0 y = 0 by simp [gradX_fig2G], show gradY fig2G 0 y = 0 by
    rw [gradY_def, show (fun y' ↦ fig2G (valleyPoint 0 y')) = fun _ ↦ 0 from
      funext fun _ ↦ by simp [fig2G_apply], gradient_fun_const], valleyPoint_zero_zero]

private theorem fig2H_adjoint_apply (M : SymmetricFrobenius (EuclideanSpace ℝ (Fin 2))) :
    fig2H.adjoint M = !₂[⟪M.toCLM e2_0, e2_0⟫_ℝ, ⟪M.toCLM e2_1, e2_1⟫_ℝ,
      Real.sqrt 2 * ⟪M.toCLM e2_0, e2_1⟫_ℝ] := by
  refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right,
    SymmetricFrobenius.inner_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin 2) ℝ),
    Fin.sum_univ_two, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply]
  have ⟨h00, h01⟩ := fig2H_toCLM_apply_coord y e2_0
  have ⟨h10, h11⟩ := fig2H_toCLM_apply_coord y e2_1
  change ⟪(fig2H y).toCLM e2_0, M.toCLM e2_0⟫_ℝ + ⟪(fig2H y).toCLM e2_1, M.toCLM e2_1⟫_ℝ = _
  rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two, h00, h01, h10, h11]
  have hm (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
      u j = ⟪u, EuclideanSpace.single j 1⟫_ℝ := by simp [EuclideanSpace.inner_single_right]
  conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, e2_0, e2_1, PiLp.single_apply, Fin.isValue,
    ite_true, Fin.reduceEq, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hm _ 0, hm _ 1, hm (M.toCLM (EuclideanSpace.single 1 1)) 0,
    hm (M.toCLM (EuclideanSpace.single 1 1)) 1, show ⟪M.toCLM (EuclideanSpace.single 1 1),
      EuclideanSpace.single 0 1⟫_ℝ = ⟪M.toCLM (EuclideanSpace.single 0 1),
      EuclideanSpace.single 1 1⟫_ℝ from toCLM_symm M e2_1 e2_0]
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

private theorem fig2H_comp_adjoint (M : SymmetricFrobenius (EuclideanSpace ℝ (Fin 2))) :
    fig2H (fig2H.adjoint M) = M := by
  apply SymmetricFrobenius.toCLM_inj.mp; ext x i
  have hx : x = x 0 • e2_0 + x 1 • e2_1 := by ext j; fin_cases j <;> simp [e2_0, e2_1]
  have ⟨c0, c1⟩ := fig2H_toCLM_apply_coord (fig2H.adjoint M) x
  fin_cases i <;> [change (fig2H (fig2H.adjoint M)).toCLM x 0 = M.toCLM x 0;
      change (fig2H (fig2H.adjoint M)).toCLM x 1 = M.toCLM x 1] <;>
    [rw [c0]; rw [c1]] <;> rw [fig2H_adjoint_apply] <;>
    [rw [show M.toCLM x 0 = ⟪M.toCLM x, e2_0⟫_ℝ by
      simp [e2_0, EuclideanSpace.inner_single_right]];
     rw [show M.toCLM x 1 = ⟪M.toCLM x, e2_1⟫_ℝ by
      simp [e2_1, EuclideanSpace.inner_single_right]]] <;>
    (conv_rhs => rw [hx]) <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
      mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0), map_add, map_smul,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, toCLM_symm M e2_1 e2_0] <;> ring

private theorem fig2H_adjoint_comp (y : EuclideanSpace ℝ (Fin 3)) :
    fig2H.adjoint (fig2H y) = y := by
  have hc (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
      ⟪x, EuclideanSpace.single i 1⟫_ℝ = x i := by simp [EuclideanSpace.inner_single_right]
  rw [fig2H_adjoint_apply]; change !₂[⟪_, EuclideanSpace.single 0 1⟫_ℝ,
    ⟪_, EuclideanSpace.single 1 1⟫_ℝ, Real.sqrt 2 * ⟪_, EuclideanSpace.single 1 1⟫_ℝ] = y
  rw [hc _ 0, hc _ 1, hc _ 1, (fig2H_toCLM_apply_coord _ _).1,
    (fig2H_toCLM_apply_coord _ _).2, (fig2H_toCLM_apply_coord _ _).2]
  ext i; fin_cases i <;> simp [e2_0, e2_1, mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

/-- **Figure 2 multi-eigenvalue persistence** (`notes.tex:154-165, 525`): at
$y_0 = (2/\eta, 2/\eta, 0)$ ($\eta > 0$), the critical subspace is the full space
$\mathbb{R}^2$ ($\dim C = 2$), no rank-one matrix $a_1 a_1^\top$ solves the self-stabilization
fixed-point equation $\Psi \Psi^*[M] = -2\,\Psi[\nabla_y h(0, y_0)]$, whereas a rank-two positive
semidefinite matrix $\widetilde{\Sigma} \in \mathrm{Sym}_+ C$ solves it. -/
theorem fig2_two_eigenvalues_persistence {η : ℝ} (hη : 0 < η) :
    let y₀ : EuclideanSpace ℝ (Fin 3) := !₂[2 / η, 2 / η, 0]
    let C := criticalSubspace fig2G η y₀
    let Ψ := criticalCompression fig2G η y₀
    C = ⊤ ∧
      Module.finrank ℝ C = 2 ∧
      (¬ ∃ a₁ : C, Ψ (Ψ.adjoint (SymmetricFrobenius.rankOneSelf a₁)) =
        (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀)) ∧
      (∃ SigmaTilde : SymmetricFrobenius C, SigmaTilde.IsPositive ∧
        Ψ (Ψ.adjoint SigmaTilde) = (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀)) := by
  intro y₀ C Ψ
  have hS_y0 : sharpHessianOp fig2G (valleyPoint 0 y₀) =
      (2 / η) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_fig2G (n := 2)),
      sharpHessian_fig2G_valleyPoint_zero]
    ext x i; have ⟨c0, c1⟩ := fig2H_toCLM_apply_coord y₀ x
    fin_cases i <;> [change (fig2H y₀).toCLM x 0 = _; change (fig2H y₀).toCLM x 1 = _] <;>
      simp [c0, c1, y₀]
  have hC_top : C = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [mem_criticalSubspace_iff, hS_y0, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_div_cancel₀ _ hη.ne']
  have hDy : sharpHessianDerivY fig2G 0 y₀ = fig2H := by
    rw [sharpHessianDerivY_def, show (fun y' ↦ sharpHessian fig2G (valleyPoint 0 y')) = fig2H from
      funext sharpHessian_fig2G_valleyPoint_zero]; exact fig2H.fderiv
  have hΨ_adj_id (M : SymmetricFrobenius C) : Ψ (Ψ.adjoint M) = M := by
    rw [show Ψ (Ψ.adjoint M) = SymmetricFrobenius.conjCLM C.subtypeL
        (fig2H (fig2H.adjoint (SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto M))) from by
      dsimp only [Ψ]; rw [adjoint_criticalCompression_apply, hDy, criticalCompression_def, hDy]
      rfl, fig2H_comp_adjoint, ← ContinuousLinearMap.comp_apply,
      ← SymmetricFrobenius.conjCLM_comp, show C.orthogonalProjectionOnto.comp C.subtypeL =
        ContinuousLinearMap.id ℝ C from ContinuousLinearMap.ext fun _ ↦ by
          simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]]
    exact SymmetricFrobenius.toCLM_inj.mp <| by ext u; simp [ContinuousLinearMap.adjoint_id]
  have hgradY : gradY fig2H_pert 0 y₀ = !₂[-2, -1, -1] :=
    gradY_eq_of_eq_inner fun _ ↦ by
      simp [fig2H_pert_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hEq : (-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀) =
      SymmetricFrobenius.conjCLM C.subtypeL (fig2H (!₂[4, 2, 2])) := by
    dsimp only [Ψ]; rw [criticalCompression_def, ContinuousLinearMap.comp_apply, hDy, ← map_smul,
      show (-2 : ℝ) • fig2H (gradY fig2H_pert 0 y₀) = fig2H (!₂[4, 2, 2]) from by
        rw [hgradY, ← map_smul]; congr 1; ext i; fin_cases i <;> norm_num]
  have hposX : (fig2H (!₂[4, 2, 2])).IsPositive := by
    rw [SymmetricFrobenius.isPositive_iff_forall_inner_nonneg]; intro x
    rw [real_inner_comm, fig2H_inner_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : (Real.sqrt 2)⁻¹ ^ 2 = 2⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
    rw [show 4 * x 0 ^ 2 + 2 * (2 / Real.sqrt 2) * x 0 * x 1 + 2 * x 1 ^ 2 =
        (2 * x 0 + (Real.sqrt 2)⁻¹ * x 1) ^ 2 + (3 * 2⁻¹) * x 1 ^ 2 by
      rw [div_eq_mul_inv]; linear_combination -(x 1 ^ 2) * hsq]; positivity
  refine ⟨hC_top, by rw [hC_top, finrank_top, finrank_euclideanSpace_fin], ?_,
    ⟨(-2 : ℝ) • Ψ (gradY fig2H_pert 0 y₀), hEq ▸ hposX.conjCLM _, hΨ_adj_id _⟩⟩
  rintro ⟨a₁, ha₁⟩; rw [hΨ_adj_id] at ha₁
  have hvec :=
    congrArg (fig2H.adjoint ∘ SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto) ha₁
  rw [Function.comp_apply, Function.comp_apply, orthogonalProjectionOnto_eq_subtypeL_adjoint C,
    SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
    ← orthogonalProjectionOnto_eq_subtypeL_adjoint C, hEq,
    show SymmetricFrobenius.conjCLM C.orthogonalProjectionOnto
        (SymmetricFrobenius.conjCLM C.subtypeL (fig2H !₂[4, 2, 2])) = fig2H !₂[4, 2, 2] from by
      rw [← ContinuousLinearMap.comp_apply, ← SymmetricFrobenius.conjCLM_comp,
        show C.subtypeL.comp C.orthogonalProjectionOnto =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) from ContinuousLinearMap.ext fun _ ↦
            by simp [Submodule.subtypeL_apply, Submodule.coe_orthogonalProjectionOnto_apply,
              hC_top, Submodule.starProjection_top]]
      exact SymmetricFrobenius.toCLM_inj.mp <| by ext u; simp [ContinuousLinearMap.adjoint_id],
    fig2H_adjoint_comp, fig2H_adjoint_apply] at hvec
  have hc0 : (C.subtypeL a₁) 0 ^ 2 = 4 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_0,
      inner_smul_left, EuclideanSpace.inner_single_right, sq] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvec
  have hc1 : (C.subtypeL a₁) 1 ^ 2 = 2 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_1,
      inner_smul_left, EuclideanSpace.inner_single_right, sq] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hvec
  have hsq : (Real.sqrt 2 * ((C.subtypeL a₁) 0 * (C.subtypeL a₁) 1)) ^ 2 = 2 ^ 2 := by
    simpa [SymmetricFrobenius.toCLM_rankOneSelf, InnerProductSpace.rankOne_apply, e2_0, e2_1,
      inner_smul_left, EuclideanSpace.inner_single_right] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2 ^ 2) hvec
  rw [mul_pow, Real.sq_sqrt (by norm_num), mul_pow, hc0, hc1] at hsq; linarith

/-! #### Globally Valid Sharp-Valley Non-Vacuity Witness on `ℝ² × ℝ³` -/

/-- Globally uniformly strictly positive $2 \times 2$ sharp-Hessian family
$H_w(y) = 4 I_2 + H_{\mathrm{fig2}}(y / (1 + y^2))$ for the globally valid non-vacuity witness on
$\mathbb{R}^2 \times \mathbb{R}^3$. -/
@[nolint defsWithUnderscore]
noncomputable def witnessH_mat (y : EuclideanSpace ℝ (Fin 3)) :
    SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)) :=
  (4 : ℝ) • SymmetricFrobenius.id _ + fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2))

theorem witnessH_mat_def : witnessH_mat = fun y ↦ (4 : ℝ) • SymmetricFrobenius.id _ +
    fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2)) := by rfl

@[simp] theorem witnessH_mat_apply (y : EuclideanSpace ℝ (Fin 3)) : witnessH_mat y =
    (4 : ℝ) • SymmetricFrobenius.id _ +
      fig2H (WithLp.toLp 2 fun i ↦ y i / (1 + y i ^ 2)) := by rfl

private theorem witnessH_mat_inner_lower (y : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 2)) : 3 * ‖x‖ ^ 2 ≤ ⟪x, (witnessH_mat y).toCLM x⟫_ℝ := by
  have hb (i : Fin 3) : |y i / (1 + y i ^ 2)| ≤ 2⁻¹ := by
    have hd : 0 < 1 + y i ^ 2 := by positivity
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]; nlinarith [sq_nonneg (1 - |y i|), sq_abs (y i)]
  have hb2 : |(y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2| ≤ 2⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.sqrt 2)]
    exact (div_le_div₀ (by norm_num) (hb 2) (by norm_num)
      (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))).trans_eq (div_one _)
  have h1 : |2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1| ≤ |x 0| * |x 1| := by
    rw [mul_assoc _ (x 0), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans_eq (one_mul _)
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  rw [witnessH_mat_apply, SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul,
    SymmetricFrobenius.toCLM_id, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, fig2H_inner_apply, hnorm]
  change _ ≤ 4 * (x 0 ^ 2 + x 1 ^ 2) + ((y 0 / (1 + y 0 ^ 2)) * x 0 ^ 2 +
    2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1 + (y 1 / (1 + y 1 ^ 2)) * x 1 ^ 2)
  nlinarith [(abs_le.mp (hb 0)).1, (abs_le.mp (hb 1)).1,
    neg_abs_le (2 * ((y 2 / (1 + y 2 ^ 2)) / Real.sqrt 2) * x 0 * x 1),
    sq_nonneg (|x 0| - |x 1|), sq_abs (x 0), sq_abs (x 1)]

/-- Base loss $g_w(x, y) = \tfrac{1}{2} \langle x, H_w(y) x \rangle$ for the globally valid
arbitrary-codimension witness on $\mathbb{R}^2 \times \mathbb{R}^3$. -/
noncomputable def witnessG
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ

theorem witnessG_def : witnessG =
    fun z ↦ (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ := by rfl

@[simp] theorem witnessG_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    witnessG z = (2⁻¹ : ℝ) * ⟪valleyX z, (witnessH_mat (valleyY z)).toCLM (valleyX z)⟫_ℝ := by rfl

/-- Perturbation loss $h_w(x, y) = -\tfrac{1}{2} y_0 - \tfrac{1}{2} y_1 - \frac{1}{\sqrt{2}} y_2$
for the globally valid arbitrary-codimension witness on $\mathbb{R}^2 \times \mathbb{R}^3$. -/
noncomputable def witnessH
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  -(2⁻¹ : ℝ) * (valleyY z) 0 - (2⁻¹ : ℝ) * (valleyY z) 1 - (Real.sqrt 2)⁻¹ * (valleyY z) 2

theorem witnessH_def : witnessH = fun z ↦ -(2⁻¹ : ℝ) * (valleyY z) 0 -
    (2⁻¹ : ℝ) * (valleyY z) 1 - (Real.sqrt 2)⁻¹ * (valleyY z) 2 := by rfl

@[simp] theorem witnessH_apply
    (z : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) :
    witnessH z = -(2⁻¹ : ℝ) * (valleyY z) 0 - (2⁻¹ : ℝ) * (valleyY z) 1 -
      (Real.sqrt 2)⁻¹ * (valleyY z) 2 := by rfl

/-- Leading-order witness trajectory $z_0 \equiv 0$. -/
noncomputable def witnessZ₀ (_ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) := 0

/-- First-order witness oscillation profile $z_1(t_1, t_2, t_3) = ((-1)^{t_1} (1, 1), 0)$. -/
noncomputable def witnessZ₁ (t₁ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) :=
  valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0

/-- Second-order witness profile $z_2 \equiv 0$. -/
noncomputable def witnessZ₂ (_ : ℕ) (_ _ : ℝ) :
    ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) := 0

theorem witnessZ₀_def : witnessZ₀ = fun (_ : ℕ) (_ _ : ℝ) ↦
    (0 : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) := by rfl
theorem witnessZ₁_def : witnessZ₁ = fun (t₁ : ℕ) (_ _ : ℝ) ↦
    valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0 := by rfl
theorem witnessZ₂_def : witnessZ₂ = fun (_ : ℕ) (_ _ : ℝ) ↦
    (0 : ValleySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3))) := by rfl
@[simp] theorem witnessZ₀_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : witnessZ₀ t₁ t₂ t₃ = 0 := by rfl
@[simp] theorem witnessZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    witnessZ₁ t₁ t₂ t₃ = valleyPoint ((-1 : ℝ) ^ t₁ • !₂[(1 : ℝ), 1]) 0 := by rfl
@[simp] theorem witnessZ₂_apply (t₁ : ℕ) (t₂ t₃ : ℝ) : witnessZ₂ t₁ t₂ t₃ = 0 := by rfl

private theorem contDiff_witnessG {n : WithTop ℕ∞} : ContDiff ℝ n witnessG :=
  witnessG_def ▸ contDiff_valleyQuad (witnessH_mat_def ▸ contDiff_const.add (fig2H.contDiff.comp
    (contDiff_piLp' 2 fun i ↦ (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2))
      fun _ ↦ by positivity).comp (contDiff_eucCoord i))))

private theorem contDiff_witnessH {n : WithTop ℕ∞} : ContDiff ℝ n witnessH := by
  have cy (i : Fin 3) := (contDiff_eucCoord i).comp (contDiff_valleyY
    (X := EuclideanSpace ℝ (Fin 2)) (Y := EuclideanSpace ℝ (Fin 3)) (n := n))
  exact witnessH_def ▸ ((contDiff_const.mul (cy 0)).sub (contDiff_const.mul (cy 1))).sub
    (contDiff_const.mul (cy 2))

private theorem gradX_witnessG_at (y : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 2)) :
    gradX witnessG x y = (witnessH_mat y).toCLM x := by
  rw [gradX_def, show (fun x' ↦ witnessG (valleyPoint x' y)) =
      fun x' ↦ (2⁻¹ : ℝ) * ⟪x', (witnessH_mat y).toCLM x'⟫_ℝ from
    funext fun _ ↦ by simp [witnessG_apply]]
  exact (hasGradientAt_quadratic_symmetric (witnessH_mat y) x).gradient

private theorem sharpHessian_witnessG_valleyPoint_zero (y : EuclideanSpace ℝ (Fin 3)) :
    sharpHessian witnessG (valleyPoint 0 y) = witnessH_mat y := by
  rw [← SymmetricFrobenius.toCLM_inj,
    toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)), sharpHessianOp_def,
    valleyX_valleyPoint, valleyY_valleyPoint, funext (gradX_witnessG_at y),
    (witnessH_mat y).toCLM.fderiv]

private theorem witness_residual_isLittleO (t₁ : ℕ) (t₂ t₃ : ℝ) :
    (fun ε : ℝ ↦ (multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε (t₁ + 1)
        (t₂ + Real.sqrt ε) (t₃ + ε) -
      multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃) - (-(2⁻¹ : ℝ) • gradient
        (perturbedLoss witnessG witnessH ε)
        (multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  refine (isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let xε : EuclideanSpace ℝ (Fin 2) := (Real.sqrt ε * (-1 : ℝ) ^ t₁) • !₂[(1 : ℝ), 1]
  have hz_eq : multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε t₁ t₂ t₃ = valleyPoint xε 0 := by
    simp [xε, ← valleyPoint_smul, smul_smul]
  have hz_next : multiscaleApprox2 witnessZ₀ witnessZ₁ witnessZ₂ ε (t₁ + 1)
      (t₂ + Real.sqrt ε) (t₃ + ε) = valleyPoint (-xε) 0 := by
    simp only [multiscaleApprox2_apply, witnessZ₀_apply, witnessZ₁_apply, witnessZ₂_apply,
      zero_add, smul_zero, add_zero, pow_succ, ← valleyPoint_smul, smul_smul, xε]
    congr 1; ext i; simp
  have hgx_G : gradX witnessG xε 0 = (4 : ℝ) • xε := by
    rw [gradX_witnessG_at, witnessH_mat_apply, show (WithLp.toLp 2 fun i : Fin 3 ↦
        (0 : EuclideanSpace ℝ (Fin 3)) i / (1 + (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2)) = 0 by
      ext i; simp, map_zero, add_zero, SymmetricFrobenius.toCLM_smul,
      SymmetricFrobenius.toCLM_id, smul_apply, ContinuousLinearMap.id_apply]
  have hgy_G : gradY witnessG xε 0 = ε • !₂[(2⁻¹ : ℝ), (2⁻¹ : ℝ), (Real.sqrt 2)⁻¹] := by
    have hxsq (i : Fin 2) : xε i ^ 2 = ε := by
      fin_cases i <;> simp [xε, mul_pow, Real.sq_sqrt hε.le, ← pow_mul, mul_comm t₁ 2]
    have hnorm : ‖xε‖ ^ 2 = 2 * ε := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, ← sq, hxsq]; ring
    have hfun : (fun y' : EuclideanSpace ℝ (Fin 3) ↦ witnessG (valleyPoint xε y')) = fun y' ↦
        4 * ε + ((2⁻¹ * ε) * (y' 0 / (1 + y' 0 ^ 2)) + (2⁻¹ * ε) * (y' 1 / (1 + y' 1 ^ 2)) +
          (ε * (Real.sqrt 2)⁻¹) * (y' 2 / (1 + y' 2 ^ 2))) := funext fun y' ↦ by
      rw [witnessG_apply, valleyX_valleyPoint, valleyY_valleyPoint, witnessH_mat_apply,
        SymmetricFrobenius.toCLM_add, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id,
        add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hnorm, fig2H_inner_apply, hxsq 0, hxsq 1,
        mul_assoc _ (xε 0) (xε 1), show xε 0 * xε 1 = ε from
          (by rw [show xε 1 = xε 0 by simp [xε], ← sq, hxsq 0]), div_eq_mul_inv]; ring
    have hd_bump : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2)) 1 0 := by
      convert (hasDerivAt_id' (0 : ℝ)).div ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
        (by norm_num) using 1; norm_num
    have hterm (i : Fin 3) (c : ℝ) : HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦
        c * (y' i / (1 + y' i ^ 2))) (c • EuclideanSpace.single i (1 : ℝ)) 0 := by
      simpa only [Function.comp_def, PiLp.zero_apply, mul_one] using
        (hd_bump.const_mul c).comp_hasGradientAt (f := fun t ↦ c * (t / (1 + t ^ 2)))
          (g := fun y' : EuclideanSpace ℝ (Fin 3) ↦ y' i) (hasGradientAt_eucCoord i 0)
    have hsum : HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 3) ↦ 4 * ε + ((2⁻¹ * ε) *
        (y' 0 / (1 + y' 0 ^ 2)) + (2⁻¹ * ε) * (y' 1 / (1 + y' 1 ^ 2)) +
        (ε * (Real.sqrt 2)⁻¹) * (y' 2 / (1 + y' 2 ^ 2))))
        (0 + (((2⁻¹ * ε) • EuclideanSpace.single 0 (1 : ℝ) +
          (2⁻¹ * ε) • EuclideanSpace.single 1 (1 : ℝ)) +
          (ε * (Real.sqrt 2)⁻¹) • EuclideanSpace.single 2 (1 : ℝ))) 0 := by
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_add, map_zero]
      exact (hasFDerivAt_const (4 * ε) 0).add
        (((hterm 0 (2⁻¹ * ε)).hasFDerivAt.add (hterm 1 (2⁻¹ * ε)).hasFDerivAt).add
          (hterm 2 (ε * (Real.sqrt 2)⁻¹)).hasFDerivAt)
    rw [gradY_def, hfun, hsum.gradient]; ext i; fin_cases i <;> simp [mul_comm]
  have hgy_H : gradY witnessH xε 0 = !₂[-(2⁻¹ : ℝ), -(2⁻¹ : ℝ), -(Real.sqrt 2)⁻¹] :=
    gradY_eq_of_eq_inner fun _ ↦ by
      simp [witnessH_apply, PiLp.inner_apply, Fin.sum_univ_three]; ring
  have hdg := (contDiff_witnessG (n := 1)).differentiable one_ne_zero
  have hdh := (contDiff_witnessH (n := 1)).differentiable one_ne_zero
  symm; rw [hz_eq, hz_next, show perturbedLoss witnessG witnessH ε = witnessG + ε • witnessH from
      funext fun _ ↦ by simp [perturbedLoss_apply],
    TauCeti.gradient_add (hdg _) ((hdh _).const_smul ε), TauCeti.gradient_const_smul,
    RCLike.conj_to_real, gradient_valleyPoint (hdg _), gradient_valleyPoint (hdh _),
    hgx_G, hgy_G, hgy_H, show gradX witnessH xε 0 = 0 from by
      rw [gradX_def, show (fun x' : EuclideanSpace ℝ (Fin 2) ↦ witnessH (valleyPoint x' 0)) =
        fun _ ↦ 0 from funext fun _ ↦ by simp [witnessH_apply], gradient_fun_const]]
  refine ValleySpace.ext ?_ (by ext i; fin_cases i <;> simp)
  simp only [valleyX_sub, valleyX_smul, valleyX_add, valleyX_valleyPoint, valleyX_zero,
    smul_zero, add_zero]; module

private theorem minimizerValley_witnessG :
    minimizerValley witnessG = zeroSharpSubspace (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 3)) := by
  ext z; simp only [mem_minimizerValley_iff, mem_zeroSharpSubspace_iff, isMinOn_univ_iff]
  refine ⟨fun hz ↦ ?_, fun hx w ↦ ?_⟩
  · have hz0 : witnessG z ≤ 0 := (hz 0).trans_eq (by simp [witnessG_apply])
    have hle := witnessG_apply z ▸
      mul_le_mul_of_nonneg_left (witnessH_mat_inner_lower (valleyY z) (valleyX z)) (by norm_num)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · simp only [witnessG_apply, hx, inner_zero_left, mul_zero]
    exact mul_nonneg (by norm_num) ((by positivity : 0 ≤ 3 * ‖valleyX w‖ ^ 2).trans
      (witnessH_mat_inner_lower (valleyY w) (valleyX w)))

private theorem isStrictlyPositive_witnessG (y : EuclideanSpace ℝ (Fin 3)) :
    IsStrictlyPositive (sharpHessianOp witnessG (valleyPoint 0 y)) := by
  rw [isStrictlyPositive_sharpHessianOp_iff_forall_inner_pos (contDiff_witnessG (n := 2)),
    ← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)),
    sharpHessian_witnessG_valleyPoint_zero]
  exact fun x _ ↦ (by positivity : 0 < 3 * ‖x‖ ^ 2).trans_le
    ((witnessH_mat_inner_lower y x).trans_eq (real_inner_comm _ _))

private theorem sharpHessianOp_witnessG_zero :
    sharpHessianOp witnessG (valleyPoint 0 0) =
      (4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← toCLM_sharpHessian_eq_sharpHessianOp (contDiff_witnessG (n := 2)),
    sharpHessian_witnessG_valleyPoint_zero, witnessH_mat_apply,
    show (WithLp.toLp 2 fun i : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)) i /
        (1 + (0 : EuclideanSpace ℝ (Fin 3)) i ^ 2)) = 0 by ext i; simp,
    map_zero, add_zero, SymmetricFrobenius.toCLM_smul, SymmetricFrobenius.toCLM_id]

private theorem norm_vec11 : ‖(!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem isMultiscaleExpansion2_witness :
    IsMultiscaleExpansion2 witnessG witnessH 2⁻¹ witnessZ₀ witnessZ₁ witnessZ₂ :=
  ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ continuous_const,
    witness_residual_isLittleO, fun _ _ ↦ (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨Real.sqrt 2, by
        rintro _ ⟨t₁, rfl⟩; dsimp only
        rw [Metric.mem_closedBall, dist_zero_right, witnessZ₁_apply, norm_valleyPoint_zero_right,
          norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          ← Real.sqrt_sq (norm_nonneg _), norm_vec11]⟩,
    fun _ _ ↦ (Bornology.isBounded_singleton (x := 0)).subset fun _ ⟨_, h⟩ ↦ h ▸ rfl,
    fun t₁ t₃ ↦ (Bornology.isBounded_singleton (x := witnessZ₁ t₁ 0 t₃)).subset
      fun _ ⟨_, h⟩ ↦ h ▸ rfl⟩

/-- **Globally valid joint non-vacuity witness** (`notes.tex:493-547`): on
$\mathbb{R}^2 \times \mathbb{R}^3$, `(witnessG, witnessH, 2⁻¹, witnessZ₀, witnessZ₁, witnessZ₂)`
jointly satisfies EVERY hypothesis of Result 6.1 and Corollary 6.2 with global minimizer valley
$V = \{0\} \times \mathbb{R}^3$, globally strictly positive sharpness $S(0, y) \succ 0$
everywhere, two critical eigenvalues ($\dim C = 2$), nonzero amplitude $\|a_1\|^2 = 2 > 0$,
and nonzero Lagrange multiplier $\Sigma(t_3) = (1, 1)(1, 1)^\top \ne 0$. -/
theorem witness_joint_nonvacuity :
    let η : ℝ := 2⁻¹
    ContDiff ℝ 3 witnessG ∧
      ContDiff ℝ 1 witnessH ∧
      minimizerValley witnessG = zeroSharpSubspace (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) ∧
      (∀ y : EuclideanSpace ℝ (Fin 3),
        IsStrictlyPositive (sharpHessianOp witnessG (valleyPoint 0 y))) ∧
      IsMultiscaleExpansion2 witnessG witnessH η witnessZ₀ witnessZ₁ witnessZ₂ ∧
      (∀ t₁ t₂ t₃, valleyX (witnessZ₀ t₁ t₂ t₃) = 0) ∧
      (∀ t₁ t₂ t₃, valleyPoint 0 (valleyY (witnessZ₀ t₁ t₂ t₃)) ∈ stableValley witnessG η) ∧
      Module.finrank ℝ (criticalSubspace witnessG η 0) = 2 ∧
      ‖(criticalSubspace witnessG η 0).orthogonalProjectionOnto
        (valleyX (witnessZ₁ 0 0 0))‖ ^ 2 = 2 ∧
      ∃ Sigmaf : ℝ → SymmetricFrobenius (EuclideanSpace ℝ (Fin 2)), ∀ t₃ : ℝ,
        (Sigmaf t₃).IsPositive ∧
          ⟪Sigmaf t₃, (2 : ℝ) • SymmetricFrobenius.id _ -
            η • sharpHessian witnessG (valleyPoint 0 (valleyY (witnessZ₀ 0 0 t₃)))⟫_ℝ = 0 ∧
          deriv (fun s ↦ valleyY (witnessZ₀ 0 0 s)) t₃ = -η • (gradY witnessH 0
            (valleyY (witnessZ₀ 0 0 t₃)) + (2⁻¹ : ℝ) • (sharpHessianDerivY witnessG 0
              (valleyY (witnessZ₀ 0 0 t₃))).adjoint (Sigmaf t₃)) ∧
          Sigmaf t₃ ≠ 0 := by
  intro η
  have hC0 : criticalSubspace witnessG η 0 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rw [mem_criticalSubspace_iff, sharpHessianOp_witnessG_zero, smul_apply,
      ContinuousLinearMap.id_apply, smul_smul]; norm_num [η]
  have hstable (t₁ : ℕ) (t₂ t₃ : ℝ) :
      valleyPoint 0 (valleyY (witnessZ₀ t₁ t₂ t₃)) ∈ stableValley witnessG η := by
    rw [mem_stableValley_iff, minimizerValley_witnessG, valleyPoint_mem_zeroSharpSubspace_iff]
    refine ⟨rfl, ?_⟩
    simp only [witnessZ₀_apply, valleyY_zero, sharpHessianOp_witnessG_zero, smul_smul]
    norm_num [η]
  have ha₁_norm : ‖(criticalSubspace witnessG η 0).orthogonalProjectionOnto
      (valleyX (witnessZ₁ 0 0 0))‖ ^ 2 = 2 := by
    rw [Submodule.norm_orthogonalProjectionOnto_apply _ (hC0 ▸ Submodule.mem_top),
      witnessZ₁_apply, valleyX_valleyPoint, pow_zero, one_smul, norm_vec11]
  have hCF (t₃ : ℝ) := arbitraryCodim_centralFlow_of_hasErgodicAverage
    (contDiff_witnessG (n := 3)) (contDiff_witnessH (n := 1)) minimizerValley_witnessG
    (by norm_num [η]) (fun s₃ ↦ isStrictlyPositive_witnessG (valleyY (witnessZ₀ 0 0 s₃)))
    isMultiscaleExpansion2_witness (fun _ _ _ ↦ by simp [witnessZ₀_apply]) hstable t₃
    (by simpa only [witnessZ₁_apply, valleyX_valleyPoint, pow_zero, one_smul] using
      hasErgodicAverage_const (SymmetricFrobenius.rankOneSelf
        ((criticalSubspace witnessG η (valleyY (witnessZ₀ 0 0 t₃))).orthogonalProjectionOnto
          !₂[(1 : ℝ), 1])))
  let SigmaConst := SymmetricFrobenius.rankOneSelf !₂[(1 : ℝ), 1]
  have hSigmaNe : SigmaConst ≠ 0 := fun h0 ↦ by
    have htr := congrArg SymmetricFrobenius.traceCLM h0
    rw [map_zero, SymmetricFrobenius.traceCLM_rankOneSelf, norm_vec11] at htr; norm_num at htr
  refine ⟨contDiff_witnessG, contDiff_witnessH, minimizerValley_witnessG,
    isStrictlyPositive_witnessG, isMultiscaleExpansion2_witness,
    fun _ _ _ ↦ by simp [witnessZ₀_apply], hstable,
    by rw [hC0, finrank_top, finrank_euclideanSpace_fin], ha₁_norm,
    ⟨fun _ ↦ SigmaConst, fun t₃ ↦ ?_⟩⟩
  have ht₃ := hCF t₃; dsimp only at ht₃
  rw [orthogonalProjectionOnto_eq_subtypeL_adjoint _,
    SymmetricFrobenius.conjCLM_adjoint_rankOneSelf,
    ← orthogonalProjectionOnto_eq_subtypeL_adjoint _, Submodule.subtypeL_apply,
    Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr
      ((by simpa [η, witnessZ₀_apply, valleyY_zero] using hC0 :
        criticalSubspace witnessG 2⁻¹ (valleyY (witnessZ₀ 0 0 t₃)) = ⊤) ▸
        Submodule.mem_top)] at ht₃
  exact ⟨ht₃.1, ht₃.2.1, ht₃.2.2, hSigmaNe⟩

end Figure2AndWitness

end Papers.arxiv_2609_01034
