module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2606_16926.Convergence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Empirical Risk Regression in a Reproducing Kernel Hilbert Space

This module formalizes the empirical risk regression task in a real scalar reproducing kernel
Hilbert space (RKHS) $\mathcal{H}_K$, its continuous linear embedding into the ambient Banach
space $L^\infty(X)$ of bounded real-valued functions, closed-form functional gradients,
smoothness bounds, and unconditional Polyak–Łojasiewicz inequalities from Daniel Csillag, Rodrigo
Schuller, Pedro Dall'Antonia, Leonidas Guibas, Luiz Velho, and Tiago Novello, *Functional Gradient
Descent with Adaptive Representations* (`arXiv:2606.16926v1`), under standard Lean axioms.

## Main declarations

* `BoundedFun`: Banach space $L^\infty(X) = \ell^\infty(X, \mathbb{R})$ under the supremum norm.
* `rkhsScalarKernel`, `rkhsScalarKernel_symm`, `kerFun_one_apply`, `inner_kerFun_one`: scalar
  reproducing kernel $K(x, x')$ and evaluation inner-product identity.
* `rkhsToBoundedFun`, `rkhsToBoundedFun_apply`, `rkhsToBoundedFun_injective`,
  `norm_rkhsToBoundedFun_le`: continuous linear injection
  $\mathcal{H}_K \hookrightarrow L^\infty(X)$ for a uniformly bounded kernel.
* `rkhsRegLoss`, `boundedRegLoss`, `extendedRKHSRegGrad`: empirical regression objective
  $L_{\mathrm{REG}}$ on $\mathcal{H}_K$ and $L^\infty(X)$ and its continuous kernel extension.
* `hasGradientAt_rkhsRegLoss`, `differentiable_rkhsRegLoss`, `gradient_rkhsRegLoss`,
  `gradient_rkhsRegLoss_apply`: closed-form RKHS functional gradient
  $\nabla L_{\mathrm{REG}}(f)(x)$.
* `hasFDerivAt_boundedRegLoss`, `differentiable_boundedRegLoss`, `fderiv_boundedRegLoss_apply`,
  `isKSmooth_boundedRegLoss`, `isKSmooth_rkhsRegLoss`: Fréchet derivative and $K$-smoothness on
  both $L^\infty(X)$ and $\mathcal{H}_K$.
* `IsStronglyConvex1D`, `strongConvex1D_sub_le`, `isPolyakLojasiewicz_boundedRegLoss`,
  `exists_isPolyakLojasiewicz_rkhsRegLoss`: unconditional Polyak–Łojasiewicz inequalities on
  $L^\infty(X)$ and $\mathcal{H}_K$ from one-dimensional strong convexity of the pointwise loss.

## Source correspondence

* Section 4.1 (`main.tex:371–447`) and Appendix A.1.2 (`main.tex:734–786`) of `main.tex`
  (`arXiv:2606.16926v1`):
  * Proposition 4.1 (`main.tex:430–436` and `main.tex:736–786`):
    `hasGradientAt_rkhsRegLoss`, `gradient_rkhsRegLoss_apply`, `isKSmooth_boundedRegLoss`,
    `isKSmooth_rkhsRegLoss`, `isPolyakLojasiewicz_boundedRegLoss`,
    `exists_isPolyakLojasiewicz_rkhsRegLoss`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace Set
open scoped Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2606_16926

/-! ### Scalar reproducing kernels and bounded-function embeddings -/

section BoundedEmbedding

/-- Ambient Banach space $L^\infty(X)$ of bounded real-valued functions on `X` equipped with the
pointwise supremum norm. -/
abbrev BoundedFun (X : Type*) : Type _ := lp (fun _ : X ↦ ℝ) ⊤

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Scalar reproducing kernel $K(x, x')$ obtained by evaluating the operator-valued kernel
`RKHS.kernel H x x'` at `1 : ℝ`. -/
def rkhsScalarKernel (x x' : X) : ℝ := RKHS.kernel H x x' 1

/-- Definitional unfolding of `rkhsScalarKernel`. -/
theorem rkhsScalarKernel_def :
    rkhsScalarKernel H (X := X) = fun x x' ↦ RKHS.kernel H x x' 1 := by rfl

/-- Evaluation of `rkhsScalarKernel H x x'` as `RKHS.kernel H x x' 1`. -/
theorem rkhsScalarKernel_apply (x x' : X) :
    rkhsScalarKernel H x x' = RKHS.kernel H x x' 1 := by rfl

variable {H}

/-- Symmetry $K(x, x') = K(x', x)$ of a real scalar reproducing kernel. -/
theorem rkhsScalarKernel_symm (x x' : X) :
    rkhsScalarKernel H x x' = rkhsScalarKernel H x' x := by
  have hInner :
      ⟪RKHS.kernel H x x' 1, (1 : ℝ)⟫_ℝ = ⟪RKHS.kernel H x' x 1, (1 : ℝ)⟫_ℝ := by
    rw [RKHS.kernel_inner, real_inner_comm, ← RKHS.kernel_inner]
  simpa [rkhsScalarKernel_apply, RCLike.inner_apply] using hInner

/-- Nonnegativity $0 \le K(x, x)$ on the diagonal of a real scalar reproducing kernel. -/
theorem rkhsScalarKernel_diag_nonneg (x : X) : 0 ≤ rkhsScalarKernel H x x := by
  have hInner : rkhsScalarKernel H x x = ⟪RKHS.kerFun H x 1, RKHS.kerFun H x 1⟫_ℝ := by
    have hK := RKHS.kernel_inner H x x 1 1
    simpa [rkhsScalarKernel_apply, RCLike.inner_apply] using hK
  rw [hInner]
  exact real_inner_self_nonneg

/-- Point evaluation of `RKHS.kerFun H x 1` at `x'` equals `rkhsScalarKernel H x x'`. -/
theorem kerFun_one_apply (x x' : X) :
    RKHS.kerFun H x 1 x' = rkhsScalarKernel H x x' := by
  rw [RKHS.kerFun_apply, ← rkhsScalarKernel_apply, rkhsScalarKernel_symm]

/-- Reproducing inner-product identity `⟪f, RKHS.kerFun H x 1⟫_ℝ = f x`. -/
theorem inner_kerFun_one (f : H) (x : X) :
    ⟪f, RKHS.kerFun H x 1⟫_ℝ = f x := by
  rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]

private theorem norm_kernel_diag_le_abs (x : X) :
    ‖RKHS.kernel H x x‖ ≤ |rkhsScalarKernel H x x| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
  have hv : RKHS.kernel H x x v = v * rkhsScalarKernel H x x := by
    conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul, ← rkhsScalarKernel_apply]
  rw [hv, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm]

private theorem rkhs_memℓp_infty {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ)
    (f : H) : Memℓp (⇑f) ⊤ := by
  refine memℓp_infty ⟨‖f‖ * √κ, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hDiag : ‖RKHS.kernel H x x‖ ≤ κ := (norm_kernel_diag_le_abs x).trans (hκ x x)
  exact (RKHS.norm_apply_le f x).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDiag)
    (norm_nonneg f))

variable (H) in
/-- Continuous linear embedding $\mathcal{H}_K \hookrightarrow L^\infty(X)$ induced by a
uniformly bounded scalar reproducing kernel. -/
def rkhsToBoundedFun {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    H →L[ℝ] BoundedFun X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨⇑f, rkhs_memℓp_infty hκ f⟩
      map_add' := fun f g ↦ lp.ext (RKHS.coe_add f g)
      map_smul' := fun c f ↦ lp.ext (RKHS.coe_smul f c) }
    (√κ)
    fun f ↦ by
      refine lp.norm_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg f)) fun x ↦ ?_
      have hDiag : ‖RKHS.kernel H x x‖ ≤ κ := (norm_kernel_diag_le_abs x).trans (hκ x x)
      exact (RKHS.norm_apply_le f x).trans <|
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDiag) (norm_nonneg f)).trans_eq
          (mul_comm _ _)

@[simp, grind =]
theorem rkhsToBoundedFun_apply {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ)
    (f : H) (x : X) :
    rkhsToBoundedFun H hκ f x = f x := by rfl

/-- Injectivity of `rkhsToBoundedFun H hκ`. -/
theorem rkhsToBoundedFun_injective {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    Function.Injective (rkhsToBoundedFun H hκ) := by
  intro f g hfg
  refine RKHS.ext fun x ↦ ?_
  have hAt := congr_fun (congr_arg (fun u : BoundedFun X ↦ (u : X → ℝ)) hfg) x
  simpa only [rkhsToBoundedFun_apply] using hAt

/-- Operator-norm bound `‖rkhsToBoundedFun H hκ f‖ ≤ √κ * ‖f‖`. -/
theorem norm_rkhsToBoundedFun_le {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ)
    (f : H) :
    ‖rkhsToBoundedFun H hκ f‖ ≤ √κ * ‖f‖ := by
  refine lp.norm_le_of_forall_le (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg f)) fun x ↦ ?_
  have hDiag : ‖RKHS.kernel H x x‖ ≤ κ := (norm_kernel_diag_le_abs x).trans (hκ x x)
  rw [rkhsToBoundedFun_apply]
  exact (RKHS.norm_apply_le f x).trans <|
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDiag) (norm_nonneg f)).trans_eq
      (mul_comm _ _)

end BoundedEmbedding

/-! ### Empirical regression functional and extended kernel gradient -/

section RegressionLoss

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

/-- Empirical regression risk $L_{\mathrm{REG}}(f) = \frac{1}{n} \sum_{i=1}^n \ell(f(X_i), Y_i)$
on the RKHS `H`. -/
def rkhsRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (f : H) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i)

/-- Definitional unfolding of `rkhsRegLoss`. -/
theorem rkhsRegLoss_def {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    rkhsRegLoss (H := H) X_data Y_data ℓ =
      fun f ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) := by rfl

@[simp, grind =]
theorem rkhsRegLoss_apply {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (f : H) :
    rkhsRegLoss X_data Y_data ℓ f =
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) := by rfl

/-- Empirical regression risk $L_{\mathrm{REG}}(f) = \frac{1}{n} \sum_{i=1}^n \ell(f(X_i), Y_i)$
on $L^\infty(X)$. -/
def boundedRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (f : BoundedFun X) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i)

/-- Definitional unfolding of `boundedRegLoss`. -/
theorem boundedRegLoss_def {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    boundedRegLoss X_data Y_data ℓ =
      fun f ↦ (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) := by rfl

@[simp, grind =]
theorem boundedRegLoss_apply {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (f : BoundedFun X) :
    boundedRegLoss X_data Y_data ℓ f =
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) := by rfl

/-- Compatibility of `boundedRegLoss` and `rkhsRegLoss` along `rkhsToBoundedFun`. -/
theorem boundedRegLoss_rkhsToBoundedFun [CompleteSpace H] {n : ℕ} (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : H) :
    boundedRegLoss X_data Y_data ℓ (rkhsToBoundedFun H hκ f) =
      rkhsRegLoss X_data Y_data ℓ f := by rfl

private theorem memℓp_extendedRKHSRegGrad [CompleteSpace H] {n : ℕ} (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) :
    Memℓp (fun x : X ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
      deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x) ⊤ := by
  refine memℓp_infty
    ⟨(1 / (n : ℝ)) * ∑ i : Fin n, |deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))| * κ, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hκ (X_data i) x) (abs_nonneg _)

variable (H) in
/-- Continuous extension of the RKHS regression gradient to $L^\infty(X)$, sending
$f \in L^\infty(X)$ to
$x \mapsto \frac{1}{n} \sum_{i=1}^n \ell'(f(X_i), Y_i) K(X_i, x)$. -/
def extendedRKHSRegGrad [CompleteSpace H] {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {κ : ℝ} (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ)
    (f : BoundedFun X) : BoundedFun X :=
  ⟨fun x ↦ (1 / (n : ℝ)) * ∑ i : Fin n,
    deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x,
    memℓp_extendedRKHSRegGrad X_data Y_data ℓ hκ f⟩

/-- Definitional unfolding of `extendedRKHSRegGrad`. -/
theorem extendedRKHSRegGrad_def [CompleteSpace H] {n : ℕ} (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) (x : X) :
    extendedRKHSRegGrad H X_data Y_data ℓ hκ f x =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x := by rfl

@[simp, grind =]
theorem extendedRKHSRegGrad_apply [CompleteSpace H] {n : ℕ} (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {κ : ℝ}
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) (f : BoundedFun X) (x : X) :
    extendedRKHSRegGrad H X_data Y_data ℓ hκ f x =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x := by rfl

end RegressionLoss

/-! ### Functional gradient, smoothness, and Polyak–Łojasiewicz properties -/

section RegressionProperties

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Exact Hilbert gradient of `rkhsRegLoss` as a finite combination of kernel functions
$\frac{1}{n} \sum_{i=1}^n \ell'(f(X_i), Y_i) K_{X_i}$. -/
theorem hasGradientAt_rkhsRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f : H) :
    HasGradientAt (rkhsRegLoss X_data Y_data ℓ)
      ((1 / (n : ℝ)) • ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.kerFun H (X_data i) 1)
      f := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hTerm : ∀ i : Fin n,
      HasFDerivAt (fun v : H ↦ ℓ (v (X_data i)) (Y_data i))
        (deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.eval H (X_data i)) f := by
    intro i
    have hd : HasDerivAt (fun u ↦ ℓ u (Y_data i))
        (deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))) (f (X_data i)) :=
      (hDiff i (f (X_data i))).hasDerivAt
    have hFun : (⇑(RKHS.eval H (X_data i)) : H → ℝ) = fun v : H ↦ v (X_data i) :=
      funext fun v ↦ RKHS.eval_apply (X_data i) v
    have hEv : HasFDerivAt (fun v : H ↦ v (X_data i)) (RKHS.eval H (X_data i)) f :=
      hFun ▸ (RKHS.eval H (X_data i)).hasFDerivAt
    convert hd.comp_hasFDerivAt f hEv using 1
    ext v
    simp
  have hSum :
      HasFDerivAt (rkhsRegLoss (H := H) X_data Y_data ℓ)
        ((1 / (n : ℝ)) • ∑ i : Fin n,
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.eval H (X_data i))
        f := by
    have hRaw := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hTerm i).const_smul (1 / (n : ℝ))
    convert hRaw using 1
    ext v
    simp [rkhsRegLoss_apply]
  have hDual :
      (toDual ℝ H) ((1 / (n : ℝ)) • ∑ i : Fin n,
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.kerFun H (X_data i) 1) =
        (1 / (n : ℝ)) • ∑ i : Fin n,
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.eval H (X_data i) := by
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left, sum_inner, RKHS.kerFun_inner, RCLike.inner_apply,
      conj_trivial, mul_one, RKHS.eval_apply]
  rwa [hDual]

/-- Global Fréchet differentiability of `rkhsRegLoss` on `H`. -/
theorem differentiable_rkhsRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i))) :
    Differentiable ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) :=
  fun f ↦ (hasGradientAt_rkhsRegLoss X_data Y_data ℓ hDiff f).differentiableAt

/-- Closed-form expression for `gradient (rkhsRegLoss X_data Y_data ℓ) f` in `H`. -/
theorem gradient_rkhsRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f : H) :
    gradient (rkhsRegLoss X_data Y_data ℓ) f =
      (1 / (n : ℝ)) • ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.kerFun H (X_data i) 1 :=
  (hasGradientAt_rkhsRegLoss X_data Y_data ℓ hDiff f).gradient

/-- Pointwise evaluation of `gradient (rkhsRegLoss X_data Y_data ℓ) f` at `x : X`. -/
theorem gradient_rkhsRegLoss_apply {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f : H) (x : X) :
    gradient (rkhsRegLoss X_data Y_data ℓ) f x =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x := by
  rw [gradient_rkhsRegLoss X_data Y_data ℓ hDiff f]
  have hEv :
      RKHS.eval H x ((1 / (n : ℝ)) • ∑ i : Fin n,
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) • RKHS.kerFun H (X_data i) 1) =
        (1 / (n : ℝ)) * ∑ i : Fin n,
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * rkhsScalarKernel H (X_data i) x := by
    simp only [map_smul, map_sum, smul_eq_mul, RKHS.eval_apply, kerFun_one_apply]
  simpa only [RKHS.eval_apply] using hEv

/-- Fréchet derivative of `boundedRegLoss` on $L^\infty(X)$. -/
theorem hasFDerivAt_boundedRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f : BoundedFun X) :
    HasFDerivAt (boundedRegLoss X_data Y_data ℓ)
      ((1 / (n : ℝ)) • ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) •
          lp.evalCLM ℝ (fun _ : X ↦ ℝ) ⊤ (X_data i))
      f := by
  have hTerm : ∀ i : Fin n,
      HasFDerivAt (fun v : BoundedFun X ↦ ℓ (v (X_data i)) (Y_data i))
        (deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) •
          lp.evalCLM ℝ (fun _ : X ↦ ℝ) ⊤ (X_data i))
        f := by
    intro i
    have hd : HasDerivAt (fun u ↦ ℓ u (Y_data i))
        (deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))) (f (X_data i)) :=
      (hDiff i (f (X_data i))).hasDerivAt
    have hEv : HasFDerivAt (fun v : BoundedFun X ↦ v (X_data i))
        (lp.evalCLM ℝ (fun _ : X ↦ ℝ) ⊤ (X_data i)) f :=
      (lp.evalCLM ℝ (fun _ : X ↦ ℝ) ⊤ (X_data i)).hasFDerivAt
    convert HasDerivAt.comp_hasFDerivAt f hd hEv using 1
    ext h
    simp
  have hRaw := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hTerm i).const_smul (1 / (n : ℝ))
  convert hRaw using 1
  ext v
  simp [boundedRegLoss_apply]

/-- Global Fréchet differentiability of `boundedRegLoss` on $L^\infty(X)$. -/
theorem differentiable_boundedRegLoss {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i))) :
    Differentiable ℝ (boundedRegLoss X_data Y_data ℓ) :=
  fun f ↦ (hasFDerivAt_boundedRegLoss X_data Y_data ℓ hDiff f).differentiableAt

/-- Directional evaluation of `fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f h`. -/
theorem fderiv_boundedRegLoss_apply {n : ℕ} (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f h : BoundedFun X) :
    fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f h =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * h (X_data i) := by
  rw [(hasFDerivAt_boundedRegLoss X_data Y_data ℓ hDiff f).fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rfl

private theorem isKSmooth_1d_apply {φ : ℝ → ℝ} {M : ℝ} (hφ : IsKSmooth φ M) (a b : ℝ) :
    φ a ≤ φ b + deriv φ b * (a - b) + (M / 2) * (a - b) ^ 2 := by
  have h := (isKSmooth_iff.mp hφ).2 a b
  simpa [fderiv_eq_smul_deriv, smul_eq_mul, Real.norm_eq_abs, sq_abs, mul_comm] using h

/-- $M$-smoothness of `boundedRegLoss` on $L^\infty(X)$ when every pointwise loss is
$M$-smooth with $M \ge 0$ and $n > 0$. -/
theorem isKSmooth_boundedRegLoss {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (hSmooth : ∀ i : Fin n, IsKSmooth (fun u ↦ ℓ u (Y_data i)) M) :
    IsKSmooth (boundedRegLoss X_data Y_data ℓ) M := by
  rw [isKSmooth_iff]
  refine ⟨differentiable_boundedRegLoss X_data Y_data ℓ hDiff, fun f f' ↦ ?_⟩
  have hSum :
      ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) ≤
        ∑ i : Fin n, (ℓ (f' (X_data i)) (Y_data i) +
          deriv (fun u ↦ ℓ u (Y_data i)) (f' (X_data i)) * (f (X_data i) - f' (X_data i)) +
          (M / 2) * ‖f - f'‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hPt := isKSmooth_1d_apply (hSmooth i) (f (X_data i)) (f' (X_data i))
    have hNorm : (f (X_data i) - f' (X_data i)) ^ 2 ≤ ‖f - f'‖ ^ 2 := by
      rw [← sq_abs]
      have hAbs : |f (X_data i) - f' (X_data i)| ≤ ‖f - f'‖ := by
        simpa [Real.norm_eq_abs, lp.coeFn_sub] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero (f - f') (X_data i)
      exact pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    linarith [mul_le_mul_of_nonneg_left hNorm (by positivity : 0 ≤ M / 2)]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul] at hSum
  have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 1 / (n : ℝ))
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [boundedRegLoss_apply, boundedRegLoss_apply,
    fderiv_boundedRegLoss_apply X_data Y_data ℓ hDiff f' (f - f')]
  simp only [lp.coeFn_sub, Pi.sub_apply]
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f (X_data i)) (Y_data i)
      ≤ (1 / (n : ℝ)) * (∑ i : Fin n, ℓ (f' (X_data i)) (Y_data i) +
          ∑ i : Fin n, deriv (fun u ↦ ℓ u (Y_data i)) (f' (X_data i)) *
            (f (X_data i) - f' (X_data i)) +
          (n : ℝ) * ((M / 2) * ‖f - f'‖ ^ 2)) := hMul
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (f' (X_data i)) (Y_data i) +
          (1 / (n : ℝ)) * ∑ i : Fin n, deriv (fun u ↦ ℓ u (Y_data i)) (f' (X_data i)) *
            (f (X_data i) - f' (X_data i)) +
          (M / 2) * ‖f - f'‖ ^ 2 := by
        field_simp [hn_ne]

/-- $(\kappa M)$-smoothness of `rkhsRegLoss` on `H` when the kernel is bounded by $\kappa$ and
every pointwise loss is $M$-smooth ($M \ge 0$, $n > 0$). -/
theorem isKSmooth_rkhsRegLoss {n : ℕ} (hn : 0 < n) (X_data : Fin n → X) (Y_data : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {M κ : ℝ} (hM : 0 ≤ M)
    (hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (hSmooth : ∀ i : Fin n, IsKSmooth (fun u ↦ ℓ u (Y_data i)) M)
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    IsKSmooth (rkhsRegLoss (H := H) X_data Y_data ℓ) (κ * M) := by
  rw [isKSmooth_iff]
  refine ⟨differentiable_rkhsRegLoss X_data Y_data ℓ hDiff, fun f f' ↦ ?_⟩
  set ι := rkhsToBoundedFun H hκ
  have hBnd := (isKSmooth_iff.mp (isKSmooth_boundedRegLoss hn X_data Y_data ℓ hM hDiff hSmooth)).2
    (ι f) (ι f')
  have hFderiv :
      fderiv ℝ (boundedRegLoss X_data Y_data ℓ) (ι f') (ι f - ι f') =
        fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f' (f - f') := by
    rw [fderiv_boundedRegLoss_apply X_data Y_data ℓ hDiff (ι f') (ι f - ι f'),
      ← inner_gradient_left, gradient_rkhsRegLoss X_data Y_data ℓ hDiff f']
    simp only [ι, rkhsToBoundedFun_apply, lp.coeFn_sub, Pi.sub_apply]
    rw [real_inner_smul_left, sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm, inner_kerFun_one, RKHS.coe_sub, Pi.sub_apply]
  have hκ_nonneg : 0 ≤ κ :=
    (abs_nonneg _).trans (hκ (X_data ⟨0, hn⟩) (X_data ⟨0, hn⟩))
  have hNormSq : ‖ι f - ι f'‖ ^ 2 ≤ κ * ‖f - f'‖ ^ 2 := by
    rw [← map_sub ι f f']
    have hLe := norm_rkhsToBoundedFun_le hκ (f - f')
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hLe 2
    rw [mul_pow, Real.sq_sqrt hκ_nonneg] at hSq
    exact hSq
  rw [boundedRegLoss_rkhsToBoundedFun, boundedRegLoss_rkhsToBoundedFun, hFderiv] at hBnd
  linarith [mul_le_mul_of_nonneg_left hNormSq (by positivity : 0 ≤ M / 2)]

/-- One-dimensional $\mu$-strong convexity of `φ : ℝ → ℝ`: $\mu > 0$, `Differentiable ℝ φ`, and
`φ b + deriv φ b * (a - b) + (μ / 2) * (a - b) ^ 2 ≤ φ a` for all `a, b : ℝ`. -/
def IsStronglyConvex1D (φ : ℝ → ℝ) (μ : ℝ) : Prop :=
  0 < μ ∧ Differentiable ℝ φ ∧ ∀ a b : ℝ, φ b + deriv φ b * (a - b) + (μ / 2) * (a - b) ^ 2 ≤ φ a

/-- Definitional unfolding of `IsStronglyConvex1D`. -/
theorem isStronglyConvex1D_def (φ : ℝ → ℝ) (μ : ℝ) :
    IsStronglyConvex1D φ μ =
      (0 < μ ∧ Differentiable ℝ φ ∧
        ∀ a b : ℝ, φ b + deriv φ b * (a - b) + (μ / 2) * (a - b) ^ 2 ≤ φ a) := by rfl

@[simp, grind =]
theorem isStronglyConvex1D_iff {φ : ℝ → ℝ} {μ : ℝ} :
    IsStronglyConvex1D φ μ ↔
      0 < μ ∧ Differentiable ℝ φ ∧
        ∀ a b : ℝ, φ b + deriv φ b * (a - b) + (μ / 2) * (a - b) ^ 2 ≤ φ a := by rfl

/-- Fenchel-type suboptimality bound `φ b - φ a ≤ (1 / (2 * μ)) * (deriv φ b) ^ 2` for a
one-dimensional $\mu$-strongly convex function `φ`. -/
theorem strongConvex1D_sub_le {φ : ℝ → ℝ} {μ : ℝ} (hφ : IsStronglyConvex1D φ μ) (a b : ℝ) :
    φ b - φ a ≤ (1 / (2 * μ)) * (deriv φ b) ^ 2 := by
  have hμ : 0 < μ := hφ.1
  have hConv := hφ.2.2 a b
  have hSq : 0 ≤ (μ / 2) * (a - b + deriv φ b / μ) ^ 2 := by positivity
  have hId :
      (1 / (2 * μ)) * (deriv φ b) ^ 2 - (μ / 2) * (a - b + deriv φ b / μ) ^ 2 =
        -(deriv φ b * (a - b) + (μ / 2) * (a - b) ^ 2) := by
    field_simp [hμ.ne']
    ring
  linarith

private theorem isStronglyConvex1D_fiberAverage {n : ℕ} {Y_data : Fin n → ℝ}
    {ℓ : ℝ → ℝ → ℝ} {μ : ℝ}
    (hSC : ∀ i : Fin n, IsStronglyConvex1D (fun u ↦ ℓ u (Y_data i)) μ)
    {I : Finset (Fin n)} (hI : I.Nonempty) :
    IsStronglyConvex1D (fun u ↦ (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ u (Y_data i)) μ := by
  have hμ : 0 < μ := (hSC hI.choose).1
  have hc_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI.card_pos
  have hDiff : Differentiable ℝ (fun u ↦ (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ u (Y_data i)) :=
    (Differentiable.fun_sum fun i _ ↦ (hSC i).2.1).const_mul _
  refine ⟨hμ, hDiff, fun a b ↦ ?_⟩
  have hDeriv :
      deriv (fun u ↦ (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ u (Y_data i)) b =
        (1 / (I.card : ℝ)) * ∑ i ∈ I, deriv (fun u ↦ ℓ u (Y_data i)) b := by
    have hF :
        HasDerivAt (fun u ↦ (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ u (Y_data i))
          ((1 / (I.card : ℝ)) * ∑ i ∈ I, deriv (fun u ↦ ℓ u (Y_data i)) b) b :=
      (HasDerivAt.fun_sum fun i _ ↦ ((hSC i).2.1 b).hasDerivAt).const_mul _
    exact hF.deriv
  have hSum :
      ∑ i ∈ I, (ℓ b (Y_data i) + deriv (fun u ↦ ℓ u (Y_data i)) b * (a - b) +
        (μ / 2) * (a - b) ^ 2) ≤ ∑ i ∈ I, ℓ a (Y_data i) :=
    Finset.sum_le_sum fun i _ ↦ (hSC i).2.2 a b
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    nsmul_eq_mul] at hSum
  have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 1 / (I.card : ℝ))
  rw [hDeriv]
  have hc_ne : (I.card : ℝ) ≠ 0 := hc_pos.ne'
  calc
    (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ b (Y_data i) +
        ((1 / (I.card : ℝ)) * ∑ i ∈ I, deriv (fun u ↦ ℓ u (Y_data i)) b) * (a - b) +
        (μ / 2) * (a - b) ^ 2
      = (1 / (I.card : ℝ)) * (∑ i ∈ I, ℓ b (Y_data i) +
          (∑ i ∈ I, deriv (fun u ↦ ℓ u (Y_data i)) b) * (a - b) +
          (I.card : ℝ) * ((μ / 2) * (a - b) ^ 2)) := by
        field_simp [hc_ne]
    _ ≤ (1 / (I.card : ℝ)) * ∑ i ∈ I, ℓ a (Y_data i) := hMul

private theorem fiberwise_deriv_sq_le_opNorm_sq [DecidableEq X] {n : ℕ} (hn : 0 < n)
    (X_data : Fin n → X) (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (hDiffLoss : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)))
    (f : BoundedFun X) :
    let S : Finset X := Finset.image X_data Finset.univ
    let I : X → Finset (Fin n) := fun z ↦ Finset.univ.filter fun i ↦ X_data i = z
    let φ : X → ℝ → ℝ := fun z u ↦ (1 / ((I z).card : ℝ)) * ∑ i ∈ I z, ℓ u (Y_data i)
    ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2 ≤
      (n : ℝ) * ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ^ 2 := by
  intro S I φ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hI_ne : ∀ z ∈ S, (I z).Nonempty := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hFiber : ∀ (ψ : Fin n → ℝ), ∑ i : Fin n, ψ i = ∑ z ∈ S, ∑ i ∈ I z, ψ i := fun ψ ↦
    (Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ψ).symm
  have hSign_mem : Memℓp (fun x : X ↦
      if x ∈ S then if 0 ≤ deriv (φ x) (f x) then (1 : ℝ) else (-1 : ℝ) else 0) ⊤ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    dsimp only
    split_ifs <;> simp
  let h : BoundedFun X := ⟨_, hSign_mem⟩
  have hNorm_h : ‖h‖ ≤ 1 := lp.norm_le_of_forall_le zero_le_one fun x ↦ by
    change |if x ∈ S then if 0 ≤ deriv (φ x) (f x) then (1 : ℝ) else (-1 : ℝ) else 0| ≤ 1
    split_ifs <;> norm_num
  have hDeriv_eq :
      fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f h =
        ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)| := by
    rw [fderiv_boundedRegLoss_apply X_data Y_data ℓ hDiffLoss f h,
      hFiber fun i ↦ deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * h (X_data i),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hc_ne : ((I z).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hI_ne z hz).card_pos).ne'
    have hTerm :
        ∑ i ∈ I z, deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * h (X_data i) =
          (∑ i ∈ I z, deriv (fun u ↦ ℓ u (Y_data i)) (f z)) * h z := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    have hDeriv_z :
        deriv (φ z) (f z) =
          (1 / ((I z).card : ℝ)) * ∑ i ∈ I z, deriv (fun u ↦ ℓ u (Y_data i)) (f z) :=
      ((HasDerivAt.fun_sum fun i _ ↦ (hDiffLoss i (f z)).hasDerivAt).const_mul _).deriv
    have hz_val : h z = if 0 ≤ deriv (φ z) (f z) then (1 : ℝ) else (-1 : ℝ) := by
      change (if z ∈ S then if 0 ≤ deriv (φ z) (f z) then (1 : ℝ) else (-1 : ℝ) else 0) = _
      simp only [hz, ↓reduceIte]
    have hSum_eq : ∑ i ∈ I z, deriv (fun u ↦ ℓ u (Y_data i)) (f z) =
        ((I z).card : ℝ) * deriv (φ z) (f z) := by
      rw [hDeriv_z]; field_simp [hc_ne]
    rw [hTerm, hSum_eq, hz_val]
    by_cases hd : 0 ≤ deriv (φ z) (f z)
    · simp only [hd, ↓reduceIte, abs_of_nonneg hd]; field_simp [hc_ne]
    · simp only [hd, ↓reduceIte, abs_of_neg (lt_of_not_ge hd)]; field_simp [hc_ne]
  have hSum_le_opNorm :
      ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)| ≤
        ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ := by
    rw [← hDeriv_eq]
    calc
      fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f h
        ≤ |fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f h| := le_abs_self _
      _ ≤ ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ * ‖h‖ :=
          (fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f).le_opNorm h
      _ ≤ ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ * 1 :=
          mul_le_mul_of_nonneg_left hNorm_h (norm_nonneg _)
      _ = ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ := mul_one _
  have hTerm_le : ∀ z ∈ S,
      (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2 ≤
        (n : ℝ) * ((((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 := by
    intro z hz
    have hc_ge : (1 : ℝ) ≤ ((I z).card : ℝ) := by exact_mod_cast (hI_ne z hz).card_pos
    have h1 : (1 : ℝ) ≤ (n : ℝ) * (((I z).card : ℝ) / (n : ℝ)) := by
      rw [mul_div_cancel₀ _ hn_ne]; exact hc_ge
    calc
      (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2
        ≤ ((n : ℝ) * (((I z).card : ℝ) / (n : ℝ))) *
            ((((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2) :=
          le_mul_of_one_le_left (by positivity) h1
      _ = (n : ℝ) * ((((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 := by
          rw [mul_pow, sq_abs]; ring
  have hSumSq :
      ∑ z ∈ S, ((((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 ≤
        (∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun z _ ↦ by positivity
  have hSqNorm :
      (∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 ≤
        ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun z _ ↦ by positivity) hSum_le_opNorm 2
  calc
    ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2
      ≤ ∑ z ∈ S, (n : ℝ) * ((((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 :=
          Finset.sum_le_sum hTerm_le
    _ = (n : ℝ) * ∑ z ∈ S, ((((I z).card : ℝ) / (n : ℝ)) * |deriv (φ z) (f z)|) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (n : ℝ) * ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hSumSq.trans hSqNorm) hn_pos.le

/-- Unconditional Polyak–Łojasiewicz inequality on $L^\infty(X)$ with constant $\mu / n$ whenever
each pointwise loss is $\mu$-strongly convex and $n > 0$ (without assuming distinct sample points
or a nonsingular kernel matrix). -/
theorem isPolyakLojasiewicz_boundedRegLoss {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {μ κ : ℝ}
    (hSC : ∀ i : Fin n, IsStronglyConvex1D (fun u ↦ ℓ u (Y_data i)) μ)
    (hκ : ∀ x x' : X, |rkhsScalarKernel H x x'| ≤ κ) :
    IsPolyakLojasiewicz (rkhsToBoundedFun H hκ) (boundedRegLoss X_data Y_data ℓ)
      (μ / (n : ℝ)) := by
  classical
  have hμ : 0 < μ := (hSC ⟨0, hn⟩).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  set S : Finset X := Finset.image X_data Finset.univ
  let I : X → Finset (Fin n) := fun z ↦ Finset.univ.filter fun i ↦ X_data i = z
  let φ : X → ℝ → ℝ := fun z u ↦ (1 / ((I z).card : ℝ)) * ∑ i ∈ I z, ℓ u (Y_data i)
  have hI_ne : ∀ z ∈ S, (I z).Nonempty := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, _, hi⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hFiber : ∀ (ψ : Fin n → ℝ), ∑ i : Fin n, ψ i = ∑ z ∈ S, ∑ i ∈ I z, ψ i := fun ψ ↦
    (Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ψ).symm
  have hφ_sc : ∀ z ∈ S, IsStronglyConvex1D (φ z) μ := fun z hz ↦
    isStronglyConvex1D_fiberAverage hSC (hI_ne z hz)
  have hφ_bdd : ∀ z ∈ S, BddBelow (Set.range (φ z)) := fun z hz ↦ by
    refine ⟨φ z 0 - (1 / (2 * μ)) * (deriv (φ z) 0) ^ 2, ?_⟩
    rintro _ ⟨a, rfl⟩
    linarith [strongConvex1D_sub_le (hφ_sc z hz) a 0]
  have hLoss_decomp : ∀ (u : X → ℝ),
      (1 / (n : ℝ)) * ∑ i : Fin n, ℓ (u (X_data i)) (Y_data i) =
        ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * φ z (u z) := by
    intro u
    rw [hFiber fun i ↦ ℓ (u (X_data i)) (Y_data i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hc_ne : ((I z).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hI_ne z hz).card_pos).ne'
    have hEq : ∑ i ∈ I z, ℓ (u (X_data i)) (Y_data i) = ∑ i ∈ I z, ℓ (u z) (Y_data i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [hEq]
    dsimp only [φ]
    field_simp [hc_ne, hn_ne]
  set L_inf : ℝ := ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * sInf (Set.range (φ z))
  have hLower_rkhs : ∀ g : H,
      L_inf ≤ boundedRegLoss X_data Y_data ℓ (rkhsToBoundedFun H hκ g) := by
    intro g
    rw [boundedRegLoss_apply]
    simp_rw [rkhsToBoundedFun_apply]
    rw [hLoss_decomp (⇑g)]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    exact mul_le_mul_of_nonneg_left (csInf_le (hφ_bdd z hz) ⟨g z, rfl⟩) (by positivity)
  have hBdd : BddBelow (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) := by
    refine ⟨L_inf, ?_⟩
    rintro _ ⟨g, rfl⟩
    exact hLower_rkhs g
  have hInf_ge :
      L_inf ≤ sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) :=
    le_csInf ⟨_, ⟨(0 : H), rfl⟩⟩ fun _ ⟨g, hg⟩ ↦ hg ▸ hLower_rkhs g
  rw [isPolyakLojasiewicz_iff]
  refine ⟨differentiable_boundedRegLoss X_data Y_data ℓ (fun i ↦ (hSC i).2.1), inferInstance,
    div_pos hμ hn_pos, hBdd, fun f ↦ ?_⟩
  have hSub_le : boundedRegLoss X_data Y_data ℓ f - L_inf ≤
      (1 / (2 * μ)) * ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2 := by
    rw [boundedRegLoss_apply, hLoss_decomp (⇑f)]
    have hDiffSum :
        ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * φ z (f z) - L_inf =
          ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * (φ z (f z) - sInf (Set.range (φ z))) := by
      dsimp only [L_inf]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hDiffSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hPL_z : φ z (f z) - sInf (Set.range (φ z)) ≤ (1 / (2 * μ)) * (deriv (φ z) (f z)) ^ 2 := by
      have hLe : φ z (f z) - (1 / (2 * μ)) * (deriv (φ z) (f z)) ^ 2 ≤ sInf (Set.range (φ z)) :=
        le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨a, ha⟩ ↦
          ha ▸ by linarith [strongConvex1D_sub_le (hφ_sc z hz) a (f z)]
      linarith
    linarith [mul_le_mul_of_nonneg_left hPL_z (by positivity : 0 ≤ ((I z).card : ℝ) / (n : ℝ))]
  have hQuad_bound :
      ∑ z ∈ S, (((I z).card : ℝ) / (n : ℝ)) * (deriv (φ z) (f z)) ^ 2 ≤
        (n : ℝ) * ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ^ 2 :=
    fiberwise_deriv_sq_le_opNorm_sq hn X_data Y_data ℓ (fun i ↦ (hSC i).2.1) f
  have hStep1 :
      boundedRegLoss X_data Y_data ℓ f -
          sInf (Set.range (boundedRegLoss X_data Y_data ℓ ∘ rkhsToBoundedFun H hκ)) ≤
        (1 / (2 * μ)) * ((n : ℝ) * ‖fderiv ℝ (boundedRegLoss X_data Y_data ℓ) f‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hQuad_bound (by positivity : 0 ≤ 1 / (2 * μ))]
  exact hStep1.trans_eq <| by
    rw [one_div, one_div, mul_div_assoc', inv_div]
    ring

private theorem exists_eval_adjoint_antilipschitz {n : ℕ} (X_data : Fin n → X) :
    let evalMap : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ RKHS.eval H (X_data i))
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (evalMap : H →ₗ[ℝ] _)
    have _ : CompleteSpace W := W.isClosed_of_finiteDimensional.completeSpace_coe
    ∃ C_anti : ℝ, 0 < C_anti ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      ‖W.starProjection v‖ ≤ C_anti * ‖evalMap.adjoint v‖ := by
  intro evalMap W _
  let S_W : W →ₗ[ℝ] H := (evalMap.adjoint : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] H).comp W.subtype
  have hKer : LinearMap.ker S_W = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro w₁ w₂ hw
    rw [← sub_eq_zero]
    have hwSub : w₁.1 - w₂.1 ∈ W := W.sub_mem w₁.2 w₂.2
    rcases hwSub with ⟨f, hf⟩
    have hf' : evalMap f = w₁.1 - w₂.1 := hf
    have hAdj0 : evalMap.adjoint (w₁.1 - w₂.1) = 0 := by
      have hSub : S_W (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
      simpa [S_W] using hSub
    have hInner0 : ⟪w₁.1 - w₂.1, w₁.1 - w₂.1⟫_ℝ = 0 := by
      calc
        ⟪w₁.1 - w₂.1, w₁.1 - w₂.1⟫_ℝ = ⟪w₁.1 - w₂.1, evalMap f⟫_ℝ := by rw [hf']
        _ = ⟪evalMap.adjoint (w₁.1 - w₂.1), f⟫_ℝ := (adjoint_inner_left _ _ _).symm
        _ = 0 := by rw [hAdj0, inner_zero_left]
    exact Subtype.ext (inner_self_eq_zero.mp hInner0)
  obtain ⟨K_anti, hK_pos, hAnti⟩ := LinearMap.exists_antilipschitzWith S_W hKer
  have hAntiNorm : ∀ w ∈ W, ‖w‖ ≤ (K_anti : ℝ) * ‖evalMap.adjoint w‖ := by
    intro w hw
    simpa [S_W, dist_zero_right] using hAnti.le_mul_dist ⟨w, hw⟩ 0
  have hAdj_proj : ∀ v : EuclideanSpace ℝ (Fin n),
      evalMap.adjoint (W.starProjection v) = evalMap.adjoint v := by
    intro v
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [adjoint_inner_left, adjoint_inner_left, ← sub_eq_zero, ← inner_sub_left]
    have hOrth : ⟪v - W.starProjection v, evalMap h⟫_ℝ = 0 :=
      W.starProjection_inner_eq_zero v (evalMap h) ⟨h, rfl⟩
    rw [show W.starProjection v - v = -(v - W.starProjection v) by abel,
      inner_neg_left, hOrth, neg_zero]
  refine ⟨(K_anti : ℝ), hK_pos, fun v ↦ ?_⟩
  calc
    ‖W.starProjection v‖
      ≤ (K_anti : ℝ) * ‖evalMap.adjoint (W.starProjection v)‖ :=
        hAntiNorm (W.starProjection v) (W.starProjection_apply_mem v)
    _ = (K_anti : ℝ) * ‖evalMap.adjoint v‖ := by rw [hAdj_proj]

/-- Unconditional Polyak–Łojasiewicz property of `rkhsRegLoss` on `H` itself whenever each
pointwise loss is $\mu$-strongly convex and $n > 0$ (even if the empirical kernel matrix is
singular). -/
theorem exists_isPolyakLojasiewicz_rkhsRegLoss {n : ℕ} (hn : 0 < n) (X_data : Fin n → X)
    (Y_data : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) {μ : ℝ}
    (hSC : ∀ i : Fin n, IsStronglyConvex1D (fun u ↦ ℓ u (Y_data i)) μ) :
    ∃ μ_H > 0, IsPolyakLojasiewicz id (rkhsRegLoss (H := H) X_data Y_data ℓ) μ_H := by
  have hμ : 0 < μ := (hSC ⟨0, hn⟩).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let evalMap : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i ↦ RKHS.eval H (X_data i))
  have hEval_apply : ∀ (f : H) (i : Fin n), evalMap f i = f (X_data i) := fun f i ↦
    RKHS.eval_apply (X_data i) f
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range (evalMap : H →ₗ[ℝ] _)
  have hCompleteW : CompleteSpace W := W.isClosed_of_finiteDimensional.completeSpace_coe
  obtain ⟨C_anti, hC_pos, hProjNorm⟩ := exists_eval_adjoint_antilipschitz (H := H) X_data
  refine ⟨μ / ((n : ℝ) * C_anti ^ 2), by positivity, ?_⟩
  rw [isPolyakLojasiewicz_iff]
  have hDiff : ∀ i : Fin n, Differentiable ℝ (fun u ↦ ℓ u (Y_data i)) := fun i ↦ (hSC i).2.1
  have hGrad_adj : ∀ f : H,
      evalMap.adjoint
          ((WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
            (1 / (n : ℝ)) * deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))) =
        gradient (rkhsRegLoss X_data Y_data ℓ) f := by
    intro f
    refine ext_inner_right ℝ fun h ↦ ?_
    rw [adjoint_inner_left, ← fderiv_apply_eq_inner_gradient,
      (hasGradientAt_rkhsRegLoss X_data Y_data ℓ hDiff f).hasFDerivAt.fderiv]
    simp only [toDual_apply_apply, real_inner_smul_left, sum_inner, RKHS.kerFun_inner,
      RCLike.inner_apply, conj_trivial, mul_one, PiLp.inner_apply, WithLp.equiv_symm_apply,
      hEval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hPair : ∀ f f' : H,
      rkhsRegLoss X_data Y_data ℓ f - rkhsRegLoss X_data Y_data ℓ f' ≤
        (((n : ℝ) * C_anti ^ 2) / (2 * μ)) *
          ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ ^ 2 := by
    intro f f'
    let d : EuclideanSpace ℝ (Fin n) :=
      (WithLp.equiv 2 (Fin n → ℝ)).symm fun i : Fin n ↦
        (1 / (n : ℝ)) * deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i))
    have hTerm : ∀ i : Fin n,
        ℓ (f (X_data i)) (Y_data i) - ℓ (f' (X_data i)) (Y_data i) ≤
          deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * (f (X_data i) - f' (X_data i)) -
            (μ / 2) * (f (X_data i) - f' (X_data i)) ^ 2 := fun i ↦ by
      linarith [(hSC i).2.2 (f' (X_data i)) (f (X_data i))]
    have hLossDiff :
        rkhsRegLoss X_data Y_data ℓ f - rkhsRegLoss X_data Y_data ℓ f' ≤
          ⟪d, evalMap f - evalMap f'⟫_ℝ - (μ / (2 * (n : ℝ))) * ‖evalMap f - evalMap f'‖ ^ 2 := by
      have hSum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hTerm i
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hSum
      have hMul := mul_le_mul_of_nonneg_left hSum (by positivity : 0 ≤ 1 / (n : ℝ))
      have hNormSq : ‖evalMap f - evalMap f'‖ ^ 2 =
          ∑ i : Fin n, (f (X_data i) - f' (X_data i)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [hEval_apply]
      have hInner : ⟪d, evalMap f - evalMap f'⟫_ℝ =
          (1 / (n : ℝ)) * ∑ i : Fin n,
            deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * (f (X_data i) - f' (X_data i)) := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [d, WithLp.equiv_symm_apply, PiLp.sub_apply, hEval_apply, RCLike.inner_apply,
          conj_trivial]
        ring
      rw [rkhsRegLoss_apply, rkhsRegLoss_apply, ← mul_sub, hNormSq, hInner]
      calc
        (1 / (n : ℝ)) * (∑ i : Fin n, ℓ (f (X_data i)) (Y_data i) -
            ∑ i : Fin n, ℓ (f' (X_data i)) (Y_data i))
          ≤ (1 / (n : ℝ)) * (∑ i : Fin n,
              deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * (f (X_data i) - f' (X_data i)) -
              ∑ i : Fin n, (μ / 2) * (f (X_data i) - f' (X_data i)) ^ 2) := hMul
        _ = (1 / (n : ℝ)) * ∑ i : Fin n,
              deriv (fun u ↦ ℓ u (Y_data i)) (f (X_data i)) * (f (X_data i) - f' (X_data i)) -
              (μ / (2 * (n : ℝ))) * ∑ i : Fin n, (f (X_data i) - f' (X_data i)) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    have hDiffMem : evalMap f - evalMap f' ∈ W := W.sub_mem ⟨f, rfl⟩ ⟨f', rfl⟩
    have hProjInner :
        ⟪d, evalMap f - evalMap f'⟫_ℝ = ⟪W.starProjection d, evalMap f - evalMap f'⟫_ℝ := by
      rw [← sub_eq_zero, ← inner_sub_left, W.starProjection_inner_eq_zero d _ hDiffMem]
    have hCS : ⟪W.starProjection d, evalMap f - evalMap f'⟫_ℝ ≤
        ‖W.starProjection d‖ * ‖evalMap f - evalMap f'‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hCompleteSq :
        ‖W.starProjection d‖ * ‖evalMap f - evalMap f'‖ -
            (μ / (2 * (n : ℝ))) * ‖evalMap f - evalMap f'‖ ^ 2 ≤
          ((n : ℝ) / (2 * μ)) * ‖W.starProjection d‖ ^ 2 := by
      have hSq : 0 ≤ (μ / (2 * (n : ℝ))) *
          (‖evalMap f - evalMap f'‖ - ((n : ℝ) / μ) * ‖W.starProjection d‖) ^ 2 := by
        positivity
      have hId :
          ((n : ℝ) / (2 * μ)) * ‖W.starProjection d‖ ^ 2 -
              (μ / (2 * (n : ℝ))) *
                (‖evalMap f - evalMap f'‖ - ((n : ℝ) / μ) * ‖W.starProjection d‖) ^ 2 =
            ‖W.starProjection d‖ * ‖evalMap f - evalMap f'‖ -
              (μ / (2 * (n : ℝ))) * ‖evalMap f - evalMap f'‖ ^ 2 := by
        field_simp [hμ.ne', hn_pos.ne']
        ring
      linarith
    have hProjBound : ‖W.starProjection d‖ ≤
        C_anti * ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ := by
      calc
        ‖W.starProjection d‖ ≤ C_anti * ‖evalMap.adjoint d‖ := hProjNorm d
        _ = C_anti * ‖gradient (rkhsRegLoss X_data Y_data ℓ) f‖ := by rw [hGrad_adj f]
        _ = C_anti * ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ := by
            rw [norm_fderiv_eq_norm_gradient]
    have hProjSq := pow_le_pow_left₀ (norm_nonneg _) hProjBound 2
    rw [mul_pow] at hProjSq
    calc
      rkhsRegLoss X_data Y_data ℓ f - rkhsRegLoss X_data Y_data ℓ f'
        ≤ ⟪W.starProjection d, evalMap f - evalMap f'⟫_ℝ -
            (μ / (2 * (n : ℝ))) * ‖evalMap f - evalMap f'‖ ^ 2 := hProjInner ▸ hLossDiff
      _ ≤ ‖W.starProjection d‖ * ‖evalMap f - evalMap f'‖ -
            (μ / (2 * (n : ℝ))) * ‖evalMap f - evalMap f'‖ ^ 2 := by linarith
      _ ≤ ((n : ℝ) / (2 * μ)) * ‖W.starProjection d‖ ^ 2 := hCompleteSq
      _ ≤ ((n : ℝ) / (2 * μ)) *
            (C_anti ^ 2 * ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hProjSq (by positivity)
      _ = (((n : ℝ) * C_anti ^ 2) / (2 * μ)) *
            ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ ^ 2 := by ring
  have hBdd : BddBelow (Set.range (rkhsRegLoss (H := H) X_data Y_data ℓ ∘ id)) := by
    refine ⟨rkhsRegLoss (H := H) X_data Y_data ℓ 0 -
      (((n : ℝ) * C_anti ^ 2) / (2 * μ)) *
        ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) 0‖ ^ 2, ?_⟩
    rintro _ ⟨f', rfl⟩
    simp only [Function.comp_apply, id_eq]
    linarith [hPair 0 f']
  refine ⟨differentiable_rkhsRegLoss X_data Y_data ℓ hDiff, inferInstance, by positivity, hBdd,
    fun f ↦ ?_⟩
  have hLeInf :
      rkhsRegLoss (H := H) X_data Y_data ℓ f -
          (((n : ℝ) * C_anti ^ 2) / (2 * μ)) *
            ‖fderiv ℝ (rkhsRegLoss (H := H) X_data Y_data ℓ) f‖ ^ 2 ≤
        sInf (Set.range (rkhsRegLoss (H := H) X_data Y_data ℓ ∘ id)) := by
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨f', rfl⟩
    simp only [Function.comp_apply, id_eq]
    linarith [hPair f f']
  have hConstEq :
      1 / (2 * (μ / ((n : ℝ) * C_anti ^ 2))) =
        ((n : ℝ) * C_anti ^ 2) / (2 * μ) := by
    field_simp [hμ.ne', hn_pos.ne', hC_pos.ne']
  rw [hConstEq]
  linarith

end RegressionProperties

end Papers.arxiv_2606_16926
