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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2609_01034.SecularLemmas

/-!
# Sharp-Valley Setting and Multiscale Expansion Definitions (`arXiv:2609.01034v1`)

This module formalizes the geometric, operator-theoretic, and multiscale perturbation objects
introduced in Sections 1--6 and Appendices A--D of Raphaël Berthier, *"The Multiple Timescales of
Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow"*
(`arXiv:2609.01034v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_01034.ValleySpace`, `valleyPoint`, `valleyX`, `valleyY`: the orthogonal
  Euclidean direct sum $Z = X \oplus^\perp Y$ modeled by `WithLp 2 (X × Y)` together with its
  canonical coordinate projections and orthogonal injections (`valleyFst`, `valleySnd`,
  `valleyInl`, `valleyInr`).
* `Papers.arxiv_2609_01034.gradX`, `gradY`: partial Euclidean gradients $\nabla_x f(x, y)$ and
  $\nabla_y f(x, y)$ along the sharp and valley subspaces.
* `Papers.arxiv_2609_01034.perturbedLoss`, `gdStep`, `gdIterates`, `rescaledIterates`:
  perturbed loss $f_\varepsilon = g + \varepsilon h$, gradient descent step and trajectory,
  inverse-sharpness rescaling equivalence ($\varepsilon^{-1} g + h$ at step size
  $\varepsilon \eta$), and slow-time rescaled iterates $z(\lfloor t_3 / \varepsilon \rfloor)$.
* `Papers.arxiv_2609_01034.minimizerValley`, `zeroSharpSubspace`, `sharpHessianOp`,
  `sharpHessian`, `sharpHessianDerivX`, `sharpHessianDerivY`, `sharpScalar`, `stableValley`,
  `criticalSubspace`, `criticalCompression`: the valley $V$ of global minimizers, sharp-direction
  Hessian $S(z) = \nabla_x^2 g(z) \in \mathrm{Sym}\,X$, directional differentials $D_x S$ and
  $D_y S$, codimension-one scalar sharpness, stable valley
  $V_{\mathrm{S}} = \{z \in V : \eta S(z) \preccurlyeq 2\,\mathrm{Id}_X\}$, critical subspace
  $C = \ker(2\,\mathrm{Id}_X - \eta S(0, y_0))$, and compressed differential
  $\Psi : Y \to \mathrm{Sym}\,C$.
* `Papers.arxiv_2609_01034.partialT2`, `partialT3`, `multiscaleApprox2`, `multiscaleApprox3`,
  `IsMultiscaleExpansion2`, `IsMultiscaleExpansion3`: method-of-multiple-scales asymptotic
  expansions of gradient descent across $(t_1, t_2, t_3) = (k, \varepsilon^{1/2} k, \varepsilon k)$
  with non-secular boundedness conditions.

## Source correspondence

* `notes.tex`, Section 1 (lines 44--52): inverse-sharpness iterate
  equivalence and three timescales $(t_1, t_2, t_3)$.
* `notes.tex`, Section 2 (lines 65--89):
  orthogonal decomposition $Z = X \oplus^\perp Y$, valley $V$, sharp Hessian $S(z)$, stable valley
  $V_{\mathrm{S}}$, and Euclidean operator conventions.
* `notes.tex`, Section 3 (lines 95--137):
  rescaled iterates $z(t_3) = z(\lfloor t_3 / \varepsilon \rfloor)$ and differential $D_y S$.
* `notes.tex`, Section 4.2 (lines 218--229) and
  Appendix A (lines 618--660): multiscale expansions Eq. (4.2) to orders
  $o(\varepsilon)$ and $o(\varepsilon^{3/2})$.
* `notes.tex`, Section 6 (lines 502--507):
  critical subspace $C(t_3)$ and operator $\Psi(t_3)$.

## Formalization Notes

* Consistent with `notes.tex:51, 114` (acknowledging that the method-of-multiple-scales
  derivations are formal asymptotic expansions rather than uniform singular-perturbation proofs),
  `IsMultiscaleExpansion2` and `IsMultiscaleExpansion3` formalize the multiscale ansatz directly
  via $C^2$/$C^1$/$C^0$ regularity in $(t_2, t_3)$, $o(\varepsilon)$ / $o(\varepsilon^{3/2})$
  gradient-step residuals as $\varepsilon \to 0^+$, and non-secular boundedness in $t_1, t_2$.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### Orthogonal Valley Decomposition $Z = X \oplus^\perp Y$ -/

/-- Orthogonal Euclidean direct sum $Z = X \oplus^\perp Y$, realized canonically as the $\ell^2$
product `WithLp 2 (X × Y)`. -/
abbrev ValleySpace (X Y : Type*) := WithLp 2 (X × Y)

/-- Constructs a point $z = (x, y)$ in the orthogonal direct sum `ValleySpace X Y`. -/
def valleyPoint {X Y : Type*} (x : X) (y : Y) : ValleySpace X Y :=
  WithLp.toLp 2 (x, y)

/-- Extracts the sharp-direction coordinate $x \in X$ of $z = (x, y) \in X \oplus^\perp Y$. -/
def valleyX {X Y : Type*} (z : ValleySpace X Y) : X :=
  (WithLp.ofLp z).1

/-- Extracts the valley-direction coordinate $y \in Y$ of $z = (x, y) \in X \oplus^\perp Y$. -/
def valleyY {X Y : Type*} (z : ValleySpace X Y) : Y :=
  (WithLp.ofLp z).2

theorem valleyPoint_def {X Y : Type*} (x : X) (y : Y) :
    valleyPoint x y = WithLp.toLp 2 (x, y) := by rfl

theorem valleyX_def {X Y : Type*} (z : ValleySpace X Y) :
    valleyX z = (WithLp.ofLp z).1 := by rfl

theorem valleyY_def {X Y : Type*} (z : ValleySpace X Y) :
    valleyY z = (WithLp.ofLp z).2 := by rfl

@[simp]
theorem valleyX_valleyPoint {X Y : Type*} (x : X) (y : Y) :
    valleyX (valleyPoint x y) = x := by rfl

@[simp]
theorem valleyY_valleyPoint {X Y : Type*} (x : X) (y : Y) :
    valleyY (valleyPoint x y) = y := by rfl

@[simp]
theorem valleyPoint_valleyX_valleyY {X Y : Type*} (z : ValleySpace X Y) :
    valleyPoint (valleyX z) (valleyY z) = z := by rfl

@[ext]
theorem ValleySpace.ext {X Y : Type*} {z₁ z₂ : ValleySpace X Y}
    (hx : valleyX z₁ = valleyX z₂) (hy : valleyY z₁ = valleyY z₂) : z₁ = z₂ := by
  rcases z₁ with ⟨x₁, y₁⟩
  rcases z₂ with ⟨x₂, y₂⟩
  exact congrArg (WithLp.toLp 2) (Prod.ext hx hy)

section ValleyAddCommGroup

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

@[simp]
theorem valleyPoint_zero_zero : valleyPoint (0 : X) (0 : Y) = 0 := by rfl

@[simp]
theorem valleyX_zero : valleyX (0 : ValleySpace X Y) = 0 := by rfl

@[simp]
theorem valleyY_zero : valleyY (0 : ValleySpace X Y) = 0 := by rfl

@[simp]
theorem valleyPoint_add (x₁ x₂ : X) (y₁ y₂ : Y) :
    valleyPoint (x₁ + x₂) (y₁ + y₂) = valleyPoint x₁ y₁ + valleyPoint x₂ y₂ := by rfl

@[simp]
theorem valleyX_add (z₁ z₂ : ValleySpace X Y) :
    valleyX (z₁ + z₂) = valleyX z₁ + valleyX z₂ := by rfl

@[simp]
theorem valleyY_add (z₁ z₂ : ValleySpace X Y) :
    valleyY (z₁ + z₂) = valleyY z₁ + valleyY z₂ := by rfl

@[simp]
theorem valleyPoint_sub (x₁ x₂ : X) (y₁ y₂ : Y) :
    valleyPoint (x₁ - x₂) (y₁ - y₂) = valleyPoint x₁ y₁ - valleyPoint x₂ y₂ := by rfl

@[simp]
theorem valleyX_sub (z₁ z₂ : ValleySpace X Y) :
    valleyX (z₁ - z₂) = valleyX z₁ - valleyX z₂ := by rfl

@[simp]
theorem valleyY_sub (z₁ z₂ : ValleySpace X Y) :
    valleyY (z₁ - z₂) = valleyY z₁ - valleyY z₂ := by rfl

@[simp]
theorem valleyPoint_neg (x : X) (y : Y) :
    valleyPoint (-x) (-y) = -valleyPoint x y := by rfl

@[simp]
theorem valleyX_neg (z : ValleySpace X Y) : valleyX (-z) = -valleyX z := by rfl

@[simp]
theorem valleyY_neg (z : ValleySpace X Y) : valleyY (-z) = -valleyY z := by rfl

end ValleyAddCommGroup

section ValleyModule

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

@[simp]
theorem valleyPoint_smul (c : ℝ) (x : X) (y : Y) :
    valleyPoint (c • x) (c • y) = c • valleyPoint x y := by rfl

@[simp]
theorem valleyX_smul (c : ℝ) (z : ValleySpace X Y) :
    valleyX (c • z) = c • valleyX z := by rfl

@[simp]
theorem valleyY_smul (c : ℝ) (z : ValleySpace X Y) :
    valleyY (c • z) = c • valleyY z := by rfl

end ValleyModule

section ValleyCLM

variable (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Continuous linear coordinate projection $(x, y) \mapsto x$ onto the sharp subspace $X$. -/
noncomputable def valleyFst : ValleySpace X Y →L[ℝ] X :=
  (ContinuousLinearMap.fst ℝ X Y).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap

/-- Continuous linear coordinate projection $(x, y) \mapsto y$ onto the valley subspace $Y$. -/
noncomputable def valleySnd : ValleySpace X Y →L[ℝ] Y :=
  (ContinuousLinearMap.snd ℝ X Y).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).toContinuousLinearMap

/-- Continuous linear inclusion $x \mapsto (x, 0)$ of the sharp subspace $X$ into $Z$. -/
noncomputable def valleyInl : X →L[ℝ] ValleySpace X Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ X Y)

/-- Continuous linear inclusion $y \mapsto (0, y)$ of the valley subspace $Y$ into $Z$. -/
noncomputable def valleyInr : Y →L[ℝ] ValleySpace X Y :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ X Y)

@[simp]
theorem valleyFst_apply (z : ValleySpace X Y) : valleyFst X Y z = valleyX z := by rfl

@[simp]
theorem valleySnd_apply (z : ValleySpace X Y) : valleySnd X Y z = valleyY z := by rfl

@[simp]
theorem valleyInl_apply (x : X) : valleyInl X Y x = valleyPoint x 0 := by rfl

@[simp]
theorem valleyInr_apply (y : Y) : valleyInr X Y y = valleyPoint 0 y := by rfl

end ValleyCLM

section ValleyInner

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- The inner product on $X \oplus^\perp Y$ is the orthogonal sum of the inner products on $X$
and $Y$. -/
theorem inner_valleyPoint (x₁ x₂ : X) (y₁ y₂ : Y) :
    ⟪valleyPoint x₁ y₁, valleyPoint x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp [valleyPoint_def, WithLp.prod_inner_apply]

/-- Vectors in $X \times \{0\}$ and $\{0\} \times Y$ are orthogonal in `ValleySpace X Y`. -/
theorem inner_valleyInl_valleyInr (x : X) (y : Y) :
    ⟪valleyInl X Y x, valleyInr X Y y⟫_ℝ = 0 := by
  rw [valleyInl_apply, valleyInr_apply, inner_valleyPoint]
  simp

/-- Squared norm decomposition $\|(x, y)\|^2 = \|x\|^2 + \|y\|^2$ on `ValleySpace X Y`. -/
theorem norm_sq_valleyPoint (x : X) (y : Y) :
    ‖valleyPoint x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_valleyPoint,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

@[simp]
theorem norm_valleyPoint_zero_right (x : X) : ‖valleyPoint x (0 : Y)‖ = ‖x‖ := by
  have hsq : ‖valleyPoint x (0 : Y)‖ ^ 2 = ‖x‖ ^ 2 := by
    simpa using norm_sq_valleyPoint x (0 : Y)
  nlinarith [norm_nonneg (valleyPoint x (0 : Y)), norm_nonneg x]

@[simp]
theorem norm_valleyPoint_zero_left (y : Y) : ‖valleyPoint (0 : X) y‖ = ‖y‖ := by
  have hsq : ‖valleyPoint (0 : X) y‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa using norm_sq_valleyPoint (0 : X) y
  nlinarith [norm_nonneg (valleyPoint (0 : X) y), norm_nonneg y]

theorem norm_valleyInl (x : X) : ‖valleyInl X Y x‖ = ‖x‖ := by
  simp

theorem norm_valleyInr (y : Y) : ‖valleyInr X Y y‖ = ‖y‖ := by
  simp

theorem norm_valleyX_le (z : ValleySpace X Y) : ‖valleyX z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_valleyPoint (valleyX z) (valleyY z)
  rw [valleyPoint_valleyX_valleyY] at hsq
  nlinarith [sq_nonneg ‖valleyY z‖, norm_nonneg (valleyX z), norm_nonneg z]

theorem norm_valleyY_le (z : ValleySpace X Y) : ‖valleyY z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_valleyPoint (valleyX z) (valleyY z)
  rw [valleyPoint_valleyX_valleyY] at hsq
  nlinarith [sq_nonneg ‖valleyX z‖, norm_nonneg (valleyY z), norm_nonneg z]

end ValleyInner

section ValleyGrad

/-- Partial Euclidean gradient $\nabla_x f(x, y) \in X$ with respect to the sharp variable $x$. -/
noncomputable def gradX {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (f : ValleySpace X Y → ℝ) (x : X) (y : Y) : X :=
  gradient (fun x' ↦ f (valleyPoint x' y)) x

/-- Partial Euclidean gradient $\nabla_y f(x, y) \in Y$ with respect to the valley variable $y$. -/
noncomputable def gradY {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (f : ValleySpace X Y → ℝ) (x : X) (y : Y) : Y :=
  gradient (fun y' ↦ f (valleyPoint x y')) y

theorem gradX_def {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (f : ValleySpace X Y → ℝ) (x : X) (y : Y) :
    gradX f x y = gradient (fun x' ↦ f (valleyPoint x' y)) x := by rfl

theorem gradY_def {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (f : ValleySpace X Y → ℝ) (x : X) (y : Y) :
    gradY f x y = gradient (fun y' ↦ f (valleyPoint x y')) y := by rfl

/-- On $X \oplus^\perp Y$, the gradient of a differentiable scalar function decomposes into its
partial gradients $(\nabla_x f(x, y), \nabla_y f(x, y))$. -/
theorem gradient_valleyPoint {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {f : ValleySpace X Y → ℝ} {x : X} {y : Y}
    (hf : DifferentiableAt ℝ f (valleyPoint x y)) :
    gradient f (valleyPoint x y) = valleyPoint (gradX f x y) (gradY f x y) := by
  set G := gradient f (valleyPoint x y)
  have hg : HasFDerivAt f (toDual ℝ (ValleySpace X Y) G) (valleyPoint x y) :=
    hf.hasGradientAt.hasFDerivAt
  have hsliceX : HasFDerivAt (fun x' ↦ valleyPoint x' y) (valleyInl X Y) x := by
    have hconst : HasFDerivAt (fun _ : X ↦ valleyPoint (0 : X) y)
        (0 : X →L[ℝ] ValleySpace X Y) x := hasFDerivAt_const _ _
    convert (valleyInl X Y).hasFDerivAt.add hconst using 1
    · ext x' <;> simp
    · simp
  have hsliceY : HasFDerivAt (fun y' ↦ valleyPoint x y') (valleyInr X Y) y := by
    have hconst : HasFDerivAt (fun _ : Y ↦ valleyPoint x (0 : Y))
        (0 : Y →L[ℝ] ValleySpace X Y) y := hasFDerivAt_const _ _
    convert hconst.add (valleyInr X Y).hasFDerivAt using 1
    · ext y' <;> simp
    · simp
  have hfx : HasGradientAt (fun x' ↦ f (valleyPoint x' y)) (valleyX G) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp : HasFDerivAt (fun x' ↦ f (valleyPoint x' y))
        ((toDual ℝ (ValleySpace X Y) G).comp (valleyInl X Y)) x := hg.comp x hsliceX
    convert hcomp using 1
    ext dx
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply, valleyInl_apply]
    nth_rw 2 [← valleyPoint_valleyX_valleyY G]
    rw [inner_valleyPoint]
    simp
  have hfy : HasGradientAt (fun y' ↦ f (valleyPoint x y')) (valleyY G) y := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp : HasFDerivAt (fun y' ↦ f (valleyPoint x y'))
        ((toDual ℝ (ValleySpace X Y) G).comp (valleyInr X Y)) y := hg.comp y hsliceY
    convert hcomp using 1
    ext dy
    simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply, valleyInr_apply]
    nth_rw 2 [← valleyPoint_valleyX_valleyY G]
    rw [inner_valleyPoint]
    simp
  rw [gradX_def, gradY_def, hfx.gradient, hfy.gradient, valleyPoint_valleyX_valleyY]

end ValleyGrad

/-! ### Perturbed Loss, Gradient Descent, and Time-Rescaled Iterates -/

/-- Perturbed loss $f_\varepsilon(z) = g(z) + \varepsilon h(z)$. -/
def perturbedLoss {Z : Type*} (g h : Z → ℝ) (ε : ℝ) (z : Z) : ℝ :=
  g z + ε * h z

theorem perturbedLoss_def {Z : Type*} (g h : Z → ℝ) (ε : ℝ) :
    perturbedLoss g h ε = fun z ↦ g z + ε * h z := by rfl

@[simp]
theorem perturbedLoss_apply {Z : Type*} (g h : Z → ℝ) (ε : ℝ) (z : Z) :
    perturbedLoss g h ε z = g z + ε * h z := by rfl

/-- Single gradient descent step $z \mapsto z - \eta \nabla f(z)$ with learning rate $\eta$. -/
noncomputable def gdStep {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η : ℝ) (z : Z) : Z :=
  z - η • gradient f z

theorem gdStep_def {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (f : Z → ℝ) (η : ℝ) : gdStep f η = fun z ↦ z - η • gradient f z := by rfl

@[simp]
theorem gdStep_apply {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (f : Z → ℝ) (η : ℝ) (z : Z) : gdStep f η z = z - η • gradient f z := by rfl

/-- Trajectory $k \mapsto z(k)$ of gradient descent $z(k + 1) = z(k) - \eta \nabla f(z(k))$
starting from $z(0) = z_{\mathrm{init}}$. -/
noncomputable def gdIterates {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η : ℝ) (zInit : Z) : ℕ → Z
  | 0 => zInit
  | k + 1 => gdStep f η (gdIterates f η zInit k)

@[simp]
theorem gdIterates_zero {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η : ℝ) (zInit : Z) :
    gdIterates f η zInit 0 = zInit := by rfl

@[simp]
theorem gdIterates_succ {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η : ℝ) (zInit : Z) (k : ℕ) :
    gdIterates f η zInit (k + 1) = gdStep f η (gdIterates f η zInit k) := by rfl

/-- Discrete difference form $\Delta_k z(k) = -\eta \nabla f(z(k))$ of gradient descent. -/
theorem discreteDiff_gdIterates {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η : ℝ) (zInit : Z) (k : ℕ) :
    discreteDiff (gdIterates f η zInit) k = -η • gradient f (gdIterates f η zInit k) := by
  simp [discreteDiff_apply, gdStep_apply, sub_eq_add_neg]

/-- Gradient descent with learning rate $\eta$ on $g + \varepsilon h$ produces the exact same
sequence of iterates as gradient descent with learning rate $\varepsilon \eta$ on the
inverse-sharpness loss $\varepsilon^{-1} g + h$ for every $\varepsilon \neq 0$. -/
theorem gdIterates_perturbedLoss_eq_invSharpness {Z : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] {g h : Z → ℝ} (hg : Differentiable ℝ g)
    (hh : Differentiable ℝ h) {ε : ℝ} (hε : ε ≠ 0) (η : ℝ) (zInit : Z) (k : ℕ) :
    gdIterates (perturbedLoss g h ε) η zInit k =
      gdIterates (fun z ↦ ε⁻¹ * g z + h z) (ε * η) zInit k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [gdIterates_succ, gdIterates_succ, ih, gdStep_apply, gdStep_apply]
    set z := gdIterates (fun z ↦ ε⁻¹ * g z + h z) (ε * η) zInit k
    have hg1 : HasGradientAt (perturbedLoss g h ε) (gradient g z + ε • gradient h z) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert (hg z).hasGradientAt.hasFDerivAt.add
        ((hh z).hasGradientAt.hasFDerivAt.const_smul ε) using 1
      · ext w
        simp [perturbedLoss_apply]
      · rw [map_add, map_smul]
    have hg2 : HasGradientAt (fun w ↦ ε⁻¹ * g w + h w)
        (ε⁻¹ • gradient g z + gradient h z) z := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert ((hg z).hasGradientAt.hasFDerivAt.const_smul ε⁻¹).add
        (hh z).hasGradientAt.hasFDerivAt using 1
      rw [map_add, map_smul]
    rw [hg1.gradient, hg2.gradient]
    congr 1
    have hcancel : (ε * η) * ε⁻¹ = η := by
      rw [mul_right_comm, mul_inv_cancel₀ hε, one_mul]
    rw [smul_add, smul_add, smul_smul, smul_smul, hcancel, mul_comm ε η]

/-- Slow-timescale rescaled gradient descent iterates
$z(t_3) = z(\lfloor t_3 / \varepsilon \rfloor)$ for $t_3 \ge 0$ and $\varepsilon > 0$. -/
noncomputable def rescaledIterates {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η ε : ℝ) (zInit : Z) (t₃ : ℝ) : Z :=
  gdIterates f η zInit ⌊t₃ / ε⌋₊

theorem rescaledIterates_def {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η ε : ℝ) (zInit : Z) :
    rescaledIterates f η ε zInit = fun t₃ ↦ gdIterates f η zInit ⌊t₃ / ε⌋₊ := by rfl

@[simp]
theorem rescaledIterates_apply {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (f : Z → ℝ) (η ε : ℝ) (zInit : Z) (t₃ : ℝ) :
    rescaledIterates f η ε zInit t₃ = gdIterates f η zInit ⌊t₃ / ε⌋₊ := by rfl

/-! ### Valley of Minimizers, Sharp Hessian, Stable Valley, and Critical Subspace -/

/-- The valley $V = \{z \in Z : g(z) = \min g\}$ of global minimizers of $g$. -/
def minimizerValley {Z : Type*} (g : Z → ℝ) : Set Z :=
  {z : Z | IsMinOn g Set.univ z}

theorem minimizerValley_def {Z : Type*} (g : Z → ℝ) :
    minimizerValley g = {z : Z | IsMinOn g Set.univ z} := by rfl

@[simp]
theorem mem_minimizerValley_iff {Z : Type*} (g : Z → ℝ) (z : Z) :
    z ∈ minimizerValley g ↔ IsMinOn g Set.univ z := by rfl

/-- The linear subspace $\{(0, y) : y \in Y\} \subseteq X \oplus^\perp Y$ where the sharp
coordinate vanishes. -/
def zeroSharpSubspace (X Y : Type*) [Zero X] : Set (ValleySpace X Y) :=
  {z : ValleySpace X Y | valleyX z = 0}

theorem zeroSharpSubspace_def (X Y : Type*) [Zero X] :
    zeroSharpSubspace X Y = {z : ValleySpace X Y | valleyX z = 0} := by rfl

@[simp]
theorem mem_zeroSharpSubspace_iff {X Y : Type*} [Zero X] (z : ValleySpace X Y) :
    z ∈ zeroSharpSubspace X Y ↔ valleyX z = 0 := by rfl

theorem valleyPoint_mem_zeroSharpSubspace_iff {X Y : Type*} [Zero X] (x : X) (y : Y) :
    valleyPoint x y ∈ zeroSharpSubspace X Y ↔ x = 0 := by
  simp [mem_zeroSharpSubspace_iff]

section SharpHessianOnlyX

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Continuous linear operator $\nabla_x^2 g(z) : X \to_L X$ representing the Hessian of $g$ in the
sharp directions orthogonal to the valley. -/
noncomputable def sharpHessianOp [CompleteSpace X] (g : ValleySpace X Y → ℝ)
    (z : ValleySpace X Y) : X →L[ℝ] X :=
  fderiv ℝ (fun x' ↦ gradX g x' (valleyY z)) (valleyX z)

theorem sharpHessianOp_def [CompleteSpace X] (g : ValleySpace X Y → ℝ) (z : ValleySpace X Y) :
    sharpHessianOp g z = fderiv ℝ (fun x' ↦ gradX g x' (valleyY z)) (valleyX z) := by rfl

/-- Symmetric Frobenius operator $S(z) = \nabla_x^2 g(z) \in \mathrm{Sym}\,X$ obtained as the
self-adjoint part of `sharpHessianOp` (which coincides with `sharpHessianOp` whenever $g$ is
$C^2$). -/
noncomputable def sharpHessian [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ)
    (z : ValleySpace X Y) : SymmetricFrobenius X :=
  SymmetricFrobenius.symmPartCLM (sharpHessianOp g z)

theorem sharpHessian_def [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ) (z : ValleySpace X Y) :
    sharpHessian g z = SymmetricFrobenius.symmPartCLM (sharpHessianOp g z) := by rfl

/-- Differential $D_x S(x, y) : X \to_L \mathrm{Sym}\,X$ of $S$ in the sharp variable $x$. -/
noncomputable def sharpHessianDerivX [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ)
    (x : X) (y : Y) : X →L[ℝ] SymmetricFrobenius X :=
  fderiv ℝ (fun x' ↦ sharpHessian g (valleyPoint x' y)) x

theorem sharpHessianDerivX_def [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ) (x : X) (y : Y) :
    sharpHessianDerivX g x y = fderiv ℝ (fun x' ↦ sharpHessian g (valleyPoint x' y)) x := by rfl

/-- Scalar sharp-direction curvature $\mathrm{Tr}(S(z)) \in \mathbb{R}$, which equals the unique
eigenvalue $\partial_x^2 g(z)$ when $\dim_{\mathbb{R}} X = 1$. -/
noncomputable def sharpScalar [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ)
    (z : ValleySpace X Y) : ℝ :=
  SymmetricFrobenius.traceCLM (sharpHessian g z)

theorem sharpScalar_def [FiniteDimensional ℝ X] (g : ValleySpace X Y → ℝ) (z : ValleySpace X Y) :
    sharpScalar g z = SymmetricFrobenius.traceCLM (sharpHessian g z) := by rfl

/-- The stable valley $V_{\mathrm{S}} = \{z \in V : \eta S(z) \preccurlyeq 2\,\mathrm{Id}_X\}$
where the sharpness in $X$ is at most $2 / \eta$. -/
def stableValley [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ) : Set (ValleySpace X Y) :=
  {z ∈ minimizerValley g | η • sharpHessianOp g z ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X}

theorem stableValley_def [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ) :
    stableValley g η =
      {z ∈ minimizerValley g | η • sharpHessianOp g z ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X} := by
  rfl

@[simp]
theorem mem_stableValley_iff [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ)
    (z : ValleySpace X Y) :
    z ∈ stableValley g η ↔
      z ∈ minimizerValley g ∧ η • sharpHessianOp g z ≤ (2 : ℝ) • ContinuousLinearMap.id ℝ X := by
  rfl

/-- The critical subspace $C(y_0) = \ker(2\,\mathrm{Id}_X - \eta S(0, y_0)) \subseteq X$ of
directions at the edge-of-stability threshold $2 / \eta$. -/
noncomputable def criticalSubspace [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ)
    (y₀ : Y) : Submodule ℝ X :=
  LinearMap.ker
    ((2 : ℝ) • ContinuousLinearMap.id ℝ X - η • sharpHessianOp g (valleyPoint 0 y₀)).toLinearMap

theorem criticalSubspace_def [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    criticalSubspace g η y₀ =
      LinearMap.ker ((2 : ℝ) • ContinuousLinearMap.id ℝ X -
        η • sharpHessianOp g (valleyPoint 0 y₀)).toLinearMap := by rfl

@[simp]
theorem mem_criticalSubspace_iff [CompleteSpace X] (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y)
    (x : X) :
    x ∈ criticalSubspace g η y₀ ↔
      η • sharpHessianOp g (valleyPoint 0 y₀) x = (2 : ℝ) • x := by
  rw [criticalSubspace_def, LinearMap.mem_ker, ContinuousLinearMap.toLinearMap_sub,
    LinearMap.sub_apply, sub_eq_zero]
  simp [eq_comm]

end SharpHessianOnlyX

section SharpHessianXY

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y]

/-- Differential $D_y S(x, y) : Y \to_L \mathrm{Sym}\,X$ of $S$ in the valley variable $y$. -/
noncomputable def sharpHessianDerivY [NormedSpace ℝ Y] (g : ValleySpace X Y → ℝ)
    (x : X) (y : Y) : Y →L[ℝ] SymmetricFrobenius X :=
  fderiv ℝ (fun y' ↦ sharpHessian g (valleyPoint x y')) y

theorem sharpHessianDerivY_def [NormedSpace ℝ Y] (g : ValleySpace X Y → ℝ) (x : X) (y : Y) :
    sharpHessianDerivY g x y = fderiv ℝ (fun y' ↦ sharpHessian g (valleyPoint x y')) y := by rfl

/-- Compressed Hessian differential $\Psi : Y \to_L \mathrm{Sym}\,C$ defined by
$\Psi[\delta y] = P_C D_y S(0, y_0)[\delta y] \iota_C$. -/
noncomputable def criticalCompression [InnerProductSpace ℝ Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    Y →L[ℝ] SymmetricFrobenius (criticalSubspace g η y₀) :=
  (SymmetricFrobenius.conjCLM (criticalSubspace g η y₀).subtypeL).comp
    (sharpHessianDerivY g 0 y₀)

theorem criticalCompression_def [InnerProductSpace ℝ Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y) :
    criticalCompression g η y₀ =
      (SymmetricFrobenius.conjCLM (criticalSubspace g η y₀).subtypeL).comp
        (sharpHessianDerivY g 0 y₀) := by rfl

@[simp]
theorem toCLM_criticalCompression_apply [InnerProductSpace ℝ Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ δy : Y) :
    (criticalCompression g η y₀ δy).toCLM =
      (criticalSubspace g η y₀).orthogonalProjectionOnto ∘L
        (sharpHessianDerivY g 0 y₀ δy).toCLM ∘L (criticalSubspace g η y₀).subtypeL := by
  have hadj := Submodule.adjoint_orthogonalProjection_eq_subtypeL (criticalSubspace g η y₀)
  have hadj' : (criticalSubspace g η y₀).subtypeL.adjoint =
      (criticalSubspace g η y₀).orthogonalProjectionOnto := by
    rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
  simp [criticalCompression_def, hadj']

/-- Adjoint identity $\Psi^*[M] = (D_y S(0, y_0))^*[\iota_C M P_C]$ for $M \in \mathrm{Sym}\,C$. -/
theorem adjoint_criticalCompression_apply [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (g : ValleySpace X Y → ℝ) (η : ℝ) (y₀ : Y)
    (M : SymmetricFrobenius (criticalSubspace g η y₀)) :
    (criticalCompression g η y₀).adjoint M =
      (sharpHessianDerivY g 0 y₀).adjoint
        (SymmetricFrobenius.conjCLM (criticalSubspace g η y₀).orthogonalProjectionOnto M) := by
  have hadj := Submodule.adjoint_orthogonalProjection_eq_subtypeL (criticalSubspace g η y₀)
  have hadj' : (criticalSubspace g η y₀).subtypeL.adjoint =
      (criticalSubspace g η y₀).orthogonalProjectionOnto := by
    rw [← hadj, ContinuousLinearMap.adjoint_adjoint]
  rw [criticalCompression_def, ContinuousLinearMap.adjoint_comp,
    SymmetricFrobenius.adjoint_conjCLM, hadj']
  rfl

end SharpHessianXY

/-! ### Continuous-Timescale Partial Derivatives and Method-of-Multiple-Scales Expansions -/

/-- Partial derivative $\partial_{t_2} \varphi(t_2, t_3)$ along the intermediate timescale $t_2$. -/
noncomputable def partialT2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → ℝ → E) (t₂ t₃ : ℝ) : E :=
  deriv (fun s ↦ φ s t₃) t₂

/-- Partial derivative $\partial_{t_3} \varphi(t_2, t_3)$ along the slow timescale $t_3$. -/
noncomputable def partialT3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → ℝ → E) (t₂ t₃ : ℝ) : E :=
  deriv (fun s ↦ φ t₂ s) t₃

theorem partialT2_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → ℝ → E) (t₂ t₃ : ℝ) : partialT2 φ t₂ t₃ = deriv (fun s ↦ φ s t₃) t₂ := by rfl

theorem partialT3_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → ℝ → E) (t₂ t₃ : ℝ) : partialT3 φ t₂ t₃ = deriv (fun s ↦ φ t₂ s) t₃ := by rfl

/-- Second-order multiscale approximation
$Z_\varepsilon(t_1, t_2, t_3) = z_0(t_1, t_2, t_3) + \varepsilon^{1/2} z_1(t_1, t_2, t_3) +
\varepsilon z_2(t_1, t_2, t_3)$. -/
noncomputable def multiscaleApprox2 {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) (ε : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) : Z :=
  z₀ t₁ t₂ t₃ + Real.sqrt ε • z₁ t₁ t₂ t₃ + ε • z₂ t₁ t₂ t₃

theorem multiscaleApprox2_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) :
    multiscaleApprox2 z₀ z₁ z₂ =
      fun ε t₁ t₂ t₃ ↦ z₀ t₁ t₂ t₃ + Real.sqrt ε • z₁ t₁ t₂ t₃ + ε • z₂ t₁ t₂ t₃ := by rfl

@[simp]
theorem multiscaleApprox2_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) (ε : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃ =
      z₀ t₁ t₂ t₃ + Real.sqrt ε • z₁ t₁ t₂ t₃ + ε • z₂ t₁ t₂ t₃ := by rfl

/-- Third-order multiscale approximation
$Z_\varepsilon(t_1, t_2, t_3) = z_0 + \varepsilon^{1/2} z_1 + \varepsilon z_2 +
\varepsilon^{3/2} z_3$. -/
noncomputable def multiscaleApprox3 {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z) (ε : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) : Z :=
  multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃ + (ε * Real.sqrt ε) • z₃ t₁ t₂ t₃

theorem multiscaleApprox3_def {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z) :
    multiscaleApprox3 z₀ z₁ z₂ z₃ =
      fun ε t₁ t₂ t₃ ↦ multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃ + (ε * Real.sqrt ε) • z₃ t₁ t₂ t₃ := by
  rfl

@[simp]
theorem multiscaleApprox3_apply {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z) (ε : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃ =
      multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃ + (ε * Real.sqrt ε) • z₃ t₁ t₂ t₃ := by rfl

/-- Non-secular second-order method-of-multiple-scales expansion $(z_0, z_1, z_2)$ for gradient
descent on $f_\varepsilon = g + \varepsilon h$ with learning rate $\eta$: smooth profiles in
$(t_2, t_3)$ satisfying the multiscale gradient descent step up to $o(\varepsilon)$ as
$\varepsilon \to 0^+$ with bounded (non-secular) higher-order fluctuations in $t_1$ and $t_2$. -/
structure IsMultiscaleExpansion2 {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (g h : Z → ℝ) (η : ℝ) (z₀ z₁ z₂ : ℕ → ℝ → ℝ → Z) : Prop where
  /-- Twice continuous differentiability of $z_0(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  contDiff_z₀ : ∀ t₁ : ℕ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ z₀ t₁ p.1 p.2)
  /-- Continuous differentiability of $z_1(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  contDiff_z₁ : ∀ t₁ : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ z₁ t₁ p.1 p.2)
  /-- Continuity of $z_2(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  continuous_z₂ : ∀ t₁ : ℕ, Continuous (fun p : ℝ × ℝ ↦ z₂ t₁ p.1 p.2)
  /-- Asymptotic satisfaction of the gradient descent step up to $o(\varepsilon)$ as
  $\varepsilon \to 0^+$. -/
  residual_isLittleO : ∀ (t₁ : ℕ) (t₂ t₃ : ℝ),
    (fun ε : ℝ ↦
      (multiscaleApprox2 z₀ z₁ z₂ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) -
        multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃) -
      (-η • gradient (perturbedLoss g h ε) (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε)
  /-- Fast-timescale non-secularity (boundedness in $t_1$) of $z_1$. -/
  isBounded_t₁_z₁ : ∀ t₂ t₃ : ℝ, Bornology.IsBounded (Set.range fun t₁ : ℕ ↦ z₁ t₁ t₂ t₃)
  /-- Fast-timescale non-secularity (boundedness in $t_1$) of $z_2$. -/
  isBounded_t₁_z₂ : ∀ t₂ t₃ : ℝ, Bornology.IsBounded (Set.range fun t₁ : ℕ ↦ z₂ t₁ t₂ t₃)
  /-- Intermediate-timescale non-secularity (boundedness in $t_2$) of $z_1$. -/
  isBounded_t₂_z₁ : ∀ (t₁ : ℕ) (t₃ : ℝ),
    Bornology.IsBounded (Set.range fun t₂ : ℝ ↦ z₁ t₁ t₂ t₃)

/-- Non-secular third-order method-of-multiple-scales expansion $(z_0, z_1, z_2, z_3)$ for
gradient descent on $f_\varepsilon = g + \varepsilon h$ with learning rate $\eta$ up to
$o(\varepsilon^{3/2})$ as $\varepsilon \to 0^+$. -/
structure IsMultiscaleExpansion3 {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (g h : Z → ℝ) (η : ℝ) (z₀ z₁ z₂ z₃ : ℕ → ℝ → ℝ → Z) : Prop where
  /-- Three-times continuous differentiability of $z_0(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  contDiff_z₀ : ∀ t₁ : ℕ, ContDiff ℝ 3 (fun p : ℝ × ℝ ↦ z₀ t₁ p.1 p.2)
  /-- Twice continuous differentiability of $z_1(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  contDiff_z₁ : ∀ t₁ : ℕ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ z₁ t₁ p.1 p.2)
  /-- Continuous differentiability of $z_2(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  contDiff_z₂ : ∀ t₁ : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ z₂ t₁ p.1 p.2)
  /-- Continuity of $z_3(t_1, \cdot, \cdot)$ on $\mathbb{R}^2$. -/
  continuous_z₃ : ∀ t₁ : ℕ, Continuous (fun p : ℝ × ℝ ↦ z₃ t₁ p.1 p.2)
  /-- Asymptotic satisfaction of the gradient descent step up to $o(\varepsilon^{3/2})$ as
  $\varepsilon \to 0^+$. -/
  residual_isLittleO : ∀ (t₁ : ℕ) (t₂ t₃ : ℝ),
    (fun ε : ℝ ↦
      (multiscaleApprox3 z₀ z₁ z₂ z₃ ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) -
        multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃) -
      (-η • gradient (perturbedLoss g h ε) (multiscaleApprox3 z₀ z₁ z₂ z₃ ε t₁ t₂ t₃)))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε * Real.sqrt ε)
  /-- Fast-timescale non-secularity (boundedness in $t_1$) of $z_1$. -/
  isBounded_t₁_z₁ : ∀ t₂ t₃ : ℝ, Bornology.IsBounded (Set.range fun t₁ : ℕ ↦ z₁ t₁ t₂ t₃)
  /-- Fast-timescale non-secularity (boundedness in $t_1$) of $z_2$. -/
  isBounded_t₁_z₂ : ∀ t₂ t₃ : ℝ, Bornology.IsBounded (Set.range fun t₁ : ℕ ↦ z₂ t₁ t₂ t₃)
  /-- Fast-timescale non-secularity (boundedness in $t_1$) of $z_3$. -/
  isBounded_t₁_z₃ : ∀ t₂ t₃ : ℝ, Bornology.IsBounded (Set.range fun t₁ : ℕ ↦ z₃ t₁ t₂ t₃)
  /-- Intermediate-timescale non-secularity (boundedness in $t_2$) of $z_1$. -/
  isBounded_t₂_z₁ : ∀ (t₁ : ℕ) (t₃ : ℝ),
    Bornology.IsBounded (Set.range fun t₂ : ℝ ↦ z₁ t₁ t₂ t₃)
  /-- Intermediate-timescale non-secularity (boundedness in $t_2$) of $z_2$. -/
  isBounded_t₂_z₂ : ∀ (t₁ : ℕ) (t₃ : ℝ),
    Bornology.IsBounded (Set.range fun t₂ : ℝ ↦ z₂ t₁ t₂ t₃)

end Papers.arxiv_2609_01034
