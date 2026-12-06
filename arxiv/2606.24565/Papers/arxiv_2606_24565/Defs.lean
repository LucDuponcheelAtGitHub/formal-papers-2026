module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Paicu, Dorian Popa, Mircea Dan
   Rus, "An integral formula for the inhomogeneous Jordan--von Neumann equation",
   arXiv:2606.24565, https://arxiv.org/abs/2606.24565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for the Inhomogeneous Jordan--von Neumann Equation (`arXiv:2606.24565`)

Core operators, cocycle identities, partial derivative shorthands along the second coordinate, and
the closed-form integral representation for the inhomogeneous Jordan--von Neumann quadratic
functional equation $f(x + y) + f(x - y) - 2 f(x) - 2 f(y) = g(x, y)$.

## Main declarations

* `Papers.«arxiv-2606.24565».jvnOperator`: the linear Jordan--von Neumann defect operator
  $\mathsf{Q}[f](x, y) = f(x + y) + f(x - y) - 2 f(x) - 2 f(y)$.
* `Papers.«arxiv-2606.24565».IsJvNSolution`: predicate asserting that
  $f : \mathbb{R} \to \mathbb{R}$ solves the homogeneous Jordan--von Neumann equation,
  equivalent to membership in $\ker \mathsf{Q}$.
* `Papers.«arxiv-2606.24565».cauchyOperator`, `Papers.«arxiv-2606.24565».SatisfiesLinearCocycle`,
  `Papers.«arxiv-2606.24565».SatisfiesJvNCocycle`,
  `Papers.«arxiv-2606.24565».SatisfiesIteratedCocycle`: the linear Cauchy defect $\mathsf{L}$, the
  two-cocycle and quadratic three-variable cocycle identities, and the unified iterated cocycle
  identity $T[T[f](\cdot, z)](x, y) = T[T[f](x, \cdot)](y, z)$.
* `Papers.«arxiv-2606.24565».partialTwo`, `Papers.«arxiv-2606.24565».secondPartialTwo`: first and
  second partial derivatives $\partial_2 g(x, y)$ and $\partial_2^2 g(x, y)$ in the second argument.
* `Papers.«arxiv-2606.24565».jvnIntegralSolution`, `Papers.«arxiv-2606.24565».jvnIteratedSolution`:
  the single-integral representation and equivalent iterated double-integral representation of the
  canonical $C^2$ solution to $\mathsf{Q}[f] = g$.
* `Papers.«arxiv-2606.24565».jvnSymmetricSum`: the symmetric three-variable combination $S(x, y, z)$
  appearing in the proof of necessity of the cocycle identity.

## Source correspondence

* `eq:JvN` (`integral-formula-quadratic-arxiv.tex:82`): `IsJvNSolution`.
* `eq:inhom` (`integral-formula-quadratic-arxiv.tex:102`): `jvnOperator`.
* `eq:Lcocycle` (`integral-formula-quadratic-arxiv.tex:122`): `cauchyOperator`,
  `SatisfiesLinearCocycle`.
* `eq:cocycle` (`integral-formula-quadratic-arxiv.tex:141`): `SatisfiesJvNCocycle`.
* `eq:integral` (`integral-formula-quadratic-arxiv.tex:168`): `jvnIntegralSolution`.
* `eq:Sdef` (`integral-formula-quadratic-arxiv.tex:202`): `jvnSymmetricSum`.
* `eq:iterated-cocycle` (`integral-formula-quadratic-arxiv.tex:234`): `SatisfiesIteratedCocycle`.
* `eq:iterated` (`integral-formula-quadratic-arxiv.tex:338`): `jvnIteratedSolution`.
-/

@[expose] public section

namespace Papers.arxiv_2606_24565

open MeasureTheory intervalIntegral

/-- The linear Jordan--von Neumann defect operator $\mathsf{Q} : (\mathbb{R} \to \mathbb{R}) \to
(\mathbb{R}^2 \to \mathbb{R})$ given by
$\mathsf{Q}[f](x, y) = f(x + y) + f(x - y) - 2 f(x) - 2 f(y)$. -/
def jvnOperator : (ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun f p := f (p.1 + p.2) + f (p.1 - p.2) - 2 * f p.1 - 2 * f p.2
  map_add' f₁ f₂ := by
    ext ⟨x, y⟩
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext ⟨x, y⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem jvnOperator_apply (f : ℝ → ℝ) (x y : ℝ) :
    jvnOperator f (x, y) = f (x + y) + f (x - y) - 2 * f x - 2 * f y :=
  rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the homogeneous Jordan--von Neumann
functional equation if $f(x + y) + f(x - y) = 2 f(x) + 2 f(y)$ for all $x, y \in \mathbb{R}$. -/
def IsJvNSolution (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + y) + f (x - y) = 2 * f x + 2 * f y

@[simp]
theorem isJvNSolution_iff_mem_ker (f : ℝ → ℝ) :
    IsJvNSolution f ↔ f ∈ LinearMap.ker jvnOperator := by
  simp only [IsJvNSolution, LinearMap.mem_ker, funext_iff, Prod.forall, jvnOperator_apply,
    Pi.zero_apply]
  constructor
  · intro h x y
    linarith [h x y]
  · intro h x y
    linarith [h x y]

/-- The linear Cauchy defect operator $\mathsf{L} : (\mathbb{R} \to \mathbb{R}) \to
(\mathbb{R}^2 \to \mathbb{R})$ given by $\mathsf{L}[f](x, y) = f(x + y) - f(x) - f(y)$. -/
def cauchyOperator : (ℝ → ℝ) →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun f p := f (p.1 + p.2) - f p.1 - f p.2
  map_add' f₁ f₂ := by
    ext ⟨x, y⟩
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    ext ⟨x, y⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem cauchyOperator_apply (f : ℝ → ℝ) (x y : ℝ) :
    cauchyOperator f (x, y) = f (x + y) - f x - f y :=
  rfl

/-- The standard two-cocycle identity $g(x, y) + g(x + y, z) = g(x, y + z) + g(y, z)$ for all
$x, y, z \in \mathbb{R}$ associated with the linear Cauchy operator $\mathsf{L}$. -/
def SatisfiesLinearCocycle (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, g (x, y) + g (x + y, z) = g (x, y + z) + g (y, z)

theorem satisfiesLinearCocycle_iff (g : ℝ × ℝ → ℝ) :
    SatisfiesLinearCocycle g ↔
      ∀ x y z : ℝ, g (x, y) + g (x + y, z) = g (x, y + z) + g (y, z) :=
  Iff.rfl

/-- The three-variable cocycle identity
$g(x + y, z) + g(x - y, z) + 2 g(x, y) = g(x, y + z) + g(x, y - z) + 2 g(y, z)$ for all
$x, y, z \in \mathbb{R}$ associated with the Jordan--von Neumann operator $\mathsf{Q}$. -/
def SatisfiesJvNCocycle (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ,
    g (x + y, z) + g (x - y, z) + 2 * g (x, y) = g (x, y + z) + g (x, y - z) + 2 * g (y, z)

theorem satisfiesJvNCocycle_iff (g : ℝ × ℝ → ℝ) :
    SatisfiesJvNCocycle g ↔ ∀ x y z : ℝ,
      g (x + y, z) + g (x - y, z) + 2 * g (x, y) = g (x, y + z) + g (x, y - z) + 2 * g (y, z) :=
  Iff.rfl

/-- The iterated cocycle identity $T[T[f](\cdot, z)](x, y) = T[T[f](x, \cdot)](y, z)$ for all
$x, y, z \in \mathbb{R}$, asserting axis-symmetry of the iterated defect of $T[f]$ for an operator
$T : (\mathbb{R} \to \mathbb{R}) \to (\mathbb{R}^2 \to \mathbb{R})$. -/
def SatisfiesIteratedCocycle (T : (ℝ → ℝ) → (ℝ × ℝ → ℝ)) (f : ℝ → ℝ) : Prop :=
  ∀ x y z : ℝ, T (fun t ↦ T f (t, z)) (x, y) = T (fun t ↦ T f (x, t)) (y, z)

theorem satisfiesIteratedCocycle_iff (T : (ℝ → ℝ) → (ℝ × ℝ → ℝ)) (f : ℝ → ℝ) :
    SatisfiesIteratedCocycle T f ↔
      ∀ x y z : ℝ, T (fun t ↦ T f (t, z)) (x, y) = T (fun t ↦ T f (x, t)) (y, z) :=
  Iff.rfl

/-- The first partial derivative $(\partial_2 g)(x, y)$ of $g : \mathbb{R}^2 \to \mathbb{R}$ with
respect to its second coordinate. -/
noncomputable def partialTwo (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ g (x, t)) y

theorem partialTwo_def (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    partialTwo g x y = deriv (fun t ↦ g (x, t)) y :=
  rfl

/-- The second partial derivative $(\partial_2^2 g)(x, y)$ of $g : \mathbb{R}^2 \to \mathbb{R}$
with respect to its second coordinate. -/
noncomputable def secondPartialTwo (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  iteratedDeriv 2 (fun t ↦ g (x, t)) y

theorem secondPartialTwo_def (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    secondPartialTwo g x y = iteratedDeriv 2 (fun t ↦ g (x, t)) y :=
  rfl

/-- The closed-form integral formula
$f(x) = -\tfrac{1}{2} g(0, 0) - \tfrac{1}{2} (\partial_2 g)(0, 0) x
  + \tfrac{1}{2} \int_0^x (x - t) (\partial_2^2 g)(t, 0) \, \mathrm{d}t$
solving $\mathsf{Q}[f] = g$ for $g \in C^2(\mathbb{R}^2)$ satisfying the cocycle identity. -/
noncomputable def jvnIntegralSolution (g : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * x +
    (1 / 2) * ∫ t in (0 : ℝ)..x, (x - t) * secondPartialTwo g t 0

theorem jvnIntegralSolution_def (g : ℝ × ℝ → ℝ) (x : ℝ) :
    jvnIntegralSolution g x =
      -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * x +
        (1 / 2) * ∫ t in (0 : ℝ)..x, (x - t) * secondPartialTwo g t 0 :=
  rfl

/-- The equivalent iterated double-integral form
$f(x) = -\tfrac{1}{2} g(0, 0) - \tfrac{1}{2} (\partial_2 g)(0, 0) x
  + \tfrac{1}{2} \int_0^x \int_0^v (\partial_2^2 g)(t, 0) \, \mathrm{d}t \, \mathrm{d}v$
of the integral solution formula. -/
noncomputable def jvnIteratedSolution (g : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * x +
    (1 / 2) * ∫ v in (0 : ℝ)..x, ∫ t in (0 : ℝ)..v, secondPartialTwo g t 0

theorem jvnIteratedSolution_def (g : ℝ × ℝ → ℝ) (x : ℝ) :
    jvnIteratedSolution g x =
      -(1 / 2) * g (0, 0) - (1 / 2) * partialTwo g 0 0 * x +
        (1 / 2) * ∫ v in (0 : ℝ)..x, ∫ t in (0 : ℝ)..v, secondPartialTwo g t 0 :=
  rfl

/-- The symmetric three-variable combination
$S(x, y, z) := f(x + y + z) + f(x + y - z) + f(x - y + z) + f(x - y - z)
  - 4 f(x) - 4 f(y) - 4 f(z)$
to which both sides of the cocycle identity reduce when $g = \mathsf{Q}[f]$. -/
def jvnSymmetricSum (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  f (x + y + z) + f (x + y - z) + f (x - y + z) + f (x - y - z) -
    4 * f x - 4 * f y - 4 * f z

theorem jvnSymmetricSum_def (f : ℝ → ℝ) (x y z : ℝ) :
    jvnSymmetricSum f x y z =
      f (x + y + z) + f (x + y - z) + f (x - y + z) + f (x - y - z) -
        4 * f x - 4 * f y - 4 * f z :=
  rfl

end Papers.arxiv_2606_24565
