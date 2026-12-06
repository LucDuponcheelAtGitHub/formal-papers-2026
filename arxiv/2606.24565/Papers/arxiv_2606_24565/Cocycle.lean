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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2606_24565.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Cocycle Identity and Its Consequences (`arXiv:2606.24565`, Section 2)

Necessity of the three-variable cocycle identity for $g = \mathsf{Q}[f]$ via the symmetric
expression $S(x, y, z)$, the unified iterated cocycle interpretation for $\mathsf{L}$ and
$\mathsf{Q}$, and the axial and second-order consequences of the cocycle identity for $C^0$,
$C^1$, and $C^2$ data $g : \mathbb{R}^2 \to \mathbb{R}$.

## Main declarations

* `Papers.«arxiv-2606.24565».jvnOperator_cocycle_lhs_eq_symmetricSum`,
  `Papers.«arxiv-2606.24565».jvnOperator_cocycle_rhs_eq_symmetricSum`,
  `Papers.«arxiv-2606.24565».satisfiesJvNCocycle_jvnOperator`,
  `Papers.«arxiv-2606.24565».satisfiesJvNCocycle_of_eq_jvnOperator`: necessity of the cocycle
  identity (`Theorem 1.1(i)`).
* `Papers.«arxiv-2606.24565».satisfiesIteratedCocycle_cauchyOperator_iff`,
  `Papers.«arxiv-2606.24565».satisfiesIteratedCocycle_jvnOperator_iff`,
  `Papers.«arxiv-2606.24565».satisfiesIteratedCocycle_jvnOperator`: operatorial reading of the
  cocycle identities for $\mathsf{L}$ and $\mathsf{Q}$.
* `Papers.«arxiv-2606.24565».SatisfiesJvNCocycle.eval_zero_right`: $g(x, 0) = g(0, 0)$.
* `Papers.«arxiv-2606.24565».SatisfiesJvNCocycle.partialTwo_axial_eq`,
  `Papers.«arxiv-2606.24565».SatisfiesJvNCocycle.partialTwo_zero_right`:
  $(\partial_2 g)(x, 0) = (\partial_2 g)(0, 0)$ for $g \in C^1(\mathbb{R}^2)$.
* `Papers.«arxiv-2606.24565».SatisfiesJvNCocycle.secondPartialTwo_eq`:
  $h(x + y) + h(x - y) - 2 h(y) = 2 (\partial_2^2 g)(x, y)$ where
  $h(t) = (\partial_2^2 g)(t, 0)$ for $g \in C^2(\mathbb{R}^2)$.

## Source correspondence

* `thm:main` `(i)` (`integral-formula-quadratic-arxiv.tex:161`):
  `satisfiesJvNCocycle_of_eq_jvnOperator`.
* `eq:Sdef` (`integral-formula-quadratic-arxiv.tex:202`):
  `jvnOperator_cocycle_lhs_eq_symmetricSum`, `jvnOperator_cocycle_rhs_eq_symmetricSum`.
* `subsec:origin`, `eq:iterated-cocycle` (`integral-formula-quadratic-arxiv.tex:234`):
  `satisfiesIteratedCocycle_cauchyOperator_iff`, `satisfiesIteratedCocycle_jvnOperator_iff`,
  `satisfiesIteratedCocycle_jvnOperator`.
* `lem:consequences` `(i)` (`integral-formula-quadratic-arxiv.tex:251`):
  `SatisfiesJvNCocycle.eval_zero_right`.
* `lem:consequences` `(ii)`, `eq:axial-first` (`integral-formula-quadratic-arxiv.tex:253`,
  `276`): `SatisfiesJvNCocycle.partialTwo_axial_eq`,
  `SatisfiesJvNCocycle.partialTwo_zero_right`.
* `lem:consequences` `(iii)`, `eq:secondorder` (`integral-formula-quadratic-arxiv.tex:256`,
  `259`): `SatisfiesJvNCocycle.secondPartialTwo_eq`.
-/

public section

namespace Papers.arxiv_2606_24565

/-! ### Necessity of the cocycle identity -/

/-- The left-hand side of the cocycle identity for $g = \mathsf{Q}[f]$ expands to the symmetric
combination $S(x, y, z)$. -/
theorem jvnOperator_cocycle_lhs_eq_symmetricSum (f : ℝ → ℝ) (x y z : ℝ) :
    jvnOperator f (x + y, z) + jvnOperator f (x - y, z) + 2 * jvnOperator f (x, y) =
      jvnSymmetricSum f x y z := by
  simp only [jvnOperator_apply, jvnSymmetricSum_def]
  ring

/-- The right-hand side of the cocycle identity for $g = \mathsf{Q}[f]$ expands to the symmetric
combination $S(x, y, z)$. -/
theorem jvnOperator_cocycle_rhs_eq_symmetricSum (f : ℝ → ℝ) (x y z : ℝ) :
    jvnOperator f (x, y + z) + jvnOperator f (x, y - z) + 2 * jvnOperator f (y, z) =
      jvnSymmetricSum f x y z := by
  simp only [jvnOperator_apply, jvnSymmetricSum_def]
  have h1 : x + (y + z) = x + y + z := by ring
  have h2 : x - (y + z) = x - y - z := by ring
  have h3 : x + (y - z) = x + y - z := by ring
  have h4 : x - (y - z) = x - y + z := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Every image $\mathsf{Q}[f]$ of the Jordan--von Neumann operator satisfies the three-variable
cocycle identity. -/
theorem satisfiesJvNCocycle_jvnOperator (f : ℝ → ℝ) :
    SatisfiesJvNCocycle (jvnOperator f) := by
  intro x y z
  rw [jvnOperator_cocycle_lhs_eq_symmetricSum, jvnOperator_cocycle_rhs_eq_symmetricSum]

/-- Necessity of the cocycle identity: if $g = \mathsf{Q}[f]$ for some $f : \mathbb{R} \to
\mathbb{R}$, then $g$ satisfies the three-variable cocycle identity. -/
theorem satisfiesJvNCocycle_of_eq_jvnOperator {g : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hg : jvnOperator f = g) : SatisfiesJvNCocycle g := by
  subst hg
  exact satisfiesJvNCocycle_jvnOperator f

/-! ### Operatorial reading of the cocycle identity -/

/-- For the linear Cauchy operator $\mathsf{L}$, the iterated cocycle identity
$\mathsf{L}[\mathsf{L}[f](\cdot, z)](x, y) = \mathsf{L}[\mathsf{L}[f](x, \cdot)](y, z)$ is
equivalent to the two-cocycle identity for $\mathsf{L}[f]$. -/
theorem satisfiesIteratedCocycle_cauchyOperator_iff (f : ℝ → ℝ) :
    SatisfiesIteratedCocycle cauchyOperator f ↔ SatisfiesLinearCocycle (cauchyOperator f) := by
  simp only [satisfiesIteratedCocycle_iff, satisfiesLinearCocycle_iff, cauchyOperator_apply]
  constructor
  · intro h x y z
    linarith [h x y z]
  · intro h x y z
    linarith [h x y z]

/-- The linear Cauchy defect $\mathsf{L}[f]$ always satisfies the iterated cocycle identity. -/
theorem satisfiesIteratedCocycle_cauchyOperator (f : ℝ → ℝ) :
    SatisfiesIteratedCocycle cauchyOperator f := by
  rw [satisfiesIteratedCocycle_cauchyOperator_iff]
  intro x y z
  simp only [cauchyOperator_apply]
  have h : x + (y + z) = x + y + z := by ring
  rw [h]
  ring

/-- For the Jordan--von Neumann operator $\mathsf{Q}$, the iterated cocycle identity
$\mathsf{Q}[\mathsf{Q}[f](\cdot, z)](x, y) = \mathsf{Q}[\mathsf{Q}[f](x, \cdot)](y, z)$ is
equivalent to the three-variable cocycle identity for $\mathsf{Q}[f]$. -/
theorem satisfiesIteratedCocycle_jvnOperator_iff (f : ℝ → ℝ) :
    SatisfiesIteratedCocycle jvnOperator f ↔ SatisfiesJvNCocycle (jvnOperator f) := by
  simp only [satisfiesIteratedCocycle_iff, satisfiesJvNCocycle_iff, jvnOperator_apply]
  constructor
  · intro h x y z
    linarith [h x y z]
  · intro h x y z
    linarith [h x y z]

/-- The Jordan--von Neumann defect $\mathsf{Q}[f]$ always satisfies the iterated cocycle
identity. -/
theorem satisfiesIteratedCocycle_jvnOperator (f : ℝ → ℝ) :
    SatisfiesIteratedCocycle jvnOperator f :=
  (satisfiesIteratedCocycle_jvnOperator_iff f).2 (satisfiesJvNCocycle_jvnOperator f)

/-! ### Partial-derivative calculus along the second coordinate -/

/-- Fixing the first coordinate of a $C^n$ function $g : \mathbb{R}^2 \to \mathbb{R}$ yields a
$C^n$ function in the second variable. -/
theorem contDiff_slice_right {n : WithTop ℕ∞} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ n g) (a : ℝ) :
    ContDiff ℝ n (fun t : ℝ ↦ g (a, t)) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

/-- If $g \in C^1(\mathbb{R}^2)$, then $t \mapsto g(a, t)$ is differentiable everywhere. -/
theorem differentiable_slice_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a : ℝ) :
    Differentiable ℝ (fun t : ℝ ↦ g (a, t)) :=
  (contDiff_slice_right hg a).differentiable one_ne_zero

/-- If $g \in C^1(\mathbb{R}^2)$, then $t \mapsto g(a, t)$ has derivative
$(\partial_2 g)(a, b)$ at $b$. -/
theorem hasDerivAt_slice_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (a, t)) (partialTwo g a b) b :=
  (differentiable_slice_right hg a b).hasDerivAt

/-- If $g \in C^1(\mathbb{R}^2)$, then $z \mapsto g(x, y + z)$ has derivative
$(\partial_2 g)(x, y + z)$ at any $z \in \mathbb{R}$. -/
theorem hasDerivAt_slice_right_add {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x y z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ g (x, y + w)) (partialTwo g x (y + z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x, t)) (partialTwo g x (y + z)) (y + z) :=
    hasDerivAt_slice_right hg x (y + z)
  have h2 : HasDerivAt (fun w : ℝ ↦ y + w) 1 z := (hasDerivAt_id z).const_add y
  simpa only [Function.comp_def, mul_one] using h1.comp z h2

/-- If $g \in C^1(\mathbb{R}^2)$, then $z \mapsto g(x, y - z)$ has derivative
$-(\partial_2 g)(x, y - z)$ at any $z \in \mathbb{R}$. -/
theorem hasDerivAt_slice_right_sub {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x y z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ g (x, y - w)) (-partialTwo g x (y - z)) z := by
  have h1 : HasDerivAt (fun t : ℝ ↦ g (x, t)) (partialTwo g x (y - z)) (y - z) :=
    hasDerivAt_slice_right hg x (y - z)
  have h2 : HasDerivAt (fun w : ℝ ↦ y - w) (-1) z := (hasDerivAt_id z).const_sub y
  simpa only [Function.comp_def, mul_neg_one] using h1.comp z h2

/-- For $g \in C^2(\mathbb{R}^2)$, the second partial derivative $(\partial_2^2 g)(a, b)$ equals
the derivative of $t \mapsto (\partial_2 g)(a, t)$ at $b$. -/
theorem deriv_partialTwo_eq_secondPartialTwo (g : ℝ × ℝ → ℝ) (a b : ℝ) :
    deriv (fun t : ℝ ↦ partialTwo g a t) b = secondPartialTwo g a b := by
  rw [secondPartialTwo_def, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rfl

/-- If $g \in C^2(\mathbb{R}^2)$, then $t \mapsto (\partial_2 g)(a, t)$ is $C^1$. -/
theorem contDiff_partialTwo_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a : ℝ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ partialTwo g a t) := by
  have hslice : ContDiff ℝ (2 : ℕ) (fun t : ℝ ↦ g (a, t)) := contDiff_slice_right hg a
  have h1 : ContDiff ℝ (1 : ℕ) (deriv (fun t : ℝ ↦ g (a, t))) := by
    rw [contDiff_nat_iff_iteratedDeriv] at hslice ⊢
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · rw [← iteratedDeriv_succ']
      exact hslice.1 (m + 1) (by omega)
    · rw [← iteratedDeriv_succ']
      exact hslice.2 (m + 1) (by omega)
  exact h1

/-- If $g \in C^2(\mathbb{R}^2)$, then $t \mapsto (\partial_2 g)(a, t)$ has derivative
$(\partial_2^2 g)(a, b)$ at $b$. -/
theorem hasDerivAt_partialTwo_right {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a b : ℝ) :
    HasDerivAt (fun t : ℝ ↦ partialTwo g a t) (secondPartialTwo g a b) b := by
  rw [← deriv_partialTwo_eq_secondPartialTwo]
  exact ((contDiff_partialTwo_right hg a).differentiable one_ne_zero b).hasDerivAt

/-- If $g \in C^2(\mathbb{R}^2)$, then $z \mapsto (\partial_2 g)(x, y + z)$ has derivative
$(\partial_2^2 g)(x, y + z)$ at $z$. -/
theorem hasDerivAt_partialTwo_right_add {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x y z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ partialTwo g x (y + w)) (secondPartialTwo g x (y + z)) z := by
  have h1 := hasDerivAt_partialTwo_right hg x (y + z)
  have h2 : HasDerivAt (fun w : ℝ ↦ y + w) 1 z := (hasDerivAt_id z).const_add y
  simpa only [Function.comp_def, mul_one] using h1.comp z h2

/-- If $g \in C^2(\mathbb{R}^2)$, then $z \mapsto (\partial_2 g)(x, y - z)$ has derivative
$-(\partial_2^2 g)(x, y - z)$ at $z$. -/
theorem hasDerivAt_partialTwo_right_sub {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x y z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ partialTwo g x (y - w)) (-secondPartialTwo g x (y - z)) z := by
  have h1 := hasDerivAt_partialTwo_right hg x (y - z)
  have h2 : HasDerivAt (fun w : ℝ ↦ y - w) (-1) z := (hasDerivAt_id z).const_sub y
  simpa only [Function.comp_def, mul_neg_one] using h1.comp z h2

/-! ### Consequences of the cocycle identity (`Lemma 2.1`) -/

/-- Part (i) of Lemma 2.1: if $g : \mathbb{R}^2 \to \mathbb{R}$ satisfies the cocycle identity,
then $g(x, 0) = g(0, 0)$ for every $x \in \mathbb{R}$. -/
theorem SatisfiesJvNCocycle.eval_zero_right {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g) (x : ℝ) :
    g (x, 0) = g (0, 0) := by
  have h := hg x 0 0
  simp only [add_zero, sub_zero] at h
  linarith

/-- First-order differentiated cocycle identity at any $z \in \mathbb{R}$ when
$g \in C^1(\mathbb{R}^2)$. -/
theorem SatisfiesJvNCocycle.partialTwo_cocycle {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g)
    (hg1 : ContDiff ℝ 1 g) (x y z : ℝ) :
    partialTwo g (x + y) z + partialTwo g (x - y) z =
      partialTwo g x (y + z) - partialTwo g x (y - z) + 2 * partialTwo g y z := by
  have hlhs : HasDerivAt
      (fun w : ℝ ↦ g (x + y, w) + g (x - y, w) + 2 * g (x, y))
      (partialTwo g (x + y) z + partialTwo g (x - y) z) z :=
    ((hasDerivAt_slice_right hg1 (x + y) z).add
      (hasDerivAt_slice_right hg1 (x - y) z)).add_const (2 * g (x, y))
  have hrhs : HasDerivAt
      (fun w : ℝ ↦ g (x, y + w) + g (x, y - w) + 2 * g (y, w))
      (partialTwo g x (y + z) + -partialTwo g x (y - z) + 2 * partialTwo g y z) z :=
    ((hasDerivAt_slice_right_add hg1 x y z).add
      (hasDerivAt_slice_right_sub hg1 x y z)).add
      ((hasDerivAt_slice_right hg1 y z).const_mul 2)
  have heq : (fun w : ℝ ↦ g (x + y, w) + g (x - y, w) + 2 * g (x, y)) =
      (fun w : ℝ ↦ g (x, y + w) + g (x, y - w) + 2 * g (y, w)) :=
    funext fun w ↦ hg x y w
  rw [heq] at hlhs
  linarith [hlhs.unique hrhs]

/-- Axial identity obtained by differentiating the cocycle identity once in $z$ at $z = 0$:
$(\partial_2 g)(x + y, 0) + (\partial_2 g)(x - y, 0) = 2 (\partial_2 g)(y, 0)$. -/
theorem SatisfiesJvNCocycle.partialTwo_axial_eq {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g)
    (hg1 : ContDiff ℝ 1 g) (x y : ℝ) :
    partialTwo g (x + y) 0 + partialTwo g (x - y) 0 = 2 * partialTwo g y 0 := by
  have h := hg.partialTwo_cocycle hg1 x y 0
  simp only [add_zero, sub_zero, sub_self, zero_add] at h
  exact h

/-- Part (ii) of Lemma 2.1: if $g \in C^1(\mathbb{R}^2)$ satisfies the cocycle identity, then
$(\partial_2 g)(x, 0) = (\partial_2 g)(0, 0)$ for every $x \in \mathbb{R}$. -/
theorem SatisfiesJvNCocycle.partialTwo_zero_right {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g)
    (hg1 : ContDiff ℝ 1 g) (x : ℝ) :
    partialTwo g x 0 = partialTwo g 0 0 := by
  have h := hg.partialTwo_axial_eq hg1 x 0
  simp only [add_zero, sub_zero] at h
  linarith

/-- Part (iii) of Lemma 2.1: if $g \in C^2(\mathbb{R}^2)$ satisfies the cocycle identity and
$h(t) = (\partial_2^2 g)(t, 0)$, then $h(x + y) + h(x - y) - 2 h(y) = 2 (\partial_2^2 g)(x, y)$
for all $(x, y) \in \mathbb{R}^2$. -/
theorem SatisfiesJvNCocycle.secondPartialTwo_eq {g : ℝ × ℝ → ℝ} (hg : SatisfiesJvNCocycle g)
    (hg2 : ContDiff ℝ 2 g) (x y : ℝ) :
    secondPartialTwo g (x + y) 0 + secondPartialTwo g (x - y) 0 - 2 * secondPartialTwo g y 0 =
      2 * secondPartialTwo g x y := by
  have hg1 : ContDiff ℝ 1 g := hg2.of_le one_le_two
  have hlhs : HasDerivAt
      (fun w : ℝ ↦ partialTwo g (x + y) w + partialTwo g (x - y) w)
      (secondPartialTwo g (x + y) 0 + secondPartialTwo g (x - y) 0) 0 :=
    (hasDerivAt_partialTwo_right hg2 (x + y) 0).add
      (hasDerivAt_partialTwo_right hg2 (x - y) 0)
  have hrhs : HasDerivAt
      (fun w : ℝ ↦ partialTwo g x (y + w) - partialTwo g x (y - w) + 2 * partialTwo g y w)
      (secondPartialTwo g x (y + 0) - -secondPartialTwo g x (y - 0) +
        2 * secondPartialTwo g y 0) 0 :=
    ((hasDerivAt_partialTwo_right_add hg2 x y 0).sub
      (hasDerivAt_partialTwo_right_sub hg2 x y 0)).add
      ((hasDerivAt_partialTwo_right hg2 y 0).const_mul 2)
  have heq : (fun w : ℝ ↦ partialTwo g (x + y) w + partialTwo g (x - y) w) =
      (fun w : ℝ ↦ partialTwo g x (y + w) - partialTwo g x (y - w) + 2 * partialTwo g y w) :=
    funext fun w ↦ hg.partialTwo_cocycle hg1 x y w
  rw [heq] at hlhs
  have huniq := hlhs.unique hrhs
  simp only [add_zero, sub_zero] at huniq
  linarith

end Papers.arxiv_2606_24565
