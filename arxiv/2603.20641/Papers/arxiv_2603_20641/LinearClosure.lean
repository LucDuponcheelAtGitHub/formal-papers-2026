module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Liu, Dongbin Xiu, "Predictability of
   Observables of Dynamical Systems", arXiv:2603.20641v1, https://arxiv.org/abs/2603.20641.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2603_20641.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear Systems with Linear Observations: Krylov Closure

This module formalizes Section 3.1 of *Predictability of Observables of Dynamical Systems* in
standard Lean axioms.

## Main declarations

- Linear ODE system and matrix-exponential trajectories: `linearVecField`, `linearObsMap`,
  `linearExpTrajectory`, `isTrajectory_linearExpTrajectory`,
  `eq_linearExpTrajectory_of_isTrajectory`, `iteratedDeriv_linear_observable`, and
  `observableTrajectorySpace`.
- Observable Krylov subspaces and stabilization index (Lemma 3.1): `observableKrylov`,
  `observableKrylovMatrix`, `observableKrylov_eq_range_mulVecLin`, `stabilizationIndex`,
  `stabilizationIndex_lt_n`, `finrank_observableKrylov_stabilization`, and
  `stabilizationIndex_unique`.
- Minimal order closure (Theorem 3.2): `evalMatrixPoly`, `minimal_order_closure`, including the
  matrix polynomial relation $B Q(A) = 0$, the $(r + 1)$-th order linear observable ODE, and
  strict minimality of $r + 1 \le n$.
- Cayley--Hamilton comparison (Remark 3.3, `cayley_hamilton_closure`), square invertible
  observation closure (Remark 3.4, `square_invertible_obs_closure`), differentiation invariance of
  the observable trajectory space (Corollary 3.5, `deriv_mem_observableTrajectorySpace`), and a
  non-degenerate $n = 3, m = 2$ benchmark with stabilization index $r = 1 < n - 1$.

## Source correspondence

- Section 3.1 of `arXiv:2603.20641v1`: linear system (Eq. (4)), higher-order observable
  derivative identity (Eq. (5)), observable Krylov subspace (Eq. (6)), Lemma 3.1,
  Theorem 3.2, Remarks 3.3–3.4, and Corollary 3.5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_20641

open scoped Matrix

section LinearSystem

/-- The linear vector field $u \mapsto A u$ on $\mathbb{R}^n$ for
$A \in \mathbb{R}^{n \times n}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearVecField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ u.ofLp)

/-- Unfolding identity for `linearVecField`. -/
theorem linearVecField_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearVecField A u = WithLp.toLp 2 (A *ᵥ u.ofLp) := by rfl

/-- Coordinate evaluation of `linearVecField`. -/
@[simp, grind =]
theorem linearVecField_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    linearVecField A u i = (A *ᵥ u.ofLp) i := by rfl

/-- Underlying tuple evaluation of `linearVecField`. -/
@[simp, grind =]
theorem ofLp_linearVecField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (linearVecField A u).ofLp = A *ᵥ u.ofLp := by rfl

/-- The linear observation map $u \mapsto B u$ from $\mathbb{R}^n$ to $\mathbb{R}^m$ for
$B \in \mathbb{R}^{m \times n}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearObsMap {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (B *ᵥ u.ofLp)

/-- Unfolding identity for `linearObsMap`. -/
theorem linearObsMap_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearObsMap B u = WithLp.toLp 2 (B *ᵥ u.ofLp) := by rfl

/-- Coordinate evaluation of `linearObsMap`. -/
@[simp, grind =]
theorem linearObsMap_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    linearObsMap B u i = (B *ᵥ u.ofLp) i := by rfl

/-- Underlying tuple evaluation of `linearObsMap`. -/
@[simp, grind =]
theorem ofLp_linearObsMap {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    (linearObsMap B u).ofLp = B *ᵥ u.ofLp := by rfl

/-- Composing `linearObsMap B` with `linearVecField A` yields `linearObsMap (B * A)`. -/
theorem linearObsMap_linearVecField {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    linearObsMap B (linearVecField A u) = linearObsMap (B * A) u := by
  ext i
  simp [Matrix.mulVec_mulVec]

private noncomputable def linearObsMapCLM {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := linearObsMap B
      map_add' := fun u v ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

private theorem linearObsMapCLM_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearObsMapCLM B u = linearObsMap B u := rfl

private noncomputable def linearVecFieldCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  linearObsMapCLM A

private theorem linearVecFieldCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    linearVecFieldCLM A u = linearVecField A u := rfl

/-- The matrix-exponential trajectory $t \mapsto \exp(t A) u_0$ in $\mathbb{R}^n$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linearExpTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((NormedSpace.exp (t • A)) *ᵥ u₀.ofLp)

/-- Unfolding identity for `linearExpTrajectory`. -/
theorem linearExpTrajectory_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    linearExpTrajectory A u₀ t = WithLp.toLp 2 ((NormedSpace.exp (t • A)) *ᵥ u₀.ofLp) := by rfl

/-- Coordinate evaluation of `linearExpTrajectory`. -/
@[simp, grind =]
theorem linearExpTrajectory_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    linearExpTrajectory A u₀ t i = ((NormedSpace.exp (t • A)) *ᵥ u₀.ofLp) i := by rfl

/-- Underlying tuple evaluation of `linearExpTrajectory`. -/
@[simp, grind =]
theorem ofLp_linearExpTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (linearExpTrajectory A u₀ t).ofLp = (NormedSpace.exp (t • A)) *ᵥ u₀.ofLp := by rfl

/-- Evaluating `linearExpTrajectory A u₀` at $t = 0$ recovers $u_0$. -/
@[simp, grind =]
theorem linearExpTrajectory_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    linearExpTrajectory A u₀ 0 = u₀ := by
  ext i
  simp [NormedSpace.exp_zero]

open scoped Matrix.Norms.Operator in
private noncomputable def mulVecRightOpCLM {m n : ℕ} (v : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ v)
      map_add' := fun M N ↦ by
        ext i
        simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by
        ext i
        simp [Matrix.smul_mulVec] }

open scoped Matrix.Norms.Operator in
/-- The matrix-exponential trajectory $t \mapsto \exp(t A) u_0$ solves $\dot{u} = A u$. -/
theorem isTrajectory_linearExpTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    IsTrajectory (linearVecField A) (linearExpTrajectory A u₀) := by
  intro t
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  have hcomp := (mulVecRightOpCLM u₀.ofLp).hasFDerivAt.comp_hasDerivAt t hexp
  have heq : (mulVecRightOpCLM u₀.ofLp) (A * NormedSpace.exp (t • A)) =
      linearVecField A (linearExpTrajectory A u₀ t) := by
    ext i
    simp [mulVecRightOpCLM, Matrix.mulVec_mulVec]
  change HasDerivAt (linearExpTrajectory A u₀)
    ((mulVecRightOpCLM u₀.ofLp) (A * NormedSpace.exp (t • A))) t at hcomp
  rwa [heq] at hcomp

open scoped Matrix.Norms.Operator in
/-- Uniqueness of global linear trajectories: every solution to $\dot{u} = A u$ equals
$t \mapsto \exp(t A) u(0)$. -/
theorem eq_linearExpTrajectory_of_isTrajectory {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory (linearVecField A) u) (t : ℝ) :
    u t = linearExpTrajectory A (u 0) t := by
  let w : ℝ → Fin n → ℝ := fun s ↦ (NormedSpace.exp ((-s) • A)) *ᵥ (u s).ofLp
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    rw [hasDerivAt_pi]
    intro i
    have hexp : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A))
        ((-A) * NormedSpace.exp ((-s) • A)) s := by
      have hneg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1 : ℝ) s := (hasDerivAt_id s).neg
      have hc := (hasDerivAt_exp_smul_const' A (-s)).scomp s hneg
      have hmul : (-1 : ℝ) • (A * NormedSpace.exp ((-s) • A)) =
          (-A) * NormedSpace.exp ((-s) • A) := by
        simp [neg_smul]
      change HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A))
        ((-1 : ℝ) • (A * NormedSpace.exp ((-s) • A))) s at hc
      rwa [hmul] at hc
    have hu_ofLp : HasDerivAt (fun τ : ℝ ↦ (u τ).ofLp)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) (linearVecField A (u s))) s :=
      (PiLp.hasFDerivAt_ofLp (𝕜 := ℝ) 2 (u s)).comp_hasDerivAt s (hu s)
    have hsum : HasDerivAt (fun τ : ℝ ↦ ∑ j : Fin n,
        (NormedSpace.exp ((-τ) • A)) i j * (u τ).ofLp j)
        (∑ j : Fin n, (((-A) * NormedSpace.exp ((-s) • A)) i j * (u s).ofLp j +
          (NormedSpace.exp ((-s) • A)) i j * (A *ᵥ (u s).ofLp) j)) s := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hij : HasDerivAt (fun τ : ℝ ↦ (NormedSpace.exp ((-τ) • A)) i j)
          (((-A) * NormedSpace.exp ((-s) • A)) i j) s :=
        (hasDerivAt_pi.mp ((hasDerivAt_pi.mp hexp) i)) j
      have huj : HasDerivAt (fun τ : ℝ ↦ (u τ).ofLp j) ((A *ᵥ (u s).ofLp) j) s :=
        (hasDerivAt_pi.mp hu_ofLp) j
      exact hij.mul huj
    have hcomm_exp : NormedSpace.exp ((-s) • A) * A = A * NormedSpace.exp ((-s) • A) :=
      ((Commute.refl A).smul_left (-s)).exp_left
    have hzero : (∑ j : Fin n, (((-A) * NormedSpace.exp ((-s) • A)) i j * (u s).ofLp j +
        (NormedSpace.exp ((-s) • A)) i j * (A *ᵥ (u s).ofLp) j)) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, ((-A) * NormedSpace.exp ((-s) • A)) i j * (u s).ofLp j) =
          (((-A) * NormedSpace.exp ((-s) • A)) *ᵥ (u s).ofLp) i := rfl
      have h2 : (∑ j : Fin n, (NormedSpace.exp ((-s) • A)) i j * (A *ᵥ (u s).ofLp) j) =
          ((NormedSpace.exp ((-s) • A)) *ᵥ (A *ᵥ (u s).ofLp)) i := rfl
      rw [h1, h2, Matrix.mulVec_mulVec (u s).ofLp (NormedSpace.exp ((-s) • A)) A,
        ← Pi.add_apply, ← Matrix.add_mulVec, Matrix.neg_mul, hcomm_exp, neg_add_cancel,
        Matrix.zero_mulVec, Pi.zero_apply]
    have hfun_w : (fun τ : ℝ ↦ ∑ j : Fin n,
        (NormedSpace.exp ((-τ) • A)) i j * (u τ).ofLp j) = fun τ : ℝ ↦ w τ i := rfl
    rw [hfun_w, hzero] at hsum
    exact hsum
  have hw_diff : Differentiable ℝ w := fun s ↦ (hw_deriv s).differentiableAt
  have hw_zero : ∀ s : ℝ, deriv w s = 0 := fun s ↦ (hw_deriv s).deriv
  have hconst : w t = w 0 := is_const_of_deriv_eq_zero hw_diff hw_zero t 0
  have hw0 : w 0 = (u 0).ofLp := by
    simp [w, NormedSpace.exp_zero]
  rw [hw0] at hconst
  have hcomm : Commute (t • A) ((-t) • A) :=
    (Commute.refl A).smul_left t |>.smul_right (-t)
  have hexp_inv : NormedSpace.exp (t • A) * NormedSpace.exp (-(t • A)) = 1 := by
    rw [← neg_smul, ← Matrix.exp_add_of_commute (t • A) ((-t) • A) hcomm, ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  ext i
  have hmul := congrArg (fun v ↦ ((NormedSpace.exp (t • A)) *ᵥ v) i) hconst
  simpa [w, Matrix.mulVec_mulVec, hexp_inv] using hmul

/-- Every matrix-exponential trajectory $t \mapsto \exp(t A) u_0$ is $C^\infty$. -/
theorem contDiff_linearExpTrajectory {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ (⊤ : ℕ∞) (linearExpTrajectory A u₀) := by
  rw [contDiff_infty]
  intro k
  induction k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (isTrajectory_linearExpTrajectory A u₀).continuous
  | succ k ih =>
    have hcast : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
      norm_cast
    rw [hcast, contDiff_succ_iff_deriv]
    refine ⟨(isTrajectory_linearExpTrajectory A u₀).differentiable,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    have hderiv : deriv (linearExpTrajectory A u₀) =
        ⇑(linearVecFieldCLM A) ∘ linearExpTrajectory A u₀ := by
      ext t i
      exact congrArg (fun v ↦ v i) ((isTrajectory_linearExpTrajectory A u₀).deriv_eq t)
    rw [hderiv]
    exact (linearVecFieldCLM A).contDiff.comp ih

/-- Every trajectory of a linear ODE $\dot{u} = A u$ is $C^\infty$. -/
theorem IsTrajectory.contDiff_linear {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory (linearVecField A) u) :
    ContDiff ℝ (⊤ : ℕ∞) u := by
  have heq : u = linearExpTrajectory A (u 0) :=
    funext (eq_linearExpTrajectory_of_isTrajectory hu)
  rw [heq]
  exact contDiff_linearExpTrajectory A (u 0)

/-- Every linear observation $y(t) = B u(t)$ along a linear trajectory is $C^\infty$. -/
theorem contDiff_linear_observable {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin m) (Fin n) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory (linearVecField A) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ linearObsMap B (u t)) :=
  (linearObsMapCLM B).contDiff.comp hu.contDiff_linear

/-- Higher-order derivative formula (Eq. (5)):
$y^{(k)}(t) = B A^k u(t)$ for all $k \ge 0$ and $t \in \mathbb{R}$. -/
theorem iteratedDeriv_linear_observable {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin m) (Fin n) ℝ) {u : ℝ → EuclideanSpace ℝ (Fin n)}
    (hu : IsTrajectory (linearVecField A) u) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s ↦ linearObsMap B (u s)) t = linearObsMap (B * A ^ k) (u t) := by
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s ↦ linearObsMap B (u s)) =
        fun s ↦ linearObsMapCLM (B * A ^ k) (u s) := by
      ext s i
      exact congrArg (fun v ↦ v i) (ih s)
    rw [hfun]
    have hd : HasDerivAt (fun s ↦ linearObsMapCLM (B * A ^ k) (u s))
        (linearObsMapCLM (B * A ^ k) (linearVecField A (u t))) t :=
      (linearObsMapCLM (B * A ^ k)).hasFDerivAt.comp_hasDerivAt t (hu t)
    rw [hd.deriv, linearObsMapCLM_apply, linearObsMap_linearVecField, Matrix.mul_assoc,
      ← pow_succ]

/-- The $\mathbb{R}$-subspace $\mathcal{S}$ of observable trajectories $y(t) = B u(t)$
generated by solutions $\dot{u} = A u$. -/
@[nolint defsWithUnderscore]
noncomputable def observableTrajectorySpace {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (ℝ → EuclideanSpace ℝ (Fin m)) where
  carrier := {y | ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
    IsTrajectory (linearVecField A) u ∧ y = fun t ↦ linearObsMap B (u t)}
  zero_mem' := by
    refine ⟨0, fun t ↦ ?_, ?_⟩
    · have h0 : linearVecField A ((0 : ℝ → EuclideanSpace ℝ (Fin n)) t) = 0 := by
        ext i
        simp
      rw [h0]
      exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin n))
    · ext t i
      simp
  add_mem' := by
    rintro y₁ y₂ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩
    refine ⟨u₁ + u₂, fun t ↦ ?_, ?_⟩
    · have hlin : linearVecField A ((u₁ + u₂) t) =
          linearVecField A (u₁ t) + linearVecField A (u₂ t) := by
        ext i
        simp [Matrix.mulVec_add]
      rw [hlin]
      exact (hu₁ t).add (hu₂ t)
    · ext t i
      simp [Matrix.mulVec_add]
  smul_mem' := by
    rintro c y ⟨u, hu, rfl⟩
    refine ⟨c • u, fun t ↦ ?_, ?_⟩
    · have hlin : linearVecField A ((c • u) t) = c • linearVecField A (u t) := by
        ext i
        simp [Matrix.mulVec_smul]
      rw [hlin]
      exact (hu t).const_smul c
    · ext t i
      simp [Matrix.mulVec_smul]

/-- Membership characterization for `observableTrajectorySpace`. -/
@[simp, grind =]
theorem mem_observableTrajectorySpace_iff {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (y : ℝ → EuclideanSpace ℝ (Fin m)) :
    y ∈ observableTrajectorySpace A B ↔
      ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
        IsTrajectory (linearVecField A) u ∧ y = fun t ↦ linearObsMap B (u t) := Iff.rfl

/-- Unfolding identity for `observableTrajectorySpace`. -/
theorem observableTrajectorySpace_def {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    (observableTrajectorySpace A B : Set (ℝ → EuclideanSpace ℝ (Fin m))) =
      {y | ∃ u : ℝ → EuclideanSpace ℝ (Fin n),
        IsTrajectory (linearVecField A) u ∧ y = fun t ↦ linearObsMap B (u t)} := by
  ext y
  exact mem_observableTrajectorySpace_iff A B y

/-- Every linear observation $t \mapsto B u(t)$ of a trajectory $u$ belongs to
`observableTrajectorySpace A B`. -/
theorem mem_observableTrajectorySpace_of_isTrajectory {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → EuclideanSpace ℝ (Fin n)} (hu : IsTrajectory (linearVecField A) u) :
    (fun t ↦ linearObsMap B (u t)) ∈ observableTrajectorySpace A B :=
  ⟨u, hu, rfl⟩

end LinearSystem

section KrylovSubspace

/-- The $k$-th observable Krylov subspace
$\mathcal{V}_k = \mathrm{span}\{(A^\top)^j B^\top v : 0 \le j \le k,\ v \in \mathbb{R}^m\}
\subseteq \mathbb{R}^n$ from Eq. (6). -/
@[expose, nolint defsWithUnderscore]
noncomputable def observableKrylov {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {w | ∃ (j : ℕ) (_ : j ≤ k) (v : Fin m → ℝ), w = ((Aᵀ) ^ j * Bᵀ) *ᵥ v}

/-- Unfolding identity for `observableKrylov`. -/
theorem observableKrylov_def {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    observableKrylov A B k =
      Submodule.span ℝ
        {w | ∃ (j : ℕ) (_ : j ≤ k) (v : Fin m → ℝ), w = ((Aᵀ) ^ j * Bᵀ) *ᵥ v} := by
  rfl

/-- Every generator $(A^\top)^j B^\top v$ with $j \le k$ lies in `observableKrylov A B k`. -/
theorem pow_transpose_mul_transpose_mulVec_mem_observableKrylov {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {j k : ℕ} (hjk : j ≤ k) (v : Fin m → ℝ) :
    ((Aᵀ) ^ j * Bᵀ) *ᵥ v ∈ observableKrylov A B k :=
  Submodule.subset_span ⟨j, hjk, v, rfl⟩

/-- Horizontal block concatenation matrix
$[B^\top, A^\top B^\top, \dots, (A^\top)^k B^\top] \in \mathbb{R}^{n \times ((k + 1) m)}$
from Eq. (6). -/
@[expose, nolint defsWithUnderscore]
def observableKrylovMatrix {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin n) (Fin (k + 1) × Fin m) ℝ :=
  fun i p ↦ ((Aᵀ) ^ (p.1 : ℕ) * Bᵀ) i p.2

/-- Unfolding identity for `observableKrylovMatrix`. -/
theorem observableKrylovMatrix_def {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    observableKrylovMatrix A B k = fun i p ↦ ((Aᵀ) ^ (p.1 : ℕ) * Bᵀ) i p.2 := by rfl

/-- Coordinate evaluation of `observableKrylovMatrix`. -/
@[simp, grind =]
theorem observableKrylovMatrix_apply {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) (i : Fin n) (p : Fin (k + 1) × Fin m) :
    observableKrylovMatrix A B k i p = ((Aᵀ) ^ (p.1 : ℕ) * Bᵀ) i p.2 := by rfl

/-- Equivalence between `observableKrylov A B k` and the range of the horizontal block
concatenation matrix `[Bᵀ, Aᵀ Bᵀ, ..., (Aᵀ)^k Bᵀ]` in Eq. (6). -/
theorem observableKrylov_eq_range_mulVecLin {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    observableKrylov A B k = LinearMap.range (observableKrylovMatrix A B k).mulVecLin := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, hjk, v, rfl⟩
    let j' : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hjk⟩
    let z : Fin (k + 1) × Fin m → ℝ := fun p ↦ if p.1 = j' then v p.2 else 0
    refine ⟨z, ?_⟩
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, observableKrylovMatrix_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j']
    · simp [z, j']
    · intro r _ hr
      simp [z, hr]
    · intro hj'_mem
      exact absurd (Finset.mem_univ j') hj'_mem
  · rintro w ⟨z, rfl⟩
    have hdecomp : (observableKrylovMatrix A B k).mulVecLin z =
        ∑ r : Fin (k + 1), ((Aᵀ) ^ (r : ℕ) * Bᵀ) *ᵥ (fun l ↦ z (r, l)) := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (Nat.le_of_lt_succ r.2) _

/-- `observableKrylov A B k` equals the supremum of ranges of `(Aᵀ)^j Bᵀ` for
`j : Fin (k + 1)`. -/
theorem observableKrylov_eq_iSup_range {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    observableKrylov A B k =
      ⨆ j : Fin (k + 1), LinearMap.range (((Aᵀ) ^ (j : ℕ) * Bᵀ).mulVecLin) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, hjk, v, rfl⟩
    let j' : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hjk⟩
    exact Submodule.mem_iSup_of_mem j' ⟨v, rfl⟩
  · refine iSup_le fun j ↦ ?_
    rintro w ⟨v, rfl⟩
    exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (Nat.le_of_lt_succ j.2) v

/-- Nested inclusion $\mathcal{V}_k \subseteq \mathcal{V}_l$ for $k \le l$. -/
theorem observableKrylov_mono {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k l : ℕ} (hkl : k ≤ l) :
    observableKrylov A B k ≤ observableKrylov A B l :=
  Submodule.span_mono fun _ ⟨j, hjk, v, hw⟩ ↦ ⟨j, hjk.trans hkl, v, hw⟩

/-- Monotonicity of Krylov subspace dimensions $\dim \mathcal{V}_k \le \dim \mathcal{V}_l$
for $k \le l$. -/
theorem finrank_observableKrylov_mono {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k l : ℕ} (hkl : k ≤ l) :
    Module.finrank ℝ (observableKrylov A B k) ≤ Module.finrank ℝ (observableKrylov A B l) :=
  Submodule.finrank_mono (observableKrylov_mono A B hkl)

/-- Upper dimension bound $\dim \mathcal{V}_k \le n$. -/
theorem finrank_observableKrylov_le_n {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Module.finrank ℝ (observableKrylov A B k) ≤ n :=
  (Submodule.finrank_le (observableKrylov A B k)).trans (by simp)

/-- At $k = 0$, $\mathcal{V}_0 = \mathrm{range}(B^\top)$. -/
theorem observableKrylov_zero_eq_range_transpose {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    observableKrylov A B 0 = LinearMap.range Bᵀ.mulVecLin := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, hj0, v, rfl⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj0
    exact ⟨v, by simp [Matrix.mulVec_transpose]⟩
  · rintro w ⟨v, rfl⟩
    convert pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (le_refl 0) v using 1
    simp [Matrix.mulVec_transpose]

/-- At $k = 0$, $\dim \mathcal{V}_0 = \mathrm{rank}(B)$. -/
theorem finrank_observableKrylov_zero_eq_rank {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (observableKrylov A B 0) = B.rank := by
  rw [observableKrylov_zero_eq_range_transpose, ← Matrix.rank_transpose B]
  rfl

/-- Left multiplication by $A^\top$ maps $\mathcal{V}_k$ into $\mathcal{V}_{k + 1}$. -/
theorem mulVec_transpose_mem_observableKrylov_succ {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} {w : Fin n → ℝ}
    (hw : w ∈ observableKrylov A B k) :
    Aᵀ *ᵥ w ∈ observableKrylov A B (k + 1) := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hjk, v, rfl⟩
    have hmul : Aᵀ *ᵥ (((Aᵀ) ^ j * Bᵀ) *ᵥ v) = ((Aᵀ) ^ (j + 1) * Bᵀ) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
    rw [hmul]
    exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (Nat.succ_le_succ hjk) v
  | zero =>
    simp [Matrix.mulVec_zero]
  | add x y _ _ ihx ihy =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ c ihx

/-- One-step Krylov stabilization propagates to the next step:
$\mathcal{V}_{k + 1} = \mathcal{V}_k \implies \mathcal{V}_{k + 2} = \mathcal{V}_{k + 1}$. -/
theorem observableKrylov_succ_eq_of_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : observableKrylov A B (k + 1) = observableKrylov A B k) :
    observableKrylov A B (k + 2) = observableKrylov A B (k + 1) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨j, hj, v, rfl⟩
    cases j with
    | zero =>
      exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (Nat.zero_le _) v
    | succ j' =>
      have hj' : j' ≤ k + 1 := Nat.le_of_succ_le_succ hj
      have hmem : ((Aᵀ) ^ j' * Bᵀ) *ᵥ v ∈ observableKrylov A B k := by
        rw [← hk]
        exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B hj' v
      have hstep := mulVec_transpose_mem_observableKrylov_succ A B hmem
      have hmul : Aᵀ *ᵥ (((Aᵀ) ^ j' * Bᵀ) *ᵥ v) = ((Aᵀ) ^ (j' + 1) * Bᵀ) *ᵥ v := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ']
      rwa [hmul] at hstep
  · exact observableKrylov_mono A B (Nat.le_succ (k + 1))

/-- Once $\mathcal{V}_{k + 1} = \mathcal{V}_k$, $\mathcal{V}_{k + d} = \mathcal{V}_k$ for all
$d \ge 0$. -/
theorem observableKrylov_add_eq_of_succ_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : observableKrylov A B (k + 1) = observableKrylov A B k) (d : ℕ) :
    observableKrylov A B (k + d) = observableKrylov A B k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : observableKrylov A B (k + d + 1) = observableKrylov A B (k + d) := by
      clear ih
      induction d with
      | zero => simpa using hk
      | succ d' ihd =>
        exact observableKrylov_succ_eq_of_eq A B ihd
    rw [← Nat.add_assoc, hstep, ih]

/-- Once $\mathcal{V}_{k + 1} = \mathcal{V}_k$, $\mathcal{V}_l = \mathcal{V}_k$ for all
$l \ge k$. -/
theorem observableKrylov_eq_of_succ_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hk : observableKrylov A B (k + 1) = observableKrylov A B k) {l : ℕ} (hkl : k ≤ l) :
    observableKrylov A B l = observableKrylov A B k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  exact observableKrylov_add_eq_of_succ_eq A B hk d

/-- Equal dimensions $\dim \mathcal{V}_{k + 1} = \dim \mathcal{V}_k$ imply subspace equality
$\mathcal{V}_{k + 1} = \mathcal{V}_k$. -/
theorem observableKrylov_succ_eq_of_finrank_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {k : ℕ}
    (hfin : Module.finrank ℝ (observableKrylov A B (k + 1)) =
      Module.finrank ℝ (observableKrylov A B k)) :
    observableKrylov A B (k + 1) = observableKrylov A B k := by
  symm
  exact Submodule.eq_of_le_of_finrank_eq (observableKrylov_mono A B (Nat.le_succ k)) hfin.symm

/-- Existence of a Krylov stabilization step $k \ge 0$ with
$\dim \mathcal{V}_k = \dim \mathcal{V}_{k + 1}$. -/
theorem exists_finrank_observableKrylov_eq_succ {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    ∃ k : ℕ, Module.finrank ℝ (observableKrylov A B k) =
      Module.finrank ℝ (observableKrylov A B (k + 1)) := by
  by_contra! hne
  have hstrict : ∀ k : ℕ, Module.finrank ℝ (observableKrylov A B k) <
      Module.finrank ℝ (observableKrylov A B (k + 1)) := fun k ↦
    lt_of_le_of_ne (finrank_observableKrylov_mono A B (Nat.le_succ k)) (hne k)
  have hgrow : ∀ k : ℕ, k ≤ Module.finrank ℝ (observableKrylov A B k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk := hstrict k
      omega
  have hbound := finrank_observableKrylov_le_n A B (n + 1)
  have hn1 := hgrow (n + 1)
  omega

/-- The stabilization index $r \ge 0$ of the observable Krylov sequence (Eq. (6), Lemma 3.1),
defined as the least $k \ge 0$ with $\dim \mathcal{V}_k = \dim \mathcal{V}_{k + 1}$. -/
@[nolint defsWithUnderscore]
noncomputable def stabilizationIndex {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  Nat.find (exists_finrank_observableKrylov_eq_succ A B)

/-- At the stabilization index $r$, $\dim \mathcal{V}_r = \dim \mathcal{V}_{r + 1}$. -/
theorem finrank_observableKrylov_stabilization_eq {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    Module.finrank ℝ (observableKrylov A B (stabilizationIndex A B)) =
      Module.finrank ℝ (observableKrylov A B (stabilizationIndex A B + 1)) :=
  Nat.find_spec (exists_finrank_observableKrylov_eq_succ A B)

/-- At the stabilization index $r$, $\mathcal{V}_{r + 1} = \mathcal{V}_r$. -/
theorem observableKrylov_stabilization_eq_succ {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    observableKrylov A B (stabilizationIndex A B + 1) =
      observableKrylov A B (stabilizationIndex A B) :=
  observableKrylov_succ_eq_of_finrank_eq A B (finrank_observableKrylov_stabilization_eq A B).symm

/-- For every $j \ge 0$ and $v \in \mathbb{R}^m$, $(A^\top)^j B^\top v$ lies in the stabilized
Krylov subspace $\mathcal{V}_r$. -/
theorem pow_transpose_mul_transpose_mulVec_mem_stabilization {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (j : ℕ) (v : Fin m → ℝ) :
    ((Aᵀ) ^ j * Bᵀ) *ᵥ v ∈ observableKrylov A B (stabilizationIndex A B) := by
  rcases le_total j (stabilizationIndex A B) with hj | hj
  · exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B hj v
  · rw [← observableKrylov_eq_of_succ_eq A B (observableKrylov_stabilization_eq_succ A B) hj]
    exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (le_refl j) v

/-- Strict dimension increase $\dim \mathcal{V}_s < \dim \mathcal{V}_{s + 1}$ for all
$s < r$. -/
theorem finrank_observableKrylov_lt_succ_of_lt {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {s : ℕ} (hs : s < stabilizationIndex A B) :
    Module.finrank ℝ (observableKrylov A B s) <
      Module.finrank ℝ (observableKrylov A B (s + 1)) := by
  have hne : Module.finrank ℝ (observableKrylov A B s) ≠
      Module.finrank ℝ (observableKrylov A B (s + 1)) :=
    Nat.find_min (exists_finrank_observableKrylov_eq_succ A B) hs
  exact lt_of_le_of_ne (finrank_observableKrylov_mono A B (Nat.le_succ s)) hne

/-- Linear dimension growth $\dim \mathcal{V}_0 + s \le \dim \mathcal{V}_s$ for all
$s \le r$. -/
theorem finrank_observableKrylov_zero_add_le_of_le {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {s : ℕ} (hs : s ≤ stabilizationIndex A B) :
    Module.finrank ℝ (observableKrylov A B 0) + s ≤
      Module.finrank ℝ (observableKrylov A B s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs_lt : s < stabilizationIndex A B := Nat.lt_of_succ_le hs
    have hstep := finrank_observableKrylov_lt_succ_of_lt A B hs_lt
    have ih' := ih (Nat.le_of_lt hs_lt)
    omega

/-- Upper bound $r \le n - \mathrm{rank}(B)$ whenever $\mathrm{rank}(B) \le n$. -/
theorem stabilizationIndex_le_sub_rank {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hB : B.rank ≤ n) :
    stabilizationIndex A B ≤ n - B.rank := by
  have hgrow := finrank_observableKrylov_zero_add_le_of_le A B (le_refl (stabilizationIndex A B))
  rw [finrank_observableKrylov_zero_eq_rank] at hgrow
  have hbound := finrank_observableKrylov_le_n A B (stabilizationIndex A B)
  omega

/-- Upper bound $r < n$ under full row rank $1 \le m \le n$ and $\mathrm{rank}(B) = m$. -/
theorem stabilizationIndex_lt_n {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hm : 1 ≤ m) (hmn : m ≤ n) (hB : B.rank = m) :
    stabilizationIndex A B < n := by
  have hle := stabilizationIndex_le_sub_rank A B (B.rank_le_height.trans hmn)
  omega

/-- Upper bound $r \le n - 1$ under full row rank $1 \le m \le n$ and $\mathrm{rank}(B) = m$. -/
theorem stabilizationIndex_le_sub_one {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hm : 1 ≤ m) (hmn : m ≤ n) (hB : B.rank = m) :
    stabilizationIndex A B ≤ n - 1 := by
  have hlt := stabilizationIndex_lt_n A B hm hmn hB
  omega

/-- Lemma 3.1 (Stabilization index): under full row rank $1 \le m \le n$ and $\mathrm{rank}(B) = m$,
$r := \mathrm{stabilizationIndex}(A, B) \le n - 1$ satisfies
$\dim \mathcal{V}_{r - 1} < \dim \mathcal{V}_r = \dim \mathcal{V}_{r + 1} \le n$ with
$\dim \mathcal{V}_{-1} := 0$. -/
theorem finrank_observableKrylov_stabilization {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hm : 1 ≤ m) (hB : B.rank = m) :
    let r := stabilizationIndex A B
    (if r = 0 then 0 else Module.finrank ℝ (observableKrylov A B (r - 1))) <
      Module.finrank ℝ (observableKrylov A B r) ∧
    Module.finrank ℝ (observableKrylov A B r) =
      Module.finrank ℝ (observableKrylov A B (r + 1)) := by
  dsimp only
  refine ⟨?_, finrank_observableKrylov_stabilization_eq A B⟩
  split_ifs with hr
  · rw [hr, finrank_observableKrylov_zero_eq_rank, hB]
    exact hm
  · have hpos : 0 < stabilizationIndex A B := Nat.pos_of_ne_zero hr
    have hlt : stabilizationIndex A B - 1 < stabilizationIndex A B := Nat.sub_lt hpos Nat.one_pos
    have hstep := finrank_observableKrylov_lt_succ_of_lt A B hlt
    rwa [Nat.sub_add_cancel hpos] at hstep

/-- Uniqueness of the stabilization index in Lemma 3.1: any $s \ge 0$ satisfying
$\dim \mathcal{V}_{s - 1} < \dim \mathcal{V}_s = \dim \mathcal{V}_{s + 1}$ (with
$\dim \mathcal{V}_{-1} := 0$) equals `stabilizationIndex A B`. -/
theorem stabilizationIndex_unique {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) {s : ℕ}
    (hstrict : (if s = 0 then 0 else Module.finrank ℝ (observableKrylov A B (s - 1))) <
      Module.finrank ℝ (observableKrylov A B s))
    (heq : Module.finrank ℝ (observableKrylov A B s) =
      Module.finrank ℝ (observableKrylov A B (s + 1))) :
    s = stabilizationIndex A B := by
  have hle : stabilizationIndex A B ≤ s :=
    Nat.find_min' (exists_finrank_observableKrylov_eq_succ A B) heq
  by_contra hne
  have hlt : stabilizationIndex A B < s := lt_of_le_of_ne hle (Ne.symm hne)
  have hs_pos : s ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hlt)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_pos] at hstrict
  have hle_sub : stabilizationIndex A B ≤ s - 1 := Nat.le_sub_one_of_lt hlt
  have hstab := observableKrylov_stabilization_eq_succ A B
  have h1 := observableKrylov_eq_of_succ_eq A B hstab (Nat.le_of_lt hlt)
  have h2 := observableKrylov_eq_of_succ_eq A B hstab hle_sub
  rw [h1, h2] at hstrict
  exact lt_irrefl _ hstrict

end KrylovSubspace

section MinimalOrderClosure

/-- Evaluation $B Q(A) = B A^{r + 1} - \sum_{k=0}^r C_k B A^k$ for the monic matrix polynomial
$Q(\lambda) = \lambda^{r + 1} I_m - \sum_{k=0}^r C_k \lambda^k$
from Eqs. (9) and (10). -/
@[expose, nolint defsWithUnderscore]
noncomputable def evalMatrixPoly {m n r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  B * A ^ (r + 1) - ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ))

/-- Unfolding identity for `evalMatrixPoly`. -/
theorem evalMatrixPoly_def {m n r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    evalMatrixPoly C A B = B * A ^ (r + 1) - ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) := by
  rfl

/-- Characterization of `evalMatrixPoly C A B = 0` (Eq. (10)) as the matrix identity
Eq. (8). -/
@[simp, grind =]
theorem evalMatrixPoly_eq_zero_iff {m n r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    evalMatrixPoly C A B = 0 ↔ B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) := by
  rw [evalMatrixPoly_def, sub_eq_zero]

/-- Existence of closure coefficients $C_0, \dots, C_r \in \mathbb{R}^{m \times m}$ at the
stabilization index $r := \mathrm{stabilizationIndex}(A, B)$ satisfying Eqs. (8) and (10). -/
theorem exists_matrix_closure_of_stabilization {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    let r := stabilizationIndex A B
    ∃ C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ,
      B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) ∧
      evalMatrixPoly C A B = 0 := by
  classical
  dsimp only
  let r := stabilizationIndex A B
  have hmem_range : ∀ l : Fin m,
      ((Aᵀ) ^ (r + 1) * Bᵀ) *ᵥ (Pi.single l 1) ∈
        LinearMap.range (observableKrylovMatrix A B r).mulVecLin := by
    intro l
    rw [← observableKrylov_eq_range_mulVecLin, ← observableKrylov_stabilization_eq_succ]
    exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B (le_refl (r + 1)) _
  choose z hz using hmem_range
  let C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ := fun k l q ↦ z l (k, q)
  have htranspose : (Aᵀ) ^ (r + 1) * Bᵀ =
      ∑ k : Fin (r + 1), (Aᵀ) ^ (k : ℕ) * Bᵀ * (C k)ᵀ := by
    ext i l
    have hcol : ((Aᵀ) ^ (r + 1) * Bᵀ) i l =
        (((Aᵀ) ^ (r + 1) * Bᵀ) *ᵥ (Pi.single l 1)) i := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, ← hz l]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, observableKrylovMatrix_apply,
      Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_assoc]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hC : (C k)ᵀ q l = z l (k, q) := rfl
    rw [hC]
    ring
  have hBA : B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) := by
    have ht := congrArg Matrix.transpose htranspose
    simpa [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]
      using ht
  exact ⟨C, hBA, (evalMatrixPoly_eq_zero_iff C A B).mpr hBA⟩

/-- Any matrix closure identity (Eq. (8)) implies the $(s + 1)$-th order linear ODE
(Eq. (11)) for every observable trajectory $y \in \mathcal{S}$. -/
theorem iteratedDeriv_closure_of_matrix_closure {m n s : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {C : Fin (s + 1) → Matrix (Fin m) (Fin m) ℝ}
    (hC : B * A ^ (s + 1) = ∑ k : Fin (s + 1), C k * (B * A ^ (k : ℕ)))
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) (t : ℝ) :
    iteratedDeriv (s + 1) y t =
      ∑ k : Fin (s + 1), WithLp.toLp 2 ((C k) *ᵥ (iteratedDeriv (k : ℕ) y t).ofLp) := by
  rcases (mem_observableTrajectorySpace_iff A B y).mp hy with ⟨u, hu, rfl⟩
  rw [iteratedDeriv_linear_observable B hu (s + 1) t, hC]
  ext i
  simp [iteratedDeriv_linear_observable B hu, Matrix.sum_mulVec, Matrix.mulVec_mulVec]

/-- Strict minimality of the stabilization index $r$: for any $s < r$ and any coefficient
matrices $C'_0, \dots, C'_s \in \mathbb{R}^{m \times m}$,
$B A^{s + 1} \ne \sum_{k=0}^s C'_k B A^k$. -/
theorem not_matrix_closure_of_lt_stabilizationIndex {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {s : ℕ} (hs : s < stabilizationIndex A B)
    (C' : Fin (s + 1) → Matrix (Fin m) (Fin m) ℝ) :
    B * A ^ (s + 1) ≠ ∑ k : Fin (s + 1), C' k * (B * A ^ (k : ℕ)) := by
  intro hBA
  have htranspose : (Aᵀ) ^ (s + 1) * Bᵀ =
      ∑ k : Fin (s + 1), (Aᵀ) ^ (k : ℕ) * Bᵀ * (C' k)ᵀ := by
    have ht := congrArg Matrix.transpose hBA
    simpa [Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_pow, Matrix.mul_assoc]
      using ht
  have hle : observableKrylov A B (s + 1) ≤ observableKrylov A B s := by
    refine Submodule.span_le.mpr ?_
    rintro w ⟨j, hj, v, rfl⟩
    rcases Nat.of_le_succ hj with hjs | rfl
    · exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B hjs v
    · rw [htranspose, Matrix.sum_mulVec]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rw [← Matrix.mulVec_mulVec v ((Aᵀ) ^ (k : ℕ) * Bᵀ) (C' k)ᵀ]
      exact pow_transpose_mul_transpose_mulVec_mem_observableKrylov A B
        (Nat.le_of_lt_succ k.2) _
  have heq : observableKrylov A B (s + 1) = observableKrylov A B s :=
    le_antisymm hle (observableKrylov_mono A B (Nat.le_succ s))
  have hfin : Module.finrank ℝ (observableKrylov A B s) =
      Module.finrank ℝ (observableKrylov A B (s + 1)) := by
    rw [heq]
  exact Nat.ne_of_lt (finrank_observableKrylov_lt_succ_of_lt A B hs) hfin

/-- Strict minimality on trajectories: for any $s < r$ and any coefficient matrices
$C'_0, \dots, C'_s \in \mathbb{R}^{m \times m}$, there exists an observable trajectory
$y \in \mathcal{S}$ violating the $(s + 1)$-th order ODE closure at $t = 0$. -/
theorem exists_trajectory_not_closure_of_lt_stabilizationIndex {m n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    {s : ℕ} (hs : s < stabilizationIndex A B)
    (C' : Fin (s + 1) → Matrix (Fin m) (Fin m) ℝ) :
    ∃ y ∈ observableTrajectorySpace A B,
      iteratedDeriv (s + 1) y 0 ≠
        ∑ k : Fin (s + 1), WithLp.toLp 2 ((C' k) *ᵥ (iteratedDeriv (k : ℕ) y 0).ofLp) := by
  by_contra! hall
  apply not_matrix_closure_of_lt_stabilizationIndex A B hs C'
  ext i j
  let u₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
  let y : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ linearObsMap B (linearExpTrajectory A u₀ t)
  have hy_mem : y ∈ observableTrajectorySpace A B :=
    mem_observableTrajectorySpace_of_isTrajectory B (isTrajectory_linearExpTrajectory A u₀)
  have hy_eq := hall y hy_mem
  have hcoord := congrArg (fun v ↦ v.ofLp i) hy_eq
  have hder : ∀ d : ℕ, (iteratedDeriv d y 0).ofLp = (B * A ^ d) *ᵥ (Pi.single j 1) := by
    intro d
    rw [iteratedDeriv_linear_observable B (isTrajectory_linearExpTrajectory A u₀) d 0,
      linearExpTrajectory_zero]
    rfl
  rw [hder (s + 1), WithLp.ofLp_sum] at hcoord
  simp only [hder, Finset.sum_apply, Matrix.mulVec_mulVec] at hcoord
  have hlhs : ((B * A ^ (s + 1)) *ᵥ (Pi.single j 1)) i = (B * A ^ (s + 1)) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrhs : (∑ k : Fin (s + 1), ((C' k * (B * A ^ (k : ℕ))) *ᵥ (Pi.single j 1)) i) =
      (∑ k : Fin (s + 1), C' k * (B * A ^ (k : ℕ))) i j := by
    simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.single_apply]
  rwa [hlhs, hrhs] at hcoord

/-- Theorem 3.2 (Minimal order closure): under full row rank
$1 \le m \le n$ and $\mathrm{rank}(B) = m$, for $r := \mathrm{stabilizationIndex}(A, B)$:
1. There exist $C_0, \dots, C_r \in \mathbb{R}^{m \times m}$ with
   $B A^{r + 1} = \sum_{k=0}^r C_k B A^k$ (Eq. (8)),
2. $B Q(A) = 0$ (Eq. (10)),
3. Every $y \in \mathcal{S}$ satisfies the $(r + 1)$-th order linear ODE
   $y^{(r + 1)}(t) = \sum_{k=0}^r C_k y^{(k)}(t)$ (Eq. (11)),
4. $r + 1 \le n$, and $r + 1$ is minimal with this property. -/
theorem minimal_order_closure {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (hm : 1 ≤ m) (hmn : m ≤ n) (hB : B.rank = m) :
    let r := stabilizationIndex A B
    ∃ C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ,
      B * A ^ (r + 1) = ∑ k : Fin (r + 1), C k * (B * A ^ (k : ℕ)) ∧
      evalMatrixPoly C A B = 0 ∧
      (∀ (y : ℝ → EuclideanSpace ℝ (Fin m)), y ∈ observableTrajectorySpace A B →
        ∀ t : ℝ, iteratedDeriv (r + 1) y t =
          ∑ k : Fin (r + 1), WithLp.toLp 2 ((C k) *ᵥ (iteratedDeriv (k : ℕ) y t).ofLp)) ∧
      r + 1 ≤ n ∧
      (∀ (s : ℕ), s < r → ∀ (C' : Fin (s + 1) → Matrix (Fin m) (Fin m) ℝ),
        B * A ^ (s + 1) ≠ ∑ k : Fin (s + 1), C' k * (B * A ^ (k : ℕ)) ∧
        ∃ y ∈ observableTrajectorySpace A B,
          iteratedDeriv (s + 1) y 0 ≠
            ∑ k : Fin (s + 1), WithLp.toLp 2 ((C' k) *ᵥ (iteratedDeriv (k : ℕ) y 0).ofLp)) := by
  dsimp only
  obtain ⟨C, hBA, hBQ⟩ := exists_matrix_closure_of_stabilization A B
  refine ⟨C, hBA, hBQ, ?_, ?_, ?_⟩
  · intro y hy t
    exact iteratedDeriv_closure_of_matrix_closure hBA hy t
  · exact Nat.succ_le_of_lt (stabilizationIndex_lt_n A B hm hmn hB)
  · intro s hs C'
    exact ⟨not_matrix_closure_of_lt_stabilizationIndex A B hs C',
      exists_trajectory_not_closure_of_lt_stabilizationIndex A B hs C'⟩

end MinimalOrderClosure

section RemarksAndInvariance

/-- Remark 3.3 (Relation to Cayley--Hamilton): multiplying $p_A(A) = 0$ on the left by $B$ yields
$B p_A(A) = 0$ for the characteristic polynomial $p_A$ of degree $n$. -/
theorem cayley_hamilton_closure {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    B * Polynomial.aeval A A.charpoly = 0 := by
  rw [Matrix.aeval_self_charpoly A, Matrix.mul_zero]

/-- Explicit degree-$n$ Cayley--Hamilton closure identity:
$B A^n = -\sum_{k=0}^{n - 1} c_k B A^k$ where
$p_A(\lambda) = \lambda^n + \sum_{k=0}^{n-1} c_k \lambda^k$. -/
theorem cayley_hamilton_closure_sum {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    B * A ^ n = - ∑ k : Fin n, (A.charpoly.coeff (k : ℕ)) • (B * A ^ (k : ℕ)) := by
  have hch := cayley_hamilton_closure A B
  have hdeg : A.charpoly.natDegree = n := by
    simp [Matrix.charpoly_natDegree_eq_dim]
  have hcoeff_n : A.charpoly.coeff n = 1 := by
    calc
      A.charpoly.coeff n = A.charpoly.coeff A.charpoly.natDegree := by rw [hdeg]
      _ = 1 := (Matrix.charpoly_monic A).coeff_natDegree
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, hcoeff_n, one_smul,
    Matrix.mul_add, Matrix.mul_sum, ← Fin.sum_univ_eq_sum_range] at hch
  have hsmul : ∀ k : Fin n,
      B * ((A.charpoly.coeff (k : ℕ)) • A ^ (k : ℕ)) =
        (A.charpoly.coeff (k : ℕ)) • (B * A ^ (k : ℕ)) := fun k ↦
    Matrix.mul_smul B (A.charpoly.coeff (k : ℕ)) (A ^ (k : ℕ))
  simp_rw [hsmul] at hch
  exact eq_neg_of_add_eq_zero_right hch

/-- Remark 3.4 (Square invertible observation matrix): when $B \in \mathbb{R}^{n \times n}$ is
invertible (`IsUnit B`), the stabilization index is $r = 0$ and every observable trajectory
$y \in \mathcal{S}$ satisfies the first-order ODE $\dot{y}(t) = B A B^{-1} y(t)$. -/
theorem square_invertible_obs_closure {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B) :
    stabilizationIndex A B = 0 ∧
      ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)), y ∈ observableTrajectorySpace A B →
        ∀ t : ℝ, deriv y t = WithLp.toLp 2 ((B * A * B⁻¹) *ᵥ (y t).ofLp) := by
  classical
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hdetT : IsUnit Bᵀ.det := by
    rwa [Matrix.det_transpose]
  have hinvT : Bᵀ * Bᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Bᵀ hdetT
  have hinv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have htop : observableKrylov A B 0 = ⊤ := by
    rw [observableKrylov_zero_eq_range_transpose, eq_top_iff]
    intro w _
    refine ⟨Bᵀ⁻¹ *ᵥ w, ?_⟩
    change Bᵀ *ᵥ (Bᵀ⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, hinvT, Matrix.one_mulVec]
  have h01 : observableKrylov A B 1 = observableKrylov A B 0 :=
    le_antisymm (htop ▸ le_top) (observableKrylov_mono A B (Nat.zero_le 1))
  have hr0 : stabilizationIndex A B = 0 := by
    unfold stabilizationIndex
    rw [Nat.find_eq_zero, h01]
  refine ⟨hr0, ?_⟩
  intro y hy t
  rcases (mem_observableTrajectorySpace_iff A B y).mp hy with ⟨u, hu, rfl⟩
  have hd1 : deriv (fun s ↦ linearObsMap B (u s)) t =
      iteratedDeriv 1 (fun s ↦ linearObsMap B (u s)) t :=
    congrFun (iteratedDeriv_one (f := fun s ↦ linearObsMap B (u s))).symm t
  rw [hd1, iteratedDeriv_linear_observable B hu 1 t, pow_one]
  ext i
  have hu_eq : (u t).ofLp = B⁻¹ *ᵥ (B *ᵥ (u t).ofLp) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  change ((B * A) *ᵥ (u t).ofLp) i = ((B * A * B⁻¹) *ᵥ (B *ᵥ (u t).ofLp)) i
  conv_lhs => rw [hu_eq]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Corollary of Remark 3.4 stated directly with the determinant condition `B.det ≠ 0`. -/
theorem square_invertible_obs_closure_of_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hdet : B.det ≠ 0) :
    stabilizationIndex A B = 0 ∧
      ∀ (y : ℝ → EuclideanSpace ℝ (Fin n)), y ∈ observableTrajectorySpace A B →
        ∀ t : ℝ, deriv y t = WithLp.toLp 2 ((B * A * B⁻¹) *ᵥ (y t).ofLp) :=
  square_invertible_obs_closure A B
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Differentiating Eq. (11) shows that if a smooth function $y$ satisfies the
$(r + 1)$-th order linear ODE, then its derivative $z = \dot{y}$ satisfies the exact same
$(r + 1)$-th order linear ODE (proof of Corollary 3.5). -/
theorem deriv_satisfies_minimal_order_ode {m r : ℕ}
    (C : Fin (r + 1) → Matrix (Fin m) (Fin m) ℝ)
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : ContDiff ℝ (⊤ : ℕ∞) y)
    (hode : ∀ t : ℝ, iteratedDeriv (r + 1) y t =
      ∑ k : Fin (r + 1), WithLp.toLp 2 ((C k) *ᵥ (iteratedDeriv (k : ℕ) y t).ofLp))
    (t : ℝ) :
    iteratedDeriv (r + 1) (deriv y) t =
      ∑ k : Fin (r + 1), WithLp.toLp 2 ((C k) *ᵥ (iteratedDeriv (k : ℕ) (deriv y) t).ofLp) := by
  have hsucc_deriv : ∀ d : ℕ,
      iteratedDeriv d (deriv y) t = deriv (iteratedDeriv d y) t := by
    intro d
    rw [← iteratedDeriv_succ', iteratedDeriv_succ]
  rw [hsucc_deriv (r + 1)]
  have hfun : iteratedDeriv (r + 1) y =
      fun s ↦ ∑ k : Fin (r + 1), linearObsMapCLM (C k) (iteratedDeriv (k : ℕ) y s) := by
    ext s i
    have hs := congrArg (fun v ↦ v i) (hode s)
    simpa [linearObsMapCLM_apply] using hs
  rw [hfun]
  have hd_each : ∀ k : Fin (r + 1),
      HasDerivAt (fun s ↦ linearObsMapCLM (C k) (iteratedDeriv (k : ℕ) y s))
        (linearObsMapCLM (C k) (deriv (iteratedDeriv (k : ℕ) y) t)) t := by
    intro k
    have hdiff_k : DifferentiableAt ℝ (iteratedDeriv (k : ℕ) y) t :=
      (hy.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k : ℕ)))).differentiableAt
    exact (linearObsMapCLM (C k)).hasFDerivAt.comp_hasDerivAt t hdiff_k.hasDerivAt
  have hd_sum : HasDerivAt
      (fun s ↦ ∑ k : Fin (r + 1), linearObsMapCLM (C k) (iteratedDeriv (k : ℕ) y s))
      (∑ k : Fin (r + 1), linearObsMapCLM (C k) (deriv (iteratedDeriv (k : ℕ) y) t)) t :=
    HasDerivAt.fun_sum fun k _ ↦ hd_each k
  rw [hd_sum.deriv]
  ext i
  simp [linearObsMapCLM_apply, hsucc_deriv]

/-- Corollary 3.5 (Invariance under differentiation):
the space $\mathcal{S}$ of observable trajectories is invariant under differentiation; that is,
if $y \in \mathcal{S}$, then $\dot{y} \in \mathcal{S}$. -/
theorem deriv_mem_observableTrajectorySpace {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin m) (Fin n) ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin m)} (hy : y ∈ observableTrajectorySpace A B) :
    deriv y ∈ observableTrajectorySpace A B := by
  rcases (mem_observableTrajectorySpace_iff A B y).mp hy with ⟨u, hu, rfl⟩
  let v : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ linearVecField A (u t)
  have hv : IsTrajectory (linearVecField A) v := by
    intro t
    have hd : HasDerivAt (fun s ↦ linearVecFieldCLM A (u s))
        (linearVecFieldCLM A (linearVecField A (u t))) t :=
      (linearVecFieldCLM A).hasFDerivAt.comp_hasDerivAt t (hu t)
    simpa [v, linearVecFieldCLM_apply] using hd
  refine ⟨v, hv, ?_⟩
  ext t i
  have hd : HasDerivAt (fun s ↦ linearObsMapCLM B (u s))
      (linearObsMapCLM B (linearVecField A (u t))) t :=
    (linearObsMapCLM B).hasFDerivAt.comp_hasDerivAt t (hu t)
  have hderiv : deriv (fun s ↦ linearObsMap B (u s)) t =
      linearObsMapCLM B (linearVecField A (u t)) := hd.deriv
  simp [hderiv, v, linearObsMapCLM_apply]

end RemarksAndInvariance

section Benchmark

/-- Non-degenerate $3 \times 3$ diagonal state matrix $A = \mathrm{diag}(1, 2, 3)$ for the
intended-domain benchmark with stabilization index $r = 1 < n - 1 = 2$. -/
@[nolint defsWithUnderscore]
def benchmarkA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 2, 3]

/-- Non-degenerate $2 \times 3$ full-row-rank observation matrix
$B = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}$ for the $n = 3, m = 2$ benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkB : Matrix (Fin 2) (Fin 3) ℝ :=
  ![![1, 1, 0], ![0, 0, 1]]

/-- Minimal-order closure coefficients $C_0, C_1 \in \mathbb{R}^{2 \times 2}$ satisfying
$B A^2 = C_0 B + C_1 B A$ for `benchmarkA` and `benchmarkB`. -/
@[nolint defsWithUnderscore]
def benchmarkC : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![![![-2, 0], ![0, 0]], ![![3, 0], ![0, 3]]]

private theorem benchmarkA_entries :
    benchmarkA 0 0 = 1 ∧ benchmarkA 0 1 = 0 ∧ benchmarkA 0 2 = 0 ∧
    benchmarkA 1 0 = 0 ∧ benchmarkA 1 1 = 2 ∧ benchmarkA 1 2 = 0 ∧
    benchmarkA 2 0 = 0 ∧ benchmarkA 2 1 = 0 ∧ benchmarkA 2 2 = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [benchmarkA]

private theorem benchmarkB_entries :
    benchmarkB 0 0 = 1 ∧ benchmarkB 0 1 = 1 ∧ benchmarkB 0 2 = 0 ∧
    benchmarkB 1 0 = 0 ∧ benchmarkB 1 1 = 0 ∧ benchmarkB 1 2 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem benchmarkC_entries :
    benchmarkC 0 0 0 = -2 ∧ benchmarkC 0 0 1 = 0 ∧
    benchmarkC 0 1 0 = 0 ∧ benchmarkC 0 1 1 = 0 ∧
    benchmarkC 1 0 0 = 3 ∧ benchmarkC 1 0 1 = 0 ∧
    benchmarkC 1 1 0 = 0 ∧ benchmarkC 1 1 1 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `benchmarkA` is full rank ($\mathrm{rank}(A) = 3$). -/
theorem benchmarkA_rank : benchmarkA.rank = 3 := by
  have hdet : benchmarkA.det ≠ 0 := by
    simp [benchmarkA, Matrix.det_diagonal, Fin.prod_univ_three]
  have hunit : IsUnit benchmarkA :=
    (Matrix.isUnit_iff_isUnit_det benchmarkA).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinv : benchmarkA * benchmarkA⁻¹ = 1 :=
    Matrix.mul_nonsing_inv benchmarkA ((Matrix.isUnit_iff_isUnit_det benchmarkA).mp hunit)
  have htop : LinearMap.range benchmarkA.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro w _
    refine ⟨benchmarkA⁻¹ *ᵥ w, ?_⟩
    simp [Matrix.mulVec_mulVec, hinv]
  change Module.finrank ℝ (LinearMap.range benchmarkA.mulVecLin) = 3
  rw [htop, finrank_top, Module.finrank_pi]
  simp

/-- `benchmarkB` has full row rank ($\mathrm{rank}(B) = 2$). -/
theorem benchmarkB_rank : benchmarkB.rank = 2 := by
  rcases benchmarkB_entries with ⟨hb00, _, hb02, hb10, _, hb12⟩
  have hker : LinearMap.ker benchmarkBᵀ.mulVecLin = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    have h0 : (benchmarkBᵀ *ᵥ v) 0 = 0 := congrFun hv 0
    have h2 : (benchmarkBᵀ *ᵥ v) 2 = 0 := congrFun hv 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      hb00, hb10, hb02, hb12, one_mul, zero_mul, add_zero, zero_add] at h0 h2
    ext i
    fin_cases i
    · exact h0
    · exact h2
  have hrk := LinearMap.finrank_range_add_finrank_ker benchmarkBᵀ.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_pi] at hrk
  have hTrk : benchmarkBᵀ.rank = 2 := by
    simpa [Matrix.rank] using hrk
  rwa [Matrix.rank_transpose] at hTrk

/-- For the benchmark system, $\dim \mathcal{V}_0 = \mathrm{rank}(B) = 2$. -/
theorem finrank_observableKrylov_benchmark_zero :
    Module.finrank ℝ (observableKrylov benchmarkA benchmarkB 0) = 2 := by
  rw [finrank_observableKrylov_zero_eq_rank, benchmarkB_rank]

/-- For the benchmark system, $\mathcal{V}_1 = \mathbb{R}^3$ and hence $\dim \mathcal{V}_1 = 3$. -/
theorem finrank_observableKrylov_benchmark_one :
    Module.finrank ℝ (observableKrylov benchmarkA benchmarkB 1) = 3 := by
  rcases benchmarkA_entries with ⟨ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22⟩
  rcases benchmarkB_entries with ⟨hb00, hb01, hb02, hb10, hb11, hb12⟩
  have htop : observableKrylov benchmarkA benchmarkB 1 = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hv0 : ((benchmarkAᵀ) ^ 0 * benchmarkBᵀ) *ᵥ ![1, 0] ∈
        observableKrylov benchmarkA benchmarkB 1 :=
      pow_transpose_mul_transpose_mulVec_mem_observableKrylov benchmarkA benchmarkB (by decide) _
    have hv1 : ((benchmarkAᵀ) ^ 1 * benchmarkBᵀ) *ᵥ ![1, 0] ∈
        observableKrylov benchmarkA benchmarkB 1 :=
      pow_transpose_mul_transpose_mulVec_mem_observableKrylov benchmarkA benchmarkB (by decide) _
    have hv2 : ((benchmarkAᵀ) ^ 0 * benchmarkBᵀ) *ᵥ ![0, 1] ∈
        observableKrylov benchmarkA benchmarkB 1 :=
      pow_transpose_mul_transpose_mulVec_mem_observableKrylov benchmarkA benchmarkB (by decide) _
    have hcomb : w = (2 * w 0 - w 1) • (((benchmarkAᵀ) ^ 0 * benchmarkBᵀ) *ᵥ ![1, 0]) +
        (w 1 - w 0) • (((benchmarkAᵀ) ^ 1 * benchmarkBᵀ) *ᵥ ![1, 0]) +
        w 2 • (((benchmarkAᵀ) ^ 0 * benchmarkBᵀ) *ᵥ ![0, 1]) := by
      ext i
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
         simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one,
           Matrix.one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two,
           Matrix.mul_apply, Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
           ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22,
           hb00, hb01, hb02, hb10, hb11, hb12];
         ring)
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hv0)
      (Submodule.smul_mem _ _ hv1)) (Submodule.smul_mem _ _ hv2)
  rw [htop, finrank_top, Module.finrank_pi]
  simp

/-- The benchmark system has stabilization index $r = 1 < n - 1 = 2$. -/
theorem stabilizationIndex_benchmark :
    stabilizationIndex benchmarkA benchmarkB = 1 := by
  symm
  apply stabilizationIndex_unique benchmarkA benchmarkB
  · simp [finrank_observableKrylov_benchmark_zero, finrank_observableKrylov_benchmark_one]
  · have h2le : Module.finrank ℝ (observableKrylov benchmarkA benchmarkB (1 + 1)) ≤ 3 :=
      finrank_observableKrylov_le_n benchmarkA benchmarkB (1 + 1)
    have h1le : Module.finrank ℝ (observableKrylov benchmarkA benchmarkB 1) ≤
        Module.finrank ℝ (observableKrylov benchmarkA benchmarkB (1 + 1)) :=
      finrank_observableKrylov_mono benchmarkA benchmarkB (by decide)
    rw [finrank_observableKrylov_benchmark_one] at h1le ⊢
    omega

/-- `benchmarkC` satisfies $B Q(A) = 0$ for `benchmarkA` and `benchmarkB`. -/
theorem evalMatrixPoly_benchmark :
    evalMatrixPoly benchmarkC benchmarkA benchmarkB = 0 := by
  rcases benchmarkA_entries with ⟨ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22⟩
  rcases benchmarkB_entries with ⟨hb00, hb01, hb02, hb10, hb11, hb12⟩
  rcases benchmarkC_entries with ⟨hc000, hc001, hc010, hc011, hc100, hc101, hc110, hc111⟩
  rw [evalMatrixPoly_eq_zero_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
     simp only [Matrix.sum_apply, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.mul_apply,
       hb00, hb01, hb02, hb10, hb11, hb12];
     rw [Fin.sum_univ_two];
     simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_succ, Matrix.one_mul,
       Fin.sum_univ_three, Matrix.mul_apply,
       ha00, ha01, ha02, ha10, ha11, ha12, ha20, ha21, ha22,
       hc000, hc001, hc010, hc011, hc100, hc101, hc110, hc111];
     norm_num)

/-- Every observable trajectory $y \in \mathcal{S}$ of the $n = 3, m = 2$ benchmark satisfies the
second-order ($r + 1 = 2 < 3 = n$) closed linear ODE
$\ddot{y}(t) = C_0 y(t) + C_1 \dot{y}(t)$. -/
theorem benchmark_minimal_order_ode
    {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ observableTrajectorySpace benchmarkA benchmarkB) (t : ℝ) :
    iteratedDeriv 2 y t =
      WithLp.toLp 2 (benchmarkC 0 *ᵥ (y t).ofLp + benchmarkC 1 *ᵥ (deriv y t).ofLp) := by
  have hBA :=
    (evalMatrixPoly_eq_zero_iff benchmarkC benchmarkA benchmarkB).mp evalMatrixPoly_benchmark
  have hode := iteratedDeriv_closure_of_matrix_closure hBA hy t
  rw [hode, Fin.sum_univ_two]
  ext i
  simp [iteratedDeriv_zero, iteratedDeriv_one]

end Benchmark

end Papers.arxiv_2603_20641
