module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A multiplicity theorem for
   a class of nonlocal elliptic equations involving even nonlinearities", arXiv:2607.17969,
   https://arxiv.org/abs/2607.17969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.Sobolev.Compactness
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.HolderEmbedding

/-!
# Function Spaces, Nonlinearity Class `\mathcal{A}`, and Weak Formulation for `(P)`

This module establishes the functional-analytic setting for Biagio Ricceri,
*"A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities"*
(`arXiv:2607.17969`), Section 1 (preliminaries before Theorem 1).

## Main declarations

* `DirichletH10`: the Dirichlet Sobolev space `H^1_0(\Omega)` on an open subset
  `\Omega \subseteq \mathbb{R}^n` equipped with the Dirichlet gradient inner product
  `\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}` and norm
  `\|u\| = (\int_\Omega |\nabla u(x)|^2\,dx)^{1/2}`.
* `DirichletH10.valLp`, `DirichletH10.gradLp`, `DirichletH10.norm_sq_eq_integral_grad_sq`,
  `DirichletH10.inner_eq_integral_grad`: canonical `L^2(\Omega)` value and gradient maps together
  with the integral identities for the Dirichlet norm and inner product.
* `DirichletH10.exists_poincare_const`, `DirichletH10.isCompactOperator_valLp`,
  `DirichletH10.subcriticalLp`, `DirichletH10.isCompactOperator_subcriticalLp`,
  `DirichletH10.morreyHolder1D`, `DirichletH10.morreySupBound`: Poincaré inequality, compact
  embeddings into `L^2(\Omega)` and subcritical `L^q(\Omega)`, and the one-dimensional Morrey
  supremum bound and weak-to-uniform convergence.
* `firstDirichletEigenvalue`, `firstDirichletEigenvalue_pos`,
  `firstDirichletEigenvalue_mul_integral_sq_le`: the principal Dirichlet eigenvalue
  `\lambda_1(\Omega)` and its variational lower bound.
* `IsCaratheodoryOn`, `primitive`, `InClassA`: Carathéodory nonlinearities, their primitives
  `F(x, t) = \int_0^t f(x, s)\,ds`, and the subcritical growth class `\mathcal{A}`.
* `primitiveScalar`, `IsWeakSolution`, `energyJ`, `energyPhi`: weak solutions of the nonlocal
  Dirichlet problem `(P)` and the associated energy functionals `J` and `\Phi`.

## Source correspondence

* `even.tex` lines 23–27: norm `\|u\|` on `H^1_0(\Omega)` and principal eigenvalue `\lambda_1`.
* `even.tex` lines 29–37: Carathéodory functions, primitive `F(x, t)`, and class `\mathcal{A}`.
* `even.tex` lines 38–51: problem `(P)`, weak solution definition, and functionals `J` and `\Phi`.

## Formalization Notes

* In `even.tex` line 43, the weak formulation prints `f(t, u(x))` and `g(t, u(x))` as a
  typographical slip for `f(x, u(x))` and `g(x, u(x))` matching display `(P)` on line 39; we
  formalize the spatial variable `x` as intended.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17969

open MeasureTheory TopologicalSpace Filter
open scoped InnerProductSpace ENNReal NNReal Topology BoundedContinuousFunction

/-! ### The Dirichlet Sobolev space `H^1_0(\Omega)` -/

/-- The homogeneous Dirichlet Sobolev space `H^1_0(\Omega)` on an open subset
`\Omega \subseteq \mathbb{R}^n`, endowed with the Dirichlet gradient inner product
`\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}`. -/
structure DirichletH10 {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) where
  /-- The underlying element of `TauCeti.W1p0`. -/
  toW1p0 : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2

namespace DirichletH10

section Algebraic

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- Two elements of `DirichletH10 Omega` are equal when their underlying `W^{1,2}_0` elements
agree. -/
@[ext]
theorem ext {u v : DirichletH10 Omega} (h : u.toW1p0 = v.toW1p0) : u = v := by
  cases u; cases v; congr

/-- Equality of `DirichletH10` elements is equivalent to equality of their `toW1p0` projections. -/
@[simp]
theorem toW1p0_inj {u v : DirichletH10 Omega} : u.toW1p0 = v.toW1p0 ↔ u = v :=
  ⟨ext, congrArg toW1p0⟩

theorem toW1p0_injective : Function.Injective (toW1p0 (Omega := Omega)) :=
  fun _ _ h ↦ ext h

instance : Zero (DirichletH10 Omega) := ⟨⟨0⟩⟩
instance : Add (DirichletH10 Omega) := ⟨fun u v ↦ ⟨u.toW1p0 + v.toW1p0⟩⟩
instance : Neg (DirichletH10 Omega) := ⟨fun u ↦ ⟨-u.toW1p0⟩⟩
instance : Sub (DirichletH10 Omega) := ⟨fun u v ↦ ⟨u.toW1p0 - v.toW1p0⟩⟩
instance : SMul ℕ (DirichletH10 Omega) := ⟨fun k u ↦ ⟨k • u.toW1p0⟩⟩
instance : SMul ℤ (DirichletH10 Omega) := ⟨fun k u ↦ ⟨k • u.toW1p0⟩⟩
instance : SMul ℝ (DirichletH10 Omega) := ⟨fun c u ↦ ⟨c • u.toW1p0⟩⟩

@[simp] theorem toW1p0_zero : (0 : DirichletH10 Omega).toW1p0 = 0 := rfl
@[simp] theorem toW1p0_add (u v : DirichletH10 Omega) :
    (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := rfl
@[simp] theorem toW1p0_neg (u : DirichletH10 Omega) : (-u).toW1p0 = -u.toW1p0 := rfl
@[simp] theorem toW1p0_sub (u v : DirichletH10 Omega) :
    (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := rfl
@[simp] theorem toW1p0_nsmul (k : ℕ) (u : DirichletH10 Omega) :
    (k • u).toW1p0 = k • u.toW1p0 := rfl
@[simp] theorem toW1p0_zsmul (k : ℤ) (u : DirichletH10 Omega) :
    (k • u).toW1p0 = k • u.toW1p0 := rfl
@[simp] theorem toW1p0_smul (c : ℝ) (u : DirichletH10 Omega) :
    (c • u).toW1p0 = c • u.toW1p0 := rfl

instance : AddCommGroup (DirichletH10 Omega) :=
  toW1p0_injective.addCommGroup _ toW1p0_zero toW1p0_add toW1p0_neg toW1p0_sub
    (fun u k ↦ toW1p0_nsmul k u) (fun u k ↦ toW1p0_zsmul k u)

instance : Module ℝ (DirichletH10 Omega) :=
  toW1p0_injective.module ℝ
    { toFun := toW1p0, map_zero' := toW1p0_zero, map_add' := toW1p0_add }
    toW1p0_smul

private def innerRaw (u v : DirichletH10 Omega) : ℝ :=
  ⟪TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2),
    TauCeti.W1p.gradient (v.toW1p0 : TauCeti.W1p volume Omega 2)⟫_ℝ

private lemma innerRaw_add_left (u v w : DirichletH10 Omega) :
    innerRaw (u + v) w = innerRaw u w + innerRaw v w := by
  simp only [innerRaw, toW1p0_add, Submodule.coe_add, TauCeti.W1p.gradient_add,
    _root_.inner_add_left]

private lemma innerRaw_smul_left (r : ℝ) (u v : DirichletH10 Omega) :
    innerRaw (r • u) v = r * innerRaw u v := by
  have hgrad : TauCeti.W1p.gradient ((r • u).toW1p0 : TauCeti.W1p volume Omega 2) =
      r • TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2) := by
    simp only [toW1p0_smul, Submodule.coe_smul, ← TauCeti.W1p.gradientL_apply, map_smul]
  simp only [innerRaw, hgrad, _root_.inner_smul_left, RCLike.conj_to_real]

end Algebraic

section Hilbert

variable {n : ℕ} [NeZero n] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
variable [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]

private lemma exists_poincare_raw :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ≤
        C * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))).mp
      (Fact.out : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    refine ⟨max (2 * R) 1, by positivity, fun u ↦ ?_⟩
    calc
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖
        ≤ 2 * R * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ :=
          TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball hR u.2
      _ ≤ max (2 * R) 1 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ := by
          gcongr
          exact le_max_left _ _

private def poincareConstRaw : ℝ :=
  (exists_poincare_raw (Omega := Omega)).choose

private lemma poincareConstRaw_pos : 0 < poincareConstRaw (Omega := Omega) :=
  (exists_poincare_raw (Omega := Omega)).choose_spec.1

private lemma norm_value_le_poincareConstRaw
    (u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume Omega 2)‖ ≤
      poincareConstRaw (Omega := Omega) *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega 2)‖ :=
  (exists_poincare_raw (Omega := Omega)).choose_spec.2 u

private lemma innerRaw_self_eq_zero_iff (u : DirichletH10 Omega) :
    innerRaw u u = 0 ↔ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simp only [innerRaw, inner_self_eq_zero] at hu
    have hval : TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) = 0 := by
      rw [← norm_le_zero_iff]
      calc
        ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2)‖
          ≤ poincareConstRaw (Omega := Omega) *
              ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ :=
            norm_value_le_poincareConstRaw u.toW1p0
        _ = 0 := by simp [hu]
    let z0 : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 := 0
    have hgrad0 : TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.gradient (z0 : TauCeti.W1p volume Omega 2) :=
      hu.trans (by rw [Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero])
    have hval0 : TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.value (z0 : TauCeti.W1p volume Omega 2) :=
      hval.trans (by rw [Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero])
    apply DirichletH10.ext
    exact Subtype.ext (TauCeti.W1p.ext hval0 hgrad0)
  · subst hu
    simp only [innerRaw, toW1p0_zero, Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply,
      map_zero, inner_zero_left]

/-- Inner product space core on `DirichletH10 Omega` induced by the Dirichlet gradient form. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ (DirichletH10 Omega) where
  inner := innerRaw
  conj_inner_symm u v := by
    simp only [innerRaw, starRingEnd_apply, star_trivial]
    exact real_inner_comm _ _
  re_inner_nonneg u := by
    simp only [innerRaw, RCLike.re_to_real]
    exact real_inner_self_nonneg
  definite u hu := (innerRaw_self_eq_zero_iff u).mp hu
  add_left := innerRaw_add_left
  smul_left u v r := by
    simp only [innerRaw_smul_left, starRingEnd_apply, star_trivial]

/-- Normed additive commutative group structure on `H^1_0(\Omega)` induced by the Dirichlet
gradient norm. -/
instance instNormedAddCommGroup : NormedAddCommGroup (DirichletH10 Omega) :=
  (innerCore (Omega := Omega)).toNormedAddCommGroup

/-- Real Hilbert space inner product structure on `H^1_0(\Omega)`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (DirichletH10 Omega) :=
  InnerProductSpace.ofCore (innerCore (Omega := Omega)).toCore

/-- Unfolding formula for the Dirichlet gradient inner product. -/
theorem inner_def (u v : DirichletH10 Omega) :
    ⟪u, v⟫_ℝ =
      ⟪TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2),
        TauCeti.W1p.gradient (v.toW1p0 : TauCeti.W1p volume Omega 2)⟫_ℝ := by
  change innerRaw u v = _
  rfl

/-- Additivity of the Dirichlet inner product in the first argument. -/
theorem inner_add_left (u v w : DirichletH10 Omega) :
    ⟪u + v, w⟫_ℝ = ⟪u, w⟫_ℝ + ⟪v, w⟫_ℝ :=
  innerRaw_add_left u v w

/-- Scalar homogeneity of the Dirichlet inner product in the first argument. -/
theorem inner_smul_left (r : ℝ) (u v : DirichletH10 Omega) :
    ⟪r • u, v⟫_ℝ = r * ⟪u, v⟫_ℝ :=
  innerRaw_smul_left r u v

/-- The Dirichlet norm on `H^1_0(\Omega)` equals the `L^2(\Omega)` norm of the weak gradient. -/
theorem norm_def (u : DirichletH10 Omega) :
    ‖u‖ = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ := by
  rw [norm_eq_sqrt_real_inner, inner_def, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Algebraic linear isomorphism between `DirichletH10 Omega` and `TauCeti.W1p0 volume Omega 2`. -/
def toW1p0LinearEquiv :
    DirichletH10 Omega ≃ₗ[ℝ]
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 where
  toFun := toW1p0
  invFun u := ⟨u⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' u v := toW1p0_add u v
  map_smul' c u := toW1p0_smul c u

/-- Continuous linear isomorphism between `DirichletH10 Omega` and `TauCeti.W1p0 volume Omega 2`. -/
def toW1p0Equiv :
    DirichletH10 Omega ≃L[ℝ]
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 where
  toLinearEquiv := toW1p0LinearEquiv
  continuous_toFun :=
    ((toW1p0LinearEquiv (Omega := Omega)).toLinearMap.mkContinuousOfExistsBound
      ⟨poincareConstRaw (Omega := Omega) + 1, fun u ↦ by
        calc
          ‖toW1p0LinearEquiv u‖ = ‖(u.toW1p0 : TauCeti.W1p volume Omega 2)‖ := rfl
          _ ≤ ‖TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ +
                ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ :=
              TauCeti.W1p.norm_le_norm_value_add_norm_gradient _
          _ ≤ poincareConstRaw (Omega := Omega) *
                ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ +
                ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ := by
              gcongr
              exact norm_value_le_poincareConstRaw u.toW1p0
          _ = (poincareConstRaw (Omega := Omega) + 1) * ‖u‖ := by
              rw [norm_def]
              ring⟩).continuous
  continuous_invFun :=
    ((toW1p0LinearEquiv (Omega := Omega)).symm.toLinearMap.mkContinuousOfExistsBound
      ⟨1, fun u ↦ by
        rw [one_mul, norm_def]
        exact TauCeti.W1p.norm_gradient_le (u : TauCeti.W1p volume Omega 2)⟩).continuous

@[simp]
theorem toW1p0Equiv_apply (u : DirichletH10 Omega) :
    (toW1p0Equiv (Omega := Omega)) u = u.toW1p0 := by
  rfl

@[simp]
theorem toW1p0Equiv_symm_apply
    (u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2) :
    (toW1p0Equiv (Omega := Omega)).symm u = ⟨u⟩ := by
  rfl

instance instCompleteSpace : CompleteSpace (DirichletH10 Omega) :=
  let e : UniformEquiv (DirichletH10 Omega)
      (TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2) :=
    { toEquiv := (toW1p0Equiv (Omega := Omega)).toEquiv
      uniformContinuous_toFun :=
        (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun :=
        (toW1p0Equiv (Omega := Omega)).symm.toContinuousLinearMap.uniformContinuous }
  e.completeSpace_iff.mpr inferInstance

/-- The canonical continuous linear embedding `H^1_0(\Omega) \to L^2(\Omega)`. -/
def valLp :
    DirichletH10 Omega →L[ℝ]
      Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
  TauCeti.W1p0.valueL.comp (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap

@[simp]
theorem valLp_apply (u : DirichletH10 Omega) :
    valLp u = TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) := by
  simp [valLp, TauCeti.W1p0.valueL_apply]

/-- The canonical continuous linear weak-gradient operator
`H^1_0(\Omega) \to L^2(\Omega; \mathbb{R}^n)`. -/
def gradLp :
    DirichletH10 Omega →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin n)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
  (TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume Omega 2).toSubmodule.subtypeL).comp
    (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap

@[simp]
theorem gradLp_apply (u : DirichletH10 Omega) :
    gradLp u = TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2) := by
  simp [gradLp, TauCeti.W1p.gradientL_apply]

/-- The squared Dirichlet norm equals the integral of the squared weak gradient over `\Omega`. -/
theorem norm_sq_eq_integral_grad_sq (u : DirichletH10 Omega) :
    ‖u‖ ^ 2 = ∫ x in Omega, ‖gradLp u x‖ ^ 2 := by
  rw [norm_def, gradLp_apply, TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]

/-- The Dirichlet inner product equals the integral of the pointwise gradient inner product. -/
theorem inner_eq_integral_grad (u v : DirichletH10 Omega) :
    ⟪u, v⟫_ℝ = ∫ x in Omega, ⟪gradLp u x, gradLp v x⟫_ℝ := by
  rw [inner_def, ← gradLp_apply, ← gradLp_apply, L2.inner_def]

/-- **Poincaré inequality on `H^1_0(\Omega)`**: there exists `C_P > 0` such that
`\|u\|_{L^2(\Omega)} \le C_P \|u\|_{H^1_0(\Omega)}` for all `u \in H^1_0(\Omega)`. -/
theorem exists_poincare_const :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ u : DirichletH10 Omega, ‖valLp u‖ ≤ C_P * ‖u‖ := by
  refine ⟨poincareConstRaw (Omega := Omega), poincareConstRaw_pos (Omega := Omega), fun u ↦ ?_⟩
  rw [valLp_apply, norm_def]
  exact norm_value_le_poincareConstRaw u.toW1p0

/-- **Rellich--Kondrachov compactness**: `valLp : H^1_0(\Omega) \to L^2(\Omega)` is a compact
linear operator on bounded open sets. -/
theorem isCompactOperator_valLp : IsCompactOperator (valLp (Omega := Omega)) :=
  (TauCeti.W1p0.isCompactOperator_valueL (p := 2) (by simp) Fact.out).comp_clm
    (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap

omit [NeZero n] in
private lemma subcritical_exp_aux {q : ℝ≥0∞}
    (hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹) :
    (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ := by
  simpa only [finrank_euclideanSpace_fin] using hpq

/-- Subcritical Sobolev embedding `H^1_0(\Omega) \to L^q(\Omega)` for `1 \le q < \infty` with
`2^{-1} < q^{-1} + n^{-1}`. -/
def subcriticalLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹) :
    DirichletH10 Omega →L[ℝ]
      Lp ℝ q ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
  (TauCeti.W1p0.subcriticalEmbeddingL (p := 2) (by simp) hq (subcritical_exp_aux hpq) Fact.out).comp
    (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap

/-- Almost everywhere on `\Omega`, `subcriticalLp` agrees with `valLp`. -/
theorem subcriticalLp_ae_eq_valLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹) (u : DirichletH10 Omega) :
    subcriticalLp hq hpq u =ᵐ[volume.restrict Omega] valLp u := by
  rw [valLp_apply]
  exact TauCeti.W1p0.coeFn_subcriticalEmbeddingL (p := 2) (by simp) hq (subcritical_exp_aux hpq)
    Fact.out u.toW1p0

/-- Every element of `H^1_0(\Omega)` has value in `L^q(\Omega)` for subcritical `q`. -/
theorem memLp_valLp_of_subcritical {q : ℝ≥0∞} (hq : q ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹) (u : DirichletH10 Omega) :
    MemLp (valLp u : EuclideanSpace ℝ (Fin n) → ℝ) q (volume.restrict Omega) := by
  rw [valLp_apply]
  exact TauCeti.W1p0.memLp_value_of_subcritical (p := 2) (by simp) hq (subcritical_exp_aux hpq)
    Fact.out u.toW1p0

/-- **Subcritical Rellich--Kondrachov compactness**: `subcriticalLp : H^1_0(\Omega) \to L^q(\Omega)`
is a compact linear operator for `1 \le q < \infty` with `2^{-1} < q^{-1} + n^{-1}`. -/
theorem isCompactOperator_subcriticalLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < q⁻¹ + (n : ℝ≥0∞)⁻¹) :
    IsCompactOperator (subcriticalLp (Omega := Omega) hq hpq) :=
  (TauCeti.W1p0.isCompactOperator_subcriticalEmbeddingL (p := 2) (by simp) hq
    (subcritical_exp_aux hpq) Fact.out).comp_clm
    (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap

end Hilbert

/-! ### One-dimensional Morrey embedding (`n = 1`) -/

section Morrey1D

variable {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
variable [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))]

private theorem factOneLeCoeTwo : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

attribute [local instance] factOneLeCoeTwo

private lemma one_lt_two_finrank :
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) < (2 : ℝ≥0) := by
  simp only [finrank_euclideanSpace_fin, Nat.cast_one]
  norm_num

private def w1p0CongrAux :
    ∀ {p q : ℝ≥0∞} (_ : Fact (1 ≤ p)) (_ : Fact (1 ≤ q)), p = q →
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega p →L[ℝ]
        TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega q
  | _, _, _, _, rfl => ContinuousLinearMap.id ℝ _

omit [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))] in
private lemma w1p0CongrAux_value :
    ∀ {p q : ℝ≥0∞} (hp : Fact (1 ≤ p)) (hq : Fact (1 ≤ q)) (h : p = q)
      (u : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega p),
      (TauCeti.W1p.value ((w1p0CongrAux hp hq h u :
          TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega q) :
        TauCeti.W1p volume Omega q) : EuclideanSpace ℝ (Fin 1) → ℝ) =
      (TauCeti.W1p.value (u : TauCeti.W1p volume Omega p) : EuclideanSpace ℝ (Fin 1) → ℝ)
  | _, _, _, _, rfl, _ => rfl

private def castW1p0Two (Omega : Opens (EuclideanSpace ℝ (Fin 1))) :
    TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega 2 →L[ℝ]
      TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega ((2 : ℝ≥0) : ℝ≥0∞) :=
  w1p0CongrAux inferInstance factOneLeCoeTwo ENNReal.coe_two.symm

private def extendToTop1D (u : DirichletH10 Omega) :
    TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin 1))) ⊤ ((2 : ℝ≥0) : ℝ≥0∞) :=
  (TauCeti.W1p0.extendByZeroL (Omega := Omega) (p := ((2 : ℝ≥0) : ℝ≥0∞)) (le_top : Omega ≤ ⊤)
    (castW1p0Two Omega u.toW1p0) : TauCeti.W1p volume ⊤ ((2 : ℝ≥0) : ℝ≥0∞))

/-- In dimension `n = 1`, extending by zero to `\mathbb{R}` and applying Morrey's embedding yields
a continuous linear map `H^1_0(\Omega) \to C^{0, 1/2}(\mathbb{R})`. -/
def morreyHolder1D :
    DirichletH10 Omega →L[ℝ]
      TauCeti.HolderSpace
        (1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) / (2 : ℝ≥0))
        (EuclideanSpace ℝ (Fin 1)) ℝ :=
  (TauCeti.W1p.morreyEmbedding (mu := volume) one_lt_two_finrank).comp
    ((TauCeti.w1p0Submodule volume ⊤ ((2 : ℝ≥0) : ℝ≥0∞)).toSubmodule.subtypeL.comp
      ((TauCeti.W1p0.extendByZeroL (Omega := Omega) (p := ((2 : ℝ≥0) : ℝ≥0∞))
        (le_top : Omega ≤ ⊤)).comp
        ((castW1p0Two Omega).comp (toW1p0Equiv (Omega := Omega)).toContinuousLinearMap)))

private lemma morreyHolder1D_apply_eq (u : DirichletH10 Omega) :
    morreyHolder1D u =
      TauCeti.W1p.morreyEmbedding (mu := volume) one_lt_two_finrank (extendToTop1D u) := by
  simp only [morreyHolder1D, extendToTop1D, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toW1p0Equiv_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype]

/-- The `1`-dimensional Morrey representative agrees almost everywhere on `\Omega` with
`valLp u`. -/
theorem valLp_ae_eq_morreyHolder1D (u : DirichletH10 Omega) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
      valLp u x = morreyHolder1D u x := by
  let uCoe : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega
      ((2 : ℝ≥0) : ℝ≥0∞) := castW1p0Two Omega u.toW1p0
  have h1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
      TauCeti.W1p.value (extendToTop1D u) x = morreyHolder1D u x := by
    rw [morreyHolder1D_apply_eq]
    exact (ae_restrict_iff' Omega.isOpen.measurableSet).mpr
      ((TauCeti.W1p.value_ae_eq_morreyEmbedding (mu := volume) one_lt_two_finrank
        (extendToTop1D u)).mono fun x hx _ ↦ hx)
  have h2 := TauCeti.W1p0.value_extendByZeroL (mu := volume) (Omega := Omega)
    (p := ((2 : ℝ≥0) : ℝ≥0∞)) (le_top : Omega ≤ ⊤) uCoe
  have hle_meas :
      (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega ≤ volume.restrict Set.univ :=
    Measure.restrict_mono (Set.subset_univ _) le_rfl
  have hae_le : ae ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) ≤
      ae (volume.restrict Set.univ) := fun _ hs ↦
    nonpos_iff_eq_zero.mp ((hle_meas _).trans hs.le)
  have h2_ae : TauCeti.W1p.value (extendToTop1D u) =ᵐ[volume.restrict Omega]
      TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        Omega.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
        (TauCeti.W1p.value (uCoe : TauCeti.W1p volume Omega ((2 : ℝ≥0) : ℝ≥0∞))) :=
    Filter.EventuallyEq.filter_mono (Lp.ext_iff.mp h2) hae_le
  have h3 : (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      Omega.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
      (TauCeti.W1p.value (uCoe : TauCeti.W1p volume Omega ((2 : ℝ≥0) : ℝ≥0∞))) :
        EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[volume.restrict Omega]
      TauCeti.W1p.value (uCoe : TauCeti.W1p volume Omega ((2 : ℝ≥0) : ℝ≥0∞)) := by
    have h3_univ := TauCeti.coeFn_extendByZeroLpₗᵢ ℝ
      Omega.isOpen.measurableSet.nullMeasurableSet (Set.subset_univ _)
      (TauCeti.W1p.value (uCoe : TauCeti.W1p volume Omega ((2 : ℝ≥0) : ℝ≥0∞)))
    filter_upwards [Filter.EventuallyEq.filter_mono h3_univ hae_le,
      ae_restrict_mem Omega.isOpen.measurableSet] with x hx hmem
    rw [hx, Set.indicator_of_mem hmem]
  have h4 : (TauCeti.W1p.value (uCoe : TauCeti.W1p volume Omega ((2 : ℝ≥0) : ℝ≥0∞)) :
      EuclideanSpace ℝ (Fin 1) → ℝ) =
      (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 1) → ℝ) :=
    w1p0CongrAux_value inferInstance factOneLeCoeTwo ENNReal.coe_two.symm u.toW1p0
  filter_upwards [h1, h2_ae, h3] with x hx1 hx2 hx3
  rw [valLp_apply, ← h4, ← hx3, ← hx2, hx1]

/-- **One-dimensional Morrey supremum bound (`n = 1`)**: there exists `C_\infty \ge 0` such that
`|u(x)| \le C_\infty \|u\|` almost everywhere on `\Omega` for every `u \in H^1_0(\Omega)`. -/
theorem morreySupBound :
    ∃ C_inf : ℝ, 0 ≤ C_inf ∧ ∀ u : DirichletH10 Omega,
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
        |valLp u x| ≤ C_inf * ‖u‖ := by
  refine ⟨‖morreyHolder1D (Omega := Omega)‖, norm_nonneg _, fun u ↦ ?_⟩
  filter_upwards [valLp_ae_eq_morreyHolder1D u] with x hx
  rw [hx, ← Real.norm_eq_abs]
  exact (TauCeti.HolderSpace.norm_apply_le (morreyHolder1D u) x).trans
    ((morreyHolder1D (Omega := Omega)).le_opNorm u)

private lemma morreyHolder1D_eq_zero_of_not_mem_closure (u : DirichletH10 Omega)
    {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x ∉ closure (Omega : Set (EuclideanSpace ℝ (Fin 1)))) :
    (morreyHolder1D u) x = 0 := by
  by_contra hne
  have hopen : IsOpen ((closure (Omega : Set (EuclideanSpace ℝ (Fin 1))))ᶜ ∩
      {z | (morreyHolder1D u) z ≠ 0}) :=
    isClosed_closure.isOpen_compl.inter
      ((TauCeti.HolderSpace.continuous (morreyHolder1D u)).isOpen_preimage _ isOpen_ne)
  have hpos : 0 < volume ((closure (Omega : Set (EuclideanSpace ℝ (Fin 1))))ᶜ ∩
      {z | (morreyHolder1D u) z ≠ 0}) :=
    hopen.measure_pos volume ⟨x, hx, hne⟩
  let uCoe : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 1))) Omega
      ((2 : ℝ≥0) : ℝ≥0∞) := castW1p0Two Omega u.toW1p0
  have hae1 : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      z ∉ (Omega : Set (EuclideanSpace ℝ (Fin 1))) →
      TauCeti.W1p.value (extendToTop1D u) z = 0 :=
    TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl (mu := volume) (Omega := Omega)
      (p := ((2 : ℝ≥0) : ℝ≥0∞)) uCoe
  have hae1_null : volume {z | z ∉ (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∧
      TauCeti.W1p.value (extendToTop1D u) z ≠ 0} = 0 := by
    rw [ae_iff] at hae1
    simpa only [Classical.not_imp] using hae1
  have hae2 : TauCeti.W1p.value (extendToTop1D u) =ᵐ[volume] morreyHolder1D u := by
    rw [morreyHolder1D_apply_eq]
    exact TauCeti.W1p.value_ae_eq_morreyEmbedding (mu := volume) one_lt_two_finrank
      (extendToTop1D u)
  have hsub : ((closure (Omega : Set (EuclideanSpace ℝ (Fin 1))))ᶜ ∩
      {z | (morreyHolder1D u) z ≠ 0}) ⊆
      {z | TauCeti.W1p.value (extendToTop1D u) z ≠ (morreyHolder1D u) z} ∪
      {z | z ∉ (Omega : Set (EuclideanSpace ℝ (Fin 1))) ∧
        TauCeti.W1p.value (extendToTop1D u) z ≠ 0} := by
    intro z ⟨hz1, hz2⟩
    by_cases hzv : TauCeti.W1p.value (extendToTop1D u) z = (morreyHolder1D u) z
    · right
      exact ⟨fun hOm ↦ hz1 (subset_closure hOm), by rw [hzv]; exact hz2⟩
    · left
      exact hzv
  have hnull : volume ((closure (Omega : Set (EuclideanSpace ℝ (Fin 1))))ᶜ ∩
      {z | (morreyHolder1D u) z ≠ 0}) = 0 :=
    measure_mono_null hsub (measure_union_null hae2 hae1_null)
  exact hpos.ne' hnull

private lemma weaklyConvergent_norm_bdd {uSeq : ℕ → DirichletH10 Omega}
    {u : DirichletH10 Omega}
    (hw : ∀ φ : StrongDual ℝ (DirichletH10 Omega),
      Tendsto (fun k ↦ φ (uSeq k)) atTop (𝓝 (φ u))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖morreyHolder1D (uSeq k)‖ ≤ M := by
  have hpoint : ∀ w : DirichletH10 Omega, ∃ C : ℝ, ∀ k : ℕ,
      ‖(InnerProductSpace.toDual ℝ (DirichletH10 Omega) (uSeq k)) w‖ ≤ C := by
    intro w
    obtain ⟨C, hC⟩ :=
      (Metric.isBounded_range_of_tendsto _ (hw (InnerProductSpace.toDual ℝ _ w))).subset_closedBall
        0
    refine ⟨C, fun k ↦ ?_⟩
    have hsymm : (InnerProductSpace.toDual ℝ (DirichletH10 Omega) (uSeq k)) w =
        (InnerProductSpace.toDual ℝ (DirichletH10 Omega) w) (uSeq k) := by
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      exact real_inner_comm _ _
    rw [hsymm]
    simpa [dist_zero_right] using hC (Set.mem_range_self k)
  obtain ⟨M₀, hM₀⟩ := banach_steinhaus hpoint
  refine ⟨‖morreyHolder1D (Omega := Omega)‖ * max M₀ 0, by positivity, fun k ↦ ?_⟩
  have h1 := hM₀ k
  rw [LinearIsometryEquiv.norm_map] at h1
  exact ((morreyHolder1D (Omega := Omega)).le_opNorm (uSeq k)).trans
    (mul_le_mul_of_nonneg_left (h1.trans (le_max_left _ _)) (norm_nonneg _))

private lemma morreyHolder1D_ball_precompact {R M : ℝ} (hM : 0 ≤ M)
    {uSeq : ℕ → DirichletH10 Omega} (hbdd : ∀ k : ℕ, ‖morreyHolder1D (uSeq k)‖ ≤ M) :
    IsCompact (closure (Set.range fun k : ℕ ↦
      ((morreyHolder1D (uSeq k)).toBoundedContinuousFunction.compContinuous
        ⟨Subtype.val, continuous_subtype_val⟩ :
          BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ℝ))) := by
  have _ : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℝ) M)
    (isCompact_closedBall 0 M) _ ?_ ?_
  · rintro _ x ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.compContinuous_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact (TauCeti.HolderSpace.norm_apply_le (morreyHolder1D (uSeq k)) x.val).trans (hbdd k)
  · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_)
    let α : ℝ≥0 := 1 - (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ≥0) / (2 : ℝ≥0)
    have hα_pos : (0 : ℝ) < (α : ℝ) := by
      dsimp [α]
      simp only [finrank_euclideanSpace_fin, Nat.cast_one]
      norm_num
    refine ⟨(ε / (M + 1)) ^ ((α : ℝ)⁻¹), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    intro x y hy ⟨_, ⟨k, rfl⟩⟩
    have hholder := TauCeti.HolderSpace.holderWith_nnnorm (morreyHolder1D (uSeq k))
    have hdist : dist ((morreyHolder1D (uSeq k)).toBoundedContinuousFunction x.val)
        ((morreyHolder1D (uSeq k)).toBoundedContinuousFunction y.val) ≤
        M * dist x y ^ (α : ℝ) := by
      simp only [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      refine (hholder.dist_le x.val y.val).trans ?_
      rw [coe_nnNorm]
      exact mul_le_mul_of_nonneg_right (hbdd k) (Real.rpow_nonneg dist_nonneg _)
    have hpow : dist x y ^ (α : ℝ) < ε / (M + 1) := by
      have := Real.rpow_lt_rpow dist_nonneg hy hα_pos
      rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne',
        Real.rpow_one] at this
    calc
      dist ((morreyHolder1D (uSeq k)).toBoundedContinuousFunction x.val)
          ((morreyHolder1D (uSeq k)).toBoundedContinuousFunction y.val) ≤
        M * dist x y ^ (α : ℝ) := hdist
      _ ≤ (M + 1) * dist x y ^ (α : ℝ) := by gcongr; linarith
      _ < (M + 1) * (ε / (M + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ _ (by positivity)

private lemma norm_sub_morreyHolder1D_eq_restrict {R : ℝ}
    (hcl : closure (Omega : Set (EuclideanSpace ℝ (Fin 1))) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)
    (v w : DirichletH10 Omega) :
    ‖(morreyHolder1D v).toBoundedContinuousFunction -
        (morreyHolder1D w).toBoundedContinuousFunction‖ =
      ‖((morreyHolder1D v).toBoundedContinuousFunction.compContinuous
          ⟨Subtype.val, continuous_subtype_val⟩ :
            BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ℝ) -
        ((morreyHolder1D w).toBoundedContinuousFunction.compContinuous
          ⟨Subtype.val, continuous_subtype_val⟩ :
            BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ℝ)‖ := by
  apply le_antisymm
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R
    · exact BoundedContinuousFunction.norm_coe_le_norm
        (((morreyHolder1D v).toBoundedContinuousFunction.compContinuous
            ⟨Subtype.val, continuous_subtype_val⟩ :
              BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ℝ) -
          ((morreyHolder1D w).toBoundedContinuousFunction.compContinuous
            ⟨Subtype.val, continuous_subtype_val⟩ :
              BoundedContinuousFunction (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) ℝ))
        (⟨z, hz⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R)
    · have hz_cl : z ∉ closure (Omega : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦ hz (hcl h)
      have hv0 : (morreyHolder1D v).toBoundedContinuousFunction z = 0 := by
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        exact morreyHolder1D_eq_zero_of_not_mem_closure v hz_cl
      have hw0 : (morreyHolder1D w).toBoundedContinuousFunction z = 0 := by
        rw [TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        exact morreyHolder1D_eq_zero_of_not_mem_closure w hz_cl
      simp [hv0, hw0]
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg _)]
    intro z
    exact BoundedContinuousFunction.norm_coe_le_norm
      ((morreyHolder1D v).toBoundedContinuousFunction -
        (morreyHolder1D w).toBoundedContinuousFunction) z.val

/-- In dimension `n = 1`, any weakly convergent sequence in `H^1_0(\Omega)` has Morrey
representatives converging uniformly on `\mathbb{R}`. -/
theorem morrey_tendsto_of_weaklyConvergent {uSeq : ℕ → DirichletH10 Omega}
    {u : DirichletH10 Omega}
    (hw : ∀ φ : StrongDual ℝ (DirichletH10 Omega),
      Tendsto (fun k ↦ φ (uSeq k)) atTop (𝓝 (φ u))) :
    Tendsto (fun k ↦ (morreyHolder1D (uSeq k)).toBoundedContinuousFunction) atTop
      (𝓝 (morreyHolder1D u).toBoundedContinuousFunction) := by
  classical
  obtain ⟨M, hM_nonneg, hholder_norm⟩ := weaklyConvergent_norm_bdd hw
  obtain ⟨R, hR_ball⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin 1))).mp
      (Fact.out : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 R
  have hclosure_sub_K : closure (Omega : Set (EuclideanSpace ℝ (Fin 1))) ⊆ K :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr
      (hR_ball.trans Metric.ball_subset_closedBall)
  let restrictK : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ →
      BoundedContinuousFunction K ℝ :=
    fun f ↦ f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  let fSeq : ℕ → BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
    fun k ↦ (morreyHolder1D (uSeq k)).toBoundedContinuousFunction
  let gSeq : ℕ → BoundedContinuousFunction K ℝ := fun k ↦ restrictK (fSeq k)
  have hcomp_range : IsCompact (closure (Set.range gSeq)) :=
    morreyHolder1D_ball_precompact hM_nonneg hholder_norm
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨wK, _, ms, hms, hconv⟩ :=
    hcomp_range.tendsto_subseq (fun k ↦ subset_closure (Set.mem_range_self (ns k)))
  refine ⟨ms, ?_⟩
  let fLim : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 1)) ℝ :=
    (morreyHolder1D u).toBoundedContinuousFunction
  have hwK_eq : wK = restrictK fLim := by
    have hwK_on_omega : ∀ x : K, x.val ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1))) →
        wK x = (morreyHolder1D u) x.val := by
      have hbdd_om : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))) := Fact.out
      have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hbdd_om.measure_lt_top⟩
      let wExt : EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun z ↦ if hz : z ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1))) then
          wK ⟨z, hclosure_sub_K (subset_closure hz)⟩ else 0
      have hwExt_on : ∀ {z : EuclideanSpace ℝ (Fin 1)}
          (hz : z ∈ (Omega : Set (EuclideanSpace ℝ (Fin 1)))),
          wExt z = wK ⟨z, hclosure_sub_K (subset_closure hz)⟩ := by
        intro z hz
        simp only [wExt, hz, ↓reduceDIte]
      have hwExt_meas : AEStronglyMeasurable wExt
          ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) := by
        have heq_on : Set.EqOn
            (Function.extend Subtype.val (fun z : K ↦ wK z) (fun _ ↦ (0 : ℝ))) wExt Omega := by
          intro z hz
          rw [hwExt_on hz]
          exact Subtype.val_injective.extend_apply (fun y : K ↦ wK y) (fun _ ↦ (0 : ℝ))
            ⟨z, hclosure_sub_K (subset_closure hz)⟩
        have hm : Measurable
            (Function.extend Subtype.val (fun z : K ↦ wK z) (fun _ ↦ (0 : ℝ))) :=
          (MeasurableEmbedding.subtype_coe
            Metric.isClosed_closedBall.measurableSet).measurable_extend
            wK.continuous.measurable measurable_const
        exact hm.aestronglyMeasurable.congr
          ((ae_restrict_iff' Omega.isOpen.measurableSet).mpr
            (Filter.Eventually.of_forall fun z hz ↦ heq_on hz))
      have hinner_eq : ∀ g : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega),
          ∫ x in Omega, wExt x * g x = ⟪valLp u, g⟫_ℝ := by
        intro g
        have hw1 : Tendsto (fun k ↦ ⟪valLp (uSeq (ns (ms k))), g⟫_ℝ) atTop (𝓝 ⟪valLp u, g⟫_ℝ) := by
          let ψ : StrongDual ℝ (DirichletH10 Omega) := (innerSL ℝ g).comp valLp
          have hw1' : Tendsto (fun k ↦ ⟪valLp (uSeq (ns (ms k))), g⟫_ℝ) atTop (𝓝 (ψ u)) := by
            refine ((hw ψ).comp (hns.comp hms.tendsto_atTop)).congr fun k ↦ ?_
            simp only [Function.comp_apply, ψ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
            exact real_inner_comm _ _
          have hlim : ψ u = ⟪valLp u, g⟫_ℝ := by
            simp only [ψ, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
            exact real_inner_comm _ _
          rwa [hlim] at hw1'
        have hw2 : Tendsto (fun k ↦ ⟪valLp (uSeq (ns (ms k))), g⟫_ℝ) atTop
            (𝓝 (∫ x in Omega, wExt x * g x)) := by
          have heq_int : ∀ k : ℕ, ⟪valLp (uSeq (ns (ms k))), g⟫_ℝ =
              ∫ x in Omega, fSeq (ns (ms k)) x * g x := by
            intro k
            rw [L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [valLp_ae_eq_morreyHolder1D (uSeq (ns (ms k)))] with x hx
            simp only [fSeq, TauCeti.HolderSpace.toBoundedContinuousFunction_apply, hx,
              RCLike.inner_apply, conj_trivial, mul_comm]
          simp_rw [heq_int]
          have hdom : Integrable (fun x ↦ M * ‖g x‖)
              ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) :=
            ((Lp.memLp g).integrable one_le_two).norm.const_mul M
          refine tendsto_integral_of_dominated_convergence (fun x ↦ M * ‖g x‖)
            (fun k ↦ ((fSeq (ns (ms k))).continuous.aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable g)))
            hdom
            (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_) ?_
          · rw [Real.norm_eq_abs, abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            simp only [fSeq, TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
            exact (TauCeti.HolderSpace.norm_apply_le (morreyHolder1D (uSeq (ns (ms k)))) x).trans
              (hholder_norm (ns (ms k)))
          · filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
            have hzK : x ∈ K := hclosure_sub_K (subset_closure hx)
            have hpt := ((BoundedContinuousFunction.evalCLM ℝ (⟨x, hzK⟩ : K)).continuous.tendsto
              wK).comp hconv
            have hpt' : Tendsto (fun k ↦ fSeq (ns (ms k)) x) atTop (𝓝 (wExt x)) := by
              rw [hwExt_on hx]
              exact hpt
            exact hpt'.mul_const (g x)
        exact tendsto_nhds_unique hw2 hw1
      have hwExt_memLp : MemLp wExt 2 (volume.restrict Omega) := by
        refine MemLp.of_bound hwExt_meas ‖wK‖ ?_
        filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
        rw [hwExt_on hx]
        exact wK.norm_coe_le_norm _
      let wLp : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) :=
        hwExt_memLp.toLp wExt
      have hwLp_eq : wLp = valLp u := by
        apply ext_inner_right ℝ
        intro g
        rw [L2.inner_def, ← hinner_eq g]
        refine integral_congr_ae ?_
        filter_upwards [hwExt_memLp.coeFn_toLp] with x hx
        rw [hx]
        simp only [RCLike.inner_apply, conj_trivial]
        exact mul_comm _ _
      have hae_eq : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
          wExt x = (morreyHolder1D u) x := by
        filter_upwards [hwExt_memLp.coeFn_toLp, Lp.ext_iff.mp hwLp_eq,
          valLp_ae_eq_morreyHolder1D u] with x hx1 hx2 hx3
        rw [← hx1, hx2, hx3]
      intro x hx
      by_contra hne
      have hwExt_contOn : ContinuousOn wExt (Omega : Set (EuclideanSpace ℝ (Fin 1))) := by
        let fOm : Omega → ℝ := fun y ↦ wK ⟨y.val, hclosure_sub_K (subset_closure y.property)⟩
        have hsub_cont : Continuous fOm :=
          wK.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
        have hext_contOn : ContinuousOn
            (Function.extend Subtype.val fOm (fun _ ↦ (0 : ℝ)))
            (Omega : Set (EuclideanSpace ℝ (Fin 1))) := by
          have hemb := Omega.isOpen.isOpenEmbedding_subtypeVal
          have hcomp : Continuous ((Function.extend Subtype.val fOm (fun _ ↦ (0 : ℝ))) ∘
              (Subtype.val : Omega → EuclideanSpace ℝ (Fin 1))) :=
            hsub_cont.congr fun w ↦
              (Function.comp_apply.trans
                (Subtype.val_injective.extend_apply fOm (fun _ ↦ (0 : ℝ)) w)).symm
          intro y hy
          exact (hemb.continuousAt_iff.mp (hcomp.continuousAt (x := ⟨y, hy⟩))).continuousWithinAt
        refine hext_contOn.congr fun y hy ↦ ?_
        rw [hwExt_on hy]
        exact (Subtype.val_injective.extend_apply fOm (fun _ ↦ (0 : ℝ)) ⟨y, hy⟩).symm
      have hopen : IsOpen ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩
          {z | wExt z ≠ (morreyHolder1D u) z}) :=
        (hwExt_contOn.prodMk
          (TauCeti.HolderSpace.continuous (morreyHolder1D u)).continuousOn).isOpen_inter_preimage
          Omega.isOpen (isClosed_diagonal (X := ℝ)).isOpen_compl
      have hpos : 0 < (volume.restrict Omega)
          ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {z | wExt z ≠ (morreyHolder1D u) z}) := by
        rw [Measure.restrict_apply hopen.measurableSet,
          Set.inter_eq_left.mpr Set.inter_subset_left]
        refine hopen.measure_pos volume ⟨x.val, hx, ?_⟩
        change wExt x.val ≠ (morreyHolder1D u) x.val
        rwa [hwExt_on hx]
      have hnull : (volume.restrict Omega)
          ((Omega : Set (EuclideanSpace ℝ (Fin 1))) ∩ {z | wExt z ≠ (morreyHolder1D u) z}) = 0 :=
        measure_mono_null (fun z hz ↦ hz.2) hae_eq
      exact hpos.ne' hnull
    have hwK_compl : ∀ x : K, x.val ∉ closure (Omega : Set (EuclideanSpace ℝ (Fin 1))) →
        wK x = 0 := by
      intro x hx
      have hpt := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto wK).comp hconv
      have hconst : (fun k ↦ gSeq (ns (ms k)) x) = fun _ ↦ (0 : ℝ) := by
        ext k
        simp only [gSeq, restrictK, BoundedContinuousFunction.compContinuous_apply, fSeq,
          TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        exact morreyHolder1D_eq_zero_of_not_mem_closure (uSeq (ns (ms k))) hx
      have hpt' : Tendsto (fun k ↦ gSeq (ns (ms k)) x) atTop (𝓝 (wK x)) := hpt
      rw [hconst] at hpt'
      exact tendsto_nhds_unique hpt' tendsto_const_nhds
    ext x
    by_cases hx : x.val ∈ closure (Omega : Set (EuclideanSpace ℝ (Fin 1)))
    · have heq_pre : Set.EqOn wK (restrictK fLim)
          (Subtype.val ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin 1)))) := by
        intro y hy
        simp only [restrictK, BoundedContinuousFunction.compContinuous_apply, fLim,
          TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
        exact hwK_on_omega y hy
      have hcl_pre : x ∈ closure (Subtype.val ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin 1)))) := by
        rw [mem_closure_iff] at hx ⊢
        intro U hU hxU
        obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
        subst hVU
        obtain ⟨z, hzV, hzOm⟩ := hx V hV hxU
        exact ⟨⟨z, hclosure_sub_K (subset_closure hzOm)⟩, hzV, hzOm⟩
      exact heq_pre.closure wK.continuous (restrictK fLim).continuous hcl_pre
    · rw [hwK_compl x hx]
      simp only [restrictK, BoundedContinuousFunction.compContinuous_apply, fLim,
        TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact (morreyHolder1D_eq_zero_of_not_mem_closure u hx).symm
  rw [tendsto_iff_norm_sub_tendsto_zero] at hconv ⊢
  refine hconv.congr fun k ↦ ?_
  rw [hwK_eq]
  exact (norm_sub_morreyHolder1D_eq_restrict hclosure_sub_K (uSeq (ns (ms k))) u).symm

end Morrey1D

end DirichletH10

/-! ### Principal Dirichlet eigenvalue `\lambda_1(\Omega)` -/

/-- The first Dirichlet eigenvalue `\lambda_1(\Omega)` of `-\Delta` on
`\Omega \subseteq \mathbb{R}^n`, defined as the Rayleigh-quotient infimum
`\inf_{u \in H^1_0(\Omega) \setminus \{0\}} \|u\|^2 / \int_\Omega |u(x)|^2\,dx`. -/
def firstDirichletEigenvalue {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {r : ℝ | ∃ u : DirichletH10 Omega, u ≠ 0 ∧
    r = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ ^ 2 /
      ∫ x in Omega, (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2}

/-- Unfolding formula for `firstDirichletEigenvalue`. -/
theorem firstDirichletEigenvalue_def {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n))) :
    firstDirichletEigenvalue Omega =
      sInf {r : ℝ | ∃ u : DirichletH10 Omega, u ≠ 0 ∧
        r = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ ^ 2 /
          ∫ x in Omega, (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2} := by
  simp [firstDirichletEigenvalue]

section EigenvalueProps

variable {n : ℕ} [NeZero n] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
variable [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]

private lemma integral_valLp_sq_pos_of_ne_zero {u : DirichletH10 Omega} (hu : u ≠ 0) :
    0 < ∫ x in Omega, (DirichletH10.valLp u x) ^ 2 := by
  have hval_ne : DirichletH10.valLp u ≠ 0 := by
    intro hzero
    apply hu
    apply DirichletH10.ext
    have hval0 : TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) =
        TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Omega 2) : TauCeti.W1p volume Omega 2) := by
      rw [← DirichletH10.valLp_apply (u := u), hzero, Submodule.coe_zero,
        ← TauCeti.W1p.valueL_apply, map_zero]
    exact Subtype.ext (TauCeti.W1p.ext_value hval0)
  rw [DirichletH10.valLp_apply, TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
    ← DirichletH10.valLp_apply (u := u)]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hval_ne)

/-- On a nonempty bounded open domain `\Omega \subseteq \mathbb{R}^n` (`n \ge 1`), the principal
Dirichlet eigenvalue `\lambda_1(\Omega)` is strictly positive. -/
theorem firstDirichletEigenvalue_pos
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin n))).Nonempty) :
    0 < firstDirichletEigenvalue Omega := by
  obtain ⟨C_P, hCP0, hCP⟩ := DirichletH10.exists_poincare_const (Omega := Omega)
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume) (Omega := Omega) (p := 2) hne
  let u₀ : DirichletH10 Omega := ⟨w⟩
  have hu₀ : u₀ ≠ 0 := fun h ↦ hw (by
    have h0 : w = 0 := congrArg DirichletH10.toW1p0 h
    rw [h0, Submodule.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero])
  have hne_set : {r : ℝ | ∃ u : DirichletH10 Omega, u ≠ 0 ∧
      r = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ ^ 2 /
        ∫ x in Omega, (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2}.Nonempty :=
    ⟨_, ⟨u₀, hu₀, rfl⟩⟩
  have hlb : 1 / C_P ^ 2 ≤ firstDirichletEigenvalue Omega := by
    refine le_csInf hne_set ?_
    rintro r ⟨u, hu, rfl⟩
    have hint_pos : 0 < ∫ x in Omega,
        (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2 := by
      have h := integral_valLp_sq_pos_of_ne_zero hu
      rwa [DirichletH10.valLp_apply] at h
    have hpoinc : ∫ x in Omega,
        (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2 ≤
        C_P ^ 2 * ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
      rw [TauCeti.W1p.integral_value_sq_eq_norm_value_sq, ← DirichletH10.valLp_apply,
        ← DirichletH10.norm_def]
      calc
        ‖DirichletH10.valLp u‖ ^ 2 ≤ (C_P * ‖u‖) ^ 2 := by
          gcongr
          exact hCP u
        _ = C_P ^ 2 * ‖u‖ ^ 2 := by ring
    rw [div_le_div_iff₀ (sq_pos_of_pos hCP0) hint_pos, one_mul]
    linarith
  exact lt_of_lt_of_le (by positivity) hlb

/-- Variational Poincaré inequality with optimal constant `\lambda_1(\Omega)`:
`\lambda_1(\Omega) \int_\Omega |u(x)|^2\,dx \le \|u\|^2` for all `u \in H^1_0(\Omega)`. -/
theorem firstDirichletEigenvalue_mul_integral_sq_le (u : DirichletH10 Omega) :
    firstDirichletEigenvalue Omega * ∫ x in Omega, (DirichletH10.valLp u x) ^ 2 ≤ ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    have hval0 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
        DirichletH10.valLp (0 : DirichletH10 Omega) x = 0 := by
      rw [map_zero]
      exact Lp.coeFn_zero ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)
    have hint0 : ∫ x in Omega, (DirichletH10.valLp (0 : DirichletH10 Omega) x) ^ 2 = 0 := by
      refine integral_eq_zero_of_ae (hval0.mono fun x hx ↦ ?_)
      simp only [Pi.zero_apply]
      rw [hx]
      ring
    rw [hint0, mul_zero]
    positivity
  · have hbdd : BddBelow {r : ℝ | ∃ v : DirichletH10 Omega, v ≠ 0 ∧
        r = ‖TauCeti.W1p.gradient (v.toW1p0 : TauCeti.W1p volume Omega 2)‖ ^ 2 /
          ∫ x in Omega, (TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume Omega 2) x) ^ 2} := by
      refine ⟨0, ?_⟩
      rintro r ⟨v, _, rfl⟩
      positivity
    have hle : firstDirichletEigenvalue Omega ≤
        ‖u‖ ^ 2 / ∫ x in Omega, (DirichletH10.valLp u x) ^ 2 := by
      rw [firstDirichletEigenvalue_def, DirichletH10.norm_def]
      simp_rw [DirichletH10.valLp_apply]
      exact csInf_le hbdd ⟨u, hu, rfl⟩
    have hint_pos := integral_valLp_sq_pos_of_ne_zero hu
    exact (le_div_iff₀ hint_pos).mp hle

end EigenvalueProps

/-! ### Carathéodory nonlinearities, primitives, and class `\mathcal{A}` -/

/-- A function `f : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}` is a Carathéodory function on
`\Omega` if `x \mapsto f(x, t)` is measurable on `\Omega` for every `t \in \mathbb{R}` and
`t \mapsto f(x, t)` is continuous on `\mathbb{R}` for almost every `x \in \Omega`. -/
def IsCaratheodoryOn {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, Measurable (fun x : Omega ↦ f x t)) ∧
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      Continuous (fun t : ℝ ↦ f x t)

/-- Unfolding formula for `IsCaratheodoryOn`. -/
theorem isCaratheodoryOn_def {n : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    IsCaratheodoryOn Omega f ↔
      (∀ t : ℝ, Measurable (fun x : Omega ↦ f x t)) ∧
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
          Continuous (fun t : ℝ ↦ f x t) :=
  Iff.rfl

/-- For a Carathéodory function `f` on `\Omega` and every `t \in \mathbb{R}`, `x \mapsto f(x, t)`
is almost everywhere strongly measurable on `\Omega`. -/
theorem IsCaratheodoryOn.aestronglyMeasurable {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsCaratheodoryOn Omega f) (t : ℝ) :
    AEStronglyMeasurable (fun x ↦ f x t)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  have hext : Measurable (Function.extend Subtype.val (fun x : Omega ↦ f x t) 0) :=
    (MeasurableEmbedding.subtype_coe Omega.isOpen.measurableSet).measurable_extend
      (hf.1 t) measurable_const
  refine hext.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
  exact Subtype.val_injective.extend_apply (fun y : Omega ↦ f y t) 0 ⟨x, hx⟩

/-- **Carathéodory superposition measurability**: if `f` is Carathéodory on `\Omega` and
`u : \mathbb{R}^n \to \mathbb{R}` is almost everywhere strongly measurable on `\Omega`, then
`x \mapsto f(x, u(x))` is almost everywhere strongly measurable on `\Omega`. -/
theorem IsCaratheodoryOn.aestronglyMeasurable_comp {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf : IsCaratheodoryOn Omega f) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)) :
    AEStronglyMeasurable (fun x ↦ f x (u x))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  classical
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let u₀ := hu.mk u
  have hu₀_meas : Measurable u₀ := hu.measurable_mk
  have hu₀_ae : u =ᵐ[μ] u₀ := hu.ae_eq_mk
  have happrox : ∀ k : ℕ, AEStronglyMeasurable
      (fun x ↦ f x (SimpleFunc.approxOn u₀ hu₀_meas Set.univ 0 trivial k x)) μ := by
    intro k
    let s := SimpleFunc.approxOn u₀ hu₀_meas Set.univ 0 trivial k
    have heq : (fun x ↦ f x (s x)) =
        fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun z ↦ f z c) x := by
      ext x
      rw [Finset.sum_indicator_eq_sum_filter]
      have h1 : (Finset.filter (fun c ↦ x ∈ s ⁻¹' {c}) s.range) = {s x} := by
        ext c
        simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ SimpleFunc.mem_range_self s x, h.symm⟩⟩
      rw [h1, Finset.sum_singleton]
    rw [heq]
    exact (Finset.aestronglyMeasurable_sum s.range fun c _ ↦
      (hf.aestronglyMeasurable c).indicator (s.measurableSet_preimage {c})).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x s.range _)
  have htendsto : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ f x (SimpleFunc.approxOn u₀ hu₀_meas Set.univ 0 trivial k x)) atTop
        (𝓝 (f x (u x))) := by
    filter_upwards [hf.2, hu₀_ae] with x hcont hxu
    rw [hxu]
    exact (hcont.tendsto (u₀ x)).comp
      (SimpleFunc.tendsto_approxOn hu₀_meas trivial (by simp))
  exact aestronglyMeasurable_of_tendsto_ae atTop happrox htendsto

/-- The primitive `F(x, t) = \int_0^t f(x, s)\,ds` of
`f : \mathbb{R}^n \to \mathbb{R} \to \mathbb{R}`. -/
def primitive {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, f x s

/-- Unfolding formula for `primitive`. -/
theorem primitive_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    primitive f x t = ∫ s in (0 : ℝ)..t, f x s := by
  simp [primitive]

/-- `F(x, 0) = 0`. -/
@[simp]
theorem primitive_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    primitive f x 0 = 0 := by
  simp [primitive]

/-- If `s \mapsto f(x, s)` is even, then its primitive `t \mapsto F(x, t)` is odd. -/
theorem primitive_neg_of_even {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (heven : ∀ s : ℝ, f x (-s) = f x s) (t : ℝ) :
    primitive f x (-t) = -primitive f x t := by
  simp only [primitive]
  have h1 : (∫ s in (0 : ℝ)..t, f x (-s)) = ∫ s in (0 : ℝ)..t, f x s :=
    intervalIntegral.integral_congr fun s _ ↦ heven s
  rw [intervalIntegral.integral_comp_neg, neg_zero, intervalIntegral.integral_symm] at h1
  linarith

/-- Fundamental theorem of calculus for `primitive`: if `s \mapsto f(x, s)` is continuous, then
`\partial_t F(x, t) = f(x, t)`. -/
theorem hasDerivAt_primitive {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hcont : Continuous (fun s : ℝ ↦ f x s)) (t : ℝ) :
    HasDerivAt (primitive f x) (f x t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt

/-- The class `\mathcal{A}` of Carathéodory nonlinearities on `\Omega \subseteq \mathbb{R}^n` with
subcritical polynomial growth for `n \ge 2` (`|f(x, t)| \le C (1 + |t|^q)` with `0 < q` and
`q < (n+2)/(n-2)` when `n > 2`) and locally `L^1`-bounded profiles for `n < 2`. -/
def InClassA (n : ℕ) (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop :=
  IsCaratheodoryOn Omega f ∧
    if 2 ≤ n then
      ∃ (q C : ℝ), 0 < q ∧ (2 < n → q < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∧ 0 ≤ C ∧
        ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
          ∀ t : ℝ, |f x t| ≤ C * (1 + |t| ^ q)
    else
      ∀ r : ℝ, 0 < r →
        ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn h Omega volume ∧
          ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
            ∀ t : ℝ, |t| ≤ r → |f x t| ≤ h x

/-- Unfolding formula for `InClassA` when `2 \le n`. -/
theorem inClassA_iff_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    InClassA n Omega f ↔
      IsCaratheodoryOn Omega f ∧
        ∃ (q C : ℝ), 0 < q ∧ (2 < n → q < ((n : ℝ) + 2) / ((n : ℝ) - 2)) ∧ 0 ≤ C ∧
          ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
            ∀ t : ℝ, |f x t| ≤ C * (1 + |t| ^ q) := by
  simp [InClassA, hn]

/-- Unfolding formula for `InClassA` when `n < 2`. -/
theorem inClassA_iff_of_lt_two {n : ℕ} (hn : n < 2)
    (Omega : Opens (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    InClassA n Omega f ↔
      IsCaratheodoryOn Omega f ∧
        ∀ r : ℝ, 0 < r →
          ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, IntegrableOn h Omega volume ∧
            ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
              ∀ t : ℝ, |t| ≤ r → |f x t| ≤ h x := by
  simp [InClassA, not_le.mpr hn]

/-- Every function in class `\mathcal{A}` is Carathéodory on `\Omega`. -/
theorem InClassA.isCaratheodoryOn {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) :
    IsCaratheodoryOn Omega f :=
  hf.1

/-! ### Nonlocal Dirichlet problem `(P)`, weak solutions, and energy functionals -/

/-- The scalar primitive `\tilde{Q}(t) = \int_0^t Q(s)\,ds` of `Q : \mathbb{R} \to \mathbb{R}`. -/
def primitiveScalar (Q : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Q s

/-- Unfolding formula for `primitiveScalar`. -/
theorem primitiveScalar_def (Q : ℝ → ℝ) (t : ℝ) :
    primitiveScalar Q t = ∫ s in (0 : ℝ)..t, Q s := by
  simp [primitiveScalar]

/-- `\tilde{Q}(0) = 0`. -/
@[simp]
theorem primitiveScalar_zero (Q : ℝ → ℝ) : primitiveScalar Q 0 = 0 := by
  simp [primitiveScalar]

/-- Fundamental theorem of calculus for `primitiveScalar`. -/
theorem hasDerivAt_primitiveScalar {Q : ℝ → ℝ} (hQ : Continuous Q) (t : ℝ) :
    HasDerivAt (primitiveScalar Q) (Q t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hQ.intervalIntegrable 0 t) (hQ.stronglyMeasurableAtFilter _ _) hQ.continuousAt

/-- A function `u \in H^1_0(\Omega)` is a weak solution of the nonlocal Dirichlet problem `(P)`
if for every test function `v \in H^1_0(\Omega)`,
`\int_\Omega \langle \nabla u(x), \nabla v(x) \rangle\,dx
 - Q(\int_\Omega F(x, u(x))\,dx) \int_\Omega f(x, u(x)) v(x)\,dx
 - \int_\Omega g(x, u(x)) v(x)\,dx = 0`. -/
def IsWeakSolution {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) : Prop :=
  ∀ v : DirichletH10 Omega,
    (∫ x in Omega, ⟪DirichletH10.gradLp u x, DirichletH10.gradLp v x⟫_ℝ) -
      Q (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) *
        (∫ x in Omega, f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) -
      (∫ x in Omega, g x (DirichletH10.valLp u x) * DirichletH10.valLp v x) = 0

/-- Unfolding formula for `IsWeakSolution`. -/
theorem isWeakSolution_def {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) :
    IsWeakSolution Omega Q f g u ↔
      ∀ v : DirichletH10 Omega,
        (∫ x in Omega, ⟪DirichletH10.gradLp u x, DirichletH10.gradLp v x⟫_ℝ) -
          Q (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) *
            (∫ x in Omega, f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) -
          (∫ x in Omega, g x (DirichletH10.valLp u x) * DirichletH10.valLp v x) = 0 :=
  Iff.rfl

/-- Characterization of weak solutions of `(P)` in terms of the Hilbert inner product on
`H^1_0(\Omega)`. -/
theorem isWeakSolution_iff_inner {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) :
    IsWeakSolution Omega Q f g u ↔
      ∀ v : DirichletH10 Omega,
        ⟪u, v⟫_ℝ =
          Q (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) *
            (∫ x in Omega, f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) +
          (∫ x in Omega, g x (DirichletH10.valLp u x) * DirichletH10.valLp v x) := by
  refine forall_congr' fun v ↦ ?_
  rw [← DirichletH10.inner_eq_integral_grad, sub_sub, sub_eq_zero]

/-- The nonlinear functional
`J(u) = \tilde{Q}(\int_\Omega F(x, u(x))\,dx) + \int_\Omega G(x, u(x))\,dx` on `H^1_0(\Omega)`. -/
def energyJ {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) : ℝ :=
  primitiveScalar Q (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) +
    ∫ x in Omega, primitive g x (DirichletH10.valLp u x)

/-- Unfolding formula for `energyJ`. -/
theorem energyJ_def {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) :
    energyJ Omega Q f g u =
      primitiveScalar Q (∫ x in Omega, primitive f x (DirichletH10.valLp u x)) +
        ∫ x in Omega, primitive g x (DirichletH10.valLp u x) := by
  simp [energyJ]

/-- The Euler--Lagrange energy functional `\Phi(u) = \frac{1}{2} \|u\|^2 - J(u)` on
`H^1_0(\Omega)`. -/
def energyPhi {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) : ℝ :=
  (1 / 2 : ℝ) * ‖u‖ ^ 2 - energyJ Omega Q f g u

/-- Unfolding formula for `energyPhi`. -/
theorem energyPhi_def {n : ℕ} [NeZero n] (Omega : Opens (EuclideanSpace ℝ (Fin n)))
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]
    (Q : ℝ → ℝ) (f g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) :
    energyPhi Omega Q f g u = (1 / 2 : ℝ) * ‖u‖ ^ 2 - energyJ Omega Q f g u := by
  simp [energyPhi]

end Papers.arxiv_2607_17969
