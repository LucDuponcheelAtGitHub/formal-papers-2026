module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2607_16800.HomotopyPerturbation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.Dual

/-!
# Implicit Function Theorem Continuation of Nondegenerate Local Minima

This module formalizes nondegenerate local minima on real inner product spaces, coercive symmetric
Hessian invertibility and inverse spectral-norm bounds, Hilbert-space second-order sufficient
optimality with local quadratic growth, the complete five-step Implicit Function Theorem
continuation proof (with global continuous-curve uniqueness, initial velocity formula, Weyl Hessian
persistence, and strict local optimality), and linear parameter-slice SE energy functionals from
Section 4.2 and Appendix B.3 of Hadjidimoulas, Patel, and Kyrillidis (`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.IsNondegenerateLocalMin`,
  `Papers.arxiv_2607_16800.isLocalMin_eq_zero_of_hasFDerivAt_innerSL`,
  `Papers.arxiv_2607_16800.coerciveEquiv`,
  `Papers.arxiv_2607_16800.norm_coerciveEquiv_symm_le`:
  nondegenerate local minima, first-order stationarity, invertibility of coercive operators on
  finite-dimensional inner product spaces, and inverse operator norm bound $\le 1/\mu$.
* `Papers.arxiv_2607_16800.partialGradTheta`, `Papers.arxiv_2607_16800.partialHessTheta`,
  `Papers.arxiv_2607_16800.isStrictLocalMin_of_coercive_hessian`,
  `Papers.arxiv_2607_16800.local_continuation_ift`:
  partial Riesz gradient and Hessian operators, Hilbert-space second-order sufficiency with
  quadratic growth, and the general $C^2$ homotopy continuation theorem.
* `Papers.arxiv_2607_16800.seSliceEnergy`, `Papers.arxiv_2607_16800.seSliceHomotopyEnergy`,
  `Papers.arxiv_2607_16800.contDiff_seSliceEnergy`,
  `Papers.arxiv_2607_16800.contDiff_seSliceHomotopyEnergy`:
  quantum SE energy and homotopy energy restricted along continuous linear parameter slices.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):

* Section 4.2 Assumption 4.6 (`1519-1524`, ) and Appendix B.3 Step 1
  (`3339-3367`, , ):
  `IsNondegenerateLocalMin`, `isNondegenerateLocalMin_flatSEEnergy_iff`,
  `isLocalMin_eq_zero_of_hasFDerivAt_innerSL`, `gradient_eq_zero_of_isLocalMin`,
  `mul_norm_le_norm_of_coercive`, `injective_of_coercive`, `bijective_of_coercive`,
  `coerciveEquiv`, `isInvertible_of_coercive`, `norm_coerciveEquiv_symm_le`.
* Section 4.2 Theorem 4.7 (`1525-1586`, , ) and
  Appendix B.3 Steps 1–5 (`3321-3491`, ,
  , , ,
  , , ,
  ):
  `partialGradTheta`, `partialHessTheta`, `isStrictLocalMin_of_coercive_hessian`,
  `local_continuation_ift`, `seSliceEnergy`, `seSliceHomotopyEnergy`.

## Formalization Notes

See `README.md#formalization-notes` and `QuantumContinuation.lean` regarding the layer-$0$
wire-phase and $\mathrm{SU}(2)$ overparameterization gauge nullspace of `flatSEHess` on unreduced
$\mathbb{R}^{3nD}$, and its gauge-fixed subspace formulation via `seSliceEnergy` /
`seSliceHomotopyEnergy`.
-/

@[expose] public section

open Filter Set
open scoped BigOperators ComplexOrder Gradient InnerProductSpace Matrix Matrix.Norms.L2Operator
open scoped Topology

namespace Papers.arxiv_2607_16800

/-! ### 1. Nondegenerate Local Minima, Stationarity, and Coercive Operator Inversion -/

/-- A point `θ_star : E` is a $\mu$-nondegenerate local minimizer of $f : E \to \mathbb{R}$ with
Riesz Hessian operator `H₀ : E →L[ℝ] E` if `θ_star` is a local minimizer of `f`, `0 < μ`, `H₀`
represents the second Fréchet derivative of `f` at `θ_star` in the inner product, `H₀` is
symmetric, and `⟪H₀ u, u⟫_ℝ ≥ μ ‖u‖²` for all `u : E`. -/
structure IsNondegenerateLocalMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (H₀ : E →L[ℝ] E) (θ_star : E) (μ : ℝ) : Prop where
  /-- Local optimality of `θ_star` for `f`. -/
  isLocalMin : IsLocalMin f θ_star
  /-- Strict positivity of the lower curvature bound `μ`. -/
  mu_pos : 0 < μ
  /-- Inner-product representation of the second Fréchet derivative of `f` at `θ_star`. -/
  hessian_apply : ∀ u v : E, fderiv ℝ (fderiv ℝ f) θ_star u v = ⟪H₀ u, v⟫_ℝ
  /-- Symmetry of `H₀` with respect to the real inner product. -/
  isSymmetric : ∀ u v : E, ⟪H₀ u, v⟫_ℝ = ⟪u, H₀ v⟫_ℝ
  /-- Uniform positive-definite coercivity `H₀ ⪰ μ I`. -/
  coercive : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ

@[simp] lemma isNondegenerateLocalMin_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → ℝ) (H₀ : E →L[ℝ] E) (θ_star : E) (μ : ℝ) :
    IsNondegenerateLocalMin f H₀ θ_star μ ↔
      IsLocalMin f θ_star ∧ 0 < μ ∧ (∀ u v : E, fderiv ℝ (fderiv ℝ f) θ_star u v = ⟪H₀ u, v⟫_ℝ) ∧
        (∀ u v : E, ⟪H₀ u, v⟫_ℝ = ⟪u, H₀ v⟫_ℝ) ∧ ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- First-order necessary optimality condition in Riesz form: if `θ_star` is a local minimizer of
`f` and `f` has Fréchet derivative `⟪g₀, ·⟫_ℝ` at `θ_star`, then `g₀ = 0`. -/
theorem isLocalMin_eq_zero_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {θ_star g₀ : E} (hmin : IsLocalMin f θ_star)
    (hf : HasFDerivAt f (innerSL ℝ g₀) θ_star) : g₀ = 0 := by
  have h0 : (innerSL ℝ g₀ : E →L[ℝ] ℝ) = 0 := hmin.hasFDerivAt_eq_zero hf
  exact ext_inner_right ℝ fun v ↦ by simpa using DFunLike.congr_fun h0 v

/-- At any local minimizer `θ_star` of `f` on a real Hilbert space, the Riesz gradient `∇ f θ_star`
vanishes. -/
theorem gradient_eq_zero_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {θ_star : E} (hmin : IsLocalMin f θ_star) :
    gradient f θ_star = 0 :=
  (TauCeti.gradient_eq_zero_iff (f := f) (x := θ_star)).mpr hmin.fderiv_eq_zero

private lemma fderiv_gradient_eq_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (gradient f) x =
      InnerProductSpace.toDualSymmL.comp (fderiv ℝ (fderiv ℝ f) x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  let L : StrongDual ℝ E →L[ℝ] E := InnerProductSpace.toDualSymmL
  have hfun : gradient f = ⇑L ∘ fderiv ℝ f :=
    funext fun z ↦ (InnerProductSpace.toDualSymmL_apply _).symm
  rw [hfun, fderiv_comp x L.differentiableAt hd, ContinuousLinearMap.fderiv]

/-- Inner-product evaluation of the Riesz Hessian `fderiv ℝ (gradient f) x` for $C^2$ `f`. -/
theorem inner_fderiv_gradient_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (u v : E) : ⟪fderiv ℝ (gradient f) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [fderiv_gradient_eq_comp hf, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDualSymmL_apply, InnerProductSpace.toDual_symm_apply]

/-- Characterization of `IsNondegenerateLocalMin` on a real Hilbert space when `f` is $C^2$ at
`θ_star` and `H₀ = fderiv ℝ (gradient f) θ_star`. -/
theorem isNondegenerateLocalMin_fderiv_gradient_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {θ_star : E}
    (hf : ContDiffAt ℝ 2 f θ_star) (μ : ℝ) :
    IsNondegenerateLocalMin f (fderiv ℝ (gradient f) θ_star) θ_star μ ↔
      IsLocalMin f θ_star ∧ 0 < μ ∧
        ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) θ_star u, u⟫_ℝ := by
  rw [isNondegenerateLocalMin_iff]
  refine ⟨fun ⟨h1, h2, _, _, h5⟩ ↦ ⟨h1, h2, h5⟩, fun ⟨h1, h2, h5⟩ ↦ ⟨h1, h2, ?_, ?_, h5⟩⟩
  · exact fun u v ↦ (inner_fderiv_gradient_apply hf u v).symm
  · intro u v
    rw [inner_fderiv_gradient_apply hf, real_inner_comm, inner_fderiv_gradient_apply hf,
      (hf.isSymmSndFDerivAt (by norm_num)).eq]

/-- Characterization of `IsNondegenerateLocalMin` for `flatSEEnergy` and `flatSEHess` on
`FlatSEParams n D`. -/
theorem isNondegenerateLocalMin_flatSEEnergy_iff {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ)
    (θ_star : FlatSEParams n D) (μ : ℝ) :
    IsNondegenerateLocalMin (flatSEEnergy H U_ent D) (flatSEHess H U_ent D θ_star) θ_star μ ↔
      IsLocalMin (flatSEEnergy H U_ent D) θ_star ∧ 0 < μ ∧
        ∀ u : FlatSEParams n D, μ * ‖u‖ ^ 2 ≤ ⟪flatSEHess H U_ent D θ_star u, u⟫_ℝ := by
  have heq : flatSEHess H U_ent D θ_star = fderiv ℝ (gradient (flatSEEnergy H U_ent D)) θ_star := by
    rw [flatSEHess_def]; congr 1
  rw [heq]
  exact isNondegenerateLocalMin_fderiv_gradient_iff
    (contDiff_flatSEEnergy H U_ent D 2).contDiffAt μ

/-- Cauchy–Schwarz lower norm bound for a $\mu$-coercive continuous linear operator:
`μ * ‖u‖ ≤ ‖H₀ u‖` for all `u : E`. -/
theorem mul_norm_le_norm_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H₀ : E →L[ℝ] E} {μ : ℝ} (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ)
    (u : E) : μ * ‖u‖ ≤ ‖H₀ u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    nlinarith [hcoerc u, real_inner_le_norm (H₀ u) u]

/-- Every $\mu$-coercive continuous linear operator (`0 < μ`) on an inner product space is
injective. -/
theorem injective_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ) (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) :
    Function.Injective H₀ := by
  intro u v huv
  have hsub : H₀ (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hle := mul_norm_le_norm_of_coercive hcoerc (u - v)
  rw [hsub, norm_zero] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (u - v)])
    (norm_nonneg _)))

/-- On a finite-dimensional real inner product space, every $\mu$-coercive operator (`0 < μ`) is
bijective. -/
theorem bijective_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) : Function.Bijective H₀ :=
  ⟨injective_of_coercive hμ hcoerc,
    LinearMap.surjective_of_injective (f := H₀.toLinearMap) (injective_of_coercive hμ hcoerc)⟩

/-- Continuous linear equivalence `E ≃L[ℝ] E` induced by a $\mu$-coercive operator `H₀` (`0 < μ`)
on a finite-dimensional real inner product space. -/
noncomputable def coerciveEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective H₀.toLinearMap (bijective_of_coercive hμ hcoerc)).toContinuousLinearEquiv

lemma coerciveEquiv_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) :
    coerciveEquiv hμ hcoerc =
      (LinearEquiv.ofBijective H₀.toLinearMap
        (bijective_of_coercive hμ hcoerc)).toContinuousLinearEquiv := rfl

@[simp] lemma coe_coerciveEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) :
    (coerciveEquiv hμ hcoerc : E →L[ℝ] E) = H₀ := by ext u; rfl

@[simp] lemma coerciveEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) (u : E) :
    coerciveEquiv hμ hcoerc u = H₀ u := rfl

/-- Every $\mu$-coercive continuous linear operator (`0 < μ`) on a finite-dimensional real inner
product space satisfies `ContinuousLinearMap.IsInvertible`. -/
theorem isInvertible_of_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) : H₀.IsInvertible :=
  ⟨coerciveEquiv hμ hcoerc, coe_coerciveEquiv hμ hcoerc⟩

/-- Inverse operator norm bound for a $\mu$-coercive operator (`0 < μ`):
`‖(coerciveEquiv hμ hcoerc).symm‖ ≤ 1 / μ`. -/
theorem norm_coerciveEquiv_symm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H₀ : E →L[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoerc : ∀ u : E, μ * ‖u‖ ^ 2 ≤ ⟪H₀ u, u⟫_ℝ) :
    ‖((coerciveEquiv hμ hcoerc).symm : E →L[ℝ] E)‖ ≤ 1 / μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have h := mul_norm_le_norm_of_coercive hcoerc ((coerciveEquiv hμ hcoerc).symm y)
  have hy : H₀ ((coerciveEquiv hμ hcoerc).symm y) = y :=
    (coerciveEquiv hμ hcoerc).apply_symm_apply y
  rw [hy] at h
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ]
  exact h

/-! ### 2. Partial Riesz Derivatives, Second-Order Sufficiency, and $C^2$ Continuation -/

/-- Partial Euclidean Riesz gradient $\nabla_{\boldsymbol{\theta}} F(\boldsymbol{\theta}, \lambda)$
of $F : E \times \mathbb{R} \to \mathbb{R}$ with respect to its first argument. -/
noncomputable def partialGradTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (p : E × ℝ) : E :=
  gradient (fun θ ↦ F (θ, p.2)) p.1

lemma partialGradTheta_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (p : E × ℝ) :
    partialGradTheta F p = gradient (fun θ ↦ F (θ, p.2)) p.1 := rfl

@[simp] lemma partialGradTheta_mk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (θ : E) (lam : ℝ) :
    partialGradTheta F (θ, lam) = gradient (fun θ' ↦ F (θ', lam)) θ := rfl

lemma inner_partialGradTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (θ u : E) (lam : ℝ) :
    ⟪partialGradTheta F (θ, lam), u⟫_ℝ = fderiv ℝ (fun θ' ↦ F (θ', lam)) θ u := by
  rw [partialGradTheta_mk, inner_gradient_left]

/-- Partial Euclidean Riesz Hessian operator
$\nabla^2_{\boldsymbol{\theta}\boldsymbol{\theta}} F(\boldsymbol{\theta}, \lambda) : E \to_L E$ of
$F : E \times \mathbb{R} \to \mathbb{R}$ with respect to its first argument. -/
noncomputable def partialHessTheta {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (p : E × ℝ) : E →L[ℝ] E :=
  fderiv ℝ (fun θ ↦ partialGradTheta F (θ, p.2)) p.1

lemma partialHessTheta_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (p : E × ℝ) :
    partialHessTheta F p = fderiv ℝ (fun θ ↦ partialGradTheta F (θ, p.2)) p.1 := rfl

@[simp] lemma partialHessTheta_mk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E × ℝ → ℝ) (θ : E) (lam : ℝ) :
    partialHessTheta F (θ, lam) = fderiv ℝ (gradient (fun θ' ↦ F (θ', lam))) θ := rfl

/-- Second-order sufficient optimality condition on a real Hilbert space: if `g` is $C^2$ at a
stationary point `a` (`gradient g a = 0`) whose Hessian satisfies `⟪H u, u⟫_ℝ ≥ c ‖u‖²` with
`0 < c`, then `g` satisfies local quadratic growth `g a + (c / 4) ‖y - a‖² ≤ g y`, so `a` is a
strict local minimizer (and hence a local minimizer) of `g`. -/
theorem isStrictLocalMin_of_coercive_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {a : E} {c : ℝ}
    (hg : ContDiffAt ℝ 2 g a) (hcrit : gradient g a = 0) (hc : 0 < c)
    (hcoerc : ∀ u : E, c * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (gradient g) a u, u⟫_ℝ) :
    (∀ᶠ y in 𝓝 a, g a + (c / 4) * ‖y - a‖ ^ 2 ≤ g y) ∧
      (∀ᶠ y in 𝓝 a, y ≠ a → g a < g y) ∧ IsLocalMin g a := by
  set H := fderiv ℝ (gradient g) a
  have hH : HasFDerivAt (gradient g) H a :=
    ((hg.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hdiff_ev : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hbound_ev : ∀ᶠ z in 𝓝 a, ‖gradient g z - H (z - a)‖ ≤ (c / 4) * ‖z - a‖ := by
    simpa [hcrit] using hH.isLittleO.bound (by positivity : (0 : ℝ) < c / 4)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hdiff_ev.and hbound_ev)
  have hgrow : ∀ᶠ y in 𝓝 a, g a + (c / 4) * ‖y - a‖ ^ 2 ≤ g y := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds a hδ) fun y hy ↦ ?_
    set v := y - a
    have hv_lt : ‖v‖ < δ := by simpa [v, dist_eq_norm] using hy
    let φ : ℝ → ℝ := fun t ↦ g (a + t • v) - g a - t ^ 2 / 2 * ⟪H v, v⟫_ℝ
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t • v ∈ Metric.ball a δ := fun t ht ↦ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv_lt
    have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ⟪gradient g (a + t • v) - H (t • v), v⟫_ℝ t := fun t ht ↦ by
      have hray : HasDerivAt (fun s : ℝ ↦ a + s • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add a
      have hg_d : HasDerivAt (fun s : ℝ ↦ g (a + s • v)) ⟪gradient g (a + t • v), v⟫_ℝ t := by
        have hf := ((hball (hmem t ht)).1.hasFDerivAt).comp_hasDerivAt t hray
        exact hf.congr_deriv inner_gradient_left.symm
      have hq_d : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * ⟪H v, v⟫_ℝ) ⟪H (t • v), v⟫_ℝ t := by
        have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * ⟪H v, v⟫_ℝ) (t * ⟪H v, v⟫_ℝ) t := by
          simpa using (((hasDerivAt_pow 2 t).div_const 2).mul_const ⟪H v, v⟫_ℝ)
        exact hs2.congr_deriv (by rw [map_smul, real_inner_smul_left])
      exact ((hg_d.sub_const (g a)).sub hq_d).congr_deriv (inner_sub_left _ _ _).symm
    have hφ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ (c / 4) * ‖v‖ ^ 2 := fun t ht ↦ by
      rw [(hφ_deriv t ht).deriv]
      have hb := (hball (hmem t ht)).2
      rw [add_sub_cancel_left] at hb
      have ht_norm : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      calc ‖⟪gradient g (a + t • v) - H (t • v), v⟫_ℝ‖
          ≤ ‖gradient g (a + t • v) - H (t • v)‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ ((c / 4) * ‖t • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg v)
        _ ≤ ((c / 4) * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ht_norm (by positivity)) (norm_nonneg v)
        _ = (c / 4) * ‖v‖ ^ 2 := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc 0 1)
      (fun t ht ↦ (hφ_deriv t ht).differentiableAt) hφ_le (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hφ1 : φ 1 = g y - g a - 1 / 2 * ⟪H v, v⟫_ℝ := by simp [φ, v]
    rw [hφ1, hφ0, sub_zero, sub_zero, Real.norm_eq_abs, norm_one, mul_one] at hmvt
    linarith [abs_le.mp hmvt, hcoerc v]
  refine ⟨hgrow, hgrow.mono fun y hy hne ↦ ?_, hgrow.mono fun y hy ↦ ?_⟩
  · linarith [mul_pos (by positivity : 0 < c / 4)
      (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))]
  · nlinarith [sq_nonneg ‖y - a‖]

/-- Joint $C^1$ regularity of `partialGradTheta F` and continuity of `partialHessTheta F` on any
open set where `F` is $C^2$. -/
theorem contDiffOn_partialGradTheta_and_continuousOn_partialHessTheta {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {F : E × ℝ → ℝ}
    {U : Set (E × ℝ)} (hU : IsOpen U) (hC2 : ∀ p ∈ U, ContDiffAt ℝ 2 F p) :
    ContDiffOn ℝ 1 (partialGradTheta F) U ∧ ContinuousOn (partialHessTheta F) U := by
  let pullInl : StrongDual ℝ (E × ℝ) →L[ℝ] StrongDual ℝ E :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
  let L₁ : StrongDual ℝ (E × ℝ) →L[ℝ] E := InnerProductSpace.toDualSymmL.comp pullInl
  have hgrad_eq : ∀ p ∈ U, partialGradTheta F p = L₁ (fderiv ℝ F p) := fun p hp ↦ by
    have hd : DifferentiableAt ℝ F p := (hC2 p hp).differentiableAt (by norm_num)
    have hinl : HasFDerivAt (fun θ' : E ↦ (θ', p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 :=
      ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add
        (hasFDerivAt_const ((0 : E), p.2) p.1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ' ↦ by simp) |>.congr_fderiv (add_zero _)
    have hcomp : HasFDerivAt (fun θ' : E ↦ F (θ', p.2))
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 :=
      hd.hasFDerivAt.comp (f := fun θ' : E ↦ (θ', p.2)) p.1 hinl
    rw [partialGradTheta_def, gradient, hcomp.fderiv]
    simp [L₁, pullInl]
  have hgrad_at : ∀ p ∈ U, ContDiffAt ℝ 1 (partialGradTheta F) p := fun p hp ↦ by
    have hc : ContDiffAt ℝ 1 (fun q ↦ L₁ (fderiv ℝ F q)) p :=
      L₁.contDiff.contDiffAt.comp p
        ((hC2 p hp).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
      hgrad_eq q hq)
  let pullHess : ((E × ℝ) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hhess_eq : ∀ p ∈ U,
      partialHessTheta F p = pullHess (fderiv ℝ (partialGradTheta F) p) := fun p hp ↦ by
    have hd : DifferentiableAt ℝ (partialGradTheta F) p :=
      (hgrad_at p hp).differentiableAt one_ne_zero
    have hinl : HasFDerivAt (fun θ' : E ↦ (θ', p.2)) (ContinuousLinearMap.inl ℝ E ℝ) p.1 :=
      ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add
        (hasFDerivAt_const ((0 : E), p.2) p.1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun θ' ↦ by simp) |>.congr_fderiv (add_zero _)
    have hcomp : HasFDerivAt (fun θ ↦ partialGradTheta F (θ, p.2))
        ((fderiv ℝ (partialGradTheta F) p).comp (ContinuousLinearMap.inl ℝ E ℝ)) p.1 :=
      hd.hasFDerivAt.comp (f := fun θ' : E ↦ (θ', p.2)) p.1 hinl
    rw [partialHessTheta_def, hcomp.fderiv]
    simp [pullHess]
  refine ⟨fun p hp ↦ (hgrad_at p hp).contDiffWithinAt, fun p hp ↦ ?_⟩
  have hcont : ContinuousAt (fun q ↦ pullHess (fderiv ℝ (partialGradTheta F) q)) p :=
    pullHess.continuous.continuousAt.comp ((hgrad_at p hp).continuousAt_fderiv one_ne_zero)
  exact (hcont.congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
    hhess_eq q hq)).continuousWithinAt

/-- General $C^2$ local continuation theorem for nondegenerate local minima on a finite-dimensional
real inner product space: given a $\mu$-nondegenerate local minimizer `θ_star` of `E_D` with
Hessian `H₀`, a homotopy functional `F : E × ℝ → ℝ` that is $C^2$ at `(θ_star, 0)` with
`F(θ, 0) = E_D(θ)` for all `θ`, and non-trivial mixed derivative
`∂_λ (∇_θ F)(θ_star, 0) ≠ 0`, there exist `lam_max ∈ (0, 1]` and a $C^1$ curve
`θ_curve : ℝ → E` tracking a unique continuous branch of critical points from `θ_star` with
explicit nonzero initial velocity, $1/\mu$ speed bound, $\mu/2$ Weyl Hessian persistence, and
strict local optimality throughout `[0, lam_max]`. -/
theorem local_continuation_ift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {E_D : E → ℝ} {H₀ : E →L[ℝ] E} {θ_star : E} {μ : ℝ}
    {F : E × ℝ → ℝ}
    (hmin : IsNondegenerateLocalMin E_D H₀ θ_star μ)
    (hC2 : ContDiffAt ℝ 2 F (θ_star, 0))
    (hF0 : ∀ θ : E, F (θ, 0) = E_D θ)
    (hcoup : deriv (fun lam ↦ partialGradTheta F (θ_star, lam)) 0 ≠ 0) :
    ∃ (lam_max : ℝ) (θ_curve : ℝ → E),
      lam_max ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ContDiffOn ℝ 1 θ_curve (Set.Icc 0 lam_max) ∧ DifferentiableAt ℝ θ_curve 0) ∧
      (θ_curve 0 = θ_star ∧
        ∀ lam ∈ Set.Icc 0 lam_max, partialGradTheta F (θ_curve lam, lam) = 0) ∧
      (∀ γ : ℝ → E, ContinuousOn γ (Set.Icc 0 lam_max) → γ 0 = θ_star →
        (∀ lam ∈ Set.Icc 0 lam_max, partialGradTheta F (γ lam, lam) = 0) →
        ∀ lam ∈ Set.Icc 0 lam_max, γ lam = θ_curve lam) ∧
      (deriv θ_curve 0 =
          -((coerciveEquiv hmin.mu_pos hmin.coercive).symm
            (deriv (fun lam ↦ partialGradTheta F (θ_star, lam)) 0)) ∧
        deriv θ_curve 0 ≠ 0 ∧
        ‖deriv θ_curve 0‖ ≤ ‖deriv (fun lam ↦ partialGradTheta F (θ_star, lam)) 0‖ / μ) ∧
      (∀ lam ∈ Set.Icc 0 lam_max,
        ‖partialHessTheta F (θ_curve lam, lam) - H₀‖ ≤ μ / 2 ∧
        (∀ u : E, (μ / 2) * ‖u‖ ^ 2 ≤ ⟪partialHessTheta F (θ_curve lam, lam) u, u⟫_ℝ) ∧
        (∀ᶠ θ in 𝓝 (θ_curve lam), θ ≠ θ_curve lam → F (θ_curve lam, lam) < F (θ, lam)) ∧
        IsLocalMin (fun θ ↦ F (θ, lam)) (θ_curve lam)) := by
  obtain ⟨U, hU_cd, hU_open, h0U⟩ := eventually_nhds_iff.mp (hC2.eventually (by simp))
  obtain ⟨hΦ_C1, hHess_cont⟩ :=
    contDiffOn_partialGradTheta_and_continuousOn_partialHessTheta hU_open hU_cd
  set Φ := partialGradTheta F
  set H_eq := coerciveEquiv hmin.mu_pos hmin.coercive
  set v_lam := deriv (fun lam ↦ Φ (θ_star, lam)) 0
  have hED_eq : (fun θ ↦ F (θ, 0)) = E_D := funext hF0
  have hED_C2 : ContDiffAt ℝ 2 E_D θ_star := by
    rw [← hED_eq]; exact hC2.comp θ_star (contDiffAt_id.prodMk contDiffAt_const)
  have hH₀_eq : fderiv ℝ (gradient E_D) θ_star = H₀ := by
    ext u; refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_fderiv_gradient_apply hED_C2, hmin.hessian_apply]
  have hΦ_zero : ∀ θ : E, Φ (θ, 0) = gradient E_D θ := fun θ ↦ by simp [Φ, hED_eq]
  have hΦ_root0 : Φ (θ_star, 0) = 0 := by
    rw [hΦ_zero]; exact gradient_eq_zero_of_isLocalMin hmin.isLocalMin
  have hΦ_diff0 : DifferentiableAt ℝ Φ (θ_star, 0) :=
    (hΦ_C1.contDiffAt (hU_open.mem_nhds h0U)).differentiableAt one_ne_zero
  have hΦ_inl : (fderiv ℝ Φ (θ_star, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ) = H₀ := by
    have h1 : HasFDerivAt (fun θ ↦ Φ (θ, 0))
        ((fderiv ℝ Φ (θ_star, 0)).comp (ContinuousLinearMap.inl ℝ E ℝ)) θ_star :=
      hΦ_diff0.hasFDerivAt.comp (f := fun θ : E ↦ (θ, (0 : ℝ))) θ_star
        (ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt
    have h2 : HasFDerivAt (gradient E_D) H₀ θ_star := by
      rw [← hH₀_eq]
      exact ((hED_C2.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hΦ_zero))
  have hΦ_inr : fderiv ℝ Φ (θ_star, 0) (0, 1) = v_lam := by
    have hr : HasDerivAt (fun lam : ℝ ↦ Φ (θ_star, lam)) (fderiv ℝ Φ (θ_star, 0) (0, 1)) 0 :=
      hΦ_diff0.hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) θ_star).prodMk (hasDerivAt_id 0))
    exact hr.deriv.symm
  have hΦ_fderiv : ∀ p : E × ℝ, fderiv ℝ Φ (θ_star, 0) p = H₀ p.1 + p.2 • v_lam := fun p ↦ by
    have hp : p = ContinuousLinearMap.inl ℝ E ℝ p.1 + p.2 • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, ← ContinuousLinearMap.comp_apply, hΦ_inl, hΦ_inr]
  let Ψ : ℝ × E → ℝ × E := fun q ↦ (q.1, Φ (q.2, q.1))
  let V : Set (ℝ × E) := Prod.swap ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage continuous_swap
  have h0V : ((0 : ℝ), θ_star) ∈ V := h0U
  have hΨ_C1 : ContDiffOn ℝ 1 Ψ V :=
    contDiffOn_fst.prodMk (hΦ_C1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hq ↦ hq)
  let L_fwd : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod
      (H₀.comp (ContinuousLinearMap.snd ℝ ℝ E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight v_lam)
  let L_inv : (ℝ × E) →L[ℝ] (ℝ × E) :=
    (ContinuousLinearMap.fst ℝ ℝ E).prod
      ((H_eq.symm : E →L[ℝ] E).comp
        (ContinuousLinearMap.snd ℝ ℝ E - (ContinuousLinearMap.fst ℝ ℝ E).smulRight v_lam))
  let L_eq : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    ContinuousLinearEquiv.equivOfInverse L_fwd L_inv
      (fun ⟨a, u⟩ ↦ by
        simp only [L_fwd, L_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, sub_apply, add_sub_cancel_right]
        exact Prod.ext rfl (H_eq.symm_apply_apply u))
      (fun ⟨a, w⟩ ↦ by
        simp only [L_fwd, L_inv, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.smulRight_apply, sub_apply]
        have hw : H₀ ((H_eq.symm : E →L[ℝ] E) (w - a • v_lam)) = w - a • v_lam :=
          H_eq.apply_symm_apply _
        rw [hw, sub_add_cancel])
  have hΨ_fderiv : (L_eq : (ℝ × E) →L[ℝ] (ℝ × E)) = fderiv ℝ Ψ (0, θ_star) := by
    let swapCLM : (ℝ × E) →L[ℝ] (E × ℝ) :=
      (ContinuousLinearMap.snd ℝ ℝ E).prod (ContinuousLinearMap.fst ℝ ℝ E)
    have hdΨ : HasFDerivAt Ψ L_fwd (0, θ_star) := by
      refine (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.prodMk ?_
      refine (hΦ_diff0.hasFDerivAt.comp (f := swapCLM) ((0 : ℝ), θ_star)
        swapCLM.hasFDerivAt).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun ⟨a, u⟩ ↦ by simp [swapCLM, hΦ_fderiv]
    exact hdΨ.fderiv.symm
  obtain ⟨Θ, hΘ_coe, h0_src, hΘ_sub, hΘ_symm_C1⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hΨ_C1 hV_open h0V le_rfl hΨ_fderiv
  have hΨ0 : Ψ (0, θ_star) = (0, 0) := by simp [Ψ, hΦ_root0]
  have h0_tgt : ((0 : ℝ), (0 : E)) ∈ Θ.target := by
    rw [← hΨ0, ← hΘ_coe]; exact Θ.map_source h0_src
  have hΘ_symm0 : Θ.symm (0, 0) = (0, θ_star) := by
    have h := Θ.left_inv h0_src; rwa [hΘ_coe, hΨ0] at h
  let θ_curve : ℝ → E := fun lam ↦ (Θ.symm (lam, 0)).2
  have hθ0 : θ_curve 0 = θ_star := by simp [θ_curve, hΘ_symm0]
  let W₀ : Set ℝ := (fun lam : ℝ ↦ (lam, (0 : E))) ⁻¹' Θ.target
  have hW₀_open : IsOpen W₀ := Θ.open_target.preimage (continuous_id.prodMk continuous_const)
  have h0W₀ : (0 : ℝ) ∈ W₀ := h0_tgt
  have hθ_C1_W₀ : ContDiffOn ℝ 1 θ_curve W₀ :=
    (hΘ_symm_C1.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ h ↦ h).snd
  have hθ_diff0 : DifferentiableAt ℝ θ_curve 0 :=
    (hθ_C1_W₀.contDiffAt (hW₀_open.mem_nhds h0W₀)).differentiableAt one_ne_zero
  have hW₀_props : ∀ lam ∈ W₀,
      (lam, θ_curve lam) ∈ Θ.source ∧ (θ_curve lam, lam) ∈ U ∧ Φ (θ_curve lam, lam) = 0 := by
    intro lam hlam
    have hsrc : Θ.symm (lam, 0) ∈ Θ.source := Θ.map_target hlam
    have hrinv : Ψ (Θ.symm (lam, 0)) = (lam, 0) := by rw [← hΘ_coe]; exact Θ.right_inv hlam
    have hfst : (Θ.symm (lam, 0)).1 = lam := congr_arg Prod.fst hrinv
    have heq : Θ.symm (lam, 0) = (lam, θ_curve lam) := Prod.ext hfst rfl
    rw [heq] at hsrc hrinv
    exact ⟨hsrc, hΘ_sub hsrc, congr_arg Prod.snd hrinv⟩
  have hvel_eq : H₀ (deriv θ_curve 0) + v_lam = 0 := by
    have hchain : HasDerivAt (fun lam ↦ Φ (θ_curve lam, lam))
        (fderiv ℝ Φ (θ_star, 0) (deriv θ_curve 0, 1)) 0 := by
      have hp : HasDerivAt (fun lam ↦ (θ_curve lam, lam)) (deriv θ_curve 0, 1) 0 :=
        hθ_diff0.hasDerivAt.prodMk (hasDerivAt_id 0)
      exact hΦ_diff0.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (Prod.ext hθ0.symm rfl)
    have hzero : HasDerivAt (fun lam ↦ Φ (θ_curve lam, lam)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : E)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW₀_open.mem_nhds h0W₀) fun lam hlam ↦ (hW₀_props lam hlam).2.2)
    have hu := hchain.unique hzero
    rwa [hΦ_fderiv, one_smul] at hu
  have hvel : deriv θ_curve 0 = -(H_eq.symm v_lam) := by
    have h1 : H_eq (deriv θ_curve 0) = -v_lam := eq_neg_of_add_eq_zero_left hvel_eq
    rw [← H_eq.symm_apply_apply (deriv θ_curve 0), h1, map_neg]
  have hvel_ne : deriv θ_curve 0 ≠ 0 := by
    rw [hvel, neg_ne_zero]
    exact (LinearEquiv.map_ne_zero_iff H_eq.symm.toLinearEquiv).mpr hcoup
  have hvel_norm : ‖deriv θ_curve 0‖ ≤ ‖v_lam‖ / μ := by
    rw [hvel, norm_neg]
    calc ‖(H_eq.symm : E →L[ℝ] E) v_lam‖
        ≤ ‖(H_eq.symm : E →L[ℝ] E)‖ * ‖v_lam‖ := (H_eq.symm : E →L[ℝ] E).le_opNorm v_lam
      _ ≤ (1 / μ) * ‖v_lam‖ :=
          mul_le_mul_of_nonneg_right (norm_coerciveEquiv_symm_le hmin.mu_pos hmin.coercive)
            (norm_nonneg _)
      _ = ‖v_lam‖ / μ := one_div_mul_eq_div _ _
  have hHess0 : partialHessTheta F (θ_star, 0) = H₀ := by
    simp [hED_eq, hH₀_eq]
  have hHess_at0 : ContinuousAt (fun lam ↦ partialHessTheta F (θ_curve lam, lam)) 0 := by
    have hc1 : ContinuousAt (partialHessTheta F) (θ_star, 0) :=
      hHess_cont.continuousAt (hU_open.mem_nhds h0U)
    have hc2 : ContinuousAt (fun lam ↦ (θ_curve lam, lam)) 0 :=
      hθ_diff0.continuousAt.prodMk continuousAt_id
    exact hc1.comp_of_eq hc2 (Prod.ext hθ0 rfl)
  have hHess_ev : ∀ᶠ lam in 𝓝 (0 : ℝ),
      lam ∈ W₀ ∧ ‖partialHessTheta F (θ_curve lam, lam) - H₀‖ ≤ μ / 2 := by
    refine (Filter.eventually_of_mem (hW₀_open.mem_nhds h0W₀) fun _ h ↦ h).and ?_
    have hb : Metric.closedBall H₀ (μ / 2) ∈ 𝓝 (partialHessTheta F (θ_curve 0, 0)) := by
      rw [hθ0, hHess0]
      exact Metric.closedBall_mem_nhds H₀ (by linarith [hmin.mu_pos])
    exact (hHess_at0.eventually hb).mono fun lam hlam ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hlam
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hHess_ev
  let lam_max : ℝ := min 1 (r / 2)
  have hlam_pos : 0 < lam_max := lt_min zero_lt_one (half_pos hr_pos)
  have hlam_Ioc : lam_max ∈ Set.Ioc (0 : ℝ) 1 := ⟨hlam_pos, min_le_left _ _⟩
  have hIcc_ball : Set.Icc (0 : ℝ) lam_max ⊆ Metric.ball (0 : ℝ) r := fun lam hlam ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hlam.1]
    exact (hlam.2.trans (min_le_right 1 (r / 2))).trans_lt (half_lt_self hr_pos)
  have hIcc_W₀ : Set.Icc (0 : ℝ) lam_max ⊆ W₀ :=
    fun lam hlam ↦ (hr_ball (hIcc_ball hlam)).1
  refine ⟨lam_max, θ_curve, hlam_Ioc, ⟨hθ_C1_W₀.mono hIcc_W₀, hθ_diff0⟩,
    ⟨hθ0, fun lam hlam ↦ (hW₀_props lam (hIcc_W₀ hlam)).2.2⟩, ?_,
    ⟨hvel, hvel_ne, hvel_norm⟩, fun lam hlam ↦ ?_⟩
  · intro γ hγ_cont hγ0 hγ_root
    let I : Set ℝ := Set.Icc 0 lam_max
    have hprec : PreconnectedSpace I := Subtype.preconnectedSpace isPreconnected_Icc
    have hf₁_cont : Continuous (fun x : I ↦ (x.1, γ x.1)) :=
      continuous_subtype_val.prodMk (continuousOn_iff_continuous_domRestrict.mp hγ_cont)
    have hf₂_cont : Continuous (fun x : I ↦ θ_curve x.1) :=
      continuousOn_iff_continuous_domRestrict.mp (hθ_C1_W₀.mono hIcc_W₀).continuousOn
    let A : Set I := {x : I | γ x.1 = θ_curve x.1}
    have hA_closed : IsClosed A :=
      isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hγ_cont) hf₂_cont
    have hA_eq : A = (fun x : I ↦ (x.1, γ x.1)) ⁻¹' Θ.source := by
      ext x; simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rw [hx]; exact (hW₀_props x.1 (hIcc_W₀ x.2)).1
      · have hsrc2 := (hW₀_props x.1 (hIcc_W₀ x.2)).1
        have heval : Θ (x.1, γ x.1) = Θ (x.1, θ_curve x.1) := by
          rw [hΘ_coe]; dsimp [Ψ]
          rw [hγ_root x.1 x.2, (hW₀_props x.1 (hIcc_W₀ x.2)).2.2]
        exact (Prod.ext_iff.mp (Θ.injOn hx hsrc2 heval)).2
    have hA_open : IsOpen A := hA_eq ▸ Θ.open_source.preimage hf₁_cont
    have hA_ne : A.Nonempty :=
      ⟨⟨0, Set.left_mem_Icc.mpr hlam_pos.le⟩, by dsimp [A]; rw [hγ0, hθ0]⟩
    have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
    intro lam hlam
    have hx : (⟨lam, hlam⟩ : I) ∈ A := by rw [hA_univ]; trivial
    exact hx
  · have hclose : ‖partialHessTheta F (θ_curve lam, lam) - H₀‖ ≤ μ / 2 :=
      (hr_ball (hIcc_ball hlam)).2
    have hweyl : ∀ u : E, (μ / 2) * ‖u‖ ^ 2 ≤ ⟪partialHessTheta F (θ_curve lam, lam) u, u⟫_ℝ := by
      intro u
      set E_lam := partialHessTheta F (θ_curve lam, lam) - H₀
      have hdiff_u : partialHessTheta F (θ_curve lam, lam) u = H₀ u + E_lam u := by simp [E_lam]
      have hE_le : |⟪E_lam u, u⟫_ℝ| ≤ (μ / 2) * ‖u‖ ^ 2 := by
        calc |⟪E_lam u, u⟫_ℝ|
            ≤ ‖E_lam u‖ * ‖u‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖E_lam‖ * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (E_lam.le_opNorm u) (norm_nonneg _)
          _ ≤ ((μ / 2) * ‖u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hclose (norm_nonneg _)) (norm_nonneg _)
          _ = (μ / 2) * ‖u‖ ^ 2 := by ring
      rw [hdiff_u, inner_add_left]
      linarith [hmin.coercive u, abs_le.mp hE_le]
    have hg_C2 : ContDiffAt ℝ 2 (fun θ ↦ F (θ, lam)) (θ_curve lam) :=
      (hU_cd _ (hW₀_props lam (hIcc_W₀ hlam)).2.1).comp (θ_curve lam)
        (contDiffAt_id.prodMk contDiffAt_const)
    obtain ⟨_, hstrict, hloc⟩ := isStrictLocalMin_of_coercive_hessian hg_C2
      (hW₀_props lam (hIcc_W₀ hlam)).2.2 (half_pos hmin.mu_pos) hweyl
    exact ⟨hclose, hweyl, hstrict, hloc⟩

/-! ### 3. Linear Parameter-Slice SE Energy and Homotopy Energy Functionals -/

/-- Depth-$D$ SE VQE energy restricted to a continuous linear parameter slice
`ι : E →L[ℝ] FlatSEParams n D`. -/
noncomputable def seSliceEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H U_ent : NQuBitMatrix n) (D : ℕ) (ι : E →L[ℝ] FlatSEParams n D) (x : E) : ℝ :=
  flatSEEnergy H U_ent D (ι x)

lemma seSliceEnergy_def {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H U_ent : NQuBitMatrix n) (D : ℕ) (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    seSliceEnergy H U_ent D ι x = flatSEEnergy H U_ent D (ι x) := rfl

@[simp] lemma seSliceEnergy_id {n : ℕ} (H U_ent : NQuBitMatrix n) (D : ℕ) (θ : FlatSEParams n D) :
    seSliceEnergy H U_ent D (.id ℝ (FlatSEParams n D)) θ = flatSEEnergy H U_ent D θ := rfl

/-- Smoothness ($C^\infty$) of `seSliceEnergy` along any continuous linear parameter slice `ι`. -/
theorem contDiff_seSliceEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H U_ent : NQuBitMatrix n) (D : ℕ) (ι : E →L[ℝ] FlatSEParams n D) (m : WithTop ℕ∞) :
    ContDiff ℝ m (seSliceEnergy H U_ent D ι) :=
  (contDiff_flatSEEnergy H U_ent D m).comp ι.contDiff

/-- Joint quantum SE homotopy energy $F(\mathbf{x}, \lambda)$ along a continuous linear parameter
slice `ι : E →L[ℝ] FlatSEParams n D`. -/
noncomputable def seSliceHomotopyEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (ι : E →L[ℝ] FlatSEParams n D) (p : E × ℝ) : ℝ :=
  flatHomotopyEnergy H U_ent G D (ι p.1, p.2)

lemma seSliceHomotopyEnergy_def {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (ι : E →L[ℝ] FlatSEParams n D) (p : E × ℝ) :
    seSliceHomotopyEnergy H U_ent G D ι p = flatHomotopyEnergy H U_ent G D (ι p.1, p.2) := rfl

@[simp] lemma seSliceHomotopyEnergy_zero {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (ι : E →L[ℝ] FlatSEParams n D) (x : E) :
    seSliceHomotopyEnergy H U_ent G D ι (x, 0) = seSliceEnergy H U_ent D ι x :=
  flatHomotopyEnergy_zero H U_ent G D (ι x)

@[simp] lemma seSliceHomotopyEnergy_id {n : ℕ} (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (p : FlatSEParams n D × ℝ) :
    seSliceHomotopyEnergy H U_ent G D (.id ℝ (FlatSEParams n D)) p =
      flatHomotopyEnergy H U_ent G D p := rfl

/-- Smoothness ($C^\infty$) of `seSliceHomotopyEnergy` for any continuous linear parameter slice
`ι`. -/
theorem contDiff_seSliceHomotopyEnergy {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H U_ent G : NQuBitMatrix n) (D : ℕ)
    (ι : E →L[ℝ] FlatSEParams n D) (m : WithTop ℕ∞) :
    ContDiff ℝ m (seSliceHomotopyEnergy H U_ent G D ι) :=
  (contDiff_flatHomotopyEnergy H U_ent G D m).comp ((ι.contDiff.comp contDiff_fst).prodMk
    contDiff_snd)

end Papers.arxiv_2607_16800
