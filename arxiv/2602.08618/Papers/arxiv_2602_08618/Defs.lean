module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiya Sakabe, "Nesterov's accelerated
   gradient for unbounded convex functions finds the minimum-norm point in the dual space",
   arXiv:2602.08618, https://arxiv.org/abs/2602.08618v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Topology

/-!
# Core Definitions for Unbounded Convex First-Order Methods

Shared definitions and non-unfolding `@[simp]`/`_def` API lemmas for the formalization of
Keiya Sakabe, *"Nesterov's Accelerated Gradient for Unbounded Convex Functions Finds the
Minimum-Norm Point in the Dual Space"* (`arXiv:2602.08618`).

## Main declarations

* Convexity and smoothness (§2): `IsSmoothConvex`, `effDom`, `dualDomain`, `dualDiv`,
  `dualDivReal`, `minNormPoint`, `HasMinNormPoint`, `shiftedObj`, `HasDualUpperBound`.
* Mirror descent and gradient descent (§3): `IsMirrorSmoothOn`, `cumsum`, `gdSeq`,
  `gdAvgDisp`, `mirrorThetaSeq`, `mirrorXSeq`, `mdEnergy`.
* Continuous-time AMD and NAG ODEs (§4): `IsAmdSol`, `IsNagSol`, `amdEnergy`, `nagVelDual`,
  `nagDispDual`, `nagPrimalEnergy`.
* Discrete-time accelerated gradient methods (§5): `IsNagStepSize`, `IsNagMethod`,
  `IsNagMethodTwo`, `nagTwoX`, `nagTwoY`, `nagThreeZ`, `nesterovAlpha`, `nesterovASeq`,
  `quadASeq`, `nagDiscreteEnergy`, `nagPScale`, `nagPSeq`, `nagBCoeff`, `nagCCoeff`,
  `nagCPrimeCoeff`, `nagQScale`, `nagQSeq`, `nagTildeBCoeff`, `nagTildeCCoeff`,
  `nagTildeCPrimeCoeff`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2602.08618`):
* `\label{sec:preliminaries}`, `\label{dfn:minimum-norm point}`.
* `\label{sec:gd}`, `\label{dfn:boundeddual}`.
* `\label{sec:continuous-time}`, `\label{dfn:Lyapunov_continuous}`.
* `\label{sec:discrete-time}`,
  `\label{rem:discrete_specific_coefficients}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped InnerProductSpace

namespace Papers.arxiv_2602_08618

/-! ### Preliminaries: Smooth Convexity, Dual Space, Dual Divergence, Minimum-Norm Point -/

section PreliminariesComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Class `\mathcal{F}_L(E)` of `L`-smooth convex functions on `E` (`L > 0`, convex on
`Set.univ`, and globally differentiable with `L`-Lipschitz gradient `gradient f`). -/
def IsSmoothConvex (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)

/-- Unfolding identity for `IsSmoothConvex`. -/
theorem isSmoothConvex_def (L : ℝ) (f : E → ℝ) :
    IsSmoothConvex L f =
      (0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f)) := by
  rfl

/-- Characterization of `IsSmoothConvex`. -/
@[simp]
theorem isSmoothConvex_iff {L : ℝ} {f : E → ℝ} :
    IsSmoothConvex L f ↔
      0 < L ∧ ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

/-- Positivity of the smoothness parameter `L`. -/
theorem IsSmoothConvex.pos {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) : 0 < L := hf.1

/-- Nonnegativity of the smoothness parameter `L`. -/
theorem IsSmoothConvex.nonneg {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) : 0 ≤ L := hf.1.le

/-- Global convexity of `f` on `E`. -/
theorem IsSmoothConvex.convexOn {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    ConvexOn ℝ univ f :=
  hf.2.1

/-- Lipschitz gradient property of `f` with `gradient f`. -/
theorem IsSmoothConvex.hasLipschitzGrad {L : ℝ} {f : E → ℝ} (hf : IsSmoothConvex L f) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  hf.2.2

end PreliminariesComplete

/-- Effective domain `{x | f x ≠ ⊤}` of an extended-real function `f : E → EReal`. -/
def effDom {E : Type*} (f : E → EReal) : Set E := {x : E | f x ≠ ⊤}

/-- Defining set identity for `effDom`. -/
theorem effDom_def {E : Type*} (f : E → EReal) : effDom f = {x : E | f x ≠ ⊤} := by rfl

/-- Membership characterization for `effDom`. -/
@[simp]
theorem mem_effDom_iff {E : Type*} {f : E → EReal} {x : E} : x ∈ effDom f ↔ f x ≠ ⊤ := by rfl

section PreliminariesDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Effective domain `\mathrm{dom}\, f^\ast` of the Legendre-Fenchel conjugate of `f : E → ℝ`. -/
def dualDomain (f : E → ℝ) : Set E :=
  effDom (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)))

/-- Defining set identity for `dualDomain`. -/
theorem dualDomain_def (f : E → ℝ) :
    dualDomain f =
      {p : E | TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p ≠ ⊤} := by
  rfl

/-- Membership characterization for `dualDomain`. -/
@[simp]
theorem mem_dualDomain_iff {f : E → ℝ} {p : E} :
    p ∈ dualDomain f ↔ TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p ≠ ⊤ := by
  rfl

/-- Extended-real dual divergence `D_f(x, p) = f x + f⋆ p - ⟪p, x⟫`. -/
def dualDiv (f : E → EReal) (x p : E) : EReal :=
  f x + TauCeti.fenchelConjugate (innerₗ E) f p - ((⟪p, x⟫_ℝ : ℝ) : EReal)

/-- Unfolding identity for `dualDiv`. -/
theorem dualDiv_def (f : E → EReal) (x p : E) :
    dualDiv f x p =
      f x + TauCeti.fenchelConjugate (innerₗ E) f p - ((⟪p, x⟫_ℝ : ℝ) : EReal) := by
  rfl

/-- Real-valued dual divergence `D_f(x, p) = f x + (f⋆ p).toReal - ⟪p, x⟫` for `f : E → ℝ`.
Analytic nonnegativity and conjugate identities require `p ∈ dualDomain f`. -/
def dualDivReal (f : E → ℝ) (x p : E) : ℝ :=
  f x + (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal - ⟪p, x⟫_ℝ

/-- Unfolding identity for `dualDivReal`. -/
theorem dualDivReal_def (f : E → ℝ) (x p : E) :
    dualDivReal f x p =
      f x + (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal -
        ⟪p, x⟫_ℝ := by
  rfl

/-- Minimum-norm point `p⋆` of `closure (dualDomain f)`, returning `0` if none exists. -/
def minNormPoint (f : E → ℝ) : E := by
  classical
  exact if h : ∃ p ∈ closure (dualDomain f), ∀ q ∈ closure (dualDomain f), ‖p‖ ≤ ‖q‖
    then h.choose else 0

/-- Defining choice expression for `minNormPoint`. -/
theorem minNormPoint_def (f : E → ℝ) :
    minNormPoint f =
      @dite E (∃ p ∈ closure (dualDomain f), ∀ q ∈ closure (dualDomain f), ‖p‖ ≤ ‖q‖)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- Predicate expressing that `dualDomain f` attains its minimum norm at `minNormPoint f`. -/
def HasMinNormPoint (f : E → ℝ) : Prop :=
  minNormPoint f ∈ dualDomain f

/-- Unfolding identity for `HasMinNormPoint`. -/
theorem hasMinNormPoint_def (f : E → ℝ) :
    HasMinNormPoint f = (minNormPoint f ∈ dualDomain f) := by
  rfl

/-- Membership characterization for `HasMinNormPoint`. -/
@[simp]
theorem hasMinNormPoint_iff {f : E → ℝ} :
    HasMinNormPoint f ↔ minNormPoint f ∈ dualDomain f := by
  rfl

/-- Shifted objective `g x = f x - ⟪minNormPoint f, x⟫_ℝ`. -/
def shiftedObj (f : E → ℝ) (x : E) : ℝ :=
  f x - ⟪minNormPoint f, x⟫_ℝ

/-- Unapplied defining identity for `shiftedObj`. -/
theorem shiftedObj_def (f : E → ℝ) :
    shiftedObj f = fun x ↦ f x - ⟪minNormPoint f, x⟫_ℝ := by
  rfl

/-- Evaluation formula for `shiftedObj`. -/
@[simp]
theorem shiftedObj_apply (f : E → ℝ) (x : E) :
    shiftedObj f x = f x - ⟪minNormPoint f, x⟫_ℝ := by
  rfl

/-- Bounded-dual condition `f⋆ ≤ M`: `(f⋆ p).toReal ≤ M` for every `p ∈ dualDomain f`. -/
def HasDualUpperBound (f : E → ℝ) (M : ℝ) : Prop :=
  ∀ p ∈ dualDomain f,
    (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal ≤ M

/-- Unfolding identity for `HasDualUpperBound`. -/
theorem hasDualUpperBound_def (f : E → ℝ) (M : ℝ) :
    HasDualUpperBound f M =
      (∀ p ∈ dualDomain f,
        (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal ≤ M) := by
  rfl

/-- Characterization of `HasDualUpperBound`. -/
@[simp]
theorem hasDualUpperBound_iff {f : E → ℝ} {M : ℝ} :
    HasDualUpperBound f M ↔
      ∀ p ∈ dualDomain f,
        (TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) p).toReal ≤ M := by
  rfl

end PreliminariesDefs

/-! ### Mirror Descent and Gradient Descent -/

/-- Cumulative step-size sum `a_k = ∑ i < k, η i` (`a_0 = 0`). -/
def cumsum (η : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, η i

/-- Unapplied defining identity for `cumsum`. -/
theorem cumsum_def (η : ℕ → ℝ) : cumsum η = fun k ↦ ∑ i ∈ Finset.range k, η i := by rfl

/-- Evaluation formula for `cumsum`. -/
@[simp]
theorem cumsum_apply (η : ℕ → ℝ) (k : ℕ) : cumsum η k = ∑ i ∈ Finset.range k, η i := by rfl

section MirrorAndGDDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Objective regularity for mirror descent and accelerated mirror descent: `0 < LF` and `F` is
defined and Fréchet differentiable on an open set `U ⊇ 𝒳`, convex on `𝒳`, with `LF`-Lipschitz
gradient on `𝒳`. -/
def IsMirrorSmoothOn (LF : ℝ) (𝒳 : Set E) (F : E → ℝ) : Prop :=
  0 < LF ∧
    ∃ U : Set E, IsOpen U ∧ 𝒳 ⊆ U ∧ ConvexOn ℝ 𝒳 F ∧
      (∀ x ∈ U, DifferentiableAt ℝ F x) ∧
      (∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖gradient F x - gradient F y‖ ≤ LF * ‖x - y‖)

/-- Unfolding identity for `IsMirrorSmoothOn`. -/
theorem isMirrorSmoothOn_def (LF : ℝ) (𝒳 : Set E) (F : E → ℝ) :
    IsMirrorSmoothOn LF 𝒳 F =
      (0 < LF ∧
        ∃ U : Set E, IsOpen U ∧ 𝒳 ⊆ U ∧ ConvexOn ℝ 𝒳 F ∧
          (∀ x ∈ U, DifferentiableAt ℝ F x) ∧
          (∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖gradient F x - gradient F y‖ ≤ LF * ‖x - y‖)) := by
  rfl

/-- Characterization of `IsMirrorSmoothOn`. -/
@[simp]
theorem isMirrorSmoothOn_iff {LF : ℝ} {𝒳 : Set E} {F : E → ℝ} :
    IsMirrorSmoothOn LF 𝒳 F ↔
      0 < LF ∧
        ∃ U : Set E, IsOpen U ∧ 𝒳 ⊆ U ∧ ConvexOn ℝ 𝒳 F ∧
          (∀ x ∈ U, DifferentiableAt ℝ F x) ∧
          (∀ x ∈ 𝒳, ∀ y ∈ 𝒳, ‖gradient F x - gradient F y‖ ≤ LF * ‖x - y‖) := by
  rfl

/-- Gradient descent iterates `x_{k+1} = x_k - η_k • ∇f(x_k)`. -/
def gdSeq (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => gdSeq f η x₀ k - η k • gradient f (gdSeq f η x₀ k)

/-- Base step of `gdSeq`. -/
@[simp]
theorem gdSeq_zero (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) : gdSeq f η x₀ 0 = x₀ := by rfl

/-- Recursive step of `gdSeq`. -/
@[simp]
theorem gdSeq_succ (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdSeq f η x₀ (k + 1) = gdSeq f η x₀ k - η k • gradient f (gdSeq f η x₀ k) := by
  rfl

/-- Normalized negative displacement `q_k = -(x_k - x_0) / a_k` of gradient descent (`k ≥ 1`). -/
def gdAvgDisp (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  -(1 / cumsum η k) • (gdSeq f η x₀ k - x₀)

/-- Unfolding identity for `gdAvgDisp`. -/
theorem gdAvgDisp_def (f : E → ℝ) (η : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    gdAvgDisp f η x₀ k = -(1 / cumsum η k) • (gdSeq f η x₀ k - x₀) := by
  rfl

/-- Dual sequence `θ_k` of unconstrained mirror descent (`θ_{k+1} = θ_k - η_k ∇F(∇ψ⋆(θ_k))`). -/
def mirrorThetaSeq (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) : ℕ → E
  | 0 => θ₀
  | k + 1 =>
    mirrorThetaSeq ψStar F η θ₀ k -
      η k • gradient F (gradient ψStar (mirrorThetaSeq ψStar F η θ₀ k))

/-- Base step of `mirrorThetaSeq`. -/
@[simp]
theorem mirrorThetaSeq_zero (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) :
    mirrorThetaSeq ψStar F η θ₀ 0 = θ₀ := by
  rfl

/-- Recursive step of `mirrorThetaSeq`. -/
@[simp]
theorem mirrorThetaSeq_succ (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) (k : ℕ) :
    mirrorThetaSeq ψStar F η θ₀ (k + 1) =
      mirrorThetaSeq ψStar F η θ₀ k -
        η k • gradient F (gradient ψStar (mirrorThetaSeq ψStar F η θ₀ k)) := by
  rfl

/-- Primal sequence `X_k = ∇ψ⋆(θ_k)` of unconstrained mirror descent. -/
def mirrorXSeq (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) (k : ℕ) : E :=
  gradient ψStar (mirrorThetaSeq ψStar F η θ₀ k)

/-- Unapplied defining identity for `mirrorXSeq`. -/
theorem mirrorXSeq_def (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) :
    mirrorXSeq ψStar F η θ₀ = fun k ↦ gradient ψStar (mirrorThetaSeq ψStar F η θ₀ k) := by
  rfl

/-- Evaluation formula for `mirrorXSeq`. -/
@[simp]
theorem mirrorXSeq_apply (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ : E) (k : ℕ) :
    mirrorXSeq ψStar F η θ₀ k = gradient ψStar (mirrorThetaSeq ψStar F η θ₀ k) := by
  rfl

/-- Energy function `V_w^(k) = a_k (F(X_k) - F(w)) + D_{ψ⋆}(θ_k, w)` for mirror descent. -/
def mdEnergy (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ w : E) (k : ℕ) : ℝ :=
  cumsum η k * (F (mirrorXSeq ψStar F η θ₀ k) - F w) +
    dualDivReal ψStar (mirrorThetaSeq ψStar F η θ₀ k) w

/-- Unfolding identity for `mdEnergy`. -/
theorem mdEnergy_def (ψStar F : E → ℝ) (η : ℕ → ℝ) (θ₀ w : E) (k : ℕ) :
    mdEnergy ψStar F η θ₀ w k =
      cumsum η k * (F (mirrorXSeq ψStar F η θ₀ k) - F w) +
        dualDivReal ψStar (mirrorThetaSeq ψStar F η θ₀ k) w := by
  rfl

end MirrorAndGDDefs

/-! ### Continuous-Time AMD and NAG ODEs -/

section ContinuousComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Predicate that `(X, Z)` is a global `C^1([0, ∞))` solution to the accelerated mirror
descent ODE with parameter `R > 0` and initial condition `Z(0) = Z₀, X(0) = ∇ψ⋆(Z₀)`. -/
def IsAmdSol (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (X Z : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 X (Ici 0) ∧ ContDiffOn ℝ 1 Z (Ici 0) ∧
    Z 0 = Z₀ ∧ X 0 = gradient ψStar Z₀ ∧
    (∀ t ≥ 0, X t ∈ dualDomain ψStar) ∧
    (∀ t > 0, HasDerivAt X ((R / t) • (gradient ψStar (Z t) - X t)) t) ∧
    (∀ t > 0, HasDerivAt Z (-(t / R) • gradient F (X t)) t)

/-- Unfolding identity for `IsAmdSol`. -/
theorem isAmdSol_def (ψStar F : E → ℝ) (R : ℝ) (Z₀ : E) (X Z : ℝ → E) :
    IsAmdSol ψStar F R Z₀ X Z =
      (ContDiffOn ℝ 1 X (Ici 0) ∧ ContDiffOn ℝ 1 Z (Ici 0) ∧
        Z 0 = Z₀ ∧ X 0 = gradient ψStar Z₀ ∧
        (∀ t ≥ 0, X t ∈ dualDomain ψStar) ∧
        (∀ t > 0, HasDerivAt X ((R / t) • (gradient ψStar (Z t) - X t)) t) ∧
        (∀ t > 0, HasDerivAt Z (-(t / R) • gradient F (X t)) t)) := by
  rfl

/-- Characterization of `IsAmdSol`. -/
@[simp]
theorem isAmdSol_iff {ψStar F : E → ℝ} {R : ℝ} {Z₀ : E} {X Z : ℝ → E} :
    IsAmdSol ψStar F R Z₀ X Z ↔
      ContDiffOn ℝ 1 X (Ici 0) ∧ ContDiffOn ℝ 1 Z (Ici 0) ∧
        Z 0 = Z₀ ∧ X 0 = gradient ψStar Z₀ ∧
        (∀ t ≥ 0, X t ∈ dualDomain ψStar) ∧
        (∀ t > 0, HasDerivAt X ((R / t) • (gradient ψStar (Z t) - X t)) t) ∧
        (∀ t > 0, HasDerivAt Z (-(t / R) • gradient F (X t)) t) := by
  rfl

/-- Predicate that `(x, z)` is a global `C^1([0, ∞))` solution to the first-order NAG ODE
system `x'(t) = (r/t)(z(t) - x(t))`, `z'(t) = -(t/r) ∇f(x(t))` with `x(0) = z(0) = x₀`. -/
def IsNagSol (f : E → ℝ) (r : ℝ) (x₀ : E) (x z : ℝ → E) : Prop :=
  ContDiffOn ℝ 1 x (Ici 0) ∧ ContDiffOn ℝ 1 z (Ici 0) ∧
    x 0 = x₀ ∧ z 0 = x₀ ∧
    (∀ t > 0, HasDerivAt x ((r / t) • (z t - x t)) t) ∧
    (∀ t > 0, HasDerivAt z (-(t / r) • gradient f (x t)) t)

/-- Unfolding identity for `IsNagSol`. -/
theorem isNagSol_def (f : E → ℝ) (r : ℝ) (x₀ : E) (x z : ℝ → E) :
    IsNagSol f r x₀ x z =
      (ContDiffOn ℝ 1 x (Ici 0) ∧ ContDiffOn ℝ 1 z (Ici 0) ∧
        x 0 = x₀ ∧ z 0 = x₀ ∧
        (∀ t > 0, HasDerivAt x ((r / t) • (z t - x t)) t) ∧
        (∀ t > 0, HasDerivAt z (-(t / r) • gradient f (x t)) t)) := by
  rfl

/-- Characterization of `IsNagSol`. -/
@[simp]
theorem isNagSol_iff {f : E → ℝ} {r : ℝ} {x₀ : E} {x z : ℝ → E} :
    IsNagSol f r x₀ x z ↔
      ContDiffOn ℝ 1 x (Ici 0) ∧ ContDiffOn ℝ 1 z (Ici 0) ∧
        x 0 = x₀ ∧ z 0 = x₀ ∧
        (∀ t > 0, HasDerivAt x ((r / t) • (z t - x t)) t) ∧
        (∀ t > 0, HasDerivAt z (-(t / r) • gradient f (x t)) t) := by
  rfl

end ContinuousComplete

section ContinuousDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous AMD energy function `V_w(t) = (t^2 / R)(F(X(t)) - F(w)) + R D_{ψ⋆}(Z(t), w)`. -/
def amdEnergy (ψStar F : E → ℝ) (R : ℝ) (X Z : ℝ → E) (w : E) (t : ℝ) : ℝ :=
  (t ^ 2 / R) * (F (X t) - F w) + R * dualDivReal ψStar (Z t) w

/-- Unfolding identity for `amdEnergy`. -/
theorem amdEnergy_def (ψStar F : E → ℝ) (R : ℝ) (X Z : ℝ → E) (w : E) (t : ℝ) :
    amdEnergy ψStar F R X Z w t =
      (t ^ 2 / R) * (F (X t) - F w) + R * dualDivReal ψStar (Z t) w := by
  rfl

/-- Normalized negative velocity `p(t) = (r(r + 2) / t^2)(x(t) - z(t))` of the NAG ODE
(matching `-(r + 2)/t • x'(t)` for `t > 0`). -/
def nagVelDual (x z : ℝ → E) (r t : ℝ) : E :=
  (r * (r + 2) / t ^ 2) • (x t - z t)

/-- Unfolding identity for `nagVelDual`. -/
theorem nagVelDual_def (x z : ℝ → E) (r t : ℝ) :
    nagVelDual x z r t = (r * (r + 2) / t ^ 2) • (x t - z t) := by
  rfl

/-- Normalized negative displacement `q(t) = -(2(r + 2) / t^2)(x(t) - x₀)` of the NAG ODE. -/
def nagDispDual (x : ℝ → E) (x₀ : E) (r t : ℝ) : E :=
  -(2 * (r + 2) / t ^ 2) • (x t - x₀)

/-- Unfolding identity for `nagDispDual`. -/
theorem nagDispDual_def (x : ℝ → E) (x₀ : E) (r t : ℝ) :
    nagDispDual x x₀ r t = -(2 * (r + 2) / t ^ 2) • (x t - x₀) := by
  rfl

/-- Primal-based continuous-time energy function for `r = 2`:
`𝒱_w(t) = (t^2 / 2)(g(x(t)) - g(w)) + ‖z(t) + (t^2 / 4) p⋆ - w‖^2`. -/
def nagPrimalEnergy (f : E → ℝ) (x z : ℝ → E) (w : E) (t : ℝ) : ℝ :=
  (t ^ 2 / 2) * (shiftedObj f (x t) - shiftedObj f w) +
    ‖z t + (t ^ 2 / 4) • minNormPoint f - w‖ ^ 2

/-- Unfolding identity for `nagPrimalEnergy`. -/
theorem nagPrimalEnergy_def (f : E → ℝ) (x z : ℝ → E) (w : E) (t : ℝ) :
    nagPrimalEnergy f x z w t =
      (t ^ 2 / 2) * (shiftedObj f (x t) - shiftedObj f w) +
        ‖z t + (t ^ 2 / 4) • minNormPoint f - w‖ ^ 2 := by
  rfl

end ContinuousDefs

/-! ### Discrete-Time Accelerated Gradient Method -/

/-- Parameter condition on `(A_k)` for the discrete accelerated gradient method: `A_0 = 0`,
`0 < δ^+ A_k ≤ 2 √(A_{k+1} / L)` for all `k`, and `δ^+ A_k = Θ(k)`. -/
def IsNagStepSize (L : ℝ) (A : ℕ → ℝ) : Prop :=
  A 0 = 0 ∧
    (∀ k, 0 < A (k + 1) - A k ∧ A (k + 1) - A k ≤ 2 * Real.sqrt (A (k + 1) / L)) ∧
    IsTheta atTop (fun k ↦ A (k + 1) - A k) (fun k : ℕ ↦ (k : ℝ))

/-- Unfolding identity for `IsNagStepSize`. -/
theorem isNagStepSize_def (L : ℝ) (A : ℕ → ℝ) :
    IsNagStepSize L A =
      (A 0 = 0 ∧
        (∀ k, 0 < A (k + 1) - A k ∧ A (k + 1) - A k ≤ 2 * Real.sqrt (A (k + 1) / L)) ∧
        IsTheta atTop (fun k ↦ A (k + 1) - A k) (fun k : ℕ ↦ (k : ℝ))) := by
  rfl

/-- Characterization of `IsNagStepSize`. -/
@[simp]
theorem isNagStepSize_iff {L : ℝ} {A : ℕ → ℝ} :
    IsNagStepSize L A ↔
      A 0 = 0 ∧
        (∀ k, 0 < A (k + 1) - A k ∧ A (k + 1) - A k ≤ 2 * Real.sqrt (A (k + 1) / L)) ∧
        IsTheta atTop (fun k ↦ A (k + 1) - A k) (fun k : ℕ ↦ (k : ℝ)) := by
  rfl

/-- Classical Nesterov momentum sequence `α_0 = 1`, `α_{k+1} = (1 + √(1 + 4 α_k^2)) / 2`. -/
def nesterovAlpha : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * nesterovAlpha k ^ 2)) / 2

/-- Base step of `nesterovAlpha`. -/
@[simp]
theorem nesterovAlpha_zero : nesterovAlpha 0 = 1 := by rfl

/-- Recursive step of `nesterovAlpha`. -/
@[simp]
theorem nesterovAlpha_succ (k : ℕ) :
    nesterovAlpha (k + 1) = (1 + Real.sqrt (1 + 4 * nesterovAlpha k ^ 2)) / 2 := by
  rfl

/-- Step-size schedule `A_k` induced by Nesterov's sequence: `A_k = (4 / L) ∑_{i < k} α_i`. -/
def nesterovASeq (L : ℝ) (k : ℕ) : ℝ :=
  (4 / L) * ∑ i ∈ Finset.range k, nesterovAlpha i

/-- Unapplied defining identity for `nesterovASeq`. -/
theorem nesterovASeq_def (L : ℝ) :
    nesterovASeq L = fun k ↦ (4 / L) * ∑ i ∈ Finset.range k, nesterovAlpha i := by
  rfl

/-- Evaluation formula for `nesterovASeq`. -/
@[simp]
theorem nesterovASeq_apply (L : ℝ) (k : ℕ) :
    nesterovASeq L k = (4 / L) * ∑ i ∈ Finset.range k, nesterovAlpha i := by
  rfl

/-- Simple quadratic schedule `A_k = k (k + 1) / L`. -/
def quadASeq (L : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1) / L

/-- Unapplied defining identity for `quadASeq`. -/
theorem quadASeq_def (L : ℝ) :
    quadASeq L = fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) + 1) / L := by
  rfl

/-- Evaluation formula for `quadASeq`. -/
@[simp]
theorem quadASeq_apply (L : ℝ) (k : ℕ) : quadASeq L k = (k : ℝ) * ((k : ℝ) + 1) / L := by rfl

/-- Scaling coefficient `P_k = 4 A_k A_{k+1} / (δ^+ A_k ∑_{i=1}^k A_i δ^+ A_i)` (`k ≥ 1`). -/
def nagPScale (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * A k * A (k + 1) / ((A (k + 1) - A k) * ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i))

/-- Unfolding identity for `nagPScale`. -/
theorem nagPScale_def (A : ℕ → ℝ) (k : ℕ) :
    nagPScale A k =
      4 * A k * A (k + 1) /
        ((A (k + 1) - A k) * ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)) := by
  rfl

/-- Discrete rate coefficient `B_k` for `‖p^{(k)} - p⋆‖^2 ≤ B_k D_f(x_0, p⋆)`. -/
def nagBCoeff (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  8 * ((A k * Real.sqrt (A (k + 1)) +
    ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))) /
      ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)) ^ 2

/-- Unfolding identity for `nagBCoeff`. -/
theorem nagBCoeff_def (A : ℕ → ℝ) (k : ℕ) :
    nagBCoeff A k =
      8 * ((A k * Real.sqrt (A (k + 1)) +
        ∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))) /
          ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)) ^ 2 := by
  rfl

/-- Parallel excess coefficient `C_k = 4 A_{k+1} / ∑_{i=1}^k A_i δ^+ A_i`. -/
def nagCCoeff (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * A (k + 1) / ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i)

/-- Unfolding identity for `nagCCoeff`. -/
theorem nagCCoeff_def (A : ℕ → ℝ) (k : ℕ) :
    nagCCoeff A k = 4 * A (k + 1) / ∑ i ∈ Finset.Icc 1 k, A i * (A (i + 1) - A i) := by
  rfl

/-- Combined norm-gap coefficient `C'_k = B_k + 2 C_k`. -/
def nagCPrimeCoeff (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  nagBCoeff A k + 2 * nagCCoeff A k

/-- Unfolding identity for `nagCPrimeCoeff`. -/
theorem nagCPrimeCoeff_def (A : ℕ → ℝ) (k : ℕ) :
    nagCPrimeCoeff A k = nagBCoeff A k + 2 * nagCCoeff A k := by
  rfl

/-- Scaling coefficient `Q_k = 4 A_k / ∑_{i=1}^k A_i δ^+ A_{i-1}` (`k ≥ 1`). -/
def nagQScale (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  4 * A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))

/-- Unfolding identity for `nagQScale`. -/
theorem nagQScale_def (A : ℕ → ℝ) (k : ℕ) :
    nagQScale A k = 4 * A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1)) := by
  rfl

/-- Discrete rate coefficient `\tilde B_k` for `‖q^{(k)} - p⋆‖^2 ≤ \tilde B_k D_f(x_0, p⋆)`. -/
def nagTildeBCoeff (A : ℕ → ℝ) (k : ℕ) : ℝ :=
  8 * ((∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))) /
    ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) ^ 2

/-- Unfolding identity for `nagTildeBCoeff`. -/
theorem nagTildeBCoeff_def (A : ℕ → ℝ) (k : ℕ) :
    nagTildeBCoeff A k =
      8 * ((∑ i ∈ Finset.Icc 1 k, Real.sqrt (A i) * (A i - A (i - 1))) /
        ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) ^ 2 := by
  rfl

section DiscreteCompleteDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Three-sequence Ushiyama-Sato-Matsuo accelerated gradient scheme, writing the third relation
in its cleared-denominator form `(δ^+ A_k) z^{(k+1)} = A_{k+1} x^{(k+1)} - A_k x^{(k)}` valid
for all `k` (including `k = 0`). -/
def IsNagMethod (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (x y z : ℕ → E) : Prop :=
  x 0 = x₀ ∧ z 0 = x₀ ∧
    ∀ k,
      y k - x k = ((A (k + 1) - A k) / A (k + 1)) • (z k - x k) ∧
      z (k + 1) - z k = -((A (k + 1) - A k) / 4) • gradient f (y k) ∧
      (A (k + 1) - A k) • z (k + 1) = A (k + 1) • x (k + 1) - A k • x k

/-- Unfolding identity for `IsNagMethod`. -/
theorem isNagMethod_def (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (x y z : ℕ → E) :
    IsNagMethod f A x₀ x y z =
      (x 0 = x₀ ∧ z 0 = x₀ ∧
        ∀ k,
          y k - x k = ((A (k + 1) - A k) / A (k + 1)) • (z k - x k) ∧
          z (k + 1) - z k = -((A (k + 1) - A k) / 4) • gradient f (y k) ∧
          (A (k + 1) - A k) • z (k + 1) = A (k + 1) • x (k + 1) - A k • x k) := by
  rfl

/-- Characterization of `IsNagMethod`. -/
@[simp]
theorem isNagMethod_iff {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y z : ℕ → E} :
    IsNagMethod f A x₀ x y z ↔
      x 0 = x₀ ∧ z 0 = x₀ ∧
        ∀ k,
          y k - x k = ((A (k + 1) - A k) / A (k + 1)) • (z k - x k) ∧
          z (k + 1) - z k = -((A (k + 1) - A k) / 4) • gradient f (y k) ∧
          (A (k + 1) - A k) • z (k + 1) = A (k + 1) • x (k + 1) - A k • x k := by
  rfl

/-- Reduced two-sequence accelerated gradient update relation. -/
def IsNagMethodTwo (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (x y : ℕ → E) : Prop :=
  x 0 = x₀ ∧ y 0 = x₀ ∧
    ∀ k,
      x (k + 1) =
        y k - ((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f (y k) ∧
      y (k + 1) =
        x (k + 1) +
          (A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k))) •
            (x (k + 1) - x k)

/-- Unfolding identity for `IsNagMethodTwo`. -/
theorem isNagMethodTwo_def (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (x y : ℕ → E) :
    IsNagMethodTwo f A x₀ x y =
      (x 0 = x₀ ∧ y 0 = x₀ ∧
        ∀ k,
          x (k + 1) =
            y k - ((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f (y k) ∧
          y (k + 1) =
            x (k + 1) +
              (A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k))) •
                (x (k + 1) - x k)) := by
  rfl

/-- Characterization of `IsNagMethodTwo`. -/
@[simp]
theorem isNagMethodTwo_iff {f : E → ℝ} {A : ℕ → ℝ} {x₀ : E} {x y : ℕ → E} :
    IsNagMethodTwo f A x₀ x y ↔
      x 0 = x₀ ∧ y 0 = x₀ ∧
        ∀ k,
          x (k + 1) =
            y k - ((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f (y k) ∧
          y (k + 1) =
            x (k + 1) +
              (A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k))) •
                (x (k + 1) - x k) := by
  rfl

/-- Mutually recursive `(x, y)` pair generated by the reduced two-sequence scheme. -/
def nagTwoPair (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let xk := (nagTwoPair f A x₀ k).1
    let yk := (nagTwoPair f A x₀ k).2
    let xNext := yk - ((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f yk
    let yNext :=
      xNext +
        (A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k))) • (xNext - xk)
    (xNext, yNext)

/-- Canonical `x`-sequence of the two-sequence scheme. -/
def nagTwoX (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (nagTwoPair f A x₀ k).1

/-- Canonical `y`-sequence of the two-sequence scheme. -/
def nagTwoY (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) : E :=
  (nagTwoPair f A x₀ k).2

/-- Base step for `nagTwoX`. -/
@[simp]
theorem nagTwoX_zero (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) : nagTwoX f A x₀ 0 = x₀ := by rfl

/-- Base step for `nagTwoY`. -/
@[simp]
theorem nagTwoY_zero (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) : nagTwoY f A x₀ 0 = x₀ := by rfl

/-- Recursive step for `nagTwoX`. -/
@[simp]
theorem nagTwoX_succ (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    nagTwoX f A x₀ (k + 1) =
      nagTwoY f A x₀ k -
        ((A (k + 1) - A k) ^ 2 / (4 * A (k + 1))) • gradient f (nagTwoY f A x₀ k) := by
  rfl

/-- Recursive step for `nagTwoY`. -/
@[simp]
theorem nagTwoY_succ (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    nagTwoY f A x₀ (k + 1) =
      nagTwoX f A x₀ (k + 1) +
        (A k * (A (k + 2) - A (k + 1)) / (A (k + 2) * (A (k + 1) - A k))) •
          (nagTwoX f A x₀ (k + 1) - nagTwoX f A x₀ k) := by
  rfl

/-- Discrete parallel excess coefficient `\tilde C_k` for `q^{(k)}`. -/
def nagTildeCCoeff (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
    (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
        dualDivReal f x₀ (minNormPoint f) +
      4 * ∑ i ∈ Finset.Ico 1 k, (A (i + 1) - A i) / A i)

/-- Unfolding identity for `nagTildeCCoeff`. -/
theorem nagTildeCCoeff_def (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    nagTildeCCoeff f A x₀ k =
      (A k / ∑ i ∈ Finset.Icc 1 k, A i * (A i - A (i - 1))) *
        (A 1 * ⟪gradient f x₀ - minNormPoint f, minNormPoint f⟫_ℝ /
            dualDivReal f x₀ (minNormPoint f) +
          4 * ∑ i ∈ Finset.Ico 1 k, (A (i + 1) - A i) / A i) := by
  rfl

/-- Combined norm-gap coefficient `\tilde C'_k = \tilde B_k + 2 \tilde C_k`. -/
def nagTildeCPrimeCoeff (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) : ℝ :=
  nagTildeBCoeff A k + 2 * nagTildeCCoeff f A x₀ k

/-- Unfolding identity for `nagTildeCPrimeCoeff`. -/
theorem nagTildeCPrimeCoeff_def (f : E → ℝ) (A : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    nagTildeCPrimeCoeff f A x₀ k = nagTildeBCoeff A k + 2 * nagTildeCCoeff f A x₀ k := by
  rfl

end DiscreteCompleteDefs

section DiscreteVectorDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reconstructed `z`-sequence `z^{(0)} = x_0`,
`z^{(k+1)} = (A_{k+1} x^{(k+1)} - A_k x^{(k)}) / δ^+ A_k`. -/
def nagThreeZ (A : ℕ → ℝ) (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | k + 1 => (1 / (A (k + 1) - A k)) • (A (k + 1) • x (k + 1) - A k • x k)

/-- Base step for `nagThreeZ`. -/
@[simp]
theorem nagThreeZ_zero (A : ℕ → ℝ) (x : ℕ → E) : nagThreeZ A x 0 = x 0 := by rfl

/-- Step formula for `nagThreeZ`. -/
@[simp]
theorem nagThreeZ_succ (A : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    nagThreeZ A x (k + 1) = (1 / (A (k + 1) - A k)) • (A (k + 1) • x (k + 1) - A k • x k) := by
  rfl

/-- Discrete energy function `𝒱_w^(k) = (A_k / 2)(g(x^{(k)}) - g(w)) + ‖z^{(k)} + (A_k/4)p⋆
- w‖^2`. -/
def nagDiscreteEnergy (f : E → ℝ) (A : ℕ → ℝ) (x z : ℕ → E) (w : E) (k : ℕ) : ℝ :=
  (A k / 2) * (shiftedObj f (x k) - shiftedObj f w) +
    ‖z k + (A k / 4) • minNormPoint f - w‖ ^ 2

/-- Unfolding identity for `nagDiscreteEnergy`. -/
theorem nagDiscreteEnergy_def (f : E → ℝ) (A : ℕ → ℝ) (x z : ℕ → E) (w : E) (k : ℕ) :
    nagDiscreteEnergy f A x z w k =
      (A k / 2) * (shiftedObj f (x k) - shiftedObj f w) +
        ‖z k + (A k / 4) • minNormPoint f - w‖ ^ 2 := by
  rfl

/-- Normalized negative increment `p^{(k)} = -P_k (x^{(k+1)} - x^{(k)})` (`k ≥ 1`). -/
def nagPSeq (A : ℕ → ℝ) (x : ℕ → E) (k : ℕ) : E :=
  -(nagPScale A k) • (x (k + 1) - x k)

/-- Unfolding identity for `nagPSeq`. -/
theorem nagPSeq_def (A : ℕ → ℝ) (x : ℕ → E) (k : ℕ) :
    nagPSeq A x k = -(nagPScale A k) • (x (k + 1) - x k) := by
  rfl

/-- Normalized negative displacement `q^{(k)} = -Q_k (x^{(k)} - x_0)` (`k ≥ 1`). -/
def nagQSeq (A : ℕ → ℝ) (x : ℕ → E) (x₀ : E) (k : ℕ) : E :=
  -(nagQScale A k) • (x k - x₀)

/-- Unfolding identity for `nagQSeq`. -/
theorem nagQSeq_def (A : ℕ → ℝ) (x : ℕ → E) (x₀ : E) (k : ℕ) :
    nagQSeq A x x₀ k = -(nagQScale A k) • (x k - x₀) := by
  rfl

end DiscreteVectorDefs

end Papers.arxiv_2602_08618

end
