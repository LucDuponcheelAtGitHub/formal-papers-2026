module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Juergen Beyn, Michail E. Kavousanakis,
   Yannis G. Kevrekidis, "The Right Space for Dynamics: Numerics with Diffeomorphism
   Equivariance", arXiv:2607.06536 (v1), https://arxiv.org/abs/2607.06536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Diffeomorphism.Group
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Shared Definitions for Diffeomorphism-Equivariant Freezing

Canonical definitions on genuine manifold, diffeomorphism-group, Riemannian, and Euclidean
carriers corresponding to Sections 1–3 of Beyn, Kavousanakis, and Kevrekidis
(`arXiv:2607.06536v1`) under standard Lean axioms, with evaluation and characterization APIs
(`*_def`, `@[simp, grind =]`).

## Main declarations

* `Papers.arxiv_2607_06536.diffeoAction`, `Papers.arxiv_2607_06536.diffeoActionLinearEquiv`:
  left action $a(g, u) = u \circ g^{-1}$ of $\mathrm{Diff}^n(M)$ on $M \to V$.
* `Papers.arxiv_2607_06536.IsDiffeoEquivariant`,
  `Papers.arxiv_2607_06536.IsDiffeoEquivariantOn`,
  `Papers.arxiv_2607_06536.diffeoTangentLift`,
  `Papers.arxiv_2607_06536.IsManifoldDiffeoEquivariant`: diffeomorphism equivariance for
  vector-space-valued and manifold-valued state spaces.
* `Papers.arxiv_2607_06536.nemytskiiOperator`,
  `Papers.arxiv_2607_06536.manifoldNemytskiiField`: Nemytskii operators $F(u)(x) = f(u(x))$.
* `Papers.arxiv_2607_06536.IsEvolutionSolution`,
  `Papers.arxiv_2607_06536.IsReducedFreezingSolution`,
  `Papers.arxiv_2607_06536.IsFreezingSolution`: solution predicates for the original evolution
  equation, the reduced Freezing PDE, and the full extended Freezing PDE system.
* `Papers.arxiv_2607_06536.l2InnerM`, `Papers.arxiv_2607_06536.l2NormSqM`: $L^2(M, V)$ inner
  product and squared norm with respect to the Riemannian volume measure.
* `Papers.arxiv_2607_06536.orthoPhaseFunctional`,
  `Papers.arxiv_2607_06536.fixedPhaseFunctional`,
  `Papers.arxiv_2607_06536.energyPhaseFunctional`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunctional`: the four phase functionals
  $\rho_1$–$\rho_4$.
* `Papers.arxiv_2607_06536.modifiedEvolutionOp`,
  `Papers.arxiv_2607_06536.orthoPhaseFunc`,
  `Papers.arxiv_2607_06536.fixedPhaseConstraint`,
  `Papers.arxiv_2607_06536.fixedPhaseHiddenFunc`,
  `Papers.arxiv_2607_06536.energyPhaseConstraint`,
  `Papers.arxiv_2607_06536.energyPhaseHiddenFunc`,
  `Papers.arxiv_2607_06536.semiDiscreteEnergyPhaseFunc`: the phase functionals and constraints
  $\psi_1$–$\psi_4$ on the tangent bundle $TM$.

## Source correspondence

* Section 1 & Section 2.1 (Eqs. (1.1)–(1.4), Eqs. (2.1)–(2.16), Remarks 2.1–2.2,
  Example 2.3, `diffeoequivariance_new.tex:105-468`): `diffeoAction`, `diffeoActionLinearEquiv`,
  `IsDiffeoEquivariant`, `IsDiffeoEquivariantOn`, `diffeoTangentLift`,
  `IsManifoldDiffeoEquivariant`, `nemytskiiOperator`, `manifoldNemytskiiField`,
  `IsEvolutionSolution`.
* Section 2.2 (Eqs. (2.19)–(2.21), `diffeoequivariance_new.tex:519-532`):
  `IsReducedFreezingSolution`, `IsFreezingSolution`.
* Section 3.1 (Eqs. (3.1)–(3.2) and unnumbered phase functionals,
  `diffeoequivariance_new.tex:558-630`): `l2InnerM`, `l2NormSqM`, `orthoPhaseFunctional`,
  `fixedPhaseFunctional`, `energyPhaseFunctional`, `semiDiscreteEnergyPhaseFunctional`.
* Section 3.2 (Eqs. (3.4)–(3.12) and summary display, `diffeoequivariance_new.tex:729-965`):
  `modifiedEvolutionOp`, `orthoPhaseFunc`, `fixedPhaseConstraint`,
  `fixedPhaseHiddenFunc`, `energyPhaseConstraint`, `energyPhaseHiddenFunc`,
  `semiDiscreteEnergyPhaseFunc`.

## Formalization Notes

None in the definitions contained in this file (note that `semiDiscreteEnergyPhaseFunc` follows
Eq. (3.12) at `diffeoequivariance_new.tex:941-949`, restoring the tangent vector argument `X`
omitted in the unnumbered summary display at `diffeoequivariance_new.tex:963`).
-/

public section

namespace Papers.arxiv_2607_06536

open Bundle MeasureTheory TauCeti.Manifold
open scoped ContDiff Manifold

/-! ### Group action, equivariance, and Nemytskii operators -/

section ActionAndEquivariance

/-- Left action of the diffeomorphism group $\mathrm{Diff}^n(M)$ on functions $M \to V$ given by
$a(g, u) = u \circ g^{-1}$. -/
@[expose] noncomputable def diffeoAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) : M → V :=
  fun x ↦ u (g.symm x)

/-- Explicit defining formula for `diffeoAction`. -/
theorem diffeoAction_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    diffeoAction g u = fun x ↦ u (g.symm x) := rfl

/-- Pointwise evaluation of `diffeoAction`. -/
@[simp, grind =]
theorem diffeoAction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) (x : M) :
    diffeoAction g u x = u (g.symm x) := rfl

/-- The identity diffeomorphism acts trivially. -/
@[simp, grind =]
theorem diffeoAction_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} (u : M → V) :
    diffeoAction (1 : M ≃ₘ^n⟮I, I⟯ M) u = u := rfl

/-- Multiplication in $\mathrm{Diff}^n(M)$ corresponds to composition of `diffeoAction`. -/
@[simp, grind =]
theorem diffeoAction_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g₁ g₂ : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    diffeoAction (g₁ * g₂) u = diffeoAction g₁ (diffeoAction g₂ u) := rfl

/-- Composition with $g$ cancels `diffeoAction g`. -/
@[grind =]
theorem diffeoAction_apply_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) (x : M) :
    diffeoAction g u (g x) = u x := by
  simp only [diffeoAction_apply, g.symm_apply_apply]

/-- Applying `diffeoAction g⁻¹` recovers precomposition $u \circ g$. -/
@[simp, grind =]
theorem diffeoAction_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    diffeoAction g⁻¹ u = u ∘ g := rfl

/-- `diffeoAction` preserves pointwise zero. -/
@[simp]
theorem diffeoAction_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [Zero V]
    (g : M ≃ₘ^n⟮I, I⟯ M) :
    diffeoAction g (0 : M → V) = 0 := rfl

/-- `diffeoAction` distributes over pointwise addition. -/
@[simp]
theorem diffeoAction_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [Add V]
    (g : M ≃ₘ^n⟮I, I⟯ M) (u₁ u₂ : M → V) :
    diffeoAction g (u₁ + u₂) = diffeoAction g u₁ + diffeoAction g u₂ := rfl

/-- `diffeoAction` distributes over pointwise negation. -/
@[simp]
theorem diffeoAction_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [Neg V]
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    diffeoAction g (-u) = -diffeoAction g u := rfl

/-- `diffeoAction` distributes over pointwise subtraction. -/
@[simp]
theorem diffeoAction_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [Sub V]
    (g : M ≃ₘ^n⟮I, I⟯ M) (u₁ u₂ : M → V) :
    diffeoAction g (u₁ - u₂) = diffeoAction g u₁ - diffeoAction g u₂ := rfl

/-- `diffeoAction` commutes with pointwise scalar multiplication. -/
@[simp]
theorem diffeoAction_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {R V : Type*} [SMul R V]
    (g : M ≃ₘ^n⟮I, I⟯ M) (c : R) (u : M → V) :
    diffeoAction g (c • u) = c • diffeoAction g u := rfl

/-- Precomposition by a $C^n$ diffeomorphism preserves $C^m$ regularity for $m \le n$. -/
theorem contMDiff_diffeoAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ∞ω}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {V : Type*} [TopologicalSpace V] [ChartedSpace H' V]
    (hmn : m ≤ n) (g : M ≃ₘ^n⟮I, I⟯ M) {u : M → V} (hu : ContMDiff I J m u) :
    ContMDiff I J m (diffeoAction g u) :=
  hu.comp (g.symm.contMDiff.of_le hmn)

/-- Precomposition by a $C^n$ diffeomorphism acts linearly on functions $M \to V$ when $V$ is a
real vector space. -/
noncomputable def diffeoActionLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (g : M ≃ₘ^n⟮I, I⟯ M) : (M → V) ≃ₗ[ℝ] (M → V) where
  toFun := diffeoAction g
  invFun := diffeoAction g⁻¹
  left_inv u := funext fun x ↦ by
    change u (g.symm (g x)) = u x
    rw [g.symm_apply_apply]
  right_inv u := funext fun x ↦ by
    change u (g (g.symm x)) = u x
    rw [g.apply_symm_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pointwise formula for `diffeoActionLinearEquiv`. -/
@[simp, grind =]
theorem diffeoActionLinearEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    diffeoActionLinearEquiv g u = diffeoAction g u := by rfl

/-- Inverse formula for `diffeoActionLinearEquiv`. -/
@[grind =]
theorem diffeoActionLinearEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    (diffeoActionLinearEquiv g).symm u = diffeoAction g⁻¹ u := by rfl

section Equivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω) (V : Type*)

/-- An operator $F : (M \to V) \to (M \to V)$ is equivariant under $\mathrm{Diff}^n(M)$ if
$F(a(g, u)) = a(g, F(u))$ for all $g \in \mathrm{Diff}^n(M)$ and $u : M \to V$. -/
def IsDiffeoEquivariant (F : (M → V) → (M → V)) : Prop :=
  ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V), F (diffeoAction g u) = diffeoAction g (F u)

/-- Explicit defining formula for `IsDiffeoEquivariant`. -/
theorem isDiffeoEquivariant_def (F : (M → V) → (M → V)) :
    IsDiffeoEquivariant I M n V F =
      ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V), F (diffeoAction g u) = diffeoAction g (F u) := by rfl

/-- Pointwise/group characterization of `IsDiffeoEquivariant`. -/
@[grind =]
theorem isDiffeoEquivariant_iff {F : (M → V) → (M → V)} :
    IsDiffeoEquivariant I M n V F ↔
      ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V), F (diffeoAction g u) = diffeoAction g (F u) := by
  rfl

/-- Right-composition form of diffeomorphism equivariance:
$F(u \circ \gamma) = F(u) \circ \gamma$ for all $\gamma \in \mathrm{Diff}^n(M)$. -/
theorem isDiffeoEquivariant_iff_comp {F : (M → V) → (M → V)} :
    IsDiffeoEquivariant I M n V F ↔
      ∀ (γ : M ≃ₘ^n⟮I, I⟯ M) (u : M → V), F (u ∘ γ) = F u ∘ γ := by
  refine ⟨fun h γ u ↦ by simpa only [diffeoAction_inv] using h γ⁻¹ u, fun h g u ↦ ?_⟩
  rw [← inv_inv g, diffeoAction_inv, diffeoAction_inv]
  exact h g⁻¹ u

/-- Subset-restricted diffeomorphism equivariance for operators defined on a
diffeomorphism-invariant domain $S \subseteq (M \to V)$ (such as regular immersions). -/
def IsDiffeoEquivariantOn (S : Set (M → V)) (F : (M → V) → (M → V)) : Prop :=
  ∀ g : M ≃ₘ^n⟮I, I⟯ M, ∀ u ∈ S, F (diffeoAction g u) = diffeoAction g (F u)

/-- Explicit defining formula for `IsDiffeoEquivariantOn`. -/
theorem isDiffeoEquivariantOn_def (S : Set (M → V)) (F : (M → V) → (M → V)) :
    IsDiffeoEquivariantOn I M n V S F =
      ∀ g : M ≃ₘ^n⟮I, I⟯ M, ∀ u ∈ S, F (diffeoAction g u) = diffeoAction g (F u) := by rfl

/-- Characterization of `IsDiffeoEquivariantOn`. -/
@[grind =]
theorem isDiffeoEquivariantOn_iff {S : Set (M → V)} {F : (M → V) → (M → V)} :
    IsDiffeoEquivariantOn I M n V S F ↔
      ∀ g : M ≃ₘ^n⟮I, I⟯ M, ∀ u ∈ S, F (diffeoAction g u) = diffeoAction g (F u) := by
  rfl

end Equivariance

section ManifoldTargetLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Tangent map $T_u a(g, \cdot)$ of the diffeomorphism action with respect to the state variable
$u : M \to N$, transporting tangent lifts $\xi(x) \in T_{u(x)} N$ to
$\xi(g^{-1}(x)) \in T_{u(g^{-1}(x))} N$. -/
noncomputable def diffeoTangentLift {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N)
    (ξ : (x : M) → TangentSpace J (u x)) :
    (x : M) → TangentSpace J (diffeoAction g u x) :=
  fun x ↦ ξ (g.symm x)

/-- Explicit defining formula for `diffeoTangentLift`. -/
theorem diffeoTangentLift_def {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N)
    (ξ : (x : M) → TangentSpace J (u x)) :
    diffeoTangentLift g u ξ = fun x ↦ ξ (g.symm x) := by rfl

/-- Pointwise evaluation of `diffeoTangentLift`. -/
@[simp, grind =]
theorem diffeoTangentLift_apply {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N)
    (ξ : (x : M) → TangentSpace J (u x)) (x : M) :
    diffeoTangentLift g u ξ x = ξ (g.symm x) := by rfl

end ManifoldTargetLift

section ManifoldTargetEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : ℕ∞ω)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
  (N : Type*) [TopologicalSpace N] [ChartedSpace H' N]

/-- Diffeomorphism equivariance $F(a(g, u)) = T_u a(g, F(u))$ for vector fields on manifold-valued
mapping spaces $M \to N$, assigning to each $u : M \to N$ a tangent lift along $u$. -/
def IsManifoldDiffeoEquivariant (F : (u : M → N) → (x : M) → TangentSpace J (u x)) : Prop :=
  ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N),
    F (diffeoAction g u) = diffeoTangentLift g u (F u)

/-- Explicit defining formula for `IsManifoldDiffeoEquivariant`. -/
theorem isManifoldDiffeoEquivariant_def (F : (u : M → N) → (x : M) → TangentSpace J (u x)) :
    IsManifoldDiffeoEquivariant I M n J N F =
      ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N),
        F (diffeoAction g u) = diffeoTangentLift g u (F u) := by rfl

end ManifoldTargetEquivariance

/-- Equivalence characterization for `IsManifoldDiffeoEquivariant`. -/
@[grind =]
theorem isManifoldDiffeoEquivariant_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    {F : (u : M → N) → (x : M) → TangentSpace J (u x)} :
    IsManifoldDiffeoEquivariant I M n J N F ↔
      ∀ (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N),
        F (diffeoAction g u) = diffeoTangentLift g u (F u) := by
  rfl

/-- Nemytskii vector field on $M \to N$ induced by a vector field $f$ on the target manifold $N$:
$F(u)(x) = f(u(x)) \in T_{u(x)} N$. -/
def manifoldNemytskiiField {M : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (f : (y : N) → TangentSpace J y) (u : M → N) (x : M) : TangentSpace J (u x) :=
  f (u x)

/-- Explicit defining formula for `manifoldNemytskiiField`. -/
theorem manifoldNemytskiiField_def {M : Type*} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (f : (y : N) → TangentSpace J y) (u : M → N) :
    manifoldNemytskiiField f u = fun x ↦ f (u x) := by rfl

/-- Pointwise evaluation of `manifoldNemytskiiField`. -/
@[simp, grind =]
theorem manifoldNemytskiiField_apply {M : Type*} {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    (f : (y : N) → TangentSpace J y) (u : M → N) (x : M) :
    manifoldNemytskiiField f u x = f (u x) := by rfl

/-- Nemytskii operator generated by a map $f : V \to V$: $F(u)(x) = f(u(x))$. -/
def nemytskiiOperator {M V : Type*} (f : V → V) (u : M → V) : M → V :=
  fun x ↦ f (u x)

/-- Explicit defining formula for `nemytskiiOperator`. -/
theorem nemytskiiOperator_def {M V : Type*} (f : V → V) (u : M → V) :
    nemytskiiOperator f u = fun x ↦ f (u x) := by rfl

/-- Pointwise evaluation of `nemytskiiOperator`. -/
@[simp, grind =]
theorem nemytskiiOperator_apply {M V : Type*} (f : V → V) (u : M → V) (x : M) :
    nemytskiiOperator f u x = f (u x) := by rfl

end ActionAndEquivariance

/-! ### Evolution and Freezing system solution predicates -/

section EvolutionSolution

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate that $u : \mathbb{R} \to M \to V$ solves the evolution equation
$\partial_t u(t, x) = F(u(t))(x)$ on a time set $S$ with initial condition $u(0) = u_0$. -/
def IsEvolutionSolution (F : (M → V) → (M → V)) (u : ℝ → M → V) (u₀ : M → V)
    (S : Set ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ S, ∀ x : M, HasDerivAt (fun s ↦ u s x) (F (u t) x) t

/-- Explicit defining formula for `IsEvolutionSolution`. -/
theorem isEvolutionSolution_def (F : (M → V) → (M → V)) (u : ℝ → M → V) (u₀ : M → V)
    (S : Set ℝ) :
    IsEvolutionSolution F u u₀ S =
      (u 0 = u₀ ∧ ∀ t ∈ S, ∀ x : M, HasDerivAt (fun s ↦ u s x) (F (u t) x) t) := by rfl

/-- Equivalence characterization for `IsEvolutionSolution`. -/
@[grind =]
theorem isEvolutionSolution_iff {F : (M → V) → (M → V)} {u : ℝ → M → V} {u₀ : M → V}
    {S : Set ℝ} :
    IsEvolutionSolution F u u₀ S ↔
      u 0 = u₀ ∧ ∀ t ∈ S, ∀ x : M, HasDerivAt (fun s ↦ u s x) (F (u t) x) t := by
  rfl

end EvolutionSolution

section FreezingSolution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Predicate that $(v, \mu)$ solves the reduced Freezing PDE
$\partial_t v(t, x) = F(v(t))(x) + \partial_x v(t, x)\mu(t, x)$ on $S$ with $v(0) = u_0$, prior to
solving the reconstruction equation for $g$. -/
def IsReducedFreezingSolution (F : (M → V) → (M → V)) (v : ℝ → M → V)
    (μ : ℝ → (x : M) → TangentSpace I x) (u₀ : M → V) (S : Set ℝ) : Prop :=
  v 0 = u₀ ∧
    ∀ t ∈ S, ∀ x : M,
      HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
      MDifferentiableAt I 𝓘(ℝ, V) (v t) x

/-- Explicit defining formula for `IsReducedFreezingSolution`. -/
theorem isReducedFreezingSolution_def (F : (M → V) → (M → V)) (v : ℝ → M → V)
    (μ : ℝ → (x : M) → TangentSpace I x) (u₀ : M → V) (S : Set ℝ) :
    IsReducedFreezingSolution I F v μ u₀ S =
      (v 0 = u₀ ∧
        ∀ t ∈ S, ∀ x : M,
          HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
          MDifferentiableAt I 𝓘(ℝ, V) (v t) x) := by rfl

/-- Equivalence characterization for `IsReducedFreezingSolution`. -/
@[grind =]
theorem isReducedFreezingSolution_iff {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ} :
    IsReducedFreezingSolution I F v μ u₀ S ↔
      v 0 = u₀ ∧
        ∀ t ∈ S, ∀ x : M,
          HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
          MDifferentiableAt I 𝓘(ℝ, V) (v t) x := by rfl

/-- Predicate that $(v, g, \mu)$ solves the Freezing system
$\partial_t v(t, x) = F(v(t))(x) + \partial_x v(t, x)\mu(t, x)$ and
$\partial_t g(t, x) = \partial_x g(t, x)\mu(t, x)$ on a time set $S$ with initial conditions
$v(0) = u_0$ and $g(0) = 1$, and spatial differentiability of $v(t)$ and $g(t)$. -/
def IsFreezingSolution {n : ℕ∞ω} (F : (M → V) → (M → V))
    (v : ℝ → M → V) (g : ℝ → M ≃ₘ^n⟮I, I⟯ M)
    (μ : ℝ → (x : M) → TangentSpace I x) (u₀ : M → V) (S : Set ℝ) : Prop :=
  v 0 = u₀ ∧ g 0 = 1 ∧
    ∀ t ∈ S, ∀ x : M,
      HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x (μ t x))) ∧
      MDifferentiableAt I 𝓘(ℝ, V) (v t) x ∧
      MDifferentiableAt I I (g t) x

/-- Explicit defining formula for `IsFreezingSolution`. -/
theorem isFreezingSolution_def {n : ℕ∞ω} (F : (M → V) → (M → V))
    (v : ℝ → M → V) (g : ℝ → M ≃ₘ^n⟮I, I⟯ M)
    (μ : ℝ → (x : M) → TangentSpace I x) (u₀ : M → V) (S : Set ℝ) :
    IsFreezingSolution I F v g μ u₀ S =
      (v 0 = u₀ ∧ g 0 = 1 ∧
        ∀ t ∈ S, ∀ x : M,
          HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x (μ t x))) ∧
          MDifferentiableAt I 𝓘(ℝ, V) (v t) x ∧
          MDifferentiableAt I I (g t) x) := by rfl

/-- Equivalence characterization for `IsFreezingSolution`. -/
@[grind =]
theorem isFreezingSolution_iff {n : ℕ∞ω} {F : (M → V) → (M → V)}
    {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ} :
    IsFreezingSolution I F v g μ u₀ S ↔
      v 0 = u₀ ∧ g 0 = 1 ∧
        ∀ t ∈ S, ∀ x : M,
          HasDerivAt (fun s ↦ v s x) (F (v t) x + mvfderiv I (v t) x (μ t x)) t ∧
          HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x (μ t x))) ∧
          MDifferentiableAt I 𝓘(ℝ, V) (v t) x ∧
          MDifferentiableAt I I (g t) x := by
  rfl

end FreezingSolution

/-! ### Riemannian L² pairing, phase functionals, and phase conditions -/

section PhaseDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Riemannian $L^2(M, V)$ inner product $\int_M \langle u(x), v(x) \rangle\, \mathrm{do}(x)$. -/
noncomputable def l2InnerM {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : M → V) : ℝ :=
  ∫ x, inner ℝ (u x) (v x) ∂TauCeti.riemannianVolume I M

/-- Explicit formula for `l2InnerM`. -/
theorem l2InnerM_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : M → V) :
    l2InnerM I M u v = ∫ x, inner ℝ (u x) (v x) ∂TauCeti.riemannianVolume I M := by rfl

/-- Squared Riemannian $L^2(M, V)$ norm $\int_M \|u(x)\|^2\, \mathrm{do}(x)$. -/
noncomputable def l2NormSqM {V : Type*} [NormedAddCommGroup V] (u : M → V) : ℝ :=
  ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I M

/-- Explicit formula for `l2NormSqM`. -/
theorem l2NormSqM_def {V : Type*} [NormedAddCommGroup V] (u : M → V) :
    l2NormSqM I M u = ∫ x, ‖u x‖ ^ 2 ∂TauCeti.riemannianVolume I M := by rfl

/-- Equality of `l2InnerM u u` and `l2NormSqM u`. -/
@[simp, grind =]
theorem l2InnerM_self {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : M → V) :
    l2InnerM I M u u = l2NormSqM I M u := by
  simp only [l2InnerM_def, l2NormSqM_def, real_inner_self_eq_norm_sq]

/-- Orthogonal phase functional (type I):
$\rho_1(w, \nu) = \|F(w) + \partial_x w\,\nu\|_{L^2(M, V)}^2$. -/
noncomputable def orthoPhaseFunctional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (M → V) → (M → V)) (w : M → V) (ν : (x : M) → TangentSpace I x) : ℝ :=
  l2NormSqM I M fun x ↦ F w x + mvfderiv I w x (ν x)

/-- Explicit formula for `orthoPhaseFunctional`. -/
theorem orthoPhaseFunctional_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (M → V) → (M → V)) (w : M → V) (ν : (x : M) → TangentSpace I x) :
    orthoPhaseFunctional I M F w ν =
      l2NormSqM I M fun x ↦ F w x + mvfderiv I w x (ν x) := by rfl

/-- Fixed phase functional (type II):
$\rho_2(w, \hat{v}, \gamma) = \|w - \hat{v} \circ \gamma\|_{L^2(M, V)}^2$. -/
noncomputable def fixedPhaseFunctional {V : Type*} [NormedAddCommGroup V]
    {n : ℕ∞ω} (w vHat : M → V) (γ : M ≃ₘ^n⟮I, I⟯ M) : ℝ :=
  l2NormSqM I M fun x ↦ w x - vHat (γ x)

/-- Explicit formula for `fixedPhaseFunctional`. -/
theorem fixedPhaseFunctional_def {V : Type*} [NormedAddCommGroup V]
    {n : ℕ∞ω} (w vHat : M → V) (γ : M ≃ₘ^n⟮I, I⟯ M) :
    fixedPhaseFunctional I M w vHat γ = l2NormSqM I M fun x ↦ w x - vHat (γ x) := by rfl

/-- Energy-based phase functional (type II):
$\rho_3(w, \gamma) = \int_M \sum_{\ell=1}^d \|\mathrm{grad}(w_\ell \circ \gamma)(x)\|^2\,
\mathrm{do}(x)$. -/
noncomputable def energyPhaseFunctional {d : ℕ} {n : ℕ∞ω}
    (w : M → EuclideanSpace ℝ (Fin d)) (γ : M ≃ₘ^n⟮I, I⟯ M) : ℝ :=
  ∫ x, ∑ ℓ : Fin d, ‖mgradient I (fun y ↦ w (γ y) ℓ) x‖ ^ 2 ∂TauCeti.riemannianVolume I M

/-- Explicit formula for `energyPhaseFunctional`. -/
theorem energyPhaseFunctional_def {d : ℕ} {n : ℕ∞ω}
    (w : M → EuclideanSpace ℝ (Fin d)) (γ : M ≃ₘ^n⟮I, I⟯ M) :
    energyPhaseFunctional I M w γ =
      ∫ x, ∑ ℓ : Fin d, ‖mgradient I (fun y ↦ w (γ y) ℓ) x‖ ^ 2
        ∂TauCeti.riemannianVolume I M := by rfl

/-- Semi-discrete energy-based phase functional (type I):
$\rho_4(w, \nu) = \int_M \sum_{\ell=1}^d
\|\mathrm{grad}(w_\ell + \Delta t (F(w) + \partial_x w\,\nu)_\ell)(x)\|^2\,\mathrm{do}(x)$. -/
noncomputable def semiDiscreteEnergyPhaseFunctional {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (w : M → EuclideanSpace ℝ (Fin d)) (ν : (x : M) → TangentSpace I x) : ℝ :=
  ∫ x, ∑ ℓ : Fin d,
    ‖mgradient I (fun y ↦ w y ℓ + dt * (F w y ℓ + mvfderiv I w y (ν y) ℓ)) x‖ ^ 2
      ∂TauCeti.riemannianVolume I M

/-- Explicit formula for `semiDiscreteEnergyPhaseFunctional`. -/
theorem semiDiscreteEnergyPhaseFunctional_def {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (w : M → EuclideanSpace ℝ (Fin d)) (ν : (x : M) → TangentSpace I x) :
    semiDiscreteEnergyPhaseFunctional I M F dt w ν =
      ∫ x, ∑ ℓ : Fin d,
        ‖mgradient I (fun y ↦ w y ℓ + dt * (F w y ℓ + mvfderiv I w y (ν y) ℓ)) x‖ ^ 2
          ∂TauCeti.riemannianVolume I M := by rfl

end PhaseDefinitions

section PhaseFunctions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Modified vector field $F(v, \mu) := F(v) + \partial_x v\,\mu$ appearing in the Freezing
equation and all four phase conditions. -/
noncomputable def modifiedEvolutionOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x) : M → V :=
  fun x ↦ F v x + mvfderiv I v x (μ x)

/-- Explicit defining formula for `modifiedEvolutionOp`. -/
theorem modifiedEvolutionOp_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x) :
    modifiedEvolutionOp I F v μ = fun x ↦ F v x + mvfderiv I v x (μ x) := by rfl

/-- Pointwise evaluation of `modifiedEvolutionOp`. -/
@[simp, grind =]
theorem modifiedEvolutionOp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x) (x : M) :
    modifiedEvolutionOp I F v μ x = F v x + mvfderiv I v x (μ x) := by rfl

/-- Orthogonal phase condition map $\psi_1(v, \mu)(x, X) =
\langle F(v)(x) + \partial_x v(x)\mu(x), \partial_x v(x) X \rangle$ on $TM$. -/
noncomputable def orthoPhaseFunc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) : ℝ :=
  inner ℝ (modifiedEvolutionOp I F v μ z.1) (mvfderiv I v z.1 z.2)

/-- Explicit formula for `orthoPhaseFunc`. -/
theorem orthoPhaseFunc_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) :
    orthoPhaseFunc I F v μ z = inner ℝ (modifiedEvolutionOp I F v μ z.1) (mvfderiv I v z.1 z.2) :=
  by rfl

/-- Pointwise evaluation of `orthoPhaseFunc`. -/
@[simp, grind =]
theorem orthoPhaseFunc_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v : M → V) (μ : (x : M) → TangentSpace I x)
    (x : M) (X : TangentSpace I x) :
    orthoPhaseFunc I F v μ (TotalSpace.mk' E x X) =
      inner ℝ (F v x + mvfderiv I v x (μ x)) (mvfderiv I v x X) := by rfl

/-- Fixed phase algebraic constraint $\langle v(x) - \hat{v}(x), \partial_x \hat{v}(x) X\rangle$
on $TM$. -/
noncomputable def fixedPhaseConstraint {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v vHat : M → V) (z : TangentBundle I M) : ℝ :=
  inner ℝ (v z.1 - vHat z.1) (mvfderiv I vHat z.1 z.2)

/-- Explicit formula for `fixedPhaseConstraint`. -/
theorem fixedPhaseConstraint_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v vHat : M → V) (z : TangentBundle I M) :
    fixedPhaseConstraint I v vHat z = inner ℝ (v z.1 - vHat z.1) (mvfderiv I vHat z.1 z.2) :=
  by rfl

/-- Pointwise evaluation of `fixedPhaseConstraint`. -/
@[simp, grind =]
theorem fixedPhaseConstraint_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (v vHat : M → V) (x : M) (X : TangentSpace I x) :
    fixedPhaseConstraint I v vHat (TotalSpace.mk' E x X) =
      inner ℝ (v x - vHat x) (mvfderiv I vHat x X) := by rfl

/-- Hidden index-2 fixed phase function $\psi_2(v, \mu)(x, X) =
\langle F(v)(x) + \partial_x v(x)\mu(x), \partial_x \hat{v}(x) X \rangle$ on $TM$. -/
noncomputable def fixedPhaseHiddenFunc {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v vHat : M → V) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) : ℝ :=
  inner ℝ (modifiedEvolutionOp I F v μ z.1) (mvfderiv I vHat z.1 z.2)

/-- Explicit formula for `fixedPhaseHiddenFunc`. -/
theorem fixedPhaseHiddenFunc_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v vHat : M → V) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) :
    fixedPhaseHiddenFunc I F v vHat μ z =
      inner ℝ (modifiedEvolutionOp I F v μ z.1) (mvfderiv I vHat z.1 z.2) := by rfl

/-- Pointwise evaluation of `fixedPhaseHiddenFunc`. -/
@[simp, grind =]
theorem fixedPhaseHiddenFunc_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) (v vHat : M → V) (μ : (x : M) → TangentSpace I x)
    (x : M) (X : TangentSpace I x) :
    fixedPhaseHiddenFunc I F v vHat μ (TotalSpace.mk' E x X) =
      inner ℝ (F v x + mvfderiv I v x (μ x)) (mvfderiv I vHat x X) := by rfl

section RiemannianPhaseFunctions

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Energy-based phase algebraic constraint $\langle \partial_x v(x) X, \Delta_M v(x) \rangle$
on $TM$. -/
noncomputable def energyPhaseConstraint {d : ℕ} (v : M → EuclideanSpace ℝ (Fin d))
    (z : TangentBundle I M) : ℝ :=
  ∑ ℓ : Fin d,
    mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 * laplaceBeltrami I (fun y ↦ v y ℓ) z.1

/-- Explicit formula for `energyPhaseConstraint`. -/
theorem energyPhaseConstraint_def {d : ℕ} (v : M → EuclideanSpace ℝ (Fin d))
    (z : TangentBundle I M) :
    energyPhaseConstraint I v z =
      ∑ ℓ : Fin d,
        mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 * laplaceBeltrami I (fun y ↦ v y ℓ) z.1 := by rfl

/-- Pointwise evaluation of `energyPhaseConstraint`. -/
@[simp, grind =]
theorem energyPhaseConstraint_apply {d : ℕ} (v : M → EuclideanSpace ℝ (Fin d))
    (x : M) (X : TangentSpace I x) :
    energyPhaseConstraint I v (TotalSpace.mk' E x X) =
      ∑ ℓ : Fin d, mvfderiv I (fun y ↦ v y ℓ) x X * laplaceBeltrami I (fun y ↦ v y ℓ) x := by rfl

/-- Hidden index-2 energy-based phase function $\psi_3(v, \mu)(x, X) =
\langle \partial_x F(v, \mu)(x) X, \Delta_M v(x) \rangle +
\langle \partial_x v(x) X, \Delta_M F(v, \mu)(x) \rangle$. -/
noncomputable def energyPhaseHiddenFunc {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) : ℝ :=
  ∑ ℓ : Fin d,
    (mvfderiv I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) z.1 z.2 *
        laplaceBeltrami I (fun y ↦ v y ℓ) z.1 +
      mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 *
        laplaceBeltrami I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) z.1)

/-- Explicit formula for `energyPhaseHiddenFunc`. -/
theorem energyPhaseHiddenFunc_def {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) :
    energyPhaseHiddenFunc I F v μ z =
      ∑ ℓ : Fin d,
        (mvfderiv I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) z.1 z.2 *
            laplaceBeltrami I (fun y ↦ v y ℓ) z.1 +
          mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 *
            laplaceBeltrami I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) z.1) := by rfl

/-- Pointwise evaluation of `energyPhaseHiddenFunc`. -/
@[simp, grind =]
theorem energyPhaseHiddenFunc_apply {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (x : M) (X : TangentSpace I x) :
    energyPhaseHiddenFunc I F v μ (TotalSpace.mk' E x X) =
      ∑ ℓ : Fin d,
        (mvfderiv I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) x X *
            laplaceBeltrami I (fun y ↦ v y ℓ) x +
          mvfderiv I (fun y ↦ v y ℓ) x X *
            laplaceBeltrami I (fun y ↦ modifiedEvolutionOp I F v μ y ℓ) x) := by rfl

/-- Semi-discrete energy-based phase function $\psi_4(v, \mu)(x, X) =
\langle \partial_x v(x) X, \Delta_M(v + \Delta t\, F(v, \mu))(x) \rangle$. -/
noncomputable def semiDiscreteEnergyPhaseFunc {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) : ℝ :=
  ∑ ℓ : Fin d,
    mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 *
      laplaceBeltrami I (fun y ↦ v y ℓ + dt * modifiedEvolutionOp I F v μ y ℓ) z.1

/-- Explicit formula for `semiDiscreteEnergyPhaseFunc`. -/
theorem semiDiscreteEnergyPhaseFunc_def {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (z : TangentBundle I M) :
    semiDiscreteEnergyPhaseFunc I F dt v μ z =
      ∑ ℓ : Fin d,
        mvfderiv I (fun y ↦ v y ℓ) z.1 z.2 *
          laplaceBeltrami I (fun y ↦ v y ℓ + dt * modifiedEvolutionOp I F v μ y ℓ) z.1 := by rfl

/-- Pointwise evaluation of `semiDiscreteEnergyPhaseFunc`. -/
@[simp, grind =]
theorem semiDiscreteEnergyPhaseFunc_apply {d : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (dt : ℝ) (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x)
    (x : M) (X : TangentSpace I x) :
    semiDiscreteEnergyPhaseFunc I F dt v μ (TotalSpace.mk' E x X) =
      ∑ ℓ : Fin d,
        mvfderiv I (fun y ↦ v y ℓ) x X *
          laplaceBeltrami I (fun y ↦ v y ℓ + dt * modifiedEvolutionOp I F v μ y ℓ) x := by rfl

end RiemannianPhaseFunctions

end PhaseFunctions

end Papers.arxiv_2607_06536
