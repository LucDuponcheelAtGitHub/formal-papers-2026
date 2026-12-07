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

public import Papers.arxiv_2607_06536.Defs
public import TauCeti.Geometry.Manifold.MFDeriv.Curve

import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Diffeomorphism Equivariance and the Freezing System

This module formalizes Sections 1, 2.1, and the core equivalence theory of Section 2.2 of Beyn,
Kavousanakis, and Kevrekidis (`arXiv:2607.06536v1`) under standard Lean axioms: linearity and
group-homomorphism properties of the diffeomorphism action, vector-valued and manifold-valued
Nemytskii operators and their ODE flow characterization, manifold-target tangent-lift
equivariance, the time-dependent inverse derivative theorem via the inverse function theorem on
$\mathbb{R} \times M$, the spatial Freezing chain rule, and the two-way equivalence between
solutions of the original evolution equation and solutions of the Freezing PDE system.

## Main declarations

* `Papers.arxiv_2607_06536.diffeoActionLinearEquiv_one`,
  `Papers.arxiv_2607_06536.diffeoActionLinearEquiv_mul`,
  `Papers.arxiv_2607_06536.diffeoActionLinearEquiv_inv`: group-representation laws for
  `diffeoActionLinearEquiv`.
* `Papers.arxiv_2607_06536.contMDiff_nemytskiiOperator`,
  `Papers.arxiv_2607_06536.nemytskiiOperator_diffeoAction`,
  `Papers.arxiv_2607_06536.isDiffeoEquivariant_nemytskiiOperator`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_nemytskiiOperator_iff`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_nemytskiiOperator_of_flow`: regularity,
  equivariance, and pointwise ODE flow characterization of Nemytskii operators.
* `Papers.arxiv_2607_06536.mfderiv_diffeoAction_eq`,
  `Papers.arxiv_2607_06536.mfderiv_equivariant_diffeoAction`,
  `Papers.arxiv_2607_06536.tangentMap_diffeoAction_eq`,
  `Papers.arxiv_2607_06536.tangentMap_equivariant_diffeoAction`,
  `Papers.arxiv_2607_06536.hasMFDerivAt_diffeoAction_tangentLift`,
  `Papers.arxiv_2607_06536.curveVelocityLift_diffeoAction_eq`,
  `Papers.arxiv_2607_06536.manifoldNemytskiiField_diffeoAction`,
  `Papers.arxiv_2607_06536.isManifoldDiffeoEquivariant_manifoldNemytskiiField`: spatial and
  state-space tangent-map equivariance for manifold-valued maps and target vector fields.
* `Papers.arxiv_2607_06536.hasMFDerivAt_diffeomorph_symm_time`,
  `Papers.arxiv_2607_06536.contMDiffOn_diffeomorph_symm`: time-dependent inverse derivative
  theorem and joint $C^1$ regularity of $(t, y) \mapsto g(t)^{-1}(y)$.
* `Papers.arxiv_2607_06536.mvfderiv_diffeo_comp_eq`,
  `Papers.arxiv_2607_06536.IsFreezingSolution.isReducedFreezingSolution`,
  `Papers.arxiv_2607_06536.isFreezingSolution_of_isEvolutionSolution_on`,
  `Papers.arxiv_2607_06536.isFreezingSolution_of_isEvolutionSolution`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_of_isFreezingSolution_on`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_of_isFreezingSolution`: Freezing spatial chain
  rule, reduced-solution projection, and two-way equivalence between evolution and Freezing
  solutions.

## Source correspondence

* Section 1 & Section 2.1 (Eqs. (1.1)–(1.4), Eqs. (2.1)–(2.16), Remarks 2.1–2.2,
  Example 2.3, `diffeoequivariance_new.tex:105-468`): `diffeoActionLinearEquiv_one`,
  `diffeoActionLinearEquiv_mul`, `diffeoActionLinearEquiv_inv`, `contMDiff_nemytskiiOperator`,
  `nemytskiiOperator_diffeoAction`, `isDiffeoEquivariant_nemytskiiOperator`,
  `isEvolutionSolution_nemytskiiOperator_iff`, `isEvolutionSolution_nemytskiiOperator_of_flow`,
  `mfderiv_diffeoAction_eq`, `mfderiv_equivariant_diffeoAction`, `tangentMap_diffeoAction_eq`,
  `tangentMap_equivariant_diffeoAction`, `hasMFDerivAt_diffeoAction_time`,
  `hasMFDerivAt_diffeoAction_tangentLift`, `curveVelocityLift_diffeoAction_eq`,
  `manifoldNemytskiiField_diffeoAction`, `isManifoldDiffeoEquivariant_manifoldNemytskiiField`.
* Section 2.2 (Eqs. (2.17)–(2.21), `diffeoequivariance_new.tex:485-532`):
  `hasMFDerivAt_diffeomorph_symm_time`, `contMDiffOn_diffeomorph_symm`,
  `mvfderiv_diffeo_comp_eq`, `IsFreezingSolution.isReducedFreezingSolution`,
  `isFreezingSolution_of_isEvolutionSolution_on`, `isFreezingSolution_of_isEvolutionSolution`,
  `isEvolutionSolution_of_isFreezingSolution_on`, `isEvolutionSolution_of_isFreezingSolution`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06536

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### Linearity, Nemytskii operators, and manifold-valued equivariance -/

section ActionAndNemytskii

section LinearEquivProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The identity diffeomorphism induces the identity linear equivalence on $M \to V$. -/
@[simp]
theorem diffeoActionLinearEquiv_one :
    diffeoActionLinearEquiv (1 : M ≃ₘ^n⟮I, I⟯ M) = LinearEquiv.refl ℝ (M → V) := by
  ext u x
  simp only [diffeoActionLinearEquiv_apply, diffeoAction_one, LinearEquiv.refl_apply]

/-- Multiplication in $\mathrm{Diff}^n(M)$ corresponds to composition of linear equivalences. -/
@[simp]
theorem diffeoActionLinearEquiv_mul (g₁ g₂ : M ≃ₘ^n⟮I, I⟯ M) :
    (diffeoActionLinearEquiv (V := V) (g₁ * g₂)) =
      (diffeoActionLinearEquiv g₂).trans (diffeoActionLinearEquiv g₁) := by
  ext u x
  simp only [diffeoActionLinearEquiv_apply, diffeoAction_mul, LinearEquiv.trans_apply]

/-- The inverse of `diffeoActionLinearEquiv g` is `diffeoActionLinearEquiv g⁻¹`. -/
@[simp]
theorem diffeoActionLinearEquiv_inv (g : M ≃ₘ^n⟮I, I⟯ M) :
    (diffeoActionLinearEquiv (V := V) g).symm = diffeoActionLinearEquiv g⁻¹ := by
  ext u x
  simp only [diffeoActionLinearEquiv_symm_apply, diffeoActionLinearEquiv_apply]

end LinearEquivProperties

section Nemytskii

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A Nemytskii operator generated by a $C^m$ map $f : N \to N$ preserves $C^m$ regularity of
manifold-valued states $u : M \to N$. -/
theorem contMDiff_nemytskiiOperator {m : ℕ∞ω} {f : N → N} (hf : ContMDiff J J m f)
    {u : M → N} (hu : ContMDiff I J m u) :
    ContMDiff I J m (nemytskiiOperator f u) := by
  rw [nemytskiiOperator_def]
  exact hf.comp hu

/-- Pointwise equivariance of any Nemytskii operator under `diffeoAction`. -/
@[simp]
theorem nemytskiiOperator_diffeoAction {n : ℕ∞ω} {V : Type*} (f : V → V)
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → V) :
    nemytskiiOperator f (diffeoAction g u) = diffeoAction g (nemytskiiOperator f u) := by
  ext x
  simp only [nemytskiiOperator_apply, diffeoAction_apply]

/-- Every Nemytskii operator `nemytskiiOperator f` is $\mathrm{Diff}^n(M)$-equivariant on any
target type `V`. -/
theorem isDiffeoEquivariant_nemytskiiOperator (n : ℕ∞ω) (V : Type*) (f : V → V) :
    IsDiffeoEquivariant I M n V (nemytskiiOperator f) := by
  rw [isDiffeoEquivariant_iff]
  intro g u
  exact nemytskiiOperator_diffeoAction f g u

end Nemytskii

section NemytskiiFlow

variable {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a Nemytskii operator $F(u) = f \circ u$, solving the evolution equation
$\partial_t u = F(u)$ on $S$ is equivalent to each spatial point $x \in M$ solving the pointwise
ordinary differential equation $\dot{w} = f(w)$ on $S$ with $u(0) = u_0$. -/
theorem isEvolutionSolution_nemytskiiOperator_iff (f : V → V) (u : ℝ → M → V) (u₀ : M → V)
    (S : Set ℝ) :
    IsEvolutionSolution (nemytskiiOperator f) u u₀ S ↔
      u 0 = u₀ ∧ ∀ x : M, ∀ t ∈ S, HasDerivAt (fun s ↦ u s x) (f (u t x)) t := by
  rw [isEvolutionSolution_iff]
  simp only [nemytskiiOperator_apply]
  exact and_congr_right' ⟨fun h x t ht ↦ h t ht x, fun h t ht x ↦ h x t ht⟩

/-- Pushing an initial state $u_0 : M \to V$ forward by a flow $\Phi : \mathbb{R} \to V \to V$ of
the autonomous ODE $\dot{w} = f(w)$ produces an evolution solution for `nemytskiiOperator f`. -/
theorem isEvolutionSolution_nemytskiiOperator_of_flow {f : V → V} {Φ : ℝ → V → V}
    (hΦ0 : ∀ y : V, Φ 0 y = y) {S : Set ℝ}
    (hΦ_deriv : ∀ t ∈ S, ∀ y : V, HasDerivAt (fun s ↦ Φ s y) (f (Φ t y)) t)
    (u₀ : M → V) :
    IsEvolutionSolution (nemytskiiOperator f) (fun t x ↦ Φ t (u₀ x)) u₀ S := by
  rw [isEvolutionSolution_nemytskiiOperator_iff]
  exact ⟨funext fun x ↦ hΦ0 (u₀ x), fun x t ht ↦ hΦ_deriv t ht (u₀ x)⟩

end NemytskiiFlow

section ManifoldTarget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- Spatial tangent-map formula for the group action `diffeoAction g u` with manifold target
`N`. -/
theorem mfderiv_diffeoAction_eq {n : ℕ∞ω} (hn : n ≠ 0) (g : M ≃ₘ^n⟮I, I⟯ M)
    (u : M → N) (x : M) :
    mfderiv I J (diffeoAction g u) x =
      (mfderiv I J u (g.symm x)).comp (mfderiv I I g.symm x) := by
  rw [diffeoAction_def]
  exact g.symm.mfderiv_comp_diffeomorph hn u x

/-- Equivariance of spatial tangent maps for any $\mathrm{Diff}^n(M)$-equivariant operator
$F : (M \to N) \to (M \to N)$ on a manifold target `N`. -/
theorem mfderiv_equivariant_diffeoAction {n : ℕ∞ω} (hn : n ≠ 0)
    {F : (M → N) → (M → N)} (hF : IsDiffeoEquivariant I M n N F)
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N) (x : M) :
    mfderiv I J (F (diffeoAction g u)) x =
      (mfderiv I J (F u) (g.symm x)).comp (mfderiv I I g.symm x) := by
  rw [isDiffeoEquivariant_iff] at hF
  rw [hF g u]
  exact mfderiv_diffeoAction_eq hn g (F u) x

/-- Tangent-map equivariance for a Nemytskii operator $F(u) = f \circ u$ between manifolds. -/
theorem mfderiv_nemytskiiOperator_diffeoAction {n : ℕ∞ω} (hn : n ≠ 0) {f : N → N}
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N) (x : M) :
    mfderiv I J (nemytskiiOperator f (diffeoAction g u)) x =
      (mfderiv I J (nemytskiiOperator f u) (g.symm x)).comp (mfderiv I I g.symm x) :=
  mfderiv_equivariant_diffeoAction hn (isDiffeoEquivariant_nemytskiiOperator n N f) g u x

/-- Total tangent-bundle map formula for `diffeoAction g u` with manifold target `N`. -/
theorem tangentMap_diffeoAction_eq {n : ℕ∞ω} (hn : n ≠ 0) (g : M ≃ₘ^n⟮I, I⟯ M)
    (u : M → N) (p : TangentBundle I M) :
    tangentMap I J (diffeoAction g u) p = tangentMap I J u (tangentMap I I g.symm p) := by
  rw [diffeoAction_def]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  simp only [tangentMap]
  change (mfderiv I J (u ∘ ⇑g.symm) p.1) p.2 =
    (mfderiv I J u (g.symm p.1)) ((mfderiv I I g.symm p.1) p.2)
  rw [g.symm.mfderiv_comp_diffeomorph hn u p.1, ContinuousLinearMap.comp_apply]

/-- Total tangent-bundle equivariance for any $\mathrm{Diff}^n(M)$-equivariant operator on
manifold-valued states `M → N`. -/
theorem tangentMap_equivariant_diffeoAction {n : ℕ∞ω} (hn : n ≠ 0)
    {F : (M → N) → (M → N)} (hF : IsDiffeoEquivariant I M n N F)
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N) (p : TangentBundle I M) :
    tangentMap I J (F (diffeoAction g u)) p =
      tangentMap I J (F u) (tangentMap I I g.symm p) := by
  rw [isDiffeoEquivariant_iff] at hF
  rw [hF g u]
  exact tangentMap_diffeoAction_eq hn g (F u) p

/-- Along a time-dependent manifold-valued family `u : ℝ → M → N`, the temporal derivative of
`diffeoAction g (u ·) x` agrees with the temporal derivative of `u · (g.symm x)`. -/
theorem hasMFDerivAt_diffeoAction_time {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M)
    {u : ℝ → M → N} {t : ℝ} {x : M}
    {v' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace J (u t (g.symm x))}
    (hu : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ u s (g.symm x)) t v') :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ diffeoAction g (u s) x) t v' := by
  simpa only [diffeoAction_apply] using hu

/-- Differentiating `s ↦ diffeoAction g (u s) x` at `s = 0` along a manifold-valued variation `u`
with `u 0 = u₀` and velocity lift `ξ` identifies `diffeoTangentLift g u₀ ξ` as the state-variable
tangent map $T_u a(g, \xi)$. -/
theorem hasMFDerivAt_diffeoAction_tangentLift {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M)
    {u : ℝ → M → N} {u₀ : M → N} (hu0 : u 0 = u₀)
    {ξ : (x : M) → TangentSpace J (u₀ x)} {x : M}
    (hu : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ u s (g.symm x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (g.symm x)))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ diffeoAction g (u s) x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (diffeoTangentLift g u₀ ξ x)) := by
  subst hu0
  exact (hasMFDerivAt_diffeoAction_time g hu).congr_mfderiv
    (ContinuousLinearMap.ext fun r ↦
      congrArg (fun v : E' ↦ (r : ℝ) • v) (diffeoTangentLift_apply g (u 0) ξ x).symm)

/-- Bundle-valued tangent-lift identity in $TN$: along a curve $u : \mathbb{R} \to M \to N$ with
$u(0) = u_0$ and initial velocity $\xi$ along $u_0$, the lifted velocity of $s \mapsto a(g, u(s))$
at $s = 0$ equals $(a(g, u_0)(x), T_{u_0} a(g, \xi)(x)) \in TN$. -/
theorem curveVelocityLift_diffeoAction_eq {n : ℕ∞ω} (g : M ≃ₘ^n⟮I, I⟯ M)
    {u : ℝ → M → N} {u₀ : M → N} (hu0 : u 0 = u₀)
    {ξ : (x : M) → TangentSpace J (u₀ x)} {x : M}
    (hu : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ u s (g.symm x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ (g.symm x)))) :
    curveVelocityLift J (fun s ↦ diffeoAction g (u s) x) 0 =
      TotalSpace.mk' E' (diffeoAction g u₀ x) (diffeoTangentLift g u₀ ξ x) := by
  subst hu0
  rw [curveVelocityLift_apply]
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  rw [curveVelocity_apply, (hasMFDerivAt_diffeoAction_tangentLift g rfl hu).mfderiv]
  exact one_smul ℝ (diffeoTangentLift g (u 0) ξ x)

/-- Action of `diffeoAction` on a manifold-target Nemytskii vector field agrees with
`diffeoTangentLift`. -/
@[simp]
theorem manifoldNemytskiiField_diffeoAction {n : ℕ∞ω} (f : (y : N) → TangentSpace J y)
    (g : M ≃ₘ^n⟮I, I⟯ M) (u : M → N) :
    manifoldNemytskiiField f (diffeoAction g u) =
      diffeoTangentLift g u (manifoldNemytskiiField f u) := by
  ext x
  simp only [manifoldNemytskiiField_apply, diffeoAction_apply, diffeoTangentLift_apply]

/-- Every manifold-target Nemytskii vector field $F(u)(x) = f(u(x)) \in T_{u(x)} N$ satisfies the
manifold-target diffeomorphism equivariance relation $F(a(g, u)) = T_u a(g, F(u))$. -/
theorem isManifoldDiffeoEquivariant_manifoldNemytskiiField (n : ℕ∞ω)
    (f : (y : N) → TangentSpace J y) :
    IsManifoldDiffeoEquivariant I M n J N (manifoldNemytskiiField f) := by
  rw [isManifoldDiffeoEquivariant_iff]
  intro g u
  exact manifoldNemytskiiField_diffeoAction f g u

/-- Chain rule along `s ↦ f (diffeoAction g (u s) x)` for a manifold-valued Nemytskii map `f`. -/
theorem hasMFDerivAt_nemytskii_diffeoAction_time {n : ℕ∞ω} {f : N → P}
    (g : M ≃ₘ^n⟮I, I⟯ M) {u : ℝ → M → N} {t : ℝ} {x : M}
    {v' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace J (u t (g.symm x))}
    (hf : MDifferentiableAt J K f (u t (g.symm x)))
    (hu : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun s ↦ u s (g.symm x)) t v') :
    HasMFDerivAt 𝓘(ℝ, ℝ) K (fun s ↦ f (diffeoAction g (u s) x)) t
      ((mfderiv J K f (u t (g.symm x))).comp v') := by
  have hcomp := hf.hasMFDerivAt.comp t hu
  exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
    simp only [Function.comp_apply, diffeoAction_apply])

/-- Joint $C^m$ regularity of `(t, x) ↦ diffeoAction g (u t) x` for $m \le n$. -/
theorem contMDiff_diffeoAction_time {m n : ℕ∞ω} (hmn : m ≤ n) (g : M ≃ₘ^n⟮I, I⟯ M)
    {u : ℝ → M → N} (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) J m fun p : ℝ × M ↦ u p.1 p.2) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) J m fun p : ℝ × M ↦ diffeoAction g (u p.1) p.2 := by
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) m
      fun p : ℝ × M ↦ (p.1, g.symm p.2) :=
    contMDiff_fst.prodMk ((g.symm.contMDiff.of_le hmn).comp contMDiff_snd)
  simpa only [Function.comp_def, diffeoAction_apply] using hu.comp hpair

end ManifoldTarget

end ActionAndNemytskii

/-! ### Time-dependent inverse derivative theorem -/

section TimeDependentInverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Linearization of `(s, z) ↦ (s, g s z)` at `(t, x₀)` as a continuous linear equivalence of
product tangent spaces, given `v ∈ T_{x₀} M` such that `∂_t g(t, x₀) = ∂_x g(t, x₀) v`. -/
private noncomputable def trackLinearEquiv {n : ℕ∞ω} (hn : n ≠ 0)
    (g : ℝ → M ≃ₘ^n⟮I, I⟯ M) (t : ℝ) (x₀ : M) (v : TangentSpace I x₀) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀) ≃L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x₀) :=
  let L := (g t).mfderivToContinuousLinearEquiv hn x₀
  (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) (t, x₀)).trans
    ({ toFun := fun p ↦ (p.1, L (NormedSpace.fromTangentSpace t p.1 • v + p.2))
       invFun := fun q ↦ (q.1, L.symm q.2 - NormedSpace.fromTangentSpace t q.1 • v)
       left_inv := fun p ↦ Prod.ext rfl (by simp [L.symm_apply_apply])
       right_inv := fun q ↦ Prod.ext rfl (by simp [L.apply_symm_apply])
       map_add' := fun p₁ p₂ ↦ Prod.ext rfl (by simp [map_add, add_smul]; abel)
       map_smul' := fun r p ↦ Prod.ext rfl (by
         change L (NormedSpace.fromTangentSpace t (r • p.1) • v + r • p.2) =
           r • L (NormedSpace.fromTangentSpace t p.1 • v + p.2)
         rw [map_smul, smul_eq_mul, mul_smul, ← smul_add, map_smul])
       continuous_toFun := by
         refine Continuous.prodMk continuous_fst ?_
         exact L.continuous.comp
           ((((NormedSpace.fromTangentSpace t).continuous.comp continuous_fst).smul
             continuous_const).add continuous_snd)
       continuous_invFun := by
         refine Continuous.prodMk continuous_fst ?_
         exact (L.symm.continuous.comp continuous_snd).sub
           (((NormedSpace.fromTangentSpace t).continuous.comp continuous_fst).smul
             continuous_const) } :
      (TangentSpace 𝓘(ℝ, ℝ) t × TangentSpace I x₀) ≃L[ℝ]
        (TangentSpace 𝓘(ℝ, ℝ) t × TangentSpace I (g t x₀))) |>.trans
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) (t, g t x₀)).symm

omit [CompleteSpace E] [IsManifold I 1 M] in
private theorem isInteriorPoint_prod_of_isInteriorPoint {t : ℝ} {x : M}
    (hx : I.IsInteriorPoint x) : (𝓘(ℝ, ℝ).prod I).IsInteriorPoint (t, x) := by
  simp only [ModelWithCorners.IsInteriorPoint, extChartAt_prod, PartialEquiv.prod_coe,
    ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ 𝓘(ℝ, ℝ),
    interior_prod_eq, interior_univ, mem_prod, mem_univ, true_and]
  exact hx

private theorem diffeomorph_symm_at_base {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ S) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀)
    {v : TangentSpace I x₀}
    (hv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x₀) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x₀ v))) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ (g p.1).symm p.2) (t, g t x₀) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s).symm (g t x₀)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-v)) := by
  let Φ : ℝ × M → ℝ × M := fun p ↦ (p.1, g p.1 p.2)
  have hΦ_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) 1 Φ (S ×ˢ Set.univ) :=
    contMDiff_fst.contMDiffOn.prodMk hg
  have hS_open : IsOpen (S ×ˢ (Set.univ : Set M)) := hS.prod isOpen_univ
  have hg_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ g p.1 p.2) (t, x₀) :=
    (hg.contMDiffAt (hS_open.mem_nhds ⟨ht, mem_univ x₀⟩)).mdifferentiableAt one_ne_zero
  let e := trackLinearEquiv hn g t x₀ v
  have hΦ_has : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) Φ (t, x₀)
      (e : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀) →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x₀)) := by
    refine ((hasMFDerivAt_fst (t, x₀)).prodMk hg_at.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun w ↦ Prod.ext ?_ ?_)
    · change w.1 = (e w).1
      dsimp only [e, trackLinearEquiv]
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
        tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_symm_apply]
      rfl
    · have hprod := mfderiv_prod_eq_add_apply hg_at (v := w)
      have htime : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ g s x₀) t (w.1 : TangentSpace 𝓘(ℝ, ℝ) t) =
          mfderiv I I (g t) x₀
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t
              (w.1 : TangentSpace 𝓘(ℝ, ℝ) t) • v) := by
        rw [hv.mfderiv]
        change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t
            (w.1 : TangentSpace 𝓘(ℝ, ℝ) t) : ℝ) • mfderiv I I (g t) x₀ v = _
        rw [← (mfderiv I I (g t) x₀).map_smul]
      change mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ g p.1 p.2) (t, x₀) w = (e w).2
      rw [hprod, htime]
      dsimp only [e, trackLinearEquiv]
      rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply,
        tangentSpaceProdEquiv_apply, tangentSpaceProdEquiv_symm_apply]
      let w₁ : TangentSpace 𝓘(ℝ, ℝ) t := w.1
      let w₂ : TangentSpace I x₀ := w.2
      change mfderiv I I (g t) x₀
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t w₁ • v) +
          mfderiv I I (g t) x₀ w₂ =
        ((g t).mfderivToContinuousLinearEquiv hn x₀)
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t w₁ • v + w₂)
      rw [← (g t).mfderivToContinuousLinearEquiv_coe hn, ← map_add]
      rfl
  have he : (e : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀) →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) (Φ (t, x₀))) =
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) Φ (t, x₀) :=
    hΦ_has.mfderiv.symm
  have hΦ_loc : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) 1 Φ (t, x₀) :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq hΦ_smooth hS_open ⟨ht, mem_univ x₀⟩
      (isInteriorPoint_prod_of_isInteriorPoint hx₀) le_rfl he
  have h_inv_eq :
      hΦ_loc.localInverse =ᶠ[𝓝 (t, g t x₀)] fun q : ℝ × M ↦ (q.1, (g q.1).symm q.2) := by
    have hev : Φ ∘ hΦ_loc.localInverse =ᶠ[𝓝 (t, g t x₀)] id :=
      hΦ_loc.localInverse_eventuallyEq_right
    filter_upwards [hev] with q hq
    change (Φ (hΦ_loc.localInverse q)) = q at hq
    obtain ⟨hq1, hq2⟩ := Prod.ext_iff.mp hq
    dsimp only [Φ] at hq1 hq2
    rw [hq1] at hq2
    exact Prod.ext hq1 ((g q.1).symm_apply_eq.mpr hq2.symm).symm
  have h_symm_smooth :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ (g p.1).symm p.2) (t, g t x₀) := by
    have h_inv_smooth : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) 1
        hΦ_loc.localInverse (t, g t x₀) :=
      hΦ_loc.contMDiffAt_localInverse
    exact contMDiffAt_snd.comp (t, g t x₀) (h_inv_smooth.congr_of_eventuallyEq h_inv_eq.symm)
  refine ⟨h_symm_smooth, ?_⟩
  have h_inv_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      hΦ_loc.localInverse (t, g t x₀) :=
    hΦ_loc.mdifferentiableAt_localInverse one_ne_zero
  have h_inv_mfderiv :
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) hΦ_loc.localInverse (t, g t x₀) =
      (e.symm : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x₀) →L[ℝ]
        TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀)) := by
    have hL : ((hΦ_loc.mfderivToContinuousLinearEquiv one_ne_zero :
          TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀) →L[ℝ]
            TangentSpace (𝓘(ℝ, ℝ).prod I) (Φ (t, x₀)))) = e :=
      (hΦ_loc.mfderivToContinuousLinearEquiv_coe one_ne_zero).trans he.symm
    have hL_eq : hΦ_loc.mfderivToContinuousLinearEquiv one_ne_zero = e :=
      ContinuousLinearEquiv.coe_injective hL
    exact congrArg (fun E ↦ (E.symm : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x₀) →L[ℝ]
      TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x₀))) hL_eq
  have hcurve_inv : (fun s : ℝ ↦ (s, (g s).symm (g t x₀))) =ᶠ[𝓝 t]
      fun s ↦ hΦ_loc.localInverse (s, g t x₀) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, g t x₀)) t :=
      continuousAt_id.prodMk continuousAt_const
    exact (hcont.eventually h_inv_eq).mono fun s hs ↦ hs.symm
  have hslice_eq : (fun s : ℝ ↦ (g s).symm (g t x₀)) =ᶠ[𝓝 t]
      (Prod.snd ∘ hΦ_loc.localInverse ∘ fun s : ℝ ↦ (s, g t x₀)) :=
    hcurve_inv.mono fun s hs ↦ congrArg Prod.snd hs
  have hpair_at := (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) (g t x₀) t)
  have hsnd_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I Prod.snd
      (hΦ_loc.localInverse (t, g t x₀)) :=
    mdifferentiableAt_snd
  have hcomp_at := hsnd_diff.hasMFDerivAt.comp t (h_inv_diff.hasMFDerivAt.comp t hpair_at)
  have hfinal := hcomp_at.congr_of_eventuallyEq hslice_eq
  refine hfinal.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  let z : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x₀) :=
    ((ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) t)).prod 0) r
  have hz : z = (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := I) (t, g t x₀)).symm
      (r, (0 : TangentSpace I (g t x₀))) := by
    rw [tangentSpaceProdEquiv_symm_apply]
    rfl
  change mfderiv (𝓘(ℝ, ℝ).prod I) I Prod.snd (hΦ_loc.localInverse (t, g t x₀))
      (mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) hΦ_loc.localInverse (t, g t x₀) z) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t r : ℝ) • (-v)
  rw [h_inv_mfderiv, mfderiv_snd]
  change (e.symm z).2 = (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t r : ℝ) • (-v)
  rw [hz]
  dsimp only [e, trackLinearEquiv]
  rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_trans_apply,
    ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.apply_symm_apply,
    tangentSpaceProdEquiv_symm_apply]
  change ((g t).mfderivToContinuousLinearEquiv hn x₀).symm 0 -
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t r • v =
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) t r • (-v)
  rw [map_zero, zero_sub, smul_neg]

/-- Pointwise interior-point version of the time-dependent inverse derivative theorem: applying
the inverse function theorem to `(s, z) ↦ (s, g s z)` yields continuity and differentiability of
`s ↦ (g s).symm y` at `t` with velocity `-v`. -/
theorem hasMFDerivAt_diffeomorph_symm_time_at_of_isInteriorPoint {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ S) {y : M} (hy : I.IsInteriorPoint y)
    {v : TangentSpace I ((g t).symm y)}
    (hv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s ((g t).symm y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) ((g t).symm y) v))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s).symm y) t ((1 : ℝ →L[ℝ] ℝ).smulRight (-v)) := by
  have hgt : g t ((g t).symm y) = y := (g t).apply_symm_apply y
  have hy' : I.IsInteriorPoint (g t ((g t).symm y)) := by rwa [hgt]
  have hx₀_int : I.IsInteriorPoint ((g t).symm y) :=
    (((g t).isLocalDiffeomorph ((g t).symm y)).isInteriorPoint_iff hn).mpr hy'
  have h := (diffeomorph_symm_at_base hn hS hg ht hx₀_int hv).2
  rwa [hgt] at h

/-- On a boundaryless manifold, the time-dependent inverse derivative theorem gives the velocity
of `s ↦ (g s).symm y` at `t` from a single-time velocity hypothesis at `(t, (g t).symm y)`. -/
theorem hasMFDerivAt_diffeomorph_symm_time_at [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ S) (y : M) {v : TangentSpace I ((g t).symm y)}
    (hv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s ((g t).symm y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) ((g t).symm y) v))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s).symm y) t ((1 : ℝ →L[ℝ] ℝ).smulRight (-v)) :=
  hasMFDerivAt_diffeomorph_symm_time_at_of_isInteriorPoint hn hS hg ht
    BoundarylessManifold.isInteriorPoint hv

/-- **Time-dependent inverse derivative theorem**: for a jointly $C^1$ family
`g : ℝ → M ≃ₘ^n⟮I, I⟯ M` on `S ×ˢ univ` solving `∂_t g(t, x) = ∂_x g(t, x) μ(t, x)`, the
inverse family satisfies `∂_t (g(t)⁻¹)(y) = -μ(t, g(t)⁻¹(y))` without assuming continuity of
`(t, y) ↦ (g t).symm y`. -/
theorem hasMFDerivAt_diffeomorph_symm_time [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ∀ t ∈ S, ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x (μ t x))))
    {t : ℝ} (ht : t ∈ S) (y : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ (g s).symm y) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-μ t ((g t).symm y))) :=
  hasMFDerivAt_diffeomorph_symm_time_at hn hS hg ht y (hμ t ht ((g t).symm y))

/-- Joint $C^1$ regularity (and hence continuity) of `(t, y) ↦ (g t).symm y` follows
automatically from joint $C^1$ regularity of `(t, x) ↦ g t x` via the inverse function theorem
applied to `(t, x) ↦ (t, g t x)`. -/
theorem contMDiffOn_diffeomorph_symm [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ (g p.1).symm p.2) (S ×ˢ Set.univ) := by
  intro ⟨t, y⟩ ⟨ht, _⟩
  have hS_open : IsOpen (S ×ˢ (Set.univ : Set M)) := hS.prod isOpen_univ
  have hmem : (t, (g t).symm y) ∈ S ×ˢ (Set.univ : Set M) := ⟨ht, mem_univ _⟩
  have hg_at : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I
      (fun p : ℝ × M ↦ g p.1 p.2) (t, (g t).symm y) :=
    (hg.contMDiffAt (hS_open.mem_nhds hmem)).mdifferentiableAt one_ne_zero
  have hg_curve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ g s ((g t).symm y)) t :=
    hg_at.comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  let v : TangentSpace I ((g t).symm y) :=
    ((g t).mfderivToContinuousLinearEquiv hn ((g t).symm y)).symm
      (curveVelocity I (fun s ↦ g s ((g t).symm y)) t)
  have hL : mfderiv I I (g t) ((g t).symm y) v =
      curveVelocity I (fun s ↦ g s ((g t).symm y)) t := by
    rw [← (g t).mfderivToContinuousLinearEquiv_coe hn]
    exact ((g t).mfderivToContinuousLinearEquiv hn ((g t).symm y)).apply_symm_apply _
  have hv : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s ((g t).symm y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) ((g t).symm y) v)) := by
    rw [hL]
    exact hasMFDerivAt_curveVelocity hg_curve
  have h := (diffeomorph_symm_at_base hn hS hg ht BoundarylessManifold.isInteriorPoint hv).1
  rw [(g t).apply_symm_apply y] at h
  exact h.contMDiffWithinAt

end TimeDependentInverse

/-! ### Freezing chain rule and two-way equivalence -/

section FreezingEquivalence

section ChainRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Freezing spatial chain rule**: if `v = u ∘ g` for a $C^n$ diffeomorphism `g` (`n ≠ 0`), then
$\partial_x v(x) = \partial_x u(g(x)) \circ \partial_x g(x)$. -/
theorem mvfderiv_diffeo_comp_eq {n : ℕ∞ω} (hn : n ≠ 0) (g : M ≃ₘ^n⟮I, I⟯ M)
    (u : M → V) (x : M) :
    mvfderiv I (u ∘ g) x = (mvfderiv I u (g x)).comp (mfderiv I I g x) := by
  ext w
  rw [mvfderiv_apply_eq_mfderiv_apply, g.mfderiv_comp_diffeomorph hn u x,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_mfderiv_apply]

end ChainRule

section TwoWayEquivalence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Projecting out the diffeomorphism component of a full Freezing solution `(v, g, μ)` yields a
solution `(v, μ)` of the reduced Freezing PDE. -/
theorem IsFreezingSolution.isReducedFreezingSolution {n : ℕ∞ω}
    {F : (M → V) → (M → V)} {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ}
    (hsol : IsFreezingSolution I F v g μ u₀ S) :
    IsReducedFreezingSolution I F v μ u₀ S := by
  rw [isFreezingSolution_iff] at hsol
  rw [isReducedFreezingSolution_iff]
  exact ⟨hsol.1, fun t ht x ↦ ⟨(hsol.2.2 t ht x).1, (hsol.2.2 t ht x).2.2.1⟩⟩

/-- **Forward Freezing theorem on an equivariant domain**: if `u` solves $\partial_t u = F(u)$
on an open time set `S` with `u t ∈ D` for all `t ∈ S`, `F` is `Diff^n(M)`-equivariant on `D`,
and `g` is a jointly $C^1$ family of diffeomorphisms with `g 0 = 1`, then `(v, g, μ)` with
`v t x = u t (g t x)` and `μ t x = (∂_x g(t, x))⁻¹ (∂_t g(t, x))` solves the Freezing system. -/
theorem isFreezingSolution_of_isEvolutionSolution_on {n : ℕ∞ω} (hn : n ≠ 0)
    {D : Set (M → V)} {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariantOn I M n V D F)
    {u : ℝ → M → V} {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hu_sol : IsEvolutionSolution F u u₀ S)
    (hu_mem : ∀ t ∈ S, u t ∈ D)
    (hu_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ u p.1 p.2) (S ×ˢ Set.univ))
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1
      (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (hg0 : g 0 = 1) :
    IsFreezingSolution I F
      (fun t x ↦ u t (g t x))
      g
      (fun t x ↦ ((g t).mfderivToContinuousLinearEquiv hn x).symm
        (curveVelocity I (fun s ↦ g s x) t))
      u₀ S := by
  rw [isEvolutionSolution_iff] at hu_sol
  rw [isFreezingSolution_iff]
  refine ⟨?_, hg0, fun t ht x ↦ ?_⟩
  · ext x
    simp only [hu_sol.1, hg0, Diffeomorph.one_apply]
  · have hS_open : IsOpen (S ×ˢ (Set.univ : Set M)) := hS.prod isOpen_univ
    have hg_prod : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I
        (fun p : ℝ × M ↦ g p.1 p.2) (t, x) :=
      (hg_smooth.contMDiffAt (hS_open.mem_nhds ⟨ht, mem_univ x⟩)).mdifferentiableAt one_ne_zero
    have hg_curve : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t :=
      hg_prod.comp t (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    have hvel := hasMFDerivAt_curveVelocity hg_curve
    let μtx := ((g t).mfderivToContinuousLinearEquiv hn x).symm
      (curveVelocity I (fun s ↦ g s x) t)
    have hL : mfderiv I I (g t) x μtx = curveVelocity I (fun s ↦ g s x) t := by
      rw [← (g t).mfderivToContinuousLinearEquiv_coe hn]
      exact ((g t).mfderivToContinuousLinearEquiv hn x).apply_symm_apply _
    have hg_mf : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (g t) x μtx)) := by
      rwa [hL]
    have hu_prod : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
        (fun p : ℝ × M ↦ u p.1 p.2) (t, g t x) :=
      (hu_smooth.contMDiffAt (hS_open.mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt one_ne_zero
    have hgx_md : MDifferentiableAt I I (g t) x := (g t).mdifferentiable hn x
    have hvx_md : MDifferentiableAt I 𝓘(ℝ, V) (fun y ↦ u t (g t y)) x :=
      (hu_prod.comp (g t x) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).comp x hgx_md
    refine ⟨?_, hg_mf, hvx_md, hgx_md⟩
    have hpair_at : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s ↦ (s, g s x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (((1 : ℝ), mfderiv I I (g t) x μtx) :
          TangentSpace (𝓘(ℝ, ℝ).prod I) (t, g t x))) := by
      refine ((hasMFDerivAt_id t).prodMk hg_mf).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
      change ((NormedSpace.fromTangentSpace t r : ℝ),
          (NormedSpace.fromTangentSpace t r : ℝ) • mfderiv I I (g t) x μtx) =
        (NormedSpace.fromTangentSpace t r : ℝ) • ((1 : ℝ), mfderiv I I (g t) x μtx)
      exact Prod.ext (by simp) rfl
    have hderiv_raw := TauCeti.Manifold.hasDerivAt_comp_curve hu_prod hpair_at
    have hsplit := hu_prod.mvfderiv_prod_eq_add_apply (v := ((1 : ℝ), mfderiv I I (g t) x μtx))
    have h_dt : mvfderiv 𝓘(ℝ, ℝ) (fun s ↦ u s (g t x)) t (1 : ℝ) =
        F (fun y ↦ u t (g t y)) x := by
      rw [mvfderiv_eq_fderiv]
      change fderiv ℝ (fun s ↦ u s (g t x)) t (1 : ℝ) = _
      rw [fderiv_apply_one_eq_deriv, (hu_sol.2 t ht (g t x)).deriv]
      rw [isDiffeoEquivariantOn_iff] at hF
      have heq := congrFun (hF (g t)⁻¹ (u t) (hu_mem t ht)) x
      rw [diffeoAction_inv, diffeoAction_inv] at heq
      exact heq.symm
    have h_dx : mvfderiv I (fun y ↦ u t y) (g t x) (mfderiv I I (g t) x μtx) =
        mvfderiv I (fun y ↦ u t (g t y)) x μtx := by
      have hchain := mvfderiv_diffeo_comp_eq hn (g t) (u t) x
      exact (DFunLike.congr_fun hchain μtx).symm
    change HasDerivAt (fun s ↦ u s (g s x)) _ t at hderiv_raw
    rw [hsplit, h_dt, h_dx] at hderiv_raw
    exact hderiv_raw

/-- **Forward Freezing theorem**: if `u` solves the evolution equation $\partial_t u = F(u)$ on an
open time set `S` for a $\mathrm{Diff}^n(M)$-equivariant operator `F`, and `g` is a jointly $C^1$
family of diffeomorphisms with `g 0 = 1`, then `(v, g, μ)` with `v t x = u t (g t x)` and
`μ t x = (∂_x g(t, x))⁻¹ (∂_t g(t, x))` solves the Freezing system. -/
theorem isFreezingSolution_of_isEvolutionSolution {n : ℕ∞ω} (hn : n ≠ 0)
    {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariant I M n V F)
    {u : ℝ → M → V} {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hu_sol : IsEvolutionSolution F u u₀ S)
    (hu_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ u p.1 p.2) (S ×ˢ Set.univ))
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hg_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1
      (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ))
    (hg0 : g 0 = 1) :
    IsFreezingSolution I F
      (fun t x ↦ u t (g t x))
      g
      (fun t x ↦ ((g t).mfderivToContinuousLinearEquiv hn x).symm
        (curveVelocity I (fun s ↦ g s x) t))
      u₀ S := by
  rw [isDiffeoEquivariant_iff] at hF
  have hFon : IsDiffeoEquivariantOn I M n V Set.univ F := by
    rw [isDiffeoEquivariantOn_iff]
    exact fun g' u' _ ↦ hF g' u'
  exact isFreezingSolution_of_isEvolutionSolution_on hn hFon hS hu_sol (fun _ _ ↦ mem_univ _)
    hu_smooth hg_smooth hg0

/-- **Converse Freezing theorem on an equivariant domain**: if `(v, g, μ)` is a Freezing solution
on an open time set `S` with `v` and `g` jointly $C^1$, `v t ∈ D` for all `t ∈ S`, and `F` is
`Diff^n(M)`-equivariant on `D`, then `u t := diffeoAction (g t) (v t)` solves the original
evolution equation. -/
theorem isEvolutionSolution_of_isFreezingSolution_on [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {D : Set (M → V)} {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariantOn I M n V D F)
    {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hv_sol : IsFreezingSolution I F v g μ u₀ S)
    (hv_mem : ∀ t ∈ S, v t ∈ D)
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (S ×ˢ Set.univ))
    (hg_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1
      (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ)) :
    IsEvolutionSolution F (fun t ↦ diffeoAction (g t) (v t)) u₀ S := by
  rw [isFreezingSolution_iff] at hv_sol
  rw [isEvolutionSolution_iff]
  refine ⟨?_, fun t ht x ↦ ?_⟩
  · rw [hv_sol.2.1, hv_sol.1, diffeoAction_one]
  · have hS_open : IsOpen (S ×ˢ (Set.univ : Set M)) := hS.prod isOpen_univ
    have hginv := hasMFDerivAt_diffeomorph_symm_time hn hS hg_smooth μ
      (fun s hs y ↦ (hv_sol.2.2 s hs y).2.1) ht x
    have hv_prod : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V)
        (fun p : ℝ × M ↦ v p.1 p.2) (t, (g t).symm x) :=
      (hv_smooth.contMDiffAt (hS_open.mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt one_ne_zero
    have hpair_at : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun s ↦ (s, (g s).symm x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (((1 : ℝ), -μ t ((g t).symm x)) :
          TangentSpace (𝓘(ℝ, ℝ).prod I) (t, (g t).symm x))) := by
      refine ((hasMFDerivAt_id t).prodMk hginv).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
      change ((NormedSpace.fromTangentSpace t r : ℝ),
          (NormedSpace.fromTangentSpace t r : ℝ) • (-μ t ((g t).symm x))) =
        (NormedSpace.fromTangentSpace t r : ℝ) • ((1 : ℝ), -μ t ((g t).symm x))
      exact Prod.ext (by simp) rfl
    have hderiv_raw := TauCeti.Manifold.hasDerivAt_comp_curve hv_prod hpair_at
    have hsplit := hv_prod.mvfderiv_prod_eq_add_apply (v := ((1 : ℝ), -μ t ((g t).symm x)))
    have h_dt : mvfderiv 𝓘(ℝ, ℝ) (fun s ↦ v s ((g t).symm x)) t (1 : ℝ) =
        F (v t) ((g t).symm x) + mvfderiv I (v t) ((g t).symm x) (μ t ((g t).symm x)) := by
      rw [mvfderiv_eq_fderiv]
      change fderiv ℝ (fun s ↦ v s ((g t).symm x)) t (1 : ℝ) = _
      rw [fderiv_apply_one_eq_deriv, (hv_sol.2.2 t ht _).1.deriv]
    have h_dx : mvfderiv I (v t) ((g t).symm x) (-μ t ((g t).symm x)) =
        -mvfderiv I (v t) ((g t).symm x) (μ t ((g t).symm x)) :=
      map_neg _ _
    have h_eqv : F (v t) ((g t).symm x) = F (diffeoAction (g t) (v t)) x := by
      rw [isDiffeoEquivariantOn_iff] at hF
      rw [← diffeoAction_apply (g t) (F (v t)) x, ← hF (g t) (v t) (hv_mem t ht)]
    change HasDerivAt (fun s ↦ diffeoAction (g s) (v s) x) _ t at hderiv_raw
    rw [hsplit, h_dt, h_dx, add_neg_cancel_right, h_eqv] at hderiv_raw
    exact hderiv_raw

/-- **Converse Freezing theorem**: if `(v, g, μ)` is a Freezing solution on an open time set `S`
with `v` and `g` jointly $C^1$, and `F` is $\mathrm{Diff}^n(M)$-equivariant, then
`u t := diffeoAction (g t) (v t)` solves the original evolution equation. -/
theorem isEvolutionSolution_of_isFreezingSolution [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariant I M n V F)
    {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hv_sol : IsFreezingSolution I F v g μ u₀ S)
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (S ×ˢ Set.univ))
    (hg_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1
      (fun p : ℝ × M ↦ g p.1 p.2) (S ×ˢ Set.univ)) :
    IsEvolutionSolution F (fun t ↦ diffeoAction (g t) (v t)) u₀ S := by
  rw [isDiffeoEquivariant_iff] at hF
  have hFon : IsDiffeoEquivariantOn I M n V Set.univ F := by
    rw [isDiffeoEquivariantOn_iff]
    exact fun g' u' _ ↦ hF g' u'
  exact isEvolutionSolution_of_isFreezingSolution_on hn hFon hS hv_sol (fun _ _ ↦ mem_univ _)
    hv_smooth hg_smooth

end TwoWayEquivalence

end FreezingEquivalence

end Papers.arxiv_2607_06536
