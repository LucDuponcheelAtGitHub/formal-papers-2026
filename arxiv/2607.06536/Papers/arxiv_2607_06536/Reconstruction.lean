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

public import Papers.arxiv_2607_06536.Freezing
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Support

import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Reconstruction Diffeomorphism and Lie-Group Generator Formulation

This module formalizes the constructive a-posteriori reconstruction theory of Sections 2.2 and
3.1 and the global-analytic Lie-group generator framework of Appendix A of Beyn, Kavousanakis,
and Kevrekidis (`arXiv:2607.06536v1`) under standard Lean axioms: construction of the smooth
family of diffeomorphisms solving the reconstruction PDE on compact boundaryless manifolds via
time-dependent flows, lifting of reduced Freezing solutions to full Freezing solutions and
solutions of the original evolution equation, coincidence of compactly supported and all smooth
vector fields on compact manifolds, infinitesimal generators of left multiplication and of the
diffeomorphism group action at the identity, smooth flow realization in $\mathrm{Diff}^\infty(M)$,
and the generator formulation of the Freezing system.

## Main declarations

* `Papers.arxiv_2607_06536.contMDiff_neg_timeDependentField`,
  `Papers.arxiv_2607_06536.isComplete_neg_timeDependentSuspension`: joint smoothness and global
  completeness of the suspended negated time-dependent vector field on a compact manifold.
* `Papers.arxiv_2607_06536.reconstructionDiffeomorph`,
  `Papers.arxiv_2607_06536.hasMFDerivAt_reconstructionDiffeomorph`: constructive reconstruction
  diffeomorphism solving $\partial_t g(t, x) = \partial_x g(t, x)\mu(t, x)$ with $g(0) = 1$.
* `Papers.arxiv_2607_06536.isFreezingSolution_reconstructionDiffeomorph`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_of_isReducedFreezingSolution_on`,
  `Papers.arxiv_2607_06536.isEvolutionSolution_of_isReducedFreezingSolution`: a-posteriori
  reconstruction lifting a reduced Freezing solution $(v, \mu)$ to a full Freezing solution
  $(v, g, \mu)$ and to an evolution solution $u(t) = a(g(t), v(t))$.
* `Papers.arxiv_2607_06536.hasCompactSupport_of_compactSpace`,
  `Papers.arxiv_2607_06536.hasMFDerivAt_leftMul_at_one`,
  `Papers.arxiv_2607_06536.hasDerivAt_diffeoAction_at_one`,
  `Papers.arxiv_2607_06536.globalFlowDiffeomorph_realizes`,
  `Papers.arxiv_2607_06536.isFreezingSolution_generator_form`: compact-support coincidence,
  infinitesimal generators on $\mathrm{Diff}^\infty(M)$, flow realization of smooth vector fields,
  and Lie-group generator form of the Freezing equations.

## Source correspondence

* Section 2.2 & Section 3.1 (Eqs. (2.19)–(2.21), Eqs. (3.1)–(3.2),
  `diffeoequivariance_new.tex:519-573`): `contMDiff_neg_timeDependentField`,
  `isComplete_neg_timeDependentSuspension`, `reconstructionDiffeomorph`,
  `hasMFDerivAt_reconstructionDiffeomorph`, `isFreezingSolution_reconstructionDiffeomorph`,
  `isEvolutionSolution_of_isReducedFreezingSolution_on`,
  `isEvolutionSolution_of_isReducedFreezingSolution`.
* Appendix A (Eqs. (2.2), (A.1)–(A.2), `diffeoequivariance_new.tex:1927-2015`):
  `hasCompactSupport_of_compactSpace`, `hasMFDerivAt_leftMul_at_one`,
  `hasDerivAt_diffeoAction_at_one`, `globalFlowDiffeomorph_realizes`,
  `isFreezingSolution_generator_form`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06536

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

/-! ### Constructive reconstruction diffeomorphism and a-posteriori lifting -/

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] in
/-- Negating a jointly smooth time-dependent vector field preserves joint smoothness. -/
theorem contMDiff_neg_timeDependentField
    {μ : ℝ → (x : M) → TangentSpace I x}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, -μ p.1 p.2⟩ : TangentBundle I M)) := by
  intro p₀
  rw [Bundle.contMDiffAt_totalSpace_iff]
  have hp₀ := (Bundle.contMDiffAt_totalSpace_iff.mp (hμ p₀))
  refine ⟨hp₀.1, ?_⟩
  let e := trivializationAt E (TangentSpace I) p₀.2
  refine hp₀.2.neg.congr_of_eventuallyEq ?_
  have hbase : ∀ᶠ p : ℝ × M in 𝓝 p₀, p.2 ∈ e.baseSet :=
    continuousAt_snd.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' p₀.2))
  filter_upwards [hbase] with p hp
  exact (e.linear ℝ hp).map_neg (μ p.1 p.2)

/-- The suspension of the negated smooth time-dependent vector field on a compact manifold is
complete. -/
theorem isComplete_neg_timeDependentSuspension
    {μ : ℝ → (x : M) → TangentSpace I x}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) :
    IsCompleteVectorField (timeDependentSuspensionField (I := I) (fun t x ↦ -μ t x)) :=
  isCompleteVectorField_timeDependentSuspensionField
    ((contMDiff_neg_timeDependentField hμ).of_le (by simp))
    isCompact_univ (fun _ _ hx ↦ (hx (mem_univ _)).elim)

/-- **Constructive reconstruction diffeomorphism**: on a compact boundaryless smooth manifold `M`,
the time-dependent flow of `-μ` from `t` to `0` produces a smooth family of diffeomorphisms
solving the reconstruction equation $\partial_t g(t, x) = \partial_x g(t, x)\mu(t, x)$ with
$g(0) = 1$. -/
noncomputable def reconstructionDiffeomorph
    (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) (t : ℝ) :
    M ≃ₘ^∞⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph (isComplete_neg_timeDependentSuspension hμ) le_top
    (contMDiff_neg_timeDependentField hμ) t 0

/-- Explicit defining formula for `reconstructionDiffeomorph`. -/
theorem reconstructionDiffeomorph_def (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) (t : ℝ) :
    reconstructionDiffeomorph μ hμ t =
      timeDependentFlowDiffeomorph (isComplete_neg_timeDependentSuspension hμ) le_top
        (contMDiff_neg_timeDependentField hμ) t 0 := by rfl

/-- Pointwise evaluation of `reconstructionDiffeomorph`. -/
@[simp, grind =]
theorem reconstructionDiffeomorph_apply (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    reconstructionDiffeomorph μ hμ t x = timeDependentFlowOf (fun s y ↦ -μ s y) t 0 x :=
  timeDependentFlowDiffeomorph_apply _ _ _ t 0 x

/-- Pointwise evaluation of the inverse of `reconstructionDiffeomorph`. -/
@[simp, grind =]
theorem reconstructionDiffeomorph_symm_apply (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    (reconstructionDiffeomorph μ hμ t).symm x =
      timeDependentFlowOf (fun s y ↦ -μ s y) 0 t x :=
  timeDependentFlowDiffeomorph_symm_apply _ _ _ t 0 x

/-- Initial condition `g 0 = 1` for `reconstructionDiffeomorph`. -/
@[simp, grind =]
theorem reconstructionDiffeomorph_zero (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) :
    reconstructionDiffeomorph μ hμ 0 = 1 := by
  ext x
  rw [reconstructionDiffeomorph_apply, timeDependentFlowOf_self, Diffeomorph.one_apply]

/-- Joint smoothness of `(t, x) ↦ reconstructionDiffeomorph μ hμ t x`. -/
theorem contMDiff_reconstructionDiffeomorph (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun p : ℝ × M ↦ reconstructionDiffeomorph μ hμ p.1 p.2) := by
  have hflow := contMDiff_timeDependentFlowOf (isComplete_neg_timeDependentSuspension hμ) le_top
    (contMDiff_neg_timeDependentField hμ)
  have harg : ContMDiff (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) ∞
      (fun p : ℝ × M ↦ ((p.1, (0 : ℝ)), p.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  simpa only [Function.comp_def, reconstructionDiffeomorph_apply] using hflow.comp harg

/-- **Reconstruction equation**: `reconstructionDiffeomorph` satisfies
$\partial_t g(t, x) = \partial_x g(t, x) \mu(t, x)$ for all `t : ℝ` and `x : M`. -/
theorem hasMFDerivAt_reconstructionDiffeomorph (μ : ℝ → (x : M) → TangentSpace I x)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M))) (t : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ reconstructionDiffeomorph μ hμ s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv I I (reconstructionDiffeomorph μ hμ t) x (μ t x))) := by
  have hcomplete := isComplete_neg_timeDependentSuspension hμ
  have hX := contMDiff_neg_timeDependentField hμ
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, -μ p.1 p.2⟩ : TangentBundle I M)) :=
    hX.of_le (by simp)
  set γ : ℝ → M := fun s ↦ timeDependentFlowOf (fun r y ↦ -μ r y) s t x
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (contMDiff_timeDependentFlowOf hcomplete le_top hX).comp
      ((contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const)
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t :=
    (hγ_smooth t).mdifferentiableAt (by simp)
  have hγ_t : γ t = x := timeDependentFlowOf_self _ t x
  have hγ_vel :
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (curveVelocity I γ t)) :=
    hasMFDerivAt_curveVelocity hγ_diff
  have hcomp :=
    hasMFDerivAt_timeDependentFlowOf_comp hcomplete hX₁ (hasMFDerivAt_id t) hγ_vel t
  have hconst : (fun s ↦ timeDependentFlowOf (fun r y ↦ -μ r y) t s (γ s)) = fun _ ↦ x := by
    funext s
    dsimp only [γ]
    rw [timeDependentFlowOf_trans hcomplete hX₁ s t s x, timeDependentFlowOf_self]
  have hconst_deriv : HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun s ↦ timeDependentFlowOf (fun r y ↦ -μ r y) t s (γ s)) t 0 := by
    rw [hconst]
    exact hasMFDerivAt_const x t
  have huniq := hcomp.mfderiv.symm.trans hconst_deriv.mfderiv
  have hid_time : timeDependentFlowOf (fun r z ↦ -μ r z) t t = id :=
    funext fun y ↦ timeDependentFlowOf_self _ t y
  have hvel_eval := ContinuousLinearMap.ext_iff.mp huniq (1 : ℝ)
  have hvel_eq : curveVelocity I γ t = μ t (γ t) := by
    dsimp only [id_eq] at hvel_eval
    change mfderiv I I (timeDependentFlowOf (fun r z ↦ -μ r z) t t) (γ t)
        ((1 : ℝ) • curveVelocity I γ t) +
        (1 : ℝ) • (-μ t (timeDependentFlowOf (fun r z ↦ -μ r z) t t (γ t))) = 0 at hvel_eval
    rw [one_smul, one_smul, hid_time, id_eq, mfderiv_id,
      ContinuousLinearMap.id_apply] at hvel_eval
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hvel_eval)
  have hg_eq : (fun s ↦ reconstructionDiffeomorph μ hμ s x) =
      (reconstructionDiffeomorph μ hμ t) ∘ γ := by
    funext s
    simp only [Function.comp_apply, reconstructionDiffeomorph_apply, γ]
    exact (timeDependentFlowOf_trans hcomplete hX₁ s t 0 x).symm
  have hdiff_gt : MDifferentiableAt I I (reconstructionDiffeomorph μ hμ t) (γ t) :=
    (reconstructionDiffeomorph μ hμ t).mdifferentiable (by simp) (γ t)
  have hcomp_g := hdiff_gt.hasMFDerivAt.comp t hγ_vel
  rw [← hg_eq] at hcomp_g
  refine hcomp_g.congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  change (mfderiv I I (reconstructionDiffeomorph μ hμ t) (γ t))
      ((NormedSpace.fromTangentSpace t r : ℝ) • curveVelocity I γ t) =
    (NormedSpace.fromTangentSpace t r : ℝ) •
      (mfderiv I I (reconstructionDiffeomorph μ hμ t) x) (μ t x)
  rw [map_smul, hvel_eq, hγ_t]

/-- **A-posteriori Freezing reconstruction**: on a compact boundaryless smooth manifold `M`, if
`(v, μ)` solves the reduced Freezing PDE on `S` and `μ` is a jointly smooth time-dependent vector
field, then adjoining `reconstructionDiffeomorph μ hμ` produces a full Freezing solution
`(v, g, μ)` on `S`. -/
theorem isFreezingSolution_reconstructionDiffeomorph
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {μ : ℝ → (x : M) → TangentSpace I x}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M)))
    {u₀ : M → V} {S : Set ℝ}
    (hred : IsReducedFreezingSolution I F v μ u₀ S) :
    IsFreezingSolution I F v (reconstructionDiffeomorph μ hμ) μ u₀ S := by
  rw [isReducedFreezingSolution_iff] at hred
  rw [isFreezingSolution_iff]
  exact ⟨hred.1, reconstructionDiffeomorph_zero μ hμ, fun t ht x ↦
    ⟨(hred.2 t ht x).1, hasMFDerivAt_reconstructionDiffeomorph μ hμ t x, (hred.2 t ht x).2,
      (reconstructionDiffeomorph μ hμ t).mdifferentiable (by simp) x⟩⟩

/-- **A-posteriori evolution reconstruction on an equivariant domain**: on a compact boundaryless
smooth manifold `M`, if `(v, μ)` solves the reduced Freezing PDE on an open time set `S` with
`v t ∈ D` for all `t ∈ S`, `F` is `Diff^∞(M)`-equivariant on `D`, `v` is jointly $C^1$ on
`S ×ˢ Set.univ`, and `μ` is jointly smooth, then
`t ↦ diffeoAction (reconstructionDiffeomorph μ hμ t) (v t)` solves the original evolution equation
on `S`. -/
theorem isEvolutionSolution_of_isReducedFreezingSolution_on
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set (M → V)} {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariantOn I M ∞ V D F)
    {v : ℝ → M → V} {μ : ℝ → (x : M) → TangentSpace I x}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M)))
    {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hred : IsReducedFreezingSolution I F v μ u₀ S)
    (hv_mem : ∀ t ∈ S, v t ∈ D)
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (S ×ˢ Set.univ)) :
    IsEvolutionSolution F
      (fun t ↦ diffeoAction (reconstructionDiffeomorph μ hμ t) (v t)) u₀ S :=
  isEvolutionSolution_of_isFreezingSolution_on (by simp : (∞ : ℕ∞ω) ≠ 0) hF hS
    (isFreezingSolution_reconstructionDiffeomorph hμ hred) hv_mem hv_smooth
    (((contMDiff_reconstructionDiffeomorph μ hμ).of_le (by simp)).contMDiffOn)

/-- **A-posteriori evolution reconstruction**: on a compact boundaryless smooth manifold `M`, if
`(v, μ)` solves the reduced Freezing PDE on an open time set `S`, `F` is
$\mathrm{Diff}^\infty(M)$-equivariant, `v` is jointly $C^1$ on `S ×ˢ Set.univ`, and `μ` is jointly
smooth, then `t ↦ diffeoAction (reconstructionDiffeomorph μ hμ t) (v t)` solves the original
evolution equation on `S`. -/
theorem isEvolutionSolution_of_isReducedFreezingSolution
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (M → V) → (M → V)} (hF : IsDiffeoEquivariant I M ∞ V F)
    {v : ℝ → M → V} {μ : ℝ → (x : M) → TangentSpace I x}
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, μ p.1 p.2⟩ : TangentBundle I M)))
    {u₀ : M → V} {S : Set ℝ} (hS : IsOpen S)
    (hred : IsReducedFreezingSolution I F v μ u₀ S)
    (hv_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) 1
      (fun p : ℝ × M ↦ v p.1 p.2) (S ×ˢ Set.univ)) :
    IsEvolutionSolution F
      (fun t ↦ diffeoAction (reconstructionDiffeomorph μ hμ t) (v t)) u₀ S := by
  rw [isDiffeoEquivariant_iff] at hF
  have hFon : IsDiffeoEquivariantOn I M ∞ V Set.univ F := by
    rw [isDiffeoEquivariantOn_iff]
    exact fun g u _ ↦ hF g u
  exact isEvolutionSolution_of_isReducedFreezingSolution_on hFon hμ hS hred
    (fun _ _ ↦ mem_univ _) hv_smooth

end Reconstruction

/-! ### Compact support, group generators, and flow realization -/

section GeneratorFormulation

section CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a compact manifold `M`, every smooth vector field `μ ∈ C^∞(M, TM)` has compact support
(`C_c^∞(M ← TM) = C^∞(M, TM)`). -/
theorem hasCompactSupport_of_compactSpace [CompactSpace M]
    (μ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    μ ∈ ContMDiffSection.compactlySupported I E ∞ (TangentSpace I : M → Type _) := by
  rw [ContMDiffSection.compactlySupported_eq_top]
  exact Submodule.mem_top

end CompactSupport

section Generators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Generator of left multiplication**: differentiating `s ↦ γ (η s x)` at `s = 0` along a path
`η` with `η 0 = 1` and velocity `μ` gives `∂_x γ(x) (μ x)`. -/
theorem hasMFDerivAt_leftMul_at_one {n m : ℕ∞ω} (hn : n ≠ 0) (γ : M ≃ₘ^n⟮I, I⟯ M)
    {η : ℝ → M ≃ₘ^m⟮I, I⟯ M} (hη0 : η 0 = 1)
    {μ : (x : M) → TangentSpace I x} {x : M}
    (hη : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ η s x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (μ x))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ γ (η s x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I γ x (μ x))) := by
  have hγ_diff : MDifferentiableAt I I γ (η 0 x) := γ.mdifferentiable hn (η 0 x)
  have hcomp := hγ_diff.hasMFDerivAt.comp 0 hη
  have heq : (fun s ↦ γ (η s x)) = ⇑γ ∘ fun s ↦ η s x := rfl
  rw [hη0, Diffeomorph.one_apply] at hcomp
  refine (heq ▸ hcomp).congr_mfderiv (ContinuousLinearMap.ext fun r ↦ ?_)
  change mfderiv I I γ x ((NormedSpace.fromTangentSpace 0 r : ℝ) • μ x) =
    (NormedSpace.fromTangentSpace 0 r : ℝ) • mfderiv I I γ x (μ x)
  exact map_smul _ _ _

/-- **Generator of the group action**: differentiating `s ↦ diffeoAction (η s) u x` at `s = 0`
along a jointly $C^1$ path `η` with `η 0 = 1` and velocity `μ` gives `-(∂_x u(x) (μ x))`. -/
theorem hasDerivAt_diffeoAction_at_one [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] {n : ℕ∞ω} (hn : n ≠ 0)
    {S : Set ℝ} (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    {η : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hη_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I 1
      (fun p : ℝ × M ↦ η p.1 p.2) (S ×ˢ Set.univ))
    (hη0 : η 0 = 1)
    {μ : (x : M) → TangentSpace I x}
    (hη_vel : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ η s x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (μ x)))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : M → V} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ, V) u x) :
    HasDerivAt (fun s ↦ diffeoAction (η s) u x) (-(mvfderiv I u x (μ x))) 0 := by
  have hsymm0 : (η 0).symm x = x := by
    rw [hη0, ← Diffeomorph.inv_def, inv_one, Diffeomorph.one_apply]
  have hvel : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ η s ((η 0).symm x)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I (η 0) ((η 0).symm x) (μ x))) := by
    rw [hsymm0, hη0, Diffeomorph.coe_one, mfderiv_id, ContinuousLinearMap.id_apply]
    exact hη_vel x
  have hsymm := hasMFDerivAt_diffeomorph_symm_time_at hn hS hη_smooth h0 x hvel
  have hu' : MDifferentiableAt I 𝓘(ℝ, V) u ((η 0).symm x) := by rwa [hsymm0]
  have hcurve := TauCeti.Manifold.hasDerivAt_comp_curve hu' hsymm
  have hcurve' : HasDerivAt (fun s ↦ diffeoAction (η s) u x)
      (mvfderiv I u ((η 0).symm x) (-μ x)) 0 :=
    hcurve.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      simp only [Function.comp_apply, diffeoAction_apply])
  rw [hsymm0, map_neg] at hcurve'
  exact hcurve'

end Generators

section FlowRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [IsManifold I ∞ M]

/-- **Flow realization of smooth vector fields**: on a compact boundaryless smooth manifold `M`,
every smooth vector field `μ` is realized at `t = 0` by the smooth path
`s ↦ globalFlowDiffeomorph ... s` in $\mathrm{Diff}^\infty(M)$. -/
theorem globalFlowDiffeomorph_realizes
    {μ : (x : M) → TangentSpace I x}
    (hμ : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, μ y⟩ : TangentBundle I M))) :
    let hcomplete := isCompleteVectorField_of_compactSpace (hμ.of_le (by simp))
    let η : ℝ → M ≃ₘ^∞⟮I, I⟯ M := globalFlowDiffeomorph hcomplete le_top hμ
    η 0 = 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ η p.1 p.2) ∧
      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ η s x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (μ x)) := by
  dsimp only
  have hcomplete := isCompleteVectorField_of_compactSpace (hμ.of_le (by simp))
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · ext x
    simp only [globalFlowDiffeomorph_apply, Flow.map_zero_apply, Diffeomorph.one_apply]
  · simpa only [globalFlowDiffeomorph_apply] using
      contMDiff_globalFlow_uncurry hcomplete le_top hμ
  · have hcurve := isMIntegralCurve_globalFlow (hμ.of_le (by simp)) hcomplete x 0
    have h_eq : (fun s ↦ (globalFlowDiffeomorph hcomplete le_top hμ s) x) =
        fun s ↦ (globalFlow μ (hμ.of_le (by simp)) hcomplete).toFun s x :=
      funext fun s ↦ globalFlowDiffeomorph_apply hcomplete le_top hμ s x
    have h0 : (globalFlow μ (hμ.of_le (by simp)) hcomplete).toFun 0 x = x :=
      Flow.map_zero_apply _ x
    dsimp only at hcurve
    rw [h_eq]
    rwa [h0] at hcurve

/-- **Generator form of the Freezing system**: given a Freezing solution `(v, g, μ)` on `S` where
`v t` is differentiable and `μ t` is smooth, choosing `η := globalFlowDiffeomorph ...` realizing
`μ t` rewrites the Freezing equations in terms of the generators of left multiplication and group
action: $\partial_t v(t) = F(v(t)) - \partial_g a(1, v(t)) \mu(t)$ and
$\partial_t g(t) = d_g L_{g(t)}(1) \mu(t)$. -/
theorem isFreezingSolution_generator_form {n : ℕ∞ω} (hn : n ≠ 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : (M → V) → (M → V)}
    {v : ℝ → M → V} {g : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ}
    (hsol : IsFreezingSolution I F v g μ u₀ S)
    {t : ℝ} (ht : t ∈ S) (x : M)
    (hvt : MDifferentiableAt I 𝓘(ℝ, V) (v t) x)
    (hμt : ContMDiff I I.tangent ∞ (fun y ↦ (⟨y, μ t y⟩ : TangentBundle I M))) :
    let hcomplete := isCompleteVectorField_of_compactSpace (hμt.of_le (by simp))
    let η : ℝ → M ≃ₘ^∞⟮I, I⟯ M := globalFlowDiffeomorph hcomplete le_top hμt
    HasDerivAt (fun s ↦ v s x)
      (F (v t) x - deriv (fun s ↦ diffeoAction (η s) (v t) x) 0) t ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ g s x) t
      (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ (g t) (η s x)) 0) := by
  dsimp only
  have hcomplete := isCompleteVectorField_of_compactSpace (hμt.of_le (by simp))
  let η : ℝ → M ≃ₘ^∞⟮I, I⟯ M := globalFlowDiffeomorph hcomplete le_top hμt
  obtain ⟨hη0, hη_smooth, hη_vel⟩ := globalFlowDiffeomorph_realizes hμt
  have h_act := hasDerivAt_diffeoAction_at_one (by simp : (∞ : ℕ∞ω) ≠ 0) isOpen_univ (mem_univ 0)
    (hη_smooth.contMDiffOn.of_le (by simp)) hη0 hη_vel hvt
  have h_left := hasMFDerivAt_leftMul_at_one hn (g t) hη0 (hη_vel x)
  rw [isFreezingSolution_iff] at hsol
  obtain ⟨hv_eq, hg_eq, _, _⟩ := hsol.2.2 t ht x
  refine ⟨?_, ?_⟩
  · rw [h_act.deriv, sub_neg_eq_add]
    exact hv_eq
  · rw [h_left.mfderiv]
    exact hg_eq

end FlowRealization

end GeneratorFormulation

end Papers.arxiv_2607_06536
