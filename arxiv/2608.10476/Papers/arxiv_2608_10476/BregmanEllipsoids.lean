module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2608_10476.BregmanSpheres
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.ExoticExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Rescaled Bregman Spheres, Hessian Ellipsoids, and Taylor Quadratic Forms

Formalization of the recentred and rescaled Bregman spheres, limiting Hessian ellipsoids, ellipsoid
unit normals, uniform compact Hessian coercivity (`main.tex:3524`), and integral Taylor quadratic
form (`prop:smoothvariationbregmanspheres-esoteric`, Part (3), `main.tex:3145–3163`, `3352–3379`) of
`arXiv:2608.10476v1` under standard Lean axioms. The tubular normal-graph diffeomorphism and locally
uniform $C^\infty$ convergence as $t \to 0^+$ are proved in
`Papers.arxiv_2608_10476.BregmanAsymptotics`.

## Main declarations

- **Rescaled Bregman spheres**: `rescaledBregmanSphere`, `rescaledBregmanSphere_def`,
  `mem_rescaledBregmanSphere_iff`, `rescaledBregmanSphere_eq_smul_sub`,
  `isEmbeddedSubmanifold_rescaledBregmanSphere`.
- **Hessian ellipsoids and uniform compact coercivity**: `bregmanEllipsoid`, `bregmanEllipsoid_def`,
  `mem_bregmanEllipsoid_iff`, `hessianQuad_contDiff`, `uniform_hessian_lower_bound`,
  `isCompact_bregmanEllipsoid`, `bregmanEllipsoid_nonempty`, `hasFDerivAt_hessianQuad`,
  `isEmbeddedSubmanifold_bregmanEllipsoid`, `isEmbeddedSubmanifold_bregmanEllipsoidBundle`.
- **Outward ellipsoid unit normal**: `bregmanEllipsoidNormal`, `bregmanEllipsoidNormal_def`,
  `bregmanEllipsoidNormal_apply`, `norm_bregmanEllipsoidNormal`,
  `bregmanEllipsoidNormal_contDiffOn`, `norm_bregmanEllipsoidNormal_le_one`.
- **Integral Taylor quadratic form**: `bregmanTaylorQuad`, `bregmanTaylorQuad_def`,
  `bregmanTaylorQuad_apply`, `bregmanTaylorQuad_contDiff`, `bregmanTaylorQuad_contDiffOn`,
  `bregmanTaylorQuad_zero`, `mul_bregmanTaylorQuad_eq_bregmanFn`, `bregmanTaylorQuad_eq_div`,
  `mem_rescaledBregmanSphere_iff_bregmanTaylorQuad`.

## Source correspondence

- `main.tex:3145–3163`, `3352–3379` (`prop:smoothvariationbregmanspheres-esoteric` Part (3)):
  `rescaledBregmanSphere`, `bregmanEllipsoid`, `isEmbeddedSubmanifold_bregmanEllipsoid`,
  `isEmbeddedSubmanifold_bregmanEllipsoidBundle`, `bregmanEllipsoidNormal`, `bregmanTaylorQuad`,
  `bregmanTaylorQuad_zero`, `bregmanTaylorQuad_eq_div`,
  `mem_rescaledBregmanSphere_iff_bregmanTaylorQuad`.
- `main.tex:3524` (uniform positive lower bound for `D²F` on compact sets):
  `uniform_hessian_lower_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set Filter
open scoped ContDiff Manifold NNReal Pointwise RealInnerProductSpace Topology

section EllipsoidsAndTaylor

private lemma mfderiv_normed_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {cod : ℕ} (g : E → (Fin cod → ℝ)) (y : E) (w : TangentSpace 𝓘(ℝ, E) y) :
    NormedSpace.fromTangentSpace (g y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) g y w) =
      fderiv ℝ g y (NormedSpace.fromTangentSpace y w) := by
  rw [mfderiv_eq_fderiv]; rfl

private lemma isEmbeddedSubmanifold_zeroLocus {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
    (hk : k + 1 = Module.finrank ℝ E) {r : ℕ∞ω} (hr : 1 ≤ r) {W : Set E} (hW : IsOpen W)
    {J : E → ℝ} (hJ : ContDiffOn ℝ r J W)
    (hreg : ∀ y ∈ {z ∈ W | J z = 0}, fderiv ℝ J y ≠ 0) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r k {z ∈ W | J z = 0} := by
  let M : Set E := {z ∈ W | J z = 0}
  let cod := Module.finrank ℝ E - k
  have hcod : cod = 1 := by omega
  let i₀ : Fin cod := ⟨0, by omega⟩
  let g : E → (Fin cod → ℝ) := fun z _ => J z
  have hg_cd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) r g W :=
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_pi.mpr fun _ => hJ)
  have hMW : M ∩ W = {z ∈ W | g z = 0} := by
    ext z; simp only [M, g, mem_inter_iff, mem_ofPred_eq, funext_iff, Pi.zero_apply]
    exact ⟨fun ⟨h, _⟩ => ⟨h.1, fun _ => h.2⟩, fun ⟨hzW, hgz⟩ => ⟨⟨hzW, hgz i₀⟩, hzW⟩⟩
  have hfd_eq : ∀ y ∈ W, fderiv ℝ g y = ContinuousLinearMap.pi fun _ : Fin cod => fderiv ℝ J y :=
    fun y hy => (hasFDerivAt_pi.mpr fun _ =>
      (((hJ.of_le hr).differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds hy)).hasFDerivAt
        ).fderiv
  have hsurj : ∀ y ∈ M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin cod → ℝ) g y) := by
    intro y hy w
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ J y v ≠ 0 := by
      by_contra h0; push Not at h0; exact hreg y hy (ContinuousLinearMap.ext h0)
    refine ⟨(NormedSpace.fromTangentSpace y).symm
        ((NormedSpace.fromTangentSpace (g y) w i₀ / fderiv ℝ J y v) • v),
      (NormedSpace.fromTangentSpace (g y)).injective ?_⟩
    rw [mfderiv_normed_apply, ContinuousLinearEquiv.apply_symm_apply, hfd_eq y hy.1]
    ext i; simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv, Fin.ext (by omega : (i : ℕ) = ↑i₀)]
  exact Manifold.isEmbeddedSubmanifold_of_local_submersion hr (by omega) fun y hy =>
    ⟨W, g, hW, hy.1, hg_cd, hMW, hsurj y hy⟩

private lemma contDiff_one_gradient {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (gradient F) := by
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_univ (by norm_num))
  have heq : gradient F = (InnerProductSpace.toDual ℝ (Euc d)).symm ∘ fderiv ℝ F := by
    ext x; rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hfderiv

private lemma inner_fderiv_gradient_eq_hessian {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (z v w : Euc d) :
    ⟪fderiv ℝ (gradient F) z v, w⟫ = fderiv ℝ (fderiv ℝ F) z v w := by
  let D := (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearMap
  have hgd : DifferentiableAt ℝ (gradient F) z :=
    ((contDiff_one_gradient hF).differentiable one_ne_zero) z
  have hcomp : HasFDerivAt (fderiv ℝ F) (D.comp (fderiv ℝ (gradient F) z)) z := by
    rw [← toDual_comp_gradient]
    exact D.hasFDerivAt.comp z hgd.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [D, InnerProductSpace.toDual_apply_apply]

/-- Recentred and rescaled Bregman sphere
`{z : Euc d | α + √(2 * t) • z ∈ bregmanSphere F α t}` (`main.tex:3147–3151`). -/
def rescaledBregmanSphere {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) : Set (Euc d) :=
  {z : Euc d | α + Real.sqrt (2 * t) • z ∈ bregmanSphere F α t}

/-- Definitional unfolding of `rescaledBregmanSphere`. -/
theorem rescaledBregmanSphere_def {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (t : ℝ) :
    rescaledBregmanSphere F α t =
      {z : Euc d | α + Real.sqrt (2 * t) • z ∈ bregmanSphere F α t} := by
  rfl

/-- Membership characterization for `rescaledBregmanSphere`. -/
@[simp, grind =]
theorem mem_rescaledBregmanSphere_iff {d : ℕ} {F : Euc d → ℝ} {α : Euc d} {t : ℝ} {z : Euc d} :
    z ∈ rescaledBregmanSphere F α t ↔ bregmanFn F α (α + Real.sqrt (2 * t) • z) = t := by
  rw [rescaledBregmanSphere_def, Set.mem_ofPred_eq, mem_bregmanSphere_iff]

/-- For `0 < t`, `rescaledBregmanSphere F α t` equals `(√(2 * t))⁻¹ • (bregmanSphere F α t - α)`
(`main.tex:3147–3151`). -/
theorem rescaledBregmanSphere_eq_smul_sub {d : ℕ} (F : Euc d → ℝ) (α : Euc d) {t : ℝ}
    (ht : 0 < t) :
    rescaledBregmanSphere F α t =
      (Real.sqrt (2 * t))⁻¹ • ((fun x => x - α) '' bregmanSphere F α t) := by
  have hr : Real.sqrt (2 * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  ext z
  simp only [mem_rescaledBregmanSphere_iff, Set.mem_smul_set, Set.mem_image, mem_bregmanSphere_iff]
  constructor
  · intro hz
    refine ⟨Real.sqrt (2 * t) • z, ⟨α + Real.sqrt (2 * t) • z, hz, add_sub_cancel_left _ _⟩, ?_⟩
    rw [inv_smul_smul₀ hr]
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    rwa [smul_inv_smul₀ hr, add_sub_cancel]

/-- For `1 ≤ d` and `0 < t`, `rescaledBregmanSphere F α t` is a `(d - 1)`-dimensional $C^\infty$
embedded hypersurface in `Euc d`. -/
theorem isEmbeddedSubmanifold_rescaledBregmanSphere {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (α : Euc d) {t : ℝ} (ht : 0 < t) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) (∞ : ℕ∞ω) (d - 1)
      (rescaledBregmanSphere F α t) := by
  let r := Real.sqrt (2 * t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let J : Euc d → ℝ := fun z => bregmanFn F α (α + r • z) - t
  have hM : rescaledBregmanSphere F α t = {z ∈ (Set.univ : Set (Euc d)) | J z = 0} := by
    ext z; simp [J, r, sub_eq_zero]
  rw [hM]
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hF_diff : Differentiable ℝ F := hF2.differentiable (by norm_num)
  have hJ_eq : J = fun z => F (α + r • z) - F α - ⟪gradient F α, α + r • z - α⟫ - t :=
    funext fun z => by dsimp only [J]; rw [bregmanFn_def]
  have hJ_cd : ContDiff ℝ (∞ : ℕ∞ω) J := by
    rw [hJ_eq]
    have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun z : Euc d => α + r • z) :=
      contDiff_const.add (contDiff_id.const_smul r)
    exact (((hF.comp hlin).sub contDiff_const).sub
      (ContDiff.inner ℝ contDiff_const (hlin.sub contDiff_const))).sub contDiff_const
  refine isEmbeddedSubmanifold_zeroLocus (by rw [finrank_euclideanSpace_fin]; omega)
    (by simp) isOpen_univ hJ_cd.contDiffOn fun z ⟨_, hz0⟩ hzero => ?_
  have hmem : α + r • z ∈ bregmanSphere F α t := mem_bregmanSphere_iff.mpr (sub_eq_zero.mp hz0)
  have hunit := norm_bregmanUnitNormal hF2 hF_pd ht hmem
  have hgnz : gradient F (α + r • z) - gradient F α ≠ 0 := fun h => by
    simp [bregmanUnitNormal_apply, h] at hunit
  have hl : HasFDerivAt (fun y : Euc d => α + r • y) (r • ContinuousLinearMap.id ℝ (Euc d)) z := by
    refine (((hasFDerivAt_id z).const_smul r).const_add α).congr_fderiv ?_
    ext w; simp
  have hb1 : HasFDerivAt (fun x : Euc d => F x - F α) (fderiv ℝ F (α + r • z)) (α + r • z) :=
    (hF_diff _).hasFDerivAt.sub_const _
  have hb2 : HasFDerivAt (fun x : Euc d => ⟪gradient F α, x - α⟫)
      (innerSL ℝ (gradient F α)) (α + r • z) := by
    refine ((innerSL ℝ (gradient F α)).hasFDerivAt.comp (α + r • z)
      ((hasFDerivAt_id (α + r • z)).sub_const α)).congr_fderiv ?_
    ext w; simp
  have hJ_at : HasFDerivAt J
      (((fderiv ℝ F (α + r • z) - innerSL ℝ (gradient F α)).comp
        (r • ContinuousLinearMap.id ℝ (Euc d)))) z :=
    (((hb1.sub hb2).comp z hl).sub_const t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by
        dsimp only [J]; rw [bregmanFn_def]; rfl)
  let v := gradient F (α + r • z) - gradient F α
  have hv0 : fderiv ℝ J z v = 0 := by rw [hzero]; simp
  rw [hJ_at.fderiv] at hv0
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, map_smul, smul_eq_mul, ← inner_gradient_left] at hv0
  have hsq : r * ‖v‖ ^ 2 = 0 := by
    have : r * ⟪gradient F (α + r • z), v⟫ - r * ⟪gradient F α, v⟫ = r * ⟪v, v⟫ := by
      rw [← mul_sub, ← inner_sub_left]
    rw [real_inner_self_eq_norm_sq] at this
    linarith
  exact hgnz (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hr_pos.ne')))

/-- Limiting **Hessian ellipsoid** `{z : Euc d | ⟪D²F(α) z, z⟫ = 1}` (`main.tex:3153–3158`). -/
noncomputable def bregmanEllipsoid {d : ℕ} (F : Euc d → ℝ) (α : Euc d) : Set (Euc d) :=
  {z : Euc d | fderiv ℝ (fderiv ℝ F) α z z = 1}

/-- Definitional unfolding of `bregmanEllipsoid`. -/
theorem bregmanEllipsoid_def {d : ℕ} (F : Euc d → ℝ) (α : Euc d) :
    bregmanEllipsoid F α = {z : Euc d | fderiv ℝ (fderiv ℝ F) α z z = 1} := by
  rfl

/-- Membership characterization for `bregmanEllipsoid`. -/
@[simp, grind =]
theorem mem_bregmanEllipsoid_iff {d : ℕ} {F : Euc d → ℝ} {α z : Euc d} :
    z ∈ bregmanEllipsoid F α ↔ fderiv ℝ (fderiv ℝ F) α z z = 1 := by
  rfl

/-- Joint $C^\infty$ smoothness of the Hessian quadratic form `(α, z) ↦ fderiv ℝ (fderiv ℝ F) α z z`
for any $C^\infty$ potential `F`. -/
theorem hessianQuad_contDiff {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ (∞ : ℕ∞ω) F) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun p : Euc d × Euc d => fderiv ℝ (fderiv ℝ F) p.1 p.2 p.2) := by
  have hF1 : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) isOpen_univ (by simp))
  have hF2 : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ (fderiv ℝ F)) :=
    contDiffOn_univ.mp (hF1.contDiffOn.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) isOpen_univ (by simp))
  have h1 : ContDiff ℝ (∞ : ℕ∞ω)
      (fun p : Euc d × Euc d => (fderiv ℝ (fderiv ℝ F) p.1) p.2) :=
    (hF2.comp contDiff_fst).clm_apply contDiff_snd
  exact h1.clm_apply contDiff_snd

/-- Uniform positive lower bound for `D²F(α)` over any compact set `K ⊆ Euc d` (`main.tex:3524`):
for `1 ≤ d` and any $C^2$ potential `F` with everywhere positive-definite Hessian, there exists
`c₀ > 0` such that `c₀ * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) α z z` for all `α ∈ K` and `z : Euc d`. -/
theorem uniform_hessian_lower_bound {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {K : Set (Euc d)} (hK : IsCompact K) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ α ∈ K, ∀ z : Euc d, c₀ * ‖z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) α z z := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
  let S := Metric.sphere (0 : Euc d) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hS_ne : S.Nonempty := ⟨e₀, by simp [S, e₀]⟩
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_univ (by norm_num))
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    continuousOn_univ.mp
      (hf1.contDiffOn.fderiv_of_isOpen (m := 0) isOpen_univ (by norm_num)).continuousOn
  have hq_cont : Continuous (fun p : Euc d × Euc d => fderiv ℝ (fderiv ℝ F) p.1 p.2 p.2) :=
    ((hf2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod hS_comp).exists_isMinOn (hKne.prod hS_ne) hq_cont.continuousOn
  have hp₀_nz : p₀.2 ≠ 0 := fun h => by
    have := hp₀.2; simp [S, h] at this
  have hc₀ : 0 < fderiv ℝ (fderiv ℝ F) p₀.1 p₀.2 p₀.2 := hF_pd p₀.1 p₀.2 hp₀_nz
  refine ⟨fderiv ℝ (fderiv ℝ F) p₀.1 p₀.2 p₀.2, hc₀, fun α hα z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · let u := ‖z‖⁻¹ • z
    have hu : u ∈ S := by
      simp [S, u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hle : fderiv ℝ (fderiv ℝ F) p₀.1 p₀.2 p₀.2 ≤ fderiv ℝ (fderiv ℝ F) α u u :=
      isMinOn_iff.mp hmin (α, u) ⟨hα, hu⟩
    have hz_eq : z = ‖z‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz)]
    have hquad : fderiv ℝ (fderiv ℝ F) α (‖z‖ • u) (‖z‖ • u) =
        fderiv ℝ (fderiv ℝ F) α u u * ‖z‖ ^ 2 := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    calc fderiv ℝ (fderiv ℝ F) p₀.1 p₀.2 p₀.2 * ‖z‖ ^ 2
        ≤ fderiv ℝ (fderiv ℝ F) α u u * ‖z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = fderiv ℝ (fderiv ℝ F) α z z := by
          rw [← hquad, ← hz_eq]

/-- Compactness of the Hessian ellipsoid `bregmanEllipsoid F α` when `F` is $C^2$ with
positive-definite Hessian. -/
theorem isCompact_bregmanEllipsoid {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) (α : Euc d) :
    IsCompact (bregmanEllipsoid F α) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Set.Subsingleton.isCompact fun x _ y _ => Subsingleton.elim x y
  obtain ⟨c₀, hc₀, hlo⟩ := uniform_hessian_lower_bound hd hF hF_pd (isCompact_singleton (x := α))
  have hcont : Continuous (fun z : Euc d => fderiv ℝ (fderiv ℝ F) α z z) :=
    (continuous_const.clm_apply continuous_id).clm_apply continuous_id
  have hcl : IsClosed (bregmanEllipsoid F α) := isClosed_eq hcont continuous_const
  refine (isCompact_closedBall (0 : Euc d) (Real.sqrt (1 / c₀))).of_isClosed_subset hcl
    fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : c₀ * ‖z‖ ^ 2 ≤ 1 := by
    linarith [hlo α (mem_singleton α) z, mem_bregmanEllipsoid_iff.mp hz]
  have h2 : ‖z‖ ^ 2 ≤ 1 / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
  exact Real.le_sqrt_of_sq_le h2

/-- Nonemptiness of `bregmanEllipsoid F α` for `1 ≤ d` when `F` has positive-definite Hessian at
`α`. -/
theorem bregmanEllipsoid_nonempty {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ} {α : Euc d}
    (hF_pd : ∀ v : Euc d, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) α v v) :
    (bregmanEllipsoid F α).Nonempty := by
  let e₀ : Euc d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he₀ : e₀ ≠ 0 := fun h => by
    have := congrArg (fun x : Euc d => x ⟨0, hd⟩) h
    simp [e₀] at this
  have hpos : 0 < fderiv ℝ (fderiv ℝ F) α e₀ e₀ := hF_pd e₀ he₀
  let s := (Real.sqrt (fderiv ℝ (fderiv ℝ F) α e₀ e₀))⁻¹
  refine ⟨s • e₀, ?_⟩
  rw [mem_bregmanEllipsoid_iff]
  simp only [map_smul, smul_apply, smul_eq_mul, s]
  calc (Real.sqrt (fderiv ℝ (fderiv ℝ F) α e₀ e₀))⁻¹ *
        ((Real.sqrt (fderiv ℝ (fderiv ℝ F) α e₀ e₀))⁻¹ * fderiv ℝ (fderiv ℝ F) α e₀ e₀)
      = ((Real.sqrt (fderiv ℝ (fderiv ℝ F) α e₀ e₀)) ^ 2)⁻¹ *
          fderiv ℝ (fderiv ℝ F) α e₀ e₀ := by ring
    _ = 1 := by rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Fréchet derivative of the Hessian quadratic form `y ↦ fderiv ℝ (fderiv ℝ F) α y y` at `z` for a
$C^2$ potential `F`. -/
theorem hasFDerivAt_hessianQuad {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (α z : Euc d) :
    HasFDerivAt (fun y : Euc d => fderiv ℝ (fderiv ℝ F) α y y)
      ((2 : ℝ) • innerSL ℝ (fderiv ℝ (gradient F) α z)) z := by
  let H : Euc d →L[ℝ] Euc d := fderiv ℝ (gradient F) α
  have hsymm : ∀ u w : Euc d, ⟪H u, w⟫ = ⟪H w, u⟫ := fun u w => by
    have h1 : ⟪H u, w⟫ = fderiv ℝ (fderiv ℝ F) α u w := inner_fderiv_gradient_eq_hessian hF α u w
    have h2 : ⟪H w, u⟫ = fderiv ℝ (fderiv ℝ F) α w u := inner_fderiv_gradient_eq_hessian hF α w u
    have h3 : fderiv ℝ (fderiv ℝ F) α u w = fderiv ℝ (fderiv ℝ F) α w u :=
      (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w
    exact h1.trans (h3.trans h2.symm)
  have heq : (fun y : Euc d => fderiv ℝ (fderiv ℝ F) α y y) = fun y => ⟪H y, y⟫ :=
    funext fun y => (inner_fderiv_gradient_eq_hessian hF α y y).symm
  rw [heq]
  have hd := H.hasFDerivAt (x := z).inner ℝ (hasFDerivAt_id z)
  refine hd.congr_fderiv ?_
  ext v
  simp only [fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, id_eq]
  have hhv : ⟪H v, z⟫ = ⟪H z, v⟫ := hsymm v z
  change ⟪H z, v⟫ + ⟪H v, z⟫ = 2 * ⟪H z, v⟫
  linarith

/-- For `1 ≤ d`, `bregmanEllipsoid F α` is a `(d - 1)`-dimensional $C^\infty$ embedded submanifold
of `Euc d` (`main.tex:3153–3161`). -/
theorem isEmbeddedSubmanifold_bregmanEllipsoid {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) (α : Euc d) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) (∞ : ℕ∞ω) (d - 1) (bregmanEllipsoid F α) := by
  let J : Euc d → ℝ := fun z => fderiv ℝ (fderiv ℝ F) α z z - 1
  have hM : bregmanEllipsoid F α = {z ∈ (Set.univ : Set (Euc d)) | J z = 0} := by
    ext z; simp [J, sub_eq_zero]
  rw [hM]
  have hJ_cd : ContDiff ℝ (∞ : ℕ∞ω) J :=
    ((hessianQuad_contDiff hF).comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  refine isEmbeddedSubmanifold_zeroLocus (by rw [finrank_euclideanSpace_fin]; omega)
    (by simp) isOpen_univ hJ_cd.contDiffOn fun z ⟨_, hz0⟩ hzero => ?_
  have hz_ell : fderiv ℝ (fderiv ℝ F) α z z = 1 := sub_eq_zero.mp hz0
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hJd : HasFDerivAt J ((2 : ℝ) • innerSL ℝ (fderiv ℝ (gradient F) α z)) z :=
    (hasFDerivAt_hessianQuad hF2 α z).sub_const 1
  have hv0 : fderiv ℝ J z z = 0 := by rw [hzero]; simp
  rw [hJd.fderiv] at hv0
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at hv0
  rw [inner_fderiv_gradient_eq_hessian hF2 α z z, hz_ell] at hv0
  norm_num at hv0

/-- Smooth dependence of the limiting Hessian ellipsoid on `s` (`main.tex:3161–3162`): the
total space `{(s, z) ∈ I × Euc d | z ∈ bregmanEllipsoid F (α s)}` is a `d`-dimensional $C^\infty$
embedded submanifold of `ℝ × Euc d`. -/
theorem isEmbeddedSubmanifold_bregmanEllipsoidBundle {d : ℕ} (_hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F) {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Euc d}
    (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, ℝ × Euc d) (∞ : ℕ∞ω) d
      {p : ℝ × Euc d | p.1 ∈ I ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} := by
  let W : Set (ℝ × Euc d) := I ×ˢ (Set.univ : Set (Euc d))
  let J : ℝ × Euc d → ℝ := fun p => fderiv ℝ (fderiv ℝ F) (α p.1) p.2 p.2 - 1
  have hM : {p : ℝ × Euc d | p.1 ∈ I ∧ p.2 ∈ bregmanEllipsoid F (α p.1)} =
      {p ∈ W | J p = 0} := by
    ext ⟨s, z⟩; simp [W, J, sub_eq_zero]
  rw [hM]
  have hα1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × Euc d => α p.1) W :=
    hα.comp (contDiff_fst.contDiffOn (s := W)) fun p hp => hp.1
  have hJ_cd : ContDiffOn ℝ (∞ : ℕ∞ω) J W :=
    ((hessianQuad_contDiff hF).comp_contDiffOn (hα1.prodMk contDiff_snd.contDiffOn)).sub
      contDiffOn_const
  have hdim : d + 1 = Module.finrank ℝ (ℝ × Euc d) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; omega
  refine isEmbeddedSubmanifold_zeroLocus hdim (by simp) (hI.prod isOpen_univ) hJ_cd
    fun ⟨s, z⟩ ⟨⟨hs, _⟩, hz0⟩ hzero => ?_
  have hz_ell : fderiv ℝ (fderiv ℝ F) (α s) z z = 1 := sub_eq_zero.mp hz0
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hJ_diff : DifferentiableAt ℝ J (s, z) :=
    ((hJ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableOn one_ne_zero).differentiableAt
      ((hI.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩)
  have hinr : HasFDerivAt (fun y : Euc d => (s, y))
      (ContinuousLinearMap.inr ℝ ℝ (Euc d)) z :=
    (hasFDerivAt_const (s : ℝ) z).prodMk (hasFDerivAt_id z)
  have hslice1 : HasFDerivAt (fun y : Euc d => J (s, y))
      ((fderiv ℝ J (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc d))) z :=
    hJ_diff.hasFDerivAt.comp z hinr
  have hslice2 : HasFDerivAt (fun y : Euc d => J (s, y))
      ((2 : ℝ) • innerSL ℝ (fderiv ℝ (gradient F) (α s) z)) z :=
    (hasFDerivAt_hessianQuad hF2 (α s) z).sub_const 1
  have heq := DFunLike.congr_fun (hslice1.unique hslice2) z
  rw [hzero] at heq
  simp only [ContinuousLinearMap.zero_comp, zero_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul] at heq
  rw [inner_fderiv_gradient_eq_hessian hF2 (α s) z z, hz_ell] at heq
  norm_num at heq

/-- Outward unit normal `D²F(α) z / ‖D²F(α) z‖` to the Hessian ellipsoid `bregmanEllipsoid F α`
(`main.tex:3378–3388`). -/
noncomputable def bregmanEllipsoidNormal {d : ℕ} (F : Euc d → ℝ) (α z : Euc d) : Euc d :=
  ‖fderiv ℝ (gradient F) α z‖⁻¹ • fderiv ℝ (gradient F) α z

/-- Definitional unfolding of `bregmanEllipsoidNormal`. -/
theorem bregmanEllipsoidNormal_def {d : ℕ} (F : Euc d → ℝ) (α z : Euc d) :
    bregmanEllipsoidNormal F α z =
      ‖fderiv ℝ (gradient F) α z‖⁻¹ • fderiv ℝ (gradient F) α z := by
  rfl

/-- Pointwise evaluation formula for `bregmanEllipsoidNormal`. -/
@[simp, grind =]
theorem bregmanEllipsoidNormal_apply {d : ℕ} (F : Euc d → ℝ) (α z : Euc d) :
    bregmanEllipsoidNormal F α z =
      ‖fderiv ℝ (gradient F) α z‖⁻¹ • fderiv ℝ (gradient F) α z := by
  rfl

/-- Unit norm of `bregmanEllipsoidNormal F α z` for every `z ≠ 0` when `F` is $C^2$ with
positive-definite Hessian. -/
theorem norm_bregmanEllipsoidNormal {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    (α : Euc d) {z : Euc d} (hz : z ≠ 0) :
    0 < ‖fderiv ℝ (gradient F) α z‖ ∧ ‖bregmanEllipsoidNormal F α z‖ = 1 := by
  have hpos := hF_pd α z hz
  rw [← inner_fderiv_gradient_eq_hessian hF α z z] at hpos
  have hnz : fderiv ℝ (gradient F) α z ≠ 0 := fun h => by
    rw [h, inner_zero_left] at hpos; exact lt_irrefl 0 hpos
  have hn_pos : 0 < ‖fderiv ℝ (gradient F) α z‖ := norm_pos_iff.mpr hnz
  refine ⟨hn_pos, ?_⟩
  rw [bregmanEllipsoidNormal_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']

/-- Joint $C^\infty$ smoothness of `(α, z) ↦ bregmanEllipsoidNormal F α z` on `{p | p.2 ≠ 0}`
when `F` is $C^\infty$ with everywhere positive-definite Hessian. -/
theorem bregmanEllipsoidNormal_contDiffOn {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v) :
    ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : Euc d × Euc d => bregmanEllipsoidNormal F p.1 p.2)
      {p : Euc d × Euc d | p.2 ≠ 0} := by
  have hF1 : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) isOpen_univ (by simp))
  have hg : ContDiff ℝ (∞ : ℕ∞ω) (gradient F) := by
    have heq : gradient F = (InnerProductSpace.toDual ℝ (Euc d)).symm ∘ fderiv ℝ F := by
      ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hF1
  have hg1 : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ (gradient F)) :=
    contDiffOn_univ.mp (hg.contDiffOn.fderiv_of_isOpen (m := (∞ : ℕ∞ω)) isOpen_univ (by simp))
  have hv : ContDiff ℝ (∞ : ℕ∞ω) (fun p : Euc d × Euc d => fderiv ℝ (gradient F) p.1 p.2) :=
    (hg1.comp contDiff_fst).clm_apply contDiff_snd
  have hF2 : ContDiff ℝ 2 F := hF.of_le (by simp)
  have hnz : ∀ p ∈ {p : Euc d × Euc d | p.2 ≠ 0}, fderiv ℝ (gradient F) p.1 p.2 ≠ 0 :=
    fun p hp h0 => by
      have hn := (norm_bregmanEllipsoidNormal hF2 hF_pd p.1 hp).1
      simp [h0] at hn
  have hnorm : ContDiffOn ℝ (∞ : ℕ∞ω)
      (fun p : Euc d × Euc d => ‖fderiv ℝ (gradient F) p.1 p.2‖)
      {p : Euc d × Euc d | p.2 ≠ 0} :=
    hv.contDiffOn.norm ℝ hnz
  exact (hnorm.inv fun p hp => norm_ne_zero_iff.mpr (hnz p hp)).smul hv.contDiffOn

/-- Global norm bound `‖bregmanEllipsoidNormal F α z‖ ≤ 1` for all `α, z : Euc d`. -/
theorem norm_bregmanEllipsoidNormal_le_one {d : ℕ} (F : Euc d → ℝ) (α z : Euc d) :
    ‖bregmanEllipsoidNormal F α z‖ ≤ 1 := by
  rw [bregmanEllipsoidNormal_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rcases eq_or_ne ‖fderiv ℝ (gradient F) α z‖ 0 with h0 | hne
  · simp [h0]
  · rw [inv_mul_cancel₀ hne]

/-- Integral Taylor quadratic form
`Q(α, r, z) := 2 * ∫ u in (0 : ℝ)..1, (1 - u) * ⟪D²F(α + (u * r) • z) z, z⟫`
(`main.tex:3353–3360`). -/
noncomputable def bregmanTaylorQuad {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (r : ℝ) (z : Euc d) :
    ℝ :=
  2 * ∫ u in (0 : ℝ)..1, (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • z) z z

/-- Definitional unfolding of `bregmanTaylorQuad`. -/
theorem bregmanTaylorQuad_def {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (r : ℝ) (z : Euc d) :
    bregmanTaylorQuad F α r z =
      2 * ∫ u in (0 : ℝ)..1, (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • z) z z := by
  rfl

/-- Pointwise evaluation formula for `bregmanTaylorQuad`. -/
theorem bregmanTaylorQuad_apply {d : ℕ} (F : Euc d → ℝ) (α : Euc d) (r : ℝ) (z : Euc d) :
    bregmanTaylorQuad F α r z =
      2 * ∫ u in (0 : ℝ)..1, (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • z) z z := by
  rfl

/-- Joint $C^\infty$ smoothness of `(α, r, z) ↦ bregmanTaylorQuad F α r z` down to `r = 0`
(`main.tex:3377`). -/
theorem bregmanTaylorQuad_contDiff {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ (∞ : ℕ∞ω) F) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun p : Euc d × ℝ × Euc d => bregmanTaylorQuad F p.1 p.2.1 p.2.2) := by
  let Y := Set.Icc (0 : ℝ) 1
  let μ : Measure Y := (volume : Measure ℝ).comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : Y → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hfin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let g : Y → ℝ := fun y => 2 * (1 - (y : ℝ))
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_const.sub continuous_subtype_val)
  have hg_int : Integrable g μ := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace g)
  let K_ker : (Euc d × ℝ × Euc d) × ℝ → ℝ :=
    fun q => fderiv ℝ (fderiv ℝ F) (q.1.1 + (q.2 * q.1.2.1) • q.1.2.2) q.1.2.2 q.1.2.2
  have hpt : ContDiff ℝ (∞ : ℕ∞ω)
      (fun q : (Euc d × ℝ × Euc d) × ℝ =>
        (q.1.1 + (q.2 * q.1.2.1) • q.1.2.2, q.1.2.2)) := by
    refine ContDiff.prodMk ?_ (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
    exact (contDiff_fst.comp contDiff_fst).add
      ((contDiff_snd.mul (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))).smul
        (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K_ker := (hessianQuad_contDiff hF).comp hpt
  have hint_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : Euc d × ℝ × Euc d => ∫ y : Y, g y • K_ker (p, (y : ℝ)) ∂μ) Set.univ :=
    TauCeti.contDiffOn_integral_smul_of_contDiffOn hg_int continuous_subtype_val isOpen_univ
      hK_cd.contDiffOn fun _ _ _ => trivial
  rw [← contDiffOn_univ]
  refine (show ContDiffOn ℝ (∞ : ℕ∞ω) _ Set.univ from hint_cd).congr fun p _ => ?_
  have heq_int : ∫ y : Y, g y • K_ker (p, (y : ℝ)) ∂μ =
      ∫ u in Set.Icc (0 : ℝ) 1, 2 * ((1 - u) *
        fderiv ℝ (fderiv ℝ F) (p.1 + (u * p.2.1) • p.2.2) p.2.2 p.2.2) := by
    rw [← MeasureTheory.integral_subtype_comap measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [g, K_ker, smul_eq_mul, mul_assoc]
  rw [bregmanTaylorQuad_apply, ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    heq_int]

/-- Smoothness of `(s, r, z) ↦ bregmanTaylorQuad F (α s) r z` on `I × ℝ × Euc d`. -/
theorem bregmanTaylorQuad_contDiffOn {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ (∞ : ℕ∞ω) F)
    {I : Set ℝ} {α : ℝ → Euc d} (hα : ContDiffOn ℝ (∞ : ℕ∞ω) α I) :
    ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => bregmanTaylorQuad F (α p.1) p.2.1 p.2.2)
      (I ×ˢ (Set.univ : Set (ℝ × Euc d))) := by
  let S : Set (ℝ × ℝ × Euc d) := I ×ˢ (Set.univ : Set (ℝ × Euc d))
  let Q : Euc d × ℝ × Euc d → ℝ := fun q => bregmanTaylorQuad F q.1 q.2.1 q.2.2
  have hQ : ContDiff ℝ (∞ : ℕ∞ω) Q := bregmanTaylorQuad_contDiff hF
  have hα1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => α p.1) S :=
    hα.comp (contDiff_fst.contDiffOn (s := S)) fun p hp => hp.1
  have hr1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => p.2.1) S :=
    (contDiff_fst.comp contDiff_snd).contDiffOn (s := S)
  have hz1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => p.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn (s := S)
  have h1 : ContDiffOn ℝ (∞ : ℕ∞ω) (fun p : ℝ × ℝ × Euc d => (α p.1, p.2.1, p.2.2)) S :=
    hα1.prodMk (hr1.prodMk hz1)
  have hcomp : ContDiffOn ℝ (∞ : ℕ∞ω) (Q ∘ fun p : ℝ × ℝ × Euc d => (α p.1, p.2.1, p.2.2)) S :=
    hQ.comp_contDiffOn h1
  exact hcomp

/-- At `r = 0`, `bregmanTaylorQuad F α 0 z` recovers the Hessian quadratic form
`⟪D²F(α) z, z⟫` (`main.tex:3371–3375`). -/
@[simp]
theorem bregmanTaylorQuad_zero {d : ℕ} (F : Euc d → ℝ) (α z : Euc d) :
    bregmanTaylorQuad F α 0 z = fderiv ℝ (fderiv ℝ F) α z z := by
  have hint : ∫ u in (0 : ℝ)..1, (1 - u) = (1 : ℝ) / 2 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - u) u :=
      fun u _ => by
        refine ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv ?_
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.sub continuous_id).intervalIntegrable (μ := volume) 0 1)]
    norm_num
  simp only [bregmanTaylorQuad_apply, mul_zero, zero_smul, add_zero,
    intervalIntegral.integral_mul_const, hint]
  ring

/-- Second-order Taylor integral identity
`(r ^ 2 / 2) * bregmanTaylorQuad F α r z = bregmanFn F α (α + r • z)` (`main.tex:3361–3368`). -/
theorem mul_bregmanTaylorQuad_eq_bregmanFn {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (α : Euc d) (r : ℝ) (z : Euc d) :
    (r ^ 2 / 2) * bregmanTaylorQuad F α r z = bregmanFn F α (α + r • z) := by
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ F) :=
    contDiffOn_univ.mp (hF.contDiffOn.fderiv_of_isOpen (m := 1) isOpen_univ (by norm_num))
  have hf1_diff : Differentiable ℝ (fderiv ℝ F) := hf1.differentiable one_ne_zero
  have hf2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    continuousOn_univ.mp
      (hf1.contDiffOn.fderiv_of_isOpen (m := 0) isOpen_univ (by norm_num)).continuousOn
  let h : ℝ → ℝ := fun u => F (α + (u * r) • z)
  let h' : ℝ → ℝ := fun u => r * fderiv ℝ F (α + (u * r) • z) z
  let h'' : ℝ → ℝ := fun u => r ^ 2 * fderiv ℝ (fderiv ℝ F) (α + (u * r) • z) z z
  let φ : ℝ → ℝ := fun u => h u + (1 - u) * h' u
  have hl : ∀ u : ℝ, HasDerivAt (fun s : ℝ => α + (s * r) • z) (r • z) u := fun u =>
    ((((hasDerivAt_id u).mul_const r).smul_const z).const_add α).congr_deriv (by simp)
  have hh : ∀ u : ℝ, HasDerivAt h (h' u) u := fun u => by
    refine ((hF_diff (α + (u * r) • z)).hasFDerivAt.comp_hasDerivAt u (hl u)).congr_deriv ?_
    simp [h', map_smul, smul_eq_mul]
  have hh' : ∀ u : ℝ, HasDerivAt h' (h'' u) u := fun u => by
    have hg : HasFDerivAt (fun x : Euc d => fderiv ℝ F x z)
        ((ContinuousLinearMap.apply ℝ ℝ z).comp (fderiv ℝ (fderiv ℝ F) (α + (u * r) • z)))
        (α + (u * r) • z) :=
      (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp _ (hf1_diff _).hasFDerivAt
    refine ((hg.comp_hasDerivAt u (hl u)).const_mul r).congr_deriv ?_
    simp only [h'', ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_smul,
      smul_eq_mul, sq]
    ring
  have hφ : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ ((1 - u) * h'' u) u := fun u _ => by
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    exact ((hh u).add (hd1.mul (hh' u))).congr_deriv (by ring)
  have hcont_int : Continuous (fun u : ℝ => (1 - u) * h'' u) := by
    have hpath : Continuous (fun u : ℝ => α + (u * r) • z) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul
      (((hf2_cont.comp hpath).clm_apply continuous_const).clm_apply continuous_const))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ
    (hcont_int.intervalIntegrable (μ := volume) 0 1)
  have hφ1 : φ 1 = F (α + r • z) := by simp [φ, h]
  have hφ0 : φ 0 = F α + ⟪gradient F α, r • z⟫ := by
    simp [φ, h, h', inner_gradient_left]
  calc (r ^ 2 / 2) * bregmanTaylorQuad F α r z
      = r ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * fderiv ℝ (fderiv ℝ F) (α + (u * r) • z) z z := by
        rw [bregmanTaylorQuad_apply]; ring
    _ = ∫ u in (0 : ℝ)..1, (1 - u) * h'' u := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ => by dsimp only [h'']; ring
    _ = φ 1 - φ 0 := hftc
    _ = bregmanFn F α (α + r • z) := by
        rw [hφ1, hφ0, bregmanFn_def, add_sub_cancel_left]
        ring

/-- For `0 < t`, `bregmanTaylorQuad F α (√(2 * t)) z = bregmanFn F α (α + √(2 * t) • z) / t`
(`main.tex:3362–3369`). -/
theorem bregmanTaylorQuad_eq_div {d : ℕ} {F : Euc d → ℝ} (hF : ContDiff ℝ 2 F)
    (α : Euc d) {t : ℝ} (ht : 0 < t) (z : Euc d) :
    bregmanTaylorQuad F α (Real.sqrt (2 * t)) z =
      bregmanFn F α (α + Real.sqrt (2 * t) • z) / t := by
  have hmul := mul_bregmanTaylorQuad_eq_bregmanFn hF α (Real.sqrt (2 * t)) z
  rw [Real.sq_sqrt (by positivity), mul_div_cancel_left₀ t two_ne_zero] at hmul
  exact eq_div_of_mul_eq ht.ne' (by linarith)

/-- Level-set equivalence `z ∈ rescaledBregmanSphere F α t ↔ bregmanTaylorQuad F α (√(2 * t)) z = 1`
for `0 < t` (`main.tex:3361–3379`). -/
theorem mem_rescaledBregmanSphere_iff_bregmanTaylorQuad {d : ℕ} {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (α : Euc d) {t : ℝ} (ht : 0 < t) (z : Euc d) :
    z ∈ rescaledBregmanSphere F α t ↔ bregmanTaylorQuad F α (Real.sqrt (2 * t)) z = 1 := by
  rw [mem_rescaledBregmanSphere_iff, bregmanTaylorQuad_eq_div hF α ht z, div_eq_one_iff_eq ht.ne']

end EllipsoidsAndTaylor

end Papers.arxiv_2608_10476
