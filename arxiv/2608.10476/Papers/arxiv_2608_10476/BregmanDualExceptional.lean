module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Marshall, "Finite Good Witnesses for
   Generalized Curve Projections at the Rectifiable Endpoint", arXiv:2608.10476,
   https://arxiv.org/abs/2608.10476v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Papers.arxiv_2608_10476.Defs
public import Papers.arxiv_2608_10476.ExoticExamples
public import Papers.arxiv_2608_10476.PolyhedralRegularization
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2608_10476.CurveProjections
import Papers.arxiv_2608_10476.DifferentialGeometry

/-!
# Dual Bregman Functionals and Exceptional-Parameter Submanifolds

Formalization of the dual parameter representation (`eq:bregmandualparameter-esoteric`,
`main.tex:3393–3417`) and Corollary 5.8 (`cor:polyhedralbregmanexceptionalset-esoteric`,
`main.tex:3418–3503`) of `arXiv:2608.10476v1` under standard Lean axioms.

## Main declarations

- `polyhedralDualFn`, `polyhedralDualFn_def`, `polyhedralDualFn_apply`, `polyhedralDualFn_contDiff`
- `bregmanFn_eq_polyhedralDualFn` (`eq:bregmandualparameter-esoteric`)
- `hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn`
- `polyhedralDualFn_isFoldNondegenerate`, `polyhedralDualFn_isAdmissible`
- `image_gradient_badParameters_bregmanFn`, `badParameters_bregmanFn_eq_preimage`
- `polyhedralBregmanExceptionalSet` (`cor:polyhedralbregmanexceptionalset-esoteric`)

## Source correspondence

- `main.tex:3398–3416` (`eq:bregmandualparameter-esoteric`): `polyhedralDualFn`,
  `bregmanFn_eq_polyhedralDualFn`, `hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn`.
- `main.tex:3420–3502` (`cor:polyhedralbregmanexceptionalset-esoteric`):
  `polyhedralDualFn_isFoldNondegenerate`, `polyhedralDualFn_isAdmissible`,
  `image_gradient_badParameters_bregmanFn`, `badParameters_bregmanFn_eq_preimage`,
  `polyhedralBregmanExceptionalSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_10476

open MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace

section DualBregmanExceptional

/-- Dual Bregman functional `ψ_β(x) := F(x) - ⟪β, x⟫` (`main.tex:3399–3403`). -/
noncomputable def polyhedralDualFn {d : ℕ} (F : Euc d → ℝ) (β x : Euc d) : ℝ :=
  F x - ⟪β, x⟫

/-- Definitional unfolding of `polyhedralDualFn`. -/
theorem polyhedralDualFn_def {d : ℕ} (F : Euc d → ℝ) (β x : Euc d) :
    polyhedralDualFn F β x = F x - ⟪β, x⟫ := by
  rfl

/-- Pointwise evaluation formula for `polyhedralDualFn`. -/
@[simp, grind =]
theorem polyhedralDualFn_apply {d : ℕ} (F : Euc d → ℝ) (β x : Euc d) :
    polyhedralDualFn F β x = F x - ⟪β, x⟫ := by
  rfl

/-- Smoothness of `polyhedralDualFn F β` inherited from `F`. -/
theorem polyhedralDualFn_contDiff {d : ℕ} {r : ℕ∞ω} {F : Euc d → ℝ} (hF : ContDiff ℝ r F)
    (β : Euc d) :
    ContDiff ℝ r (polyhedralDualFn F β) :=
  hF.sub (ContDiff.inner ℝ contDiff_const contDiff_id)

/-- **Dual Parameter Identity (`eq:bregmandualparameter-esoteric`, `main.tex:3405–3414`)**:
for `β = ∇ F(α)`, `bregmanFn F α x = polyhedralDualFn F (∇ F(α)) x - F α + ⟪∇ F(α), α⟫`. -/
theorem bregmanFn_eq_polyhedralDualFn {d : ℕ} (F : Euc d → ℝ) (α x : Euc d) :
    bregmanFn F α x = polyhedralDualFn F (gradient F α) x - F α + ⟪gradient F α, α⟫ := by
  simp only [bregmanFn_def, polyhedralDualFn_def, inner_sub_right]
  ring

/-- Translation invariance of the `1`-dimensional Hausdorff measure between `bregmanFn F α '' E`
and `polyhedralDualFn F (gradient F α) '' E` (`main.tex:3415–3416`). -/
theorem hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn {d : ℕ} (F : Euc d → ℝ)
    (α : Euc d) (E : Set (Euc d)) :
    μH[1] (bregmanFn F α '' E) = μH[1] (polyhedralDualFn F (gradient F α) '' E) := by
  let c : ℝ := -F α + ⟪gradient F α, α⟫
  have himg : bregmanFn F α '' E =
      (IsometryEquiv.addRight c) '' (polyhedralDualFn F (gradient F α) '' E) := by
    ext t
    simp only [Set.mem_image, IsometryEquiv.addRight_apply, bregmanFn_eq_polyhedralDualFn, c]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨polyhedralDualFn F (gradient F α) x, ⟨x, hx, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by ring⟩
  rw [himg, (IsometryEquiv.addRight c).hausdorffMeasure_image 1]

private lemma fderiv_canonicalEncoding_add_const {d : ℕ} (φ : Fin d → Euc d → ℝ)
    (c : Fin d → ℝ) (x : Euc d) :
    fderiv ℝ (canonicalEncoding (fun j y => φ j y + c j)) x =
      fderiv ℝ (canonicalEncoding φ) x := by
  have heq : canonicalEncoding (fun j y => φ j y + c j) =
      fun y => canonicalEncoding φ y + WithLp.toLp 2 c := by
    ext y i
    simp
  rw [heq, fderiv_add_const]

/-- Fold non-degeneracy of `j ↦ polyhedralDualFn F (β j)` for every affinely independent `d`-tuple
`β` in `Set.range (gradient F)` (`main.tex:3465–3481`). -/
theorem polyhedralDualFn_isFoldNondegenerate {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {β : Fin d → Euc d} (hβ_mem : ∀ j, β j ∈ Set.range (gradient F))
    (hβ_ind : AffineIndependent ℝ β) :
    IsFoldNondegenerateOn Set.univ (fun j => polyhedralDualFn F (β j)) := by
  choose α hα_eq using hβ_mem
  have hα_ind : AffineIndependent ℝ (fun j => gradient F (α j)) := by
    simpa [hα_eq] using hβ_ind
  have hfold := bregman_isFoldNondegenerate hd hF hF_pd hα_ind
  let c : Fin d → ℝ := fun j => F (α j) - ⟪gradient F (α j), α j⟫
  have hφ_eq : (fun j y => polyhedralDualFn F (β j) y) =
      fun j y => bregmanFn F (α j) y + c j := by
    ext j y
    rw [← hα_eq j, bregmanFn_eq_polyhedralDualFn]
    dsimp only [c]
    ring
  rw [hφ_eq]
  have hfderiv : ∀ x,
      fderiv ℝ (canonicalEncoding (fun j y => bregmanFn F (α j) y + c j)) x =
        fderiv ℝ (canonicalEncoding (fun j => bregmanFn F (α j))) x :=
    fderiv_canonicalEncoding_add_const _ c
  have hJ : jacobianDet (fun j y => bregmanFn F (α j) y + c j) =
      jacobianDet (fun j => bregmanFn F (α j)) := by
    ext x; simp [jacobianDet_def, hfderiv x]
  have hcrit : criticalSet (fun j y => bregmanFn F (α j) y + c j) =
      criticalSet (fun j => bregmanFn F (α j)) := by
    ext x
    rw [mem_criticalSet_iff, mem_criticalSet_iff, hfderiv x]
  have hfoldAt : ∀ x,
      IsFoldNondegenerateAt (fun j y => bregmanFn F (α j) y + c j) x ↔
        IsFoldNondegenerateAt (fun j => bregmanFn F (α j)) x := by
    intro x
    rw [isFoldNondegenerateAt_iff, isFoldNondegenerateAt_iff, hfderiv x, hJ]
  rw [isFoldNondegenerateOn_iff] at hfold ⊢
  rw [hcrit]
  exact fun x hx => (hfoldAt x).mpr (hfold x hx)

/-- Admissibility of `j ↦ polyhedralDualFn F (β j)` for every affinely independent `d`-tuple `β`
in `Set.range (gradient F)` (`main.tex:3465–3481`). -/
theorem polyhedralDualFn_isAdmissible {d : ℕ} (hd : 1 ≤ d) {F : Euc d → ℝ}
    (hF : ContDiff ℝ 2 F) (hF_pd : ∀ x (v : Euc d), v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) x v v)
    {β : Fin d → Euc d} (hβ_mem : ∀ j, β j ∈ Set.range (gradient F))
    (hβ_ind : AffineIndependent ℝ β) :
    IsAdmissible (fun j => polyhedralDualFn F (β j)) := by
  rw [isAdmissible_def]
  exact (polyhedralDualFn_isFoldNondegenerate hd hF hF_pd hβ_mem hβ_ind).isAdmissibleOn hd
    isOpen_univ (fun j => (polyhedralDualFn_contDiff hF (β j)).contDiffOn)

/-- Image identity `∇ F '' B_{E,ε} = B_{E,ε}^*` between the primal and dual bad parameter sets
(`main.tex:3483–3487`). -/
theorem image_gradient_badParameters_bregmanFn {d : ℕ} (F : Euc d → ℝ) (E : Set (Euc d)) :
    gradient F '' badParameters (bregmanFn F) Set.univ E =
      badParameters (polyhedralDualFn F) (Set.range (gradient F)) E := by
  ext β
  simp only [Set.mem_image, mem_badParameters_iff, Set.mem_univ, true_and, Set.mem_range]
  constructor
  · rintro ⟨α, h0, rfl⟩
    exact ⟨⟨α, rfl⟩, (hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn F α E).symm.trans h0⟩
  · rintro ⟨⟨α, rfl⟩, h0⟩
    exact ⟨α, (hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn F α E).trans h0, rfl⟩

/-- Preimage identity `B_{E,ε} = (∇ F)⁻¹' B_{E,ε}^*` (`main.tex:3483–3488`). -/
theorem badParameters_bregmanFn_eq_preimage {d : ℕ} (F : Euc d → ℝ) (E : Set (Euc d)) :
    badParameters (bregmanFn F) Set.univ E =
      gradient F ⁻¹' badParameters (polyhedralDualFn F) (Set.range (gradient F)) E := by
  ext α
  simp only [Set.mem_preimage, mem_badParameters_iff, Set.mem_univ, true_and, Set.mem_range,
    exists_apply_eq_apply, hausdorffMeasure_image_bregmanFn_eq_polyhedralDualFn]

private lemma inner_fderiv_gradient_eq_hessian {d : ℕ} {F : Euc d → ℝ} {z : Euc d}
    (hgd : DifferentiableAt ℝ (gradient F) z) (v w : Euc d) :
    ⟪fderiv ℝ (gradient F) z v, w⟫ = fderiv ℝ (fderiv ℝ F) z v w := by
  let D := (InnerProductSpace.toDual ℝ (Euc d)).toContinuousLinearMap
  have hcomp : HasFDerivAt (fderiv ℝ F) (D.comp (fderiv ℝ (gradient F) z)) z := by
    rw [← toDual_comp_gradient]
    exact D.hasFDerivAt.comp z hgd.hasFDerivAt
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  simp [D, InnerProductSpace.toDual_apply_apply]

/-- **Exceptional Parameters for Polyhedral Bregman Functionals
(`cor:polyhedralbregmanexceptionalset-esoteric`, `main.tex:3420–3502`)**: for `2 ≤ d`, any
polyhedral norm `ρ` on `Euc d`, `0 < ε`, and any Borel `1`-rectifiable set `E ⊆ Euc d` with
`0 < μH[1] E`, letting `F := polyhedralLogSumExp (polarVertices ρ hpoly) ε` and
`A_ε := Set.range (gradient F)`:
1. There exists a nonempty affine subspace `V ⊆ Euc d` of dimension at most `d - 2`
   (`Module.finrank ℝ V.direction + 2 ≤ d`) containing `badParameters (polyhedralDualFn F) A_ε E`;
2. `badParameters (bregmanFn F) Set.univ E ⊆ {y : Euc d | gradient F y ∈ (V : Set (Euc d))}`;
3. `{y : Euc d | gradient F y ∈ (V : Set (Euc d))}` is either empty or a $C^\infty$ embedded
   submanifold of `Euc d` of dimension `Module.finrank ℝ V.direction` (at most `d - 2`). -/
theorem polyhedralBregmanExceptionalSet {d : ℕ} (hd : 2 ≤ d)
    (ρ : Seminorm ℝ (Euc d)) (hpoly : Convex.IsPolytope (polyhedralUnitBall ρ))
    {ε : ℝ} (hε : 0 < ε) {E : Set (Euc d)} (hEm : MeasurableSet E)
    (hEr : TauCeti.CountablyRectifiable 1 E) (hpos : 0 < μH[1] E) :
    let F := polyhedralLogSumExp (polarVertices ρ hpoly) ε
    let A_ε := Set.range (gradient F)
    ∃ V : AffineSubspace ℝ (Euc d),
      (V : Set (Euc d)).Nonempty ∧
      Module.finrank ℝ V.direction + 2 ≤ d ∧
      badParameters (polyhedralDualFn F) A_ε E ⊆ (V : Set (Euc d)) ∧
      badParameters (bregmanFn F) Set.univ E ⊆
        {y : Euc d | gradient F y ∈ (V : Set (Euc d))} ∧
      ({y : Euc d | gradient F y ∈ (V : Set (Euc d))} = ∅ ∨
        Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Euc d) (∞ : ℕ∞ω)
          (Module.finrank ℝ V.direction)
          {y : Euc d | gradient F y ∈ (V : Set (Euc d))}) := by
  intro F A_ε
  have hU : (polarVertices ρ hpoly).Nonempty := polarVertices_nonempty ρ hpoly
  have hspan : affineSpan ℝ (polarVertices ρ hpoly : Set (Euc d)) = ⊤ :=
    affineSpan_polarVertices_eq_top ρ hpoly
  have hF_cd : ContDiff ℝ (∞ : ℕ∞ω) F := polyhedralLogSumExp_contDiff hU ε
  have hF2 : ContDiff ℝ 2 F := hF_cd.of_le (by simp)
  have hF_pd := hessian_polyhedralLogSumExp_pos hU hspan hε
  obtain ⟨V, hV_ne, hbad_dual, hdim⟩ := badParameters_subset_affineSubspace hd
    (polyhedralDualFn F) A_ε
    (fun β _ => (polyhedralDualFn_contDiff (hF_cd.of_le (by simp)) β))
    (fun β hβ hβ_ind => polyhedralDualFn_isAdmissible (by omega) hF2 hF_pd hβ hβ_ind)
    hEm hEr hpos
  have hbad_primal : badParameters (bregmanFn F) Set.univ E ⊆
      {y : Euc d | gradient F y ∈ (V : Set (Euc d))} := by
    rw [badParameters_bregmanFn_eq_preimage]
    exact fun y hy => hbad_dual hy
  refine ⟨V, hV_ne, hdim, hbad_dual, hbad_primal, ?_⟩
  let Z : Set (Euc d) := {y : Euc d | gradient F y ∈ (V : Set (Euc d))}
  rcases Z.eq_empty_or_nonempty with hZ_emp | ⟨y₀, hy₀⟩
  · exact Or.inl hZ_emp
  · refine Or.inr ?_
    let β₀ : Euc d := gradient F y₀
    have hβ₀ : β₀ ∈ V := hy₀
    let W_dir : Submodule ℝ (Euc d) := V.direction
    let k : ℕ := Module.finrank ℝ W_dir
    have hk_le : k ≤ Module.finrank ℝ (Euc d) := Submodule.finrank_le W_dir
    have hfin_orth : Module.finrank ℝ W_dirᗮ = Module.finrank ℝ (Euc d) - k := by
      have hsum := Submodule.finrank_add_finrank_orthogonal W_dir
      omega
    let e_cod : W_dirᗮ ≃L[ℝ] (Fin (Module.finrank ℝ (Euc d) - k) → ℝ) :=
      (LinearEquiv.ofFinrankEq W_dirᗮ (Fin (Module.finrank ℝ (Euc d) - k) → ℝ)
        (by rw [hfin_orth, Module.finrank_fin_fun])).toContinuousLinearEquiv
    let P_orth : Euc d →L[ℝ] W_dirᗮ := W_dirᗮ.orthogonalProjectionOnto
    have hP_surj : Function.Surjective P_orth := fun v =>
      ⟨(v : Euc d), Subtype.ext (by
        rw [Submodule.coe_orthogonalProjectionOnto_apply]
        exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero v.2 (by simp))⟩
    have hmem_V_iff : ∀ w : Euc d, w ∈ (V : Set (Euc d)) ↔ e_cod (P_orth (w - β₀)) = 0 := by
      intro w
      rw [SetLike.mem_coe, ← AffineSubspace.vsub_right_mem_direction_iff_mem hβ₀ w, vsub_eq_sub,
        map_eq_zero_iff e_cod e_cod.injective, Subtype.ext_iff, ZeroMemClass.coe_zero,
        Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val,
        sub_eq_zero]
      constructor
      · intro hw
        exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw (by simp)).symm
      · intro hw
        rw [hw]
        exact Submodule.starProjection_apply_mem W_dir (w - β₀)
    let g : Euc d → (Fin (Module.finrank ℝ (Euc d) - k) → ℝ) :=
      fun y => e_cod (P_orth (gradient F y - β₀))
    have hgrad_cd : ContDiff ℝ (∞ : ℕ∞ω) (gradient F) := by
      have hf1 : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ F) := by
        rw [← contDiffOn_univ]
        exact hF_cd.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp)
      exact (InnerProductSpace.toDual ℝ (Euc d)).symm.contDiff.comp hf1
    have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g :=
      e_cod.contDiff.comp (P_orth.contDiff.comp (hgrad_cd.sub contDiff_const))
    refine Manifold.isEmbeddedSubmanifold_of_local_submersion (by simp) hk_le fun y _ => ?_
    refine ⟨Set.univ, g, isOpen_univ, trivial, hg_cd.contDiffOn.contMDiffOn, ?_, ?_⟩
    · ext z
      simp [g, hmem_V_iff]
    · have hgrad_diff : DifferentiableAt ℝ (gradient F) y :=
        (hgrad_cd.differentiable (by simp)).differentiableAt
      let T := fderiv ℝ (gradient F) y
      have hT_inj : Function.Injective T.toLinearMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        by_contra hv0
        have hpos_v : 0 < fderiv ℝ (fderiv ℝ F) y v v := hF_pd y hv0
        rw [← inner_fderiv_gradient_eq_hessian hgrad_diff v v,
          show fderiv ℝ (gradient F) y v = 0 from hv, inner_zero_left] at hpos_v
        exact lt_irrefl 0 hpos_v
      have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
      have hg_at : HasFDerivAt g
          ((e_cod : W_dirᗮ →L[ℝ] _).comp (P_orth.comp T)) y :=
        e_cod.hasFDerivAt.comp y (P_orth.hasFDerivAt.comp y (hgrad_diff.hasFDerivAt.sub_const β₀))
      intro u
      obtain ⟨v_orth, hv_orth⟩ := e_cod.surjective (NormedSpace.fromTangentSpace (g y) u)
      obtain ⟨v_mid, hv_mid⟩ := hP_surj v_orth
      obtain ⟨v, hv⟩ := hT_surj v_mid
      refine ⟨(NormedSpace.fromTangentSpace y).symm v, ?_⟩
      apply (NormedSpace.fromTangentSpace (g y)).injective
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, hg_at.fderiv]
      simp [hv, hv_mid, hv_orth]

end DualBregmanExceptional

end Papers.arxiv_2608_10476
