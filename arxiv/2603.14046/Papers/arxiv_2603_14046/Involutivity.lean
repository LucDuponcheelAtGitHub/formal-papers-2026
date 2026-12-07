module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.Defs
public import TauCeti.Geometry.Manifold.Orientation.OpenSubset

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Involutivity Condition, Flowbox Transport, and Null FFE Families (Section 3.2)

This module formalizes, under standard Lean axioms, Section 3.2 (`The Involutivity Condition`) of
Govind Menon and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1`:
* Six-term trigonometric expansion (`g_mlieBracket_rotated_alpha_raw`, Eq. (8))
  of $g([l, \hat{s}], \hat{\alpha})$ and $g([l, \hat{s}], l) = 0$
  (`g_mlieBracket_rotated_l_eq_zero`), reduced via equipartition and uniform equipartition to
  $l(\Theta) = -\Gamma_l$ (`transversePrecessionRate`, `g_mlieBracket_rotated_alpha_eq`,
  `rotated_involutive_iff_transport`).
* Theorem 4 (`theorem4_involthem`, `GeneratesFlowboxNullFFEFamily`,
  `theorem4_distinct_foliations`, `AdmitsLocalTwoVarNullFFEFamily`): local flowbox integration by
  arbitrary smooth $\tilde{\Theta} : \mathbb{R}^3 \to \mathbb{R}$, distinctness modulo $\pi$, and
  local 2-variable families of null force-free fields.

## Source correspondence
* `Arxiv_macro.tex`: Section 3.2 (lines 432--493), including
  Theorem 4 (lines 437--444), Eq. (8) (lines 458--464),
  the transport equation Eq. (9) (lines 479--483), and Eq. (10) (lines 487--490).
-/

public section

open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section

namespace Papers.arxiv_2603_14046

/-! ### 1. Rotated Frame Bracket Expansion and Transport Equation -/
section RotatedInvolutivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Orthogonal bracket vanishing $g([l, \hat{s}], l) = 0$ for an affinely parameterized null
geodesic field $l$ and rotated spacelike vector $\hat{s} = \cos\Theta\, s + \sin\Theta\,\alpha$. -/
theorem g_mlieBracket_rotated_l_eq_zero {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    g x (mlieBracket I l (rotatedS s α Θ hΘ) x) (l x) = 0 := by
  have htet' := isNullTetrad_rotatedFrame g htet Θ hΘ
  exact g_mlieBracket_null_eq_zero g l (rotatedS s α Θ hΘ)
    (fun y ↦ ((isNullTetrad_iff g _ _ _ _).mp htet' y).2.2.2.1)
    (fun y ↦ ((isNullGeodesicField_iff g l).mp hgeod y).2.2)
    (fun y ↦ (g.apply_comm y (l y) _).trans
      ((isNullTetrad_iff g _ _ _ _).mp htet' y).2.2.2.2.2.1) x

/-- Exact six-term trigonometric expansion of $g([l, \hat{s}], \hat{\alpha})$ for a smooth null
tetrad $(s, l, \alpha, n)$ rotated by angle $\Theta : M \to \mathbb{R}$, prior to equipartition. -/
theorem g_mlieBracket_rotated_alpha_raw {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    g x (mlieBracket I l (rotatedS s α Θ hΘ) x) (rotatedAlpha s α Θ hΘ x) =
      -Real.sin (Θ x) * mvfderiv I (fun y ↦ Real.cos (Θ y)) x (l x) -
        Real.sin (Θ x) * Real.cos (Θ x) * g x (mlieBracket I l s x) (s x) -
        (Real.sin (Θ x)) ^ 2 * g x (mlieBracket I l α x) (s x) +
        (Real.cos (Θ x)) ^ 2 * g x (mlieBracket I l s x) (α x) +
        Real.cos (Θ x) * mvfderiv I (fun y ↦ Real.sin (Θ y)) x (l x) +
        Real.sin (Θ x) * Real.cos (Θ x) * g x (mlieBracket I l α x) (α x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let c : M → ℝ := Real.cos ∘ Θ; let sn : M → ℝ := Real.sin ∘ Θ
  have hc := (Real.contDiff_cos.contMDiff.comp hΘ).mdifferentiable (by simp)
  have hsn := (Real.contDiff_sin.contMDiff.comp hΘ).mdifferentiable (by simp)
  have hs := s.contMDiff.mdifferentiable (by simp); have hα := α.contMDiff.mdifferentiable (by simp)
  have hsh_eq : (rotatedS s α Θ hΘ : Π y, TangentSpace I y) =
      c • (s : Π y, TangentSpace I y) + sn • (α : Π y, TangentSpace I y) :=
    funext (rotatedS_apply s α Θ hΘ)
  have hbr : mlieBracket I l (rotatedS s α Θ hΘ) x =
      (mvfderiv I c x (l x) • s x + c x • mlieBracket I l s x) +
        (mvfderiv I sn x (l x) • α x + sn x • mlieBracket I l α x) := by
    rw [hsh_eq, mlieBracket_add_right (hc.mdifferentiableAt.smul_section hs.mdifferentiableAt)
        (hsn.mdifferentiableAt.smul_section hα.mdifferentiableAt),
      mlieBracket_smul_right hc.mdifferentiableAt hs.mdifferentiableAt,
      mlieBracket_smul_right hsn.mdifferentiableAt hα.mdifferentiableAt]
  obtain ⟨hss, hαα, _, _, _, _, hsα, _, _, _⟩ := (isNullTetrad_iff g s l α n).mp htet x
  rw [hbr, rotatedAlpha_apply]
  change g x ((mvfderiv I c x (l x) • s x + c x • mlieBracket I l s x) +
      (mvfderiv I sn x (l x) • α x + sn x • mlieBracket I l α x)) ((-sn x) • s x + c x • α x) = _
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hss, hαα, hsα,
    (g.apply_comm x (α x) (s x)).trans hsα]
  dsimp only [c, sn, Function.comp_def]; ring

/-- Under equipartition of null mean curvature, $g([l, \alpha], \alpha) = g([l, s], s)$. -/
theorem g_mlieBracket_alpha_eq_g_mlieBracket_s_of_equipartition
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (heq : AdmitsEquipartition g l s α) (x : M) :
    g x (mlieBracket I l α x) (α x) = g x (mlieBracket I l s x) (s x) := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  have hdiag : ∀ (u : Cₛ^∞⟮I; E, fun y : M ↦ TangentSpace I y⟯) (_ : ∀ y, g y (u y) (u y) = 1),
      g x (mlieBracket I l u x) (u x) = -g x (g.leviCivitaConnection l x (u x)) (u x) := by
    intro u hu; rw [← leviCivita_torsionFree g l u x, map_sub, sub_apply,
      g_leviCivita_self_eq_zero_of_const g u hu x (l x), zero_sub]
  rw [hdiag α (fun y ↦ (htet' y).2.1), hdiag s (fun y ↦ (htet' y).1),
    (admitsEquipartition_iff g l s α).mp heq x]

/-- Under uniform equipartition, $g([l, s], \alpha) = -g([l, \alpha], s)$. -/
theorem g_mlieBracket_s_alpha_eq_neg_of_uniformEquipartition
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hunif : AdmitsUniformEquipartition g l s α) (x : M) :
    g x (mlieBracket I l s x) (α x) = -g x (mlieBracket I l α x) (s x) := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  have hcross := ((admitsUniformEquipartition_iff g l s α).mp hunif).2 x
  rw [← leviCivita_torsionFree g l s x, ← leviCivita_torsionFree g l α x,
    map_sub, map_sub, sub_apply, sub_apply]
  have hsα_l := g_leviCivita_add_symm_eq_zero_of_ortho g s α
    (fun y ↦ (htet' y).2.2.2.2.2.2.1) x (l x)
  rw [g.apply_comm x (s x) (g.leviCivitaConnection α x (l x))] at hsα_l; linarith

omit [FiniteDimensional ℝ E] in
/-- Precession rate $\Gamma_l := g([l, s], \alpha)$ of the transverse frame $(s, \alpha)$. -/
def transversePrecessionRate (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) : ℝ :=
  g x (mlieBracket I l s x) (α x)

omit [FiniteDimensional ℝ E] in
theorem transversePrecessionRate_def (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    transversePrecessionRate g l s α = fun x ↦ g x (mlieBracket I l s x) (α x) := by rfl

omit [FiniteDimensional ℝ E] in
@[simp, grind =]
theorem transversePrecessionRate_apply (l s α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (x : M) : transversePrecessionRate g l s α x = g x (mlieBracket I l s x) (α x) := by rfl

/-- Under uniform equipartition, $g([l, \hat{s}], \hat{\alpha}) = l(\Theta) + \Gamma_l$. -/
theorem g_mlieBracket_rotated_alpha_eq {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hunif : AdmitsUniformEquipartition g l s α)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    g x (mlieBracket I l (rotatedS s α Θ hΘ) x) (rotatedAlpha s α Θ hΘ x) =
      mvfderiv I Θ x (l x) + transversePrecessionRate g l s α x := by
  have hΘd := (hΘ.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  have hdc : mvfderiv I (fun y ↦ Real.cos (Θ y)) x (l x) =
      -Real.sin (Θ x) * mvfderiv I Θ x (l x) := by
    change mvfderiv I (Real.cos ∘ Θ) x (l x) = _
    rw [mvfderiv_scalar_comp hΘd Real.differentiableAt_cos, smul_apply, Real.deriv_cos, smul_eq_mul]
  have hdsn : mvfderiv I (fun y ↦ Real.sin (Θ y)) x (l x) =
      Real.cos (Θ x) * mvfderiv I Θ x (l x) := by
    change mvfderiv I (Real.sin ∘ Θ) x (l x) = _
    rw [mvfderiv_scalar_comp hΘd Real.differentiableAt_sin, smul_apply, Real.deriv_sin, smul_eq_mul]
  have heq_br := g_mlieBracket_alpha_eq_g_mlieBracket_s_of_equipartition g htet
    ((admitsUniformEquipartition_iff g l s α).mp hunif).1 x
  have hlα_s : g x (mlieBracket I l α x) (s x) = -g x (mlieBracket I l s x) (α x) := by
    linarith [g_mlieBracket_s_alpha_eq_neg_of_uniformEquipartition g htet hunif x]
  have hraw := g_mlieBracket_rotated_alpha_raw g htet Θ hΘ x
  rw [hdc, hdsn, heq_br, hlα_s] at hraw; rw [hraw, transversePrecessionRate_apply]
  linear_combination (mvfderiv I Θ x (l x) + g x (mlieBracket I l s x) (α x)) *
    Real.cos_sq_add_sin_sq (Θ x)

/-- Pointwise transport equivalence for $[l, \hat{s}]_x \in \mathrm{span}_{\mathbb{R}}\{l_x,
\hat{s}_x\}$ under uniform equipartition. -/
theorem mlieBracket_rotated_mem_span_iff (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (hunif : AdmitsUniformEquipartition g l s α)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) (x : M) :
    mlieBracket I l (rotatedS s α Θ hΘ) x ∈ Submodule.span ℝ {l x, rotatedS s α Θ hΘ x} ↔
      mvfderiv I Θ x (l x) = -transversePrecessionRate g l s α x := by
  have htet' := isNullTetrad_rotatedFrame g htet Θ hΘ
  have htet'' := (isNullTetrad_iff g (rotatedS s α Θ hΘ) l (rotatedAlpha s α Θ hΘ) n).mp htet' x
  refine ⟨fun hmem ↦ ?_, fun htransport ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have h0 : g x (mlieBracket I l (rotatedS s α Θ hΘ) x) (rotatedAlpha s α Θ hΘ x) = 0 := by
      rw [← hab]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        htet''.2.2.2.2.2.2.2.2.1, htet''.2.2.2.2.2.2.1, mul_zero, add_zero]
    rw [g_mlieBracket_rotated_alpha_eq g htet hunif Θ hΘ x] at h0; linarith
  · have hexp := tetrad_expand g h4 htet' x (mlieBracket I l (rotatedS s α Θ hΘ) x)
    have hl0 := g_mlieBracket_rotated_l_eq_zero g htet hgeod Θ hΘ x
    have hα0 : g x (mlieBracket I l (rotatedS s α Θ hΘ) x) (rotatedAlpha s α Θ hΘ x) = 0 := by
      rw [g_mlieBracket_rotated_alpha_eq g htet hunif Θ hΘ x, htransport, neg_add_cancel]
    simp only [hl0, hα0, zero_smul, sub_zero, add_zero] at hexp; rw [hexp]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Involutivity of $D_{\hat{s}}(x) = \mathrm{span}_{\mathbb{R}}\{l_x, \hat{s}_x\}$ is equivalent
to the transport equation $l(\Theta) = -\Gamma_l$ everywhere on $M$. -/
theorem rotated_involutive_iff_transport (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (hunif : AdmitsUniformEquipartition g l s α) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ, ℝ) ∞ Θ) :
    IsInvolutiveDistribution I (fun x ↦ Submodule.span ℝ {l x, rotatedS s α Θ hΘ x}) ↔
      ∀ x : M, mvfderiv I Θ x (l x) = -transversePrecessionRate g l s α x := by
  rw [isInvolutiveDistribution_of_isNullTetrad_iff g (isNullTetrad_rotatedFrame g htet Θ hΘ)
    (fun _ ↦ rfl)]
  exact forall_congr' fun x ↦ mlieBracket_rotated_mem_span_iff g h4 htet hgeod hunif Θ hΘ x

end RotatedInvolutivity

/-! ### 2. Frobenius Transverse Submersion & Local 2-Variable FFE Family -/

section FrobeniusLocalFFE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem contMDiffAt_g_apply_local {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (gN : ContMDiffNondegenerateMetric (I := I) (M := N))
    {A B : Π y : N, TangentSpace I y} {y₀ : N}
    (hA : ContMDiffAt I I.tangent ∞ (T% A) y₀) (hB : ContMDiffAt I I.tangent ∞ (T% B) y₀) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : N ↦ gN y (A y) (B y)) y₀ :=
  (contMDiffAt_totalSpace_iff.mp
    (ContMDiffAt.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := fun _ : N ↦ ℝ) (gN.contMDiff y₀) hA hB)).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem contMDiff_pullbackTangentFromTarget {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) (ξ : P) :
    ContMDiff I I.tangent ∞ (T% (fun y : (⟨χ.source, χ.open_source⟩ : Opens M) ↦
      (tangentSpaceOpenEquiv (I := I) y).symm (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ))) := by
  let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hsymm_lift : ContMDiffOn 𝓘(ℝ, P) I.tangent ∞
      (fun z ↦ TotalSpace.mk' E (χ.symm z) (mfderiv 𝓘(ℝ, P) I χ.symm z ξ)) χ.target :=
    χ.symm.contMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply (by simp) χ.open_target ξ
  let F : U → TangentBundle I M := fun y ↦
    TotalSpace.mk' E (χ.symm (χ y.1)) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)
  have hF : ContMDiff I I.tangent ∞ F := hsymm_lift.comp_contMDiff
    (χ.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2) fun y ↦ χ.map_source y.2
  intro x₀; rw [contMDiffAt_section_iff]
  let eU := trivializationAt E (TangentSpace I : U → Type _) x₀
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hFx₀_mem : F x₀ ∈ eM.source := by
    have hinv : χ.symm (χ x₀.1) = x₀.1 := χ.left_inv x₀.2
    change χ.symm (χ x₀.1) ∈ eM.baseSet; rw [hinv]
    exact mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x₀ : M)
  have hev : (fun y : U ↦ (eU ⟨y, (tangentSpaceOpenEquiv (I := I) y).symm
        (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ)⟩).2) =ᶠ[𝓝 x₀] fun y : U ↦ (eM (F y)).2 := by
    filter_upwards [
      eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x₀),
      hF.continuous.continuousAt.eventually (eM.open_source.mem_nhds hFx₀_mem),
      eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x₀] with y hyU hyF hsymm
    set z : E := (eM (F y)).2
    have hMz : eM.symmL ℝ (χ.symm (χ y.1)) z = mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ := by
      have happ : eM ⟨(F y).proj, eM.symmL ℝ (F y).proj z⟩ = eM (F y) := by
        rw [eM.symmL_apply hyF, eM.apply_mk_symm hyF]; exact Prod.ext (eM.coe_fst hyF).symm rfl
      exact (eM.continuousLinearEquivAt ℝ (F y).proj hyF).injective (congrArg Prod.snd happ)
    have htrans : ∀ (x' : M) (_ : x' = y.1) (w : TangentSpace I x'), eM.symmL ℝ x' z = w →
        (tangentSpaceOpenEquiv (I := I) y).symm w = eU.symmL ℝ y z := by
      rintro x' rfl w hw; apply (tangentSpaceOpenEquiv (I := I) y).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hsymm z, hw]
    rw [htrans (χ.symm (χ y.1)) (χ.left_inv y.2) (mfderiv 𝓘(ℝ, P) I χ.symm (χ y.1) ξ) hMz,
      eU.symmL_apply hyU, eU.apply_mk_symm hyU]
  have h := (contMDiffAt_totalSpace_iff.mp (hF x₀)).2
  have hinv : (F x₀).proj = x₀.1 := χ.left_inv x₀.2
  change ContMDiffAt I 𝓘(ℝ, E) ∞
    (fun x : U ↦ (trivializationAt E (TangentSpace I : M → Type _) (F x₀).proj (F x)).2) x₀ at h
  rw [hinv] at h; exact h.congr_of_eventuallyEq hev

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem mfderiv_comp_symm_eq_id {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (χ : PartialDiffeomorph I 𝓘(ℝ, P) M P ∞) {y : M} (hy : y ∈ χ.source) :
    (mfderiv I 𝓘(ℝ, P) χ y).comp (mfderiv 𝓘(ℝ, P) I χ.symm (χ y)) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, P) (χ y)) := by
  have hsymmd := (χ.symm.contMDiffOn.contMDiffAt
    (χ.open_target.mem_nhds (χ.map_source hy))).mdifferentiableAt (by simp)
  have hχd := (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hy' : χ.symm (χ y) = y := χ.left_inv hy
  have h : HasMFDerivAt I 𝓘(ℝ, P) χ (χ.symm (χ y)) (mfderiv I 𝓘(ℝ, P) χ y) := by
    rw [hy']; exact hχd.hasMFDerivAt
  have hid : HasMFDerivAt 𝓘(ℝ, P) 𝓘(ℝ, P) (χ ∘ χ.symm) (χ y)
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, P) (χ y))) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, P)) (χ y)).congr_of_eventuallyEq <| by
      filter_upwards [χ.open_target.mem_nhds (χ.map_source hy)] with z hz using χ.right_inv hz
  exact (h.comp (χ y) hsymmd.hasMFDerivAt).mfderiv.symm.trans hid.mfderiv

private def baseTwoForm (u : EuclideanSpace ℝ (Fin 2) → ℝ) (hu : ContDiff ℝ ∞ u) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 2 :=
  let e0 := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let e1 := ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 2)) ℝ (0 : Fin 1)
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  let ω0 := ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ e0 e1
  ⟨fun z ↦ u z • ω0.compContinuousLinearMap (NormedSpace.fromTangentSpace z).toContinuousLinearMap,
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr fun z₀ v ↦ by
      let tr := trivializationAt (EuclideanSpace ℝ (Fin 2))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _) z₀
      refine ((hu.contDiffAt.contMDiffAt.mul (contMDiffAt_const (c := ω0 v)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      change u z * ω0 (fun i ↦ NormedSpace.fromTangentSpace z (tr.symmL ℝ z (v i))) = u z * ω0 v
      congr 2; ext i; rw [TangentBundle.symmL_model_space]; rfl).mem_smoothBundleForms⟩

omit [I.Boundaryless] in
private theorem finrank_ker_smul_wedge_flat_eq_two
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (F : SmoothForm I M ℝ 2) (ψ : M → ℝ)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (x : M) (hψx : ψ x ≠ 0) : Module.finrank ℝ (LinearMap.ker (F.bilinFormAt x)) = 2 := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet x
  have heval : ∀ v w : TangentSpace I x,
      (F.bilinFormAt x v) w = ψ x * (g x (α x) v * g x (l x) w - g x (α x) w * g x (l x) v) := by
    intro v w; rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, hF x,
      ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one,
      flatForm_apply, flatForm_apply, flatForm_apply, flatForm_apply]
    simp only [Matrix.cons_val_zero, smul_eq_mul]
  have hker_eq : LinearMap.ker (F.bilinFormAt x) = Submodule.span ℝ {l x, s x} := by
    ext w; rw [LinearMap.mem_ker, LinearMap.ext_iff, Submodule.mem_span_pair]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · have hwn := hw (n x)
      rw [LinearMap.zero_apply, heval w (n x), (g.apply_comm x (l x) (n x)).trans htet'.2.2.1,
        htet'.2.2.2.2.2.2.2.2.2, zero_mul, sub_zero] at hwn
      have hwα : g x (α x) w = 0 :=
        (mul_eq_zero.mp hwn).elim (fun h0 ↦ False.elim (hψx h0)) (fun h0 ↦ by linarith)
      have hwα' := hw (α x)
      rw [LinearMap.zero_apply, heval w (α x), hwα, zero_mul, zero_sub, htet'.2.1, one_mul] at hwα'
      have hwl : g x (l x) w = 0 :=
        (mul_eq_zero.mp hwα').elim (fun h0 ↦ False.elim (hψx h0)) (fun h0 ↦ by linarith)
      have hexp := tetrad_expand g h4 htet x w
      rw [g.apply_comm x w (α x), hwα, g.apply_comm x w (l x), hwl,
        zero_smul, add_zero, zero_smul, sub_zero] at hexp
      exact ⟨-g x w (n x), g x w (s x), by rw [neg_smul, add_comm, ← sub_eq_add_neg, ← hexp]⟩
    · rintro ⟨a, b, rfl⟩ v; rw [LinearMap.zero_apply, heval]
      simp only [map_add, map_smul, smul_eq_mul, htet'.2.2.2.1,
        (g.apply_comm x (α x) (l x)).trans htet'.2.2.2.2.2.2.2.2.1,
        (g.apply_comm x (α x) (s x)).trans htet'.2.2.2.2.2.2.1,
        (g.apply_comm x (l x) (s x)).trans htet'.2.2.2.2.2.1, mul_zero, add_zero, zero_mul,
        sub_self]
  have hspan_eq : Submodule.span ℝ {l x, s x} = Submodule.span ℝ (Set.range ![l x, s x]) := by
    congr 1; ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range,
      Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [hker_eq, hspan_eq, finrank_span_eq_card (linearIndependent_l_s_of_isNullTetrad g htet x),
    Fintype.card_fin]

/-- Local Frobenius 2-variable null force-free family around `x₀ : M`: an open neighborhood `V` of
`x₀`, a smooth transverse submersion `π₂ : V → ℝ²` constant along `span{l, s}`, and a smooth
nowhere-zero `κ : V → ℝ` such that every smooth `u : ℝ² → ℝ` yields a closed, null, force-free
`F = (u ∘ π₂) * κ • (α♭ ∧ l♭)` (and `IsNullForceFreeSolution` when `u ∘ π₂` is nowhere zero). -/
def AdmitsLocalTwoVarNullFFEFamily (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (s l α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x₀ : M) : Prop :=
  ∃ (V : Opens M) (_ : x₀ ∈ V) (π₂ : V → EuclideanSpace ℝ (Fin 2)) (κ : V → ℝ),
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ π₂ ∧
    (∀ y : V, Function.Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y)) ∧
    ContMDiff I 𝓘(ℝ, ℝ) ∞ κ ∧ (∀ y : V, κ y ≠ 0) ∧
    (∀ y : V, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y (restrictSection V l y) = 0 ∧
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y (restrictSection V s y) = 0) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ u → ∃ F : SmoothForm I V ℝ 2,
      (∀ y : V, F.1 y = (u (π₂ y) * κ y) • (SmoothForm.wedge
        (flatForm (g.restrictOpenTangentSpace V) (restrictSection V α))
        (flatForm (g.restrictOpenTangentSpace V) (restrictSection V l))).1 y) ∧
      F.IsClosed ∧ (∀ y : V, IsNullEMFieldAt (g.restrictOpenTangentSpace V) F y) ∧
      IsForceFreeEMField (g.restrictOpenTangentSpace V) (o.restrict V) h4 F ∧
      ((∀ y : V, u (π₂ y) ≠ 0) →
        IsNullForceFreeSolution (g.restrictOpenTangentSpace V) (o.restrict V) h4 F))

omit [I.Boundaryless] in
@[simp, grind =]
theorem admitsLocalTwoVarNullFFEFamily_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (s l α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x₀ : M) :
    AdmitsLocalTwoVarNullFFEFamily g o h4 s l α x₀ ↔
      ∃ (V : Opens M) (_ : x₀ ∈ V) (π₂ : V → EuclideanSpace ℝ (Fin 2)) (κ : V → ℝ),
        ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ π₂ ∧
        (∀ y : V, Function.Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y)) ∧
        ContMDiff I 𝓘(ℝ, ℝ) ∞ κ ∧ (∀ y : V, κ y ≠ 0) ∧
        (∀ y : V, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y (restrictSection V l y) = 0 ∧
          mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) π₂ y (restrictSection V s y) = 0) ∧
        (∀ u : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ u → ∃ F : SmoothForm I V ℝ 2,
          (∀ y : V, F.1 y = (u (π₂ y) * κ y) • (SmoothForm.wedge
            (flatForm (g.restrictOpenTangentSpace V) (restrictSection V α))
            (flatForm (g.restrictOpenTangentSpace V) (restrictSection V l))).1 y) ∧
          F.IsClosed ∧ (∀ y : V, IsNullEMFieldAt (g.restrictOpenTangentSpace V) F y) ∧
          IsForceFreeEMField (g.restrictOpenTangentSpace V) (o.restrict V) h4 F ∧
          ((∀ y : V, u (π₂ y) ≠ 0) →
            IsNullForceFreeSolution (g.restrictOpenTangentSpace V) (o.restrict V) h4 F)) := by rfl

/-- Every null field sheet foliation `(D, s, l, α, n)` locally generates a 2-variable family of
null force-free electromagnetic fields around every point `x₀ : M`. -/
theorem admitsLocalTwoVarNullFFEFamily_of_isNullFieldSheetFoliation
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hfs : IsNullFieldSheetFoliation g D s l α n) (x₀ : M) :
    AdmitsLocalTwoVarNullFFEFamily g o h4 s l α x₀ := by
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨htet, hgeod, hD, hinv⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨e, W, he, hx₀e, hW2, hflat⟩ :=
    hinv.exists_flatChart (m := (⊤ : ℕ∞)) (n := (∞ : ℕ∞ω)) le_top (by simp)
      (isContMDiffDistribution_of_isFoliationAdaptedFrame g hframe)
      BoundarylessManifold.isInteriorPoint
  let Φ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞ := e.toPartialDiffeomorphOfMemMaximalAtlas he
  obtain ⟨T, hT⟩ := W.exists_isCompl
  have hT2 : Module.finrank ℝ T = 2 := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hT; omega
  let eW := ((Module.finBasisOfFinrankEq ℝ W hW2).equiv (PiLp.basisFun 2 ℝ (Fin 2))
    (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let eT := ((Module.finBasisOfFinrankEq ℝ T hT2).equiv (PiLp.basisFun 2 ℝ (Fin 2))
    (Equiv.refl (Fin 2))).toContinuousLinearEquiv
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (Submodule.prodEquivOfIsCompl W T hT).symm.toContinuousLinearEquiv.trans (eW.prodCongr eT)
  let χ := Φ.trans (L.toPartialDiffeomorph (n := ∞)); let U : Opens M := ⟨χ.source, χ.open_source⟩
  have hx₀U : x₀ ∈ U := by
    change x₀ ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source
    rw [PartialDiffeomorph.trans_source]
    refine ⟨by rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source], ?_⟩
    change Φ x₀ ∈ (L.toPartialDiffeomorph (n := ∞)).toPartialEquiv.source
    rw [L.toPartialDiffeomorph_toPartialEquiv]; trivial
  let mkP : EuclideanSpace ℝ (Fin 2) → Cₛ^∞⟮I; E, fun y : U ↦ TangentSpace I y⟯ := fun v ↦
    ⟨fun y ↦ (tangentSpaceOpenEquiv (I := I) y).symm
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) I χ.symm (χ y.1) (0, v)),
      contMDiff_pullbackTangentFromTarget χ (0, v)⟩
  let E3 := mkP (EuclideanSpace.single 0 (1 : ℝ)); let E4 := mkP (EuclideanSpace.single 1 (1 : ℝ))
  let gU := g.restrictOpenTangentSpace U
  let sU := restrictSection U s; let lU := restrictSection U l
  let αU := restrictSection U α; let nU := restrictSection U n
  have htetU := isNullTetrad_restrict g U htet
  have htetU' := (isNullTetrad_iff gU sU lU αU nU).mp htetU
  let det34 : U → ℝ := fun y ↦
    gU y (αU y) (E3 y) * gU y (lU y) (E4 y) - gU y (αU y) (E4 y) * gU y (lU y) (E3 y)
  have hdet_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ det34 := by
    have hp : ∀ A B : Cₛ^∞⟮I; E, fun y : U ↦ TangentSpace I y⟯,
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : U ↦ gU y (A y) (B y)) := fun A B y ↦
      contMDiffAt_g_apply_local gU (A.contMDiff y) (B.contMDiff y)
    exact ((hp αU E3).mul (hp lU E4)).sub ((hp αU E4).mul (hp lU E3))
  let xTrans : U → EuclideanSpace ℝ (Fin 2) := fun y ↦ (χ y.1).2
  have hxTrans_sm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ xTrans :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).contDiff.contMDiff.comp
      (χ.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun y ↦ y.2)
  have hdx_apply : ∀ (y : U) (v : TangentSpace I y),
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y v =
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) χ y.1
          (tangentSpaceOpenEquiv (I := I) y v)).2 := by
    intro y v
    let pr2 := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    have hχd := (χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds y.2)).mdifferentiableAt (by simp)
    have hsnd := (pr2.contDiff.contMDiff (n := ∞)).mdifferentiableAt (x := χ y.1) (by simp)
    rw [show xTrans = (pr2 ∘ χ) ∘ Subtype.val from rfl, mfderiv_comp y (hsnd.comp y.1 hχd)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      mfderiv_comp y.1 hsnd hχd, pr2.mfderiv_eq, mfderiv_subtype_val]; rfl
  have hdx_ker : ∀ y : U, ∀ v : TangentSpace I y, tangentSpaceOpenEquiv (I := I) y v ∈ D y.1 →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y v = 0 := by
    intro y v hv
    have hyΦ : y.1 ∈ Φ.source := by
      have hy' : y.1 ∈ (Φ.trans (L.toPartialDiffeomorph (n := ∞))).source := y.2
      rw [PartialDiffeomorph.trans_source] at hy'; exact hy'.1
    have hye : y.1 ∈ e.source := by
      rwa [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source] at hyΦ
    have hvW : mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v) ∈ W := by
      rw [e.coe_toPartialDiffeomorphOfMemMaximalAtlas he, ← hflat y.1 hye]
      exact ⟨tangentSpaceOpenEquiv (I := I) y v, hv, rfl⟩
    have hΦd := (Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hyΦ)).mdifferentiableAt (by simp)
    have hLd := (L.contDiff.contMDiff (n := ∞)).mdifferentiableAt (x := Φ y.1) (by simp)
    have hχ_eq : (χ : M → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = L ∘ Φ := by
      funext z
      exact (congrFun (PartialDiffeomorph.coe_trans Φ (L.toPartialDiffeomorph (n := ∞))) z).trans
        (congrFun (congrArg PartialEquiv.toFun (L.toPartialDiffeomorph_toPartialEquiv (n := ∞)))
          (Φ z))
    rw [hdx_apply, hχ_eq, mfderiv_comp y.1 hLd hΦd, L.mfderiv_eq]
    change eT ((Submodule.prodEquivOfIsCompl W T hT).symm
      (mfderiv I 𝓘(ℝ, E) Φ y.1 (tangentSpaceOpenEquiv (I := I) y v))).2 = 0
    rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W T hT).mpr hvW, map_zero]
  have hdx_l : ∀ y : U, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y (lU y) = 0 := fun y ↦
    hdx_ker y (lU y) (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact
      Submodule.subset_span (Set.mem_insert _ _))
  have hdx_s : ∀ y : U, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y (sU y) = 0 := fun y ↦
    hdx_ker y (sU y) (by rw [tangentSpaceOpenEquiv_restrictSection, hD y.1]; exact
      Submodule.subset_span (by simp))
  have hdx_E : ∀ (ξ : EuclideanSpace ℝ (Fin 2)) (y : U),
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y (mkP ξ y) = ξ := fun ξ y ↦ by
    have h1 : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y (mkP ξ y) =
        ((mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) χ y.1)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) I χ.symm (χ y.1)
            (0, ξ))).2 := by
      rw [hdx_apply]; exact congrArg (fun u ↦ (mfderiv I
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) χ y.1 u).2)
        ((tangentSpaceOpenEquiv (I := I) y).apply_symm_apply _)
    exact h1.trans (congrArg Prod.snd (DFunLike.congr_fun (mfderiv_comp_symm_eq_id χ y.2) (0, ξ)))
  let dxCLM : Π y : U, TangentSpace I y →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun y ↦
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y
  let dxProj : Fin 2 → Π y : U, TangentSpace I y →L[ℝ] ℝ := fun i y ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp (dxCLM y)
  have hproj_l : ∀ (i : Fin 2) (y : U), dxProj i y (lU y) = 0 := fun i y ↦ by
    change (dxCLM y (lU y)) i = 0; rw [show dxCLM y (lU y) = 0 from hdx_l y]; rfl
  have hproj_s : ∀ (i : Fin 2) (y : U), dxProj i y (sU y) = 0 := fun i y ↦ by
    change (dxCLM y (sU y)) i = 0; rw [show dxCLM y (sU y) = 0 from hdx_s y]; rfl
  have hproj_3 : ∀ (i : Fin 2) (y : U), dxProj i y (E3 y) = if i = 0 then 1 else 0 := fun i y ↦ by
    change (dxCLM y (E3 y)) i = _; rw [show dxCLM y (E3 y) = _ from hdx_E _ y]; fin_cases i <;> simp
  have hproj_4 : ∀ (i : Fin 2) (y : U), dxProj i y (E4 y) = if i = 1 then 1 else 0 := fun i y ↦ by
    change (dxCLM y (E4 y)) i = _; rw [show dxCLM y (E4 y) = _ from hdx_E _ y]; fin_cases i <;> simp
  have hspan_top : ∀ y : U,
      Submodule.span ℝ ({lU y, sU y, E3 y, E4 y} : Set (TangentSpace I y)) = ⊤ := fun y ↦ by
    have hli : LinearIndependent ℝ ![lU y, sU y, E3 y, E4 y] :=
      Fintype.linearIndependent_iff.mpr fun c hc ↦ by
        have hc2 : c 2 = 0 := by
          simpa [Fin.sum_univ_four, map_add, map_smul, hproj_l, hproj_s, hproj_3, hproj_4] using
            congrArg (dxProj 0 y) hc
        have hc3 : c 3 = 0 := by
          simpa [Fin.sum_univ_four, map_add, map_smul, hproj_l, hproj_s, hproj_3, hproj_4] using
            congrArg (dxProj 1 y) hc
        simp only [Fin.sum_univ_four, hc2, hc3, zero_smul, add_zero] at hc
        have h01 := Fintype.linearIndependent_iff.mp
          (linearIndependent_l_s_of_isNullTetrad gU htetU y) ![c 0, c 1]
          (by simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hc)
        intro i; fin_cases i <;> [exact h01 0; exact h01 1; exact hc2; exact hc3]
    have hr := hli.span_eq_top_of_card_eq_finrank (by rw [TauCeti.finrank_tangentSpace, h4]; simp)
    have hrange : Set.range ![lU y, sU y, E3 y, E4 y] = {lU y, sU y, E3 y, E4 y} := by
      ext v; simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto
    rwa [← hrange]
  have honeForm : ∀ (y : U) (u : Cₛ^∞⟮I; E, fun z : U ↦ TangentSpace I z⟯)
      (hul : gU y (u y) (lU y) = 0) (hus : gU y (u y) (sU y) = 0) (v : TangentSpace I y),
      gU y (u y) v = gU y (u y) (E3 y) * dxProj 0 y v + gU y (u y) (E4 y) * dxProj 1 y v := by
    intro y u hul hus v
    have hv_mem : v ∈ Submodule.span ℝ ({lU y, sU y, E3 y, E4 y} : Set (TangentSpace I y)) :=
      (hspan_top y) ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by simp only [map_add, ha, hb]; ring)
      (fun r a _ ha ↦ by simp only [map_smul, smul_eq_mul, ha]; ring) hv_mem
    rintro w (rfl | rfl | rfl | rfl)
    · rw [hul, hproj_l 0 y, hproj_l 1 y]; ring
    · rw [hus, hproj_s 0 y, hproj_s 1 y]; ring
    · rw [hproj_3 0 y, hproj_3 1 y]; norm_num
    · rw [hproj_4 0 y, hproj_4 1 y]; norm_num
  let dxPair : Π y : U, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ := fun y ↦
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (dxProj 0 y))
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ (0 : Fin 1) (dxProj 1 y))
  have hwedge_eq : ∀ y : U,
      (SmoothForm.wedge (flatForm gU αU) (flatForm gU lU)).1 y = det34 y • dxPair y := fun y ↦ by
    have hαl := (gU.apply_comm y (αU y) (lU y)).trans (htetU' y).2.2.2.2.2.2.2.2.1
    have hαs := (gU.apply_comm y (αU y) (sU y)).trans (htetU' y).2.2.2.2.2.2.1
    have hll := (htetU' y).2.2.2.1
    have hls := (gU.apply_comm y (lU y) (sU y)).trans (htetU' y).2.2.2.2.2.1
    ext w; have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw, SmoothForm.wedge_apply_one_one, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.pairedWedge_apply_one_one, flatForm_apply, flatForm_apply,
      flatForm_apply, flatForm_apply]
    simp only [Matrix.cons_val_zero, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousLinearMap.mul_apply', smul_eq_mul]
    rw [honeForm y αU hαl hαs (w 0), honeForm y αU hαl hαs (w 1),
      honeForm y lU hll hls (w 0), honeForm y lU hll hls (w 1)]; dsimp only [det34]; ring
  have hdet_ne : ∀ y : U, det34 y ≠ 0 := fun y h0 ↦ by
    have heval := congrArg (fun η : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ ↦ η ![αU y, nU y])
      (hwedge_eq y)
    rw [h0, zero_smul, SmoothForm.wedge_apply_one_one, flatForm_apply, flatForm_apply,
      flatForm_apply, flatForm_apply] at heval; simp only [Matrix.cons_val_zero] at heval
    rw [(htetU' y).2.1, (gU.apply_comm y (lU y) (nU y)).trans (htetU' y).2.2.1,
      (htetU' y).2.2.2.2.2.2.2.2.2, (htetU' y).2.2.2.2.2.2.2.2.1] at heval; norm_num at heval
  let κ : U → ℝ := fun y ↦ (det34 y)⁻¹
  have hκ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ κ := hdet_sm.inv₀ hdet_ne
  have hκ_nz : ∀ y : U, κ y ≠ 0 := fun y ↦ inv_ne_zero (hdet_ne y)
  refine ⟨U, hx₀U, xTrans, κ, hxTrans_sm, fun y ξ ↦ ⟨mkP ξ y, hdx_E ξ y⟩, hκ_sm, hκ_nz,
    fun y ↦ ⟨hdx_l y, hdx_s y⟩, fun u hu ↦ ?_⟩
  let F : SmoothForm I U ℝ 2 := SmoothForm.mpullback xTrans hxTrans_sm (baseTwoForm u hu)
  have hF_apply : ∀ y : U, F.1 y = (u (xTrans y) * κ y) •
      (SmoothForm.wedge (flatForm gU αU) (flatForm gU lU)).1 y := fun y ↦ by
    have hkw : κ y • (SmoothForm.wedge (flatForm gU αU) (flatForm gU lU)).1 y = dxPair y := by
      rw [hwedge_eq y, smul_smul]; dsimp only [κ]; rw [inv_mul_cancel₀ (hdet_ne y), one_smul]
    rw [mul_smul, hkw]; ext w; rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    dsimp only [baseTwoForm, dxPair]
    rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    conv_rhs => rw [hw, ContinuousAlternatingMap.pairedWedge_apply_one_one]
    have hmw : (⇑(NormedSpace.fromTangentSpace (xTrans y)).toContinuousLinearMap ∘
        fun i : Fin 2 ↦ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) xTrans y (w i)) =
        ![dxCLM y (w 0), dxCLM y (w 1)] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hmw, ContinuousAlternatingMap.pairedWedge_apply_one_one]; rfl
  have hF_cl : F.IsClosed :=
    (SmoothForm.isClosed_of_finrank_le (by simp) (baseTwoForm u hu)).mpullback xTrans hxTrans_sm
  have hF_null : ∀ y : U, IsNullEMFieldAt gU F y := fun y ↦
    isNullEMFieldAt_of_smul_wedge_flat gU αU lU F (fun z ↦ u (xTrans z) * κ z) hF_apply
      (htetU' y).2.2.2.1 ((gU.apply_comm y (αU y) (lU y)).trans (htetU' y).2.2.2.2.2.2.2.2.1)
  have hψ_sm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z : U ↦ u (xTrans z) * κ z) :=
    (hu.contMDiff.comp hxTrans_sm).mul hκ_sm
  have hF_ff : IsForceFreeEMField gU (o.restrict U) h4 F := by
    rw [isForceFreeEMField_iff]; intro y; rw [isForceFreeEMFieldAt_iff]; intro v
    rw [f_emCurrentVec_eq_of_isClosed gU (o.restrict U) h4 htetU
      (isNullGeodesicField_restrict g U hgeod) _ hψ_sm F hF_apply hF_cl y v,
      (admitsEquipartition_iff gU lU sU αU).mp (admitsEquipartition_restrict g U heq) y,
      sub_self, mul_zero, zero_mul]
  refine ⟨F, hF_apply, hF_cl, hF_null, hF_ff, fun hunz ↦ (isNullForceFreeSolution_iff _ _ _ _).mpr
    ⟨hF_cl, hF_null, hF_ff, fun y ↦ finrank_ker_smul_wedge_flat_eq_two gU h4 htetU F _
      hF_apply y (mul_ne_zero (hunz y) (hκ_nz y))⟩⟩

end FrobeniusLocalFFE

/-! ### 3. Flowbox Integration and Theorem 4 (`involthem`) -/
section TheoremFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Distinctness criterion for two rotated transverse directions `rotatedSFun s α Θ₁` and
`rotatedSFun s α Θ₂` to span the same 2-plane with `l` at `x`. -/
theorem rotatedSFun_span_eq_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (Θ₁ Θ₂ : M → ℝ) (x : M) :
    Submodule.span ℝ {l x, rotatedSFun s α Θ₁ x} =
        Submodule.span ℝ {l x, rotatedSFun s α Θ₂ x} ↔ Real.sin (Θ₁ x - Θ₂ x) = 0 := by
  let sc := rotatedS s α (fun _ ↦ Θ₂ x) contMDiff_const
  let ac := rotatedAlpha s α (fun _ ↦ Θ₂ x) contMDiff_const
  have htet₂ := isNullTetrad_rotatedFrame g htet (fun _ ↦ Θ₂ x) contMDiff_const
  have htet' := (isNullTetrad_iff g s l α n).mp htet x
  have htet₂' := (isNullTetrad_iff g sc l ac n).mp htet₂ x
  have hαs : g x (α x) (s x) = 0 := (g.apply_comm x (α x) (s x)).trans htet'.2.2.2.2.2.2.1
  have hg_sh_ah : g x (rotatedSFun s α Θ₁ x) (ac x) = Real.sin (Θ₁ x - Θ₂ x) := by
    rw [rotatedSFun_apply, rotatedAlpha_apply]; simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htet'.1, htet'.2.1, htet'.2.2.2.2.2.2.1, hαs, mul_zero, add_zero, zero_add]
    rw [Real.sin_sub]; ring
  have hg_sh_sh : g x (rotatedSFun s α Θ₁ x) (sc x) = Real.cos (Θ₁ x - Θ₂ x) := by
    rw [rotatedSFun_apply, rotatedS_apply]; simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htet'.1, htet'.2.1, htet'.2.2.2.2.2.2.1, hαs, mul_zero, add_zero, zero_add]
    rw [Real.cos_sub]; ring
  have hexp := tetrad_expand g h4 htet₂ x (rotatedSFun s α Θ₁ x)
  have h_l : g x (rotatedSFun s α Θ₁ x) (l x) = 0 := by
    rw [rotatedSFun_apply]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      htet'.2.2.2.2.2.1, (g.apply_comm x (α x) (l x)).trans htet'.2.2.2.2.2.2.2.2.1, mul_zero,
      add_zero]
  have h_n : g x (rotatedSFun s α Θ₁ x) (n x) = 0 := by
    rw [rotatedSFun_apply]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      htet'.2.2.2.2.2.2.2.1, htet'.2.2.2.2.2.2.2.2.2, mul_zero, add_zero]
  have hsc_eq : sc x = rotatedSFun s α Θ₂ x := by rw [rotatedS_apply, rotatedSFun_apply]
  rw [hg_sh_sh, hg_sh_ah, h_n, h_l, zero_smul, sub_zero, zero_smul, sub_zero, hsc_eq] at hexp
  refine ⟨fun heq ↦ ?_, fun hsin ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
      (heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [← hg_sh_ah, ← hab, ← hsc_eq]; simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, htet₂'.2.2.2.2.2.2.2.2.1, htet₂'.2.2.2.2.2.2.1, mul_zero, add_zero]
  · rw [hsin, zero_smul, add_zero] at hexp
    have hcs2 : Real.cos (Θ₁ x - Θ₂ x) * Real.cos (Θ₁ x - Θ₂ x) = 1 := by
      have h1 := Real.cos_sq_add_sin_sq (Θ₁ x - Θ₂ x); rw [hsin] at h1; nlinarith
    have hexp2 : rotatedSFun s α Θ₂ x = Real.cos (Θ₁ x - Θ₂ x) • rotatedSFun s α Θ₁ x := by
      rw [hexp, smul_smul, hcs2, one_smul]
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro v (rfl | rfl)
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hexp]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hexp2]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

omit [I.Boundaryless] in
/-- Smoothness of the negative transverse precession rate $-\Gamma_l$ on any open domain `W`. -/
theorem contMDiff_neg_precessionRate (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (W : Opens M) (s l α : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : W ↦ -transversePrecessionRate (g.restrictOpenTangentSpace W)
      (restrictSection W l) (restrictSection W s) (restrictSection W α) x) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let br : Cₛ^∞⟮I; E, fun x : W ↦ TangentSpace I x⟯ := ⟨mlieBracket I (restrictSection W l)
    (restrictSection W s), VectorField.contMDiff_mlieBracket (restrictSection W l).contMDiff
      (restrictSection W s).contMDiff⟩
  exact ContMDiff.neg fun y ↦ contMDiffAt_g_apply_local (g.restrictOpenTangentSpace W)
    (br.contMDiff y) ((restrictSection W α).contMDiff y)

/-- Predicate asserting that a flowbox chart `T` for `l` generates, for every smooth 3-variable
$\tilde{\Theta} : \mathbb{R}^3 \to \mathbb{R}$, a smooth rank-2 null field sheet foliation via
$\Theta = T.\mathrm{solveOn}(-\Gamma_l|_W, \tilde{\Theta})$ with $l(\Theta) = -\Gamma_l$, together
with a local 2-variable family of null force-free fields around every point of `T.W`. -/
def GeneratesFlowboxNullFFEFamily (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (T : FlowboxTransportChart (I := I) l) : Prop :=
  let gW := g.restrictOpenTangentSpace T.W; let sW := restrictSection T.W s
  let lW := restrictSection T.W l; let αW := restrictSection T.W α; let nW := restrictSection T.W n
  let negGamma : T.W → ℝ := fun x ↦ -transversePrecessionRate gW lW sW αW x
  ∀ (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde),
    let Θ : T.W → ℝ := T.solveOn negGamma Θtilde
    have hΘ_sm := (T.solveOn_smooth_and_deriv (contMDiff_neg_precessionRate g T.W s l α)
      Θtilde hΘ).1
    let sh := rotatedS sW αW Θ hΘ_sm; let ah := rotatedAlpha sW αW Θ hΘ_sm
    let Dhat : Π x : T.W, Submodule ℝ (TangentSpace I x) := fun x ↦ Submodule.span ℝ {lW x, sh x}
    (∀ x : T.W, mvfderiv I Θ x (lW x) = negGamma x) ∧
      IsNullFieldSheetFoliation gW Dhat sh lW ah nW ∧
      (∃ ℱ : TauCeti.Foliation I ∞ T.W 2, IsNullFoliation gW ℱ ∧
        ∀ x : T.W, ℱ.distribution x = Dhat x) ∧
      (∀ y₀ : T.W, AdmitsLocalTwoVarNullFFEFamily gW (o.restrict T.W) h4 sh lW ah y₀)

omit [I.Boundaryless] in
@[simp, grind =]
theorem generatesFlowboxNullFFEFamily_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    (s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (T : FlowboxTransportChart (I := I) l) :
    GeneratesFlowboxNullFFEFamily g o h4 s l α n T ↔
      let gW := g.restrictOpenTangentSpace T.W; let sW := restrictSection T.W s
      let lW := restrictSection T.W l; let αW := restrictSection T.W α
      let nW := restrictSection T.W n
      let negGamma : T.W → ℝ := fun x ↦ -transversePrecessionRate gW lW sW αW x
      ∀ (Θtilde : EuclideanSpace ℝ (Fin 3) → ℝ) (hΘ : ContDiff ℝ ∞ Θtilde),
        let Θ : T.W → ℝ := T.solveOn negGamma Θtilde
        have hΘ_sm := (T.solveOn_smooth_and_deriv (contMDiff_neg_precessionRate g T.W s l α)
          Θtilde hΘ).1
        let sh := rotatedS sW αW Θ hΘ_sm; let ah := rotatedAlpha sW αW Θ hΘ_sm
        let Dhat : Π x : T.W, Submodule ℝ (TangentSpace I x) :=
          fun x ↦ Submodule.span ℝ {lW x, sh x}
        (∀ x : T.W, mvfderiv I Θ x (lW x) = negGamma x) ∧
          IsNullFieldSheetFoliation gW Dhat sh lW ah nW ∧
          (∃ ℱ : TauCeti.Foliation I ∞ T.W 2, IsNullFoliation gW ℱ ∧
            ∀ x : T.W, ℱ.distribution x = Dhat x) ∧
          (∀ y₀ : T.W, AdmitsLocalTwoVarNullFFEFamily gW (o.restrict T.W) h4 sh lW ah y₀) := by rfl

/-- Transport integration theorem: if `l` is a null geodesic congruence and `(s, l, α, n)` is a
smooth null tetrad admitting uniform equipartition of null mean curvature, then around every `x₀`
there exists a `FlowboxTransportChart` `T` (`x₀ ∈ T.W`, `T.Ψ x₀ 0 = T.c₀`) satisfying
`GeneratesFlowboxNullFFEFamily g o h4 s l α n T`. -/
theorem theorem4_involthem (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (hunif : AdmitsUniformEquipartition g l s α) (x₀ : M) :
    ∃ (T : FlowboxTransportChart (I := I) l),
      x₀ ∈ T.W ∧ T.Ψ x₀ 0 = T.c₀ ∧ GeneratesFlowboxNullFFEFamily g o h4 s l α n T := by
  obtain ⟨T, hx₀T, hslice⟩ :=
    exists_flowboxTransportChart h4 l (((isNullGeodesicField_iff g l).mp hgeod x₀).2.1)
  refine ⟨T, hx₀T, hslice, ?_⟩; rw [generatesFlowboxNullFFEFamily_iff]
  intro gW sW lW αW nW negGamma Θtilde hΘ Θ hΘ_sm sh ah Dhat
  have htetW := isNullTetrad_restrict g T.W htet
  have hgeodW := isNullGeodesicField_restrict g T.W hgeod
  have hunifW := admitsUniformEquipartition_restrict g T.W hunif
  have hderiv : ∀ x : T.W, mvfderiv I Θ x (lW x) = negGamma x := fun x ↦ by
    have hsolve :=
      (T.solveOn_smooth_and_deriv (contMDiff_neg_precessionRate g T.W s l α) Θtilde hΘ).2 x
    rwa [← restrictSection_eq_mpullback T.W l x] at hsolve
  have hinv_rot := (rotated_involutive_iff_transport gW h4 htetW hgeodW hunifW Θ hΘ_sm).mpr hderiv
  have htet_rot := isNullTetrad_rotatedFrame gW htetW Θ hΘ_sm
  have heq_rot : AdmitsEquipartition gW lW sh ah := by
    rw [admitsEquipartition_iff]; intro x
    have hunif' := (admitsUniformEquipartition_iff gW lW sW αW).mp hunifW
    have hdiff := rotated_cov_diag_diff_eq gW lW sW αW x (Θ x)
    rw [((admitsEquipartition_iff gW lW sW αW).mp hunif'.1) x, sub_self, mul_zero, zero_add,
      hunif'.2 x, mul_zero] at hdiff
    rw [rotatedS_apply, rotatedAlpha_apply]; exact sub_eq_zero.mp hdiff
  have hframe_rot : IsFoliationAdaptedFrame gW Dhat sh lW ah nW :=
    (isFoliationAdaptedFrame_iff gW Dhat sh lW ah nW).mpr ⟨htet_rot, hgeodW, fun _ ↦ rfl, hinv_rot⟩
  have hfs_rot : IsNullFieldSheetFoliation gW Dhat sh lW ah nW :=
    (isNullFieldSheetFoliation_iff gW Dhat sh lW ah nW).mpr ⟨hframe_rot, heq_rot⟩
  exact ⟨hderiv, hfs_rot, ⟨foliationOfAdaptedFrame gW hframe_rot,
      isNullFoliation_foliationOfAdaptedFrame gW hframe_rot,
      foliationOfAdaptedFrame_distribution gW hframe_rot⟩,
    admitsLocalTwoVarNullFFEFamily_of_isNullFieldSheetFoliation gW (o.restrict T.W) h4 hfs_rot⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Distinctness of generated null field sheet foliations modulo integer multiples of $\pi$. -/
theorem theorem4_distinct_foliations (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (T : FlowboxTransportChart (I := I) l)
    (Θtilde₁ Θtilde₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W) :
    let gW := g.restrictOpenTangentSpace T.W; let sW := restrictSection T.W s
    let lW := restrictSection T.W l; let αW := restrictSection T.W α
    let negGamma : T.W → ℝ := fun y ↦ -transversePrecessionRate gW lW sW αW y
    Submodule.span ℝ {lW x, rotatedSFun sW αW (T.solveOn negGamma Θtilde₁) x} =
        Submodule.span ℝ {lW x, rotatedSFun sW αW (T.solveOn negGamma Θtilde₂) x} ↔
      Real.sin (Θtilde₁ (T.transCoords x) - Θtilde₂ (T.transCoords x)) = 0 := by
  intro gW sW lW αW negGamma
  rw [rotatedSFun_span_eq_iff gW h4 (isNullTetrad_restrict g T.W htet), T.solveOn_sub_solveOn]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Non-multiple-of-$\pi$ corollary of `theorem4_distinct_foliations`. -/
theorem theorem4_distinct_foliations_of_not_int_mul_pi
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (T : FlowboxTransportChart (I := I) l)
    (Θtilde₁ Θtilde₂ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : T.W)
    (hne : ∀ k : ℤ, Θtilde₁ (T.transCoords x) - Θtilde₂ (T.transCoords x) ≠ k * Real.pi) :
    let gW := g.restrictOpenTangentSpace T.W; let sW := restrictSection T.W s
    let lW := restrictSection T.W l; let αW := restrictSection T.W α
    let negGamma : T.W → ℝ := fun y ↦ -transversePrecessionRate gW lW sW αW y
    Submodule.span ℝ {lW x, rotatedSFun sW αW (T.solveOn negGamma Θtilde₁) x} ≠
      Submodule.span ℝ {lW x, rotatedSFun sW αW (T.solveOn negGamma Θtilde₂) x} := by
  intro gW sW lW αW negGamma heq
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp
    ((theorem4_distinct_foliations g h4 htet T Θtilde₁ Θtilde₂ x).mp heq)
  exact hne k hk.symm

end TheoremFour
end Papers.arxiv_2603_14046
end
