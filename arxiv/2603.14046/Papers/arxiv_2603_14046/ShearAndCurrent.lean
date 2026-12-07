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

public import PaperLib.Geometry.Lorentzian.CoordSpacetime
public import Papers.arxiv_2603_14046.Involutivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Role of the Shear Tensor, Current Alignment, and Construction Flowchart (Sections 3.3--3.4)

This module formalizes, under standard Lean axioms, Sections 3.3--3.4 and Figure 2 of Govind
Menon and Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic Fields*,
`arXiv:2603.14046v1`, together with a genuine cylindrical Minkowski counterexample witnessing the
tacit equipartition hypothesis of Theorem 6:
* **Corollary 2** (`corollary2_equipartition_iff_shear_pullback_zero`,
  `corollary2_equipartition_iff_foliation_shear_zero`), **Theorem 5**
  (`theorem5_shearFree_of_tetrad`, `theorem5_shearFree_of_congruence_any_local_tetrad`,
  `theorem5_shearFree_of_congruence`), and **Theorem 6 + Counterexample**
  (`g_mlieBracket_alpha_l_eq_zero`, `g_mlieBracket_alpha_l_s_eq`,
  `l_alpha_involutive_iff_cross_zero`, `theorem6_shearFree_iff_l_alpha_involutive`,
  `errata_theorem6_cylindrical_counterexample`).
* **Theorem 7 + Vacuum Necessity** (`mextDeriv_flatForm_s_l_alpha`,
  `emCurrentVec_eq_of_isClosed_forceFree`, `emCurrentVec_mem_span_l_iff_isShearFree`,
  `theorem7_current_along_l_iff_shearFree`, `isShearFree_of_isVacuum_null`) and **Figure 2**
  (`flowchart_nonShearFree_candidate_dichotomy`,
  `flowchart_no_nullFieldSheetFoliation_of_neither_involutive`).

## Source correspondence
* `Arxiv_macro.tex`: Section 3.3 (Eq. (11), lines 538--541; Corollary 2, lines 545--550;
  Theorem 5, lines 555--557; Theorem 6, lines 561--575) and Section 3.4 (Theorem 7, lines 621--638;
  Figure 2, lines 662--731).
-/

public section

open Bundle Filter Lorentzian Module Set TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology
noncomputable section

namespace Papers.arxiv_2603_14046

/-! ### 1. Shear Pullback, Shear-Free Generation, Complementary Involutivity, Current & Flowchart -/
section ManifoldResults

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- For a foliation-adapted frame `(s, l, α, n)` of `D`, equipartition of null mean curvature holds
iff `nullShearTensor g l s α` vanishes on all tangent vectors to `D`. -/
theorem corollary2_equipartition_iff_shear_pullback_zero
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    AdmitsEquipartition g l s α ↔
      ∀ x (v₁ v₂ : TangentSpace I x), v₁ ∈ D x → v₂ ∈ D x →
        nullShearTensor g l s α x v₁ v₂ = 0 := by
  obtain ⟨htet, _, hD, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  rw [admitsEquipartition_iff]; refine ⟨fun heq x v₁ v₂ hv₁ hv₂ ↦ ?_, fun h x ↦ ?_⟩
  · rw [hD x] at hv₁ hv₂
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hv₁
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hv₂
    obtain ⟨_, _, _, _, _, _, hsα, _, hlα, _⟩ := htet' x
    have hexp := nullShearTensor_eq_tetrad g l s α x (a₁ • l x + b₁ • s x) (a₂ • l x + b₂ • s x)
    have hα_orth : ∀ a b : ℝ, g x (α x) (a • l x + b • s x) = 0 := fun a b ↦ by
      simp only [map_add, map_smul, smul_eq_mul, (g.apply_comm x (α x) (l x)).trans hlα,
        (g.apply_comm x (α x) (s x)).trans hsα, mul_zero, add_zero]
    simp only [heq x, sub_self, zero_mul, hα_orth, mul_zero, add_zero] at hexp; linarith
  · obtain ⟨hss, _, _, _, _, _, hsα, _, _, _⟩ := htet' x
    have hsD : s x ∈ D x := by rw [hD x]; exact Submodule.subset_span (by simp)
    have hexp := nullShearTensor_eq_tetrad g l s α x (s x) (s x)
    simp only [h x (s x) (s x) hsD hsD, mul_zero, hss,
      (g.apply_comm x (α x) (s x)).trans hsα] at hexp; linarith

/-- Formulation of `corollary2_equipartition_iff_shear_pullback_zero` on the tangent distribution
of `foliationOfAdaptedFrame g hframe`. -/
theorem corollary2_equipartition_iff_foliation_shear_zero
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    AdmitsEquipartition g l s α ↔ ∀ x (v₁ v₂ : TangentSpace I x),
      v₁ ∈ (foliationOfAdaptedFrame g hframe).distribution x →
      v₂ ∈ (foliationOfAdaptedFrame g hframe).distribution x →
      nullShearTensor g l s α x v₁ v₂ = 0 := by
  simp_rw [foliationOfAdaptedFrame_distribution g hframe]
  exact corollary2_equipartition_iff_shear_pullback_zero g hframe

/-- Shear-free generation in a smooth null tetrad `(s, l, α, n)`: around every `x₀ : M` there exists
a flowbox chart generating the 3-variable foliation family and 2-variable null FFE families. -/
theorem theorem5_shearFree_of_tetrad [I.Boundaryless] (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l)
    (hshear : IsShearFree g l s α) (x₀ : M) :
    ∃ (T : FlowboxTransportChart (I := I) l),
      x₀ ∈ T.W ∧ T.Ψ x₀ 0 = T.c₀ ∧ GeneratesFlowboxNullFFEFamily g o h4 s l α n T :=
  theorem4_involthem g o h4 htet hgeod ((admitsUniformEquipartition_iff_isShearFree g htet).mpr
    hshear) x₀

/-- Local tetrad universality for shear-free null geodesic congruences: on a 4D Lorentzian manifold
of signature `(3, 1)`, every local smooth null tetrad completion generates the flowbox families. -/
theorem theorem5_shearFree_of_congruence_any_local_tetrad [I.Boundaryless]
    (hg : IsLorentzianMetric 3 g) (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {l : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯} (hgeod : IsNullGeodesicField g l)
    (hshear : IsShearFreeNullCongruence g l) (U₀ : Opens M) {x₀ : M} (hx₀ : x₀ ∈ U₀)
    {s₀ α₀ n₀ : Cₛ^∞⟮I; E, fun y : U₀ ↦ TangentSpace I y⟯}
    (htet₀ : IsNullTetrad (g.restrictOpenTangentSpace U₀) s₀ (restrictSection U₀ l) α₀ n₀) :
    ∃ (T : FlowboxTransportChart (I := I) (restrictSection U₀ l)),
      (⟨x₀, hx₀⟩ : U₀) ∈ T.W ∧ T.Ψ ⟨x₀, hx₀⟩ 0 = T.c₀ ∧
      GeneratesFlowboxNullFFEFamily (g.restrictOpenTangentSpace U₀) (o.restrict U₀) h4
        s₀ (restrictSection U₀ l) α₀ n₀ T :=
  theorem5_shearFree_of_tetrad (g.restrictOpenTangentSpace U₀) (o.restrict U₀) h4 htet₀
    (isNullGeodesicField_restrict g U₀ hgeod)
    (((isShearFreeNullCongruence_iff_forall g hg h4 l hgeod).mp hshear) U₀ s₀ α₀ n₀ htet₀) ⟨x₀, hx₀⟩

/-- Intrinsic frame-independent shear-free generation theorem: on a 4D Lorentzian manifold `(M, g)`
of signature `(3, 1)`, given only a shear-free null geodesic congruence `l` and `x₀ : M`, there
exist a local smooth null tetrad completion and a flowbox chart generating the families. -/
theorem theorem5_shearFree_of_congruence [I.Boundaryless]
    (hg : IsLorentzianMetric 3 g) (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {l : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hgeod : IsNullGeodesicField g l) (hshear : IsShearFreeNullCongruence g l) (x₀ : M) :
    ∃ (U₀ : Opens M) (hx₀ : x₀ ∈ U₀) (s₀ α₀ n₀ : Cₛ^∞⟮I; E, fun y : U₀ ↦ TangentSpace I y⟯)
      (T : FlowboxTransportChart (I := I) (restrictSection U₀ l)),
      IsNullTetrad (g.restrictOpenTangentSpace U₀) s₀ (restrictSection U₀ l) α₀ n₀ ∧
      (⟨x₀, hx₀⟩ : U₀) ∈ T.W ∧ T.Ψ ⟨x₀, hx₀⟩ 0 = T.c₀ ∧
      GeneratesFlowboxNullFFEFamily (g.restrictOpenTangentSpace U₀) (o.restrict U₀) h4
        s₀ (restrictSection U₀ l) α₀ n₀ T := by
  obtain ⟨U₀, hx₀, s₀, α₀, n₀, htet₀⟩ :=
    exists_nullTetrad_near_of_isNullGeodesicField g hg h4 l hgeod x₀
  obtain ⟨T, hx₀T, hslice, hgen⟩ :=
    theorem5_shearFree_of_congruence_any_local_tetrad g hg o h4 hgeod hshear U₀ hx₀ htet₀
  exact ⟨U₀, hx₀, s₀, α₀, n₀, T, htet₀, hx₀T, hslice, hgen⟩

omit [FiniteDimensional ℝ E] in
private theorem isNullTetrad_alpha_neg_s {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) : IsNullTetrad g α l (-s) n := by
  rw [isNullTetrad_iff] at htet ⊢; intro x
  obtain ⟨hss, hαα, hnl, hll, hnn, hsl, hsα, hsn, hlα, hαn⟩ := htet x
  refine ⟨hαα, ?_, hnl, hll, hnn, (g.apply_comm x (α x) (l x)).trans hlα, ?_, hαn, ?_, ?_⟩ <;>
    simp [g.apply_comm x (α x) (s x), g.apply_comm x (l x) (s x), hsα, hsl, hsn, hss]

private theorem mlieBracket_swap_eq_neg (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X Y : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    mlieBracket I Y X x = -mlieBracket I X Y x := by
  rw [← leviCivita_torsionFree g Y X x, ← leviCivita_torsionFree g X Y x, neg_sub]

private theorem g_leviCivita_s_l_alpha_of_adapted {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x : M) :
    g x (g.leviCivitaConnection s x (l x)) (α x) =
      g x (g.leviCivitaConnection l x (s x)) (α x) := by
  obtain ⟨htet, _, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have htet' := (isNullTetrad_iff g s l α n).mp htet x
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp
    (mlieBracket_l_s_mem_of_isFoliationAdaptedFrame g hframe x)
  have hls_α : g x (mlieBracket I l s x) (α x) = 0 := by
    rw [← hab]; simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      htet'.2.2.2.2.2.2.2.2.1, htet'.2.2.2.2.2.2.1, mul_zero, add_zero]
  rw [← leviCivita_torsionFree g l s x, map_sub, sub_apply] at hls_α; linarith

/-- Orthogonal bracket vanishing $g([\alpha, l], l) = 0$ for a smooth null tetrad `(s, l, α, n)`
with affinely parameterized null geodesic `l`. -/
theorem g_mlieBracket_alpha_l_eq_zero {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l) (x : M) :
    g x (mlieBracket I α l x) (l x) = 0 := by
  rw [mlieBracket_swap_eq_neg g l α x, map_neg, neg_apply, neg_eq_zero]
  exact g_mlieBracket_null_eq_zero g l α
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.1)
    (fun y ↦ ((isNullGeodesicField_iff g l).mp hgeod y).2.2)
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.2.2.1) x

/-- On a foliation-adapted frame `(s, l, α, n)`, involutivity of `(l, s)` implies
$g([\alpha, l], s) = g(\nabla_\alpha l, s) + g(\nabla_s l, \alpha)$. -/
theorem g_mlieBracket_alpha_l_s_eq {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x : M) :
    g x (mlieBracket I α l x) (s x) =
      g x (g.leviCivitaConnection l x (α x)) (s x) +
        g x (g.leviCivitaConnection l x (s x)) (α x) := by
  obtain ⟨htet, _, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [← leviCivita_torsionFree g α l x, map_sub, sub_apply]
  have hsα_l := g_leviCivita_add_symm_eq_zero_of_ortho g s α
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.1) x (l x)
  rw [g.apply_comm x (s x) (g.leviCivitaConnection α x (l x))] at hsα_l
  linarith [g_leviCivita_s_l_alpha_of_adapted g hframe x]

/-- On a 4D foliation-adapted frame `(s, l, α, n)`, involutivity of `span{l, α}` holds iff the
symmetric cross-shear $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s) = 0$ vanishes on `M`. -/
theorem l_alpha_involutive_iff_cross_zero (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) :
    IsInvolutiveDistribution I (fun x ↦ Submodule.span ℝ {l x, α x}) ↔
      ∀ x : M, g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x) = 0 := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  rw [isInvolutiveDistribution_of_isNullTetrad_iff g (isNullTetrad_alpha_neg_s g htet)
    (fun _ ↦ rfl)]
  refine forall_congr' fun x ↦ ⟨fun hmem ↦ ?_, fun hcross ↦ ?_⟩
  · obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem
    have h0 : g x (mlieBracket I α l x) (s x) = 0 := by
      rw [mlieBracket_swap_eq_neg g l α x, ← hab, map_neg, neg_apply, neg_eq_zero]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
        (g.apply_comm x (l x) (s x)).trans (htet' x).2.2.2.2.2.1,
        (g.apply_comm x (α x) (s x)).trans (htet' x).2.2.2.2.2.2.1, mul_zero, add_zero]
    linarith [g_mlieBracket_alpha_l_s_eq g hframe x, h0]
  · have hexp := tetrad_expand g h4 htet x (mlieBracket I l α x)
    have hl0 : g x (mlieBracket I l α x) (l x) = 0 := by
      rw [mlieBracket_swap_eq_neg g α l x, map_neg, neg_apply,
        g_mlieBracket_alpha_l_eq_zero g htet hgeod x, neg_zero]
    have hs0 : g x (mlieBracket I l α x) (s x) = 0 := by
      rw [mlieBracket_swap_eq_neg g α l x, map_neg, neg_apply,
        g_mlieBracket_alpha_l_s_eq g hframe x]; linarith
    simp only [hs0, hl0, zero_smul, sub_zero, zero_sub] at hexp; rw [hexp]
    exact Submodule.add_mem _
      (Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Sharp complementary involutivity criterion for a null field sheet foliation: if `(s, l, α, n)`
is adapted to a null field sheet foliation `D`, then `l` is shear-free iff `span{l, α}` is also
involutive. -/
theorem theorem6_shearFree_iff_l_alpha_involutive (h4 : Module.finrank ℝ E = 4)
    {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hfs : IsNullFieldSheetFoliation g D s l α n) :
    IsShearFree g l s α ↔ IsInvolutiveDistribution I (fun x ↦ Submodule.span ℝ {l x, α x}) := by
  obtain ⟨hframe, heq⟩ := (isNullFieldSheetFoliation_iff g D s l α n).mp hfs
  obtain ⟨htet, _, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [← admitsUniformEquipartition_iff_isShearFree g htet, admitsUniformEquipartition_iff,
    ← l_alpha_involutive_iff_cross_zero g h4 hframe]
  exact ⟨And.right, fun hinv ↦ ⟨heq, hinv⟩⟩

/-- On a foliation-adapted frame `(s, l, α, n)`, evaluating $d(s^\flat)$ on `(l, α)` yields the
symmetric cross-shear $g(\nabla_s l, \alpha) + g(\nabla_\alpha l, s)$. -/
theorem mextDeriv_flatForm_s_l_alpha {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n) (x : M) :
    mextDeriv (flatForm g s).1 x ![l x, α x] =
      g x (g.leviCivitaConnection l x (s x)) (α x) +
        g x (g.leviCivitaConnection l x (α x)) (s x) := by
  obtain ⟨htet, _, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  rw [mextDeriv_flatForm_apply g s l α x]
  have hsl_α := g_leviCivita_add_symm_eq_zero_of_ortho g s l
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.1) x (α x)
  rw [g.apply_comm x (s x) (g.leviCivitaConnection l x (α x))] at hsl_α
  linarith [g_leviCivita_s_l_alpha_of_adapted g hframe x]

private theorem emCurrentForm_s_eq_of_isClosed (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hclosed : F.IsClosed) (hψnz : ∀ x, ψ x ≠ 0) (x : M) :
    (emCurrentForm g o h4 F).1 x ![s x] = -ψ x * (g x (g.leviCivitaConnection l x (s x)) (α x) +
      g x (g.leviCivitaConnection l x (α x)) (s x)) := by
  have hd0 : mextDeriv F.1 x ![s x, l x, n x] = 0 := by
    rw [(SmoothForm.isClosed_def F).mp hclosed]; simp
  have hd_exp := (mextDeriv_wedge_flat_tetrad g htet hgeod ψ hψ F hF x).1; rw [hd0] at hd_exp
  have h_sl_add := (mul_eq_zero.mp hd_exp.symm).resolve_left (hψnz x)
  have hsα_orth := g_leviCivita_add_symm_eq_zero_of_ortho g s α
    (fun y ↦ ((isNullTetrad_iff g s l α n).mp htet y).2.2.2.2.2.2.1) x (l x)
  rw [g.apply_comm x (s x) (g.leviCivitaConnection α x (l x))] at hsα_orth
  have h_sl_eq : g x (g.leviCivitaConnection s x (l x)) (α x) =
      g x (g.leviCivitaConnection l x (s x)) (α x) := by linarith [h_sl_add, hsα_orth]
  rw [(emCurrentForm_wedge_flat_tetrad g o h4 htet hgeod ψ hψ F hF x).2.2, h_sl_eq]

private theorem emCurrentVec_orth_l_alpha (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hclosed : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) (hψnz : ∀ x, ψ x ≠ 0) (x : M) :
    g x (emCurrentVec g o h4 F x) (l x) = 0 ∧ g x (emCurrentVec g o h4 F x) (α x) = 0 := by
  have hj := emCurrentForm_wedge_flat_tetrad g o h4 htet hgeod ψ hψ F hF x
  have heq := (isForceFreeEMFieldAt_wedge_flat_iff g o h4 htet hgeod ψ hψ F hF hclosed
    (hψnz x)).mp ((isForceFreeEMField_iff g o h4 F).mp hff x)
  have hd0 : mextDeriv F.1 x ![l x, α x, n x] = 0 := by
    rw [(SmoothForm.isClosed_def F).mp hclosed]; simp
  have hd_lan := (mextDeriv_wedge_flat_tetrad g htet hgeod ψ hψ F hF x).2.1
  exact ⟨by rw [g_emCurrentVec_eq, hj.1],
    by rw [g_emCurrentVec_eq, hj.2.1, heq]; linarith [hd0, hd_lan]⟩

/-- Explicit tetrad expansion of $j^\sharp$ for a closed force-free simple null field
$F = \psi (\alpha^\flat \wedge l^\flat)$ along a foliation-adapted frame `(s, l, α, n)`:
$j^\sharp = -g(j^\sharp, n) l - \psi\, d(s^\flat)(l, \alpha) s$. -/
theorem emCurrentVec_eq_of_isClosed_forceFree (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hclosed : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) (hψnz : ∀ x, ψ x ≠ 0) (x : M) :
    emCurrentVec g o h4 F x = (-g x (emCurrentVec g o h4 F x) (n x)) • l x -
      (ψ x * mextDeriv (flatForm g s).1 x ![l x, α x]) • s x := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  have hexp := tetrad_expand g h4 htet x (emCurrentVec g o h4 F x)
  obtain ⟨hjl, hjα⟩ := emCurrentVec_orth_l_alpha g o h4 htet hgeod ψ hψ F hF hclosed hff hψnz x
  have hjs : g x (emCurrentVec g o h4 F x) (s x) =
      -(ψ x * mextDeriv (flatForm g s).1 x ![l x, α x]) := by
    rw [g_emCurrentVec_eq, emCurrentForm_s_eq_of_isClosed g o h4 htet hgeod ψ hψ F hF hclosed
      hψnz x, mextDeriv_flatForm_s_l_alpha g hframe x]; ring
  rw [hjs, hjα, hjl] at hexp; simp only [zero_smul, add_zero, sub_zero] at hexp
  calc emCurrentVec g o h4 F x
      = -(ψ x * mextDeriv (flatForm g s).1 x ![l x, α x]) • s x -
          g x (emCurrentVec g o h4 F x) (n x) • l x := hexp
    _ = _ := by rw [neg_smul, neg_smul]; abel

/-- Current alignment theorem on any smooth null tetrad `(s, l, α, n)` with null geodesic `l`: for a
closed force-free simple null field $F = \psi (\alpha^\flat \wedge l^\flat)$ ($\psi \ne 0$),
$j^\sharp_x \in \mathrm{span}_{\mathbb{R}}\{l_x\}$ everywhere iff `IsShearFree g l s α`. -/
theorem emCurrentVec_mem_span_l_iff_isShearFree (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (htet : IsNullTetrad g s l α n) (hgeod : IsNullGeodesicField g l) (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hclosed : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) (hψnz : ∀ x, ψ x ≠ 0) :
    (∀ x, emCurrentVec g o h4 F x ∈ Submodule.span ℝ {l x}) ↔ IsShearFree g l s α := by
  have htet' := (isNullTetrad_iff g s l α n).mp htet
  rw [← admitsUniformEquipartition_iff_isShearFree g htet, admitsUniformEquipartition_iff]
  have heq : AdmitsEquipartition g l s α := (admitsEquipartition_iff g l s α).mpr fun x ↦
    (isForceFreeEMFieldAt_wedge_flat_iff g o h4 htet hgeod ψ hψ F hF hclosed (hψnz x)).mp
      ((isForceFreeEMField_iff g o h4 F).mp hff x)
  have hjs := emCurrentForm_s_eq_of_isClosed g o h4 htet hgeod ψ hψ F hF hclosed hψnz
  refine ⟨fun hspan ↦ ⟨heq, fun x ↦ ?_⟩, fun ⟨_, hunif⟩ x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan x)
    have hgs : g x (emCurrentVec g o h4 F x) (s x) = 0 := by
      rw [← hc, map_smul, smul_apply, smul_eq_mul,
        (g.apply_comm x (l x) (s x)).trans (htet' x).2.2.2.2.2.1, mul_zero]
    rw [g_emCurrentVec_eq, hjs x] at hgs
    exact (mul_eq_zero.mp hgs).resolve_left (neg_ne_zero.mpr (hψnz x))
  · have hexp := tetrad_expand g h4 htet x (emCurrentVec g o h4 F x)
    obtain ⟨hjl, hjα⟩ := emCurrentVec_orth_l_alpha g o h4 htet hgeod ψ hψ F hF hclosed hff hψnz x
    have hjs0 : g x (emCurrentVec g o h4 F x) (s x) = 0 := by
      rw [g_emCurrentVec_eq, hjs x, hunif x, mul_zero]
    simp only [hjs0, hjα, hjl, zero_smul, zero_sub, sub_zero, add_zero, ← neg_smul] at hexp
    exact Submodule.mem_span_singleton.mpr ⟨-g x (emCurrentVec g o h4 F x) (n x), hexp.symm⟩

/-- Current alignment theorem on a foliation-adapted frame `(s, l, α, n)`: for any closed force-free
simple null field $F = \psi (\alpha^\flat \wedge l^\flat)$ with nowhere-vanishing $\psi$, the
current vector $j^\sharp$ is everywhere aligned with $l$ iff $l$ is shear-free. -/
theorem theorem7_current_along_l_iff_shearFree (o : Orientation I M (Fin 4))
    (h4 : Module.finrank ℝ E = 4) {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hframe : IsFoliationAdaptedFrame g D s l α n)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hclosed : F.IsClosed) (hff : IsForceFreeEMField g o h4 F) (hψnz : ∀ x, ψ x ≠ 0) :
    (∀ x, emCurrentVec g o h4 F x ∈ Submodule.span ℝ {l x}) ↔ IsShearFree g l s α := by
  obtain ⟨htet, hgeod, _, _⟩ := (isFoliationAdaptedFrame_iff g D s l α n).mp hframe
  exact emCurrentVec_mem_span_l_iff_isShearFree g o h4 htet hgeod ψ hψ F hF hclosed hff hψnz

/-- Necessity half of Robinson's theorem for simple null vacuum Maxwell fields: if
$F = \psi (\alpha^\flat \wedge l^\flat)$ ($\psi \ne 0$) satisfies `IsVacuumEMField g o h4 F`,
then the generating null geodesic congruence $l$ is shear-free. -/
theorem isShearFree_of_isVacuum_null (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {s l α n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯} (htet : IsNullTetrad g s l α n)
    (hgeod : IsNullGeodesicField g l) (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (F : SmoothForm I M ℝ 2)
    (hF : ∀ x, F.1 x = ψ x • (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x)
    (hvac : IsVacuumEMField g o h4 F) (hψnz : ∀ x, ψ x ≠ 0) : IsShearFree g l s α := by
  obtain ⟨hclosed, hj0⟩ := (isVacuumEMField_iff g o h4 F).mp hvac
  have hjvec0 : ∀ x, emCurrentVec g o h4 F x = 0 := fun x ↦ (g.nondegenerate x).1 _ fun v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, g_emCurrentVec_eq, hj0]; simp
  have hff : IsForceFreeEMField g o h4 F := (isForceFreeEMField_iff g o h4 F).mpr fun x ↦
    (isForceFreeEMFieldAt_iff g o h4 F x).mpr fun v ↦ by
      have h0v : (SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x ![0, v] = 0 :=
        ((SmoothForm.wedge (flatForm g α) (flatForm g l)).1 x).map_coord_zero 0 rfl
      rw [hjvec0 x, hF x, ContinuousAlternatingMap.smul_apply, h0v, smul_zero]
  exact (emCurrentVec_mem_span_l_iff_isShearFree g o h4 htet hgeod ψ hψ F hF hclosed hff
    hψnz).mp fun x ↦ by rw [hjvec0 x]; exact Submodule.zero_mem _

private theorem span_pair_smul_eq {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) {c : ℝ}
    (hc : c ≠ 0) : Submodule.span ℝ {a, c • b} = Submodule.span ℝ {a, b} := by
  refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> intro w hw <;>
    rcases Set.mem_insert_iff.mp hw with rfl | hw
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hw]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [Set.mem_singleton_iff.mp hw]
    have hmem : c⁻¹ • (c • b) ∈ Submodule.span ℝ {a, c • b} :=
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hmem

private theorem rot_prod_zero_of_nonShear {sh l ah : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    {x : M} (heq_at : g x (g.leviCivitaConnection l x (sh x)) (sh x) =
      g x (g.leviCivitaConnection l x (ah x)) (ah x))
    (hnshear : ∃ w₁ w₂ : TangentSpace I x, nullShearTensor g l sh ah x w₁ w₂ ≠ 0) {c₁ c₂ : ℝ}
    (heq_uv : g x (g.leviCivitaConnection l x (c₁ • sh x + c₂ • ah x)) (c₁ • sh x + c₂ • ah x) =
      g x (g.leviCivitaConnection l x ((-c₂) • sh x + c₁ • ah x)) ((-c₂) • sh x + c₁ • ah x)) :
    c₁ * c₂ = 0 := by
  have hB_ne : g x (g.leviCivitaConnection l x (sh x)) (ah x) +
      g x (g.leviCivitaConnection l x (ah x)) (sh x) ≠ 0 := fun hB0 ↦ by
    obtain ⟨w₁, w₂, hw⟩ := hnshear; have hexp := nullShearTensor_eq_tetrad g l sh ah x w₁ w₂
    rw [heq_at, sub_self, zero_mul, zero_add, add_comm, hB0, zero_mul] at hexp
    exact hw (by linarith)
  have h1 := cov_diag_linear_comb g l sh ah x c₁ c₂
  have h2 := cov_diag_linear_comb g l sh ah x (-c₂) c₁
  have hdiff : 2 * c₁ * c₂ * (g x (g.leviCivitaConnection l x (sh x)) (ah x) +
      g x (g.leviCivitaConnection l x (ah x)) (sh x)) = 0 := by
    rw [← sub_eq_zero] at heq_uv; rw [h1, h2, heq_at] at heq_uv; linear_combination heq_uv
  have h0 := (mul_eq_zero.mp hdiff).resolve_right hB_ne; linarith

/-- Pointwise non-shear-free candidate dichotomy: for smooth vector fields `(sh, l, ah)`
satisfying equipartition at `x` and having nonzero `nullShearTensor g l sh ah` at `x`, any unit
transverse rotation `u = c₁ • sh x + c₂ • ah x`, `v = (-c₂) • sh x + c₁ • ah x` (`c₁² + c₂² = 1`)
satisfying equipartition satisfies `span{l x, u} = span{l x, sh x}` or
`span{l x, u} = span{l x, ah x}`. -/
theorem flowchart_nonShearFree_candidate_dichotomy
    {sh l ah : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯} {x : M}
    (heq_at : g x (g.leviCivitaConnection l x (sh x)) (sh x) =
      g x (g.leviCivitaConnection l x (ah x)) (ah x))
    (hnshear : ∃ w₁ w₂ : TangentSpace I x, nullShearTensor g l sh ah x w₁ w₂ ≠ 0)
    {c₁ c₂ : ℝ} (hunit : c₁ ^ 2 + c₂ ^ 2 = 1)
    (heq_uv : g x (g.leviCivitaConnection l x (c₁ • sh x + c₂ • ah x)) (c₁ • sh x + c₂ • ah x) =
      g x (g.leviCivitaConnection l x ((-c₂) • sh x + c₁ • ah x)) ((-c₂) • sh x + c₁ • ah x)) :
    Submodule.span ℝ {l x, c₁ • sh x + c₂ • ah x} = Submodule.span ℝ {l x, sh x} ∨
      Submodule.span ℝ {l x, c₁ • sh x + c₂ • ah x} = Submodule.span ℝ {l x, ah x} := by
  rcases mul_eq_zero.mp (rot_prod_zero_of_nonShear g heq_at hnshear heq_uv) with rfl | rfl
  · right; simp only [zero_smul, zero_add]
    exact span_pair_smul_eq (l x) (ah x) (fun h0 ↦ by rw [h0] at hunit; norm_num at hunit)
  · left; simp only [zero_smul, add_zero]
    exact span_pair_smul_eq (l x) (sh x) (fun h0 ↦ by rw [h0] at hunit; norm_num at hunit)

/-- Connected-domain flowchart obstruction: on a preconnected spacetime `M`, given smooth vector
fields `(sh, l, ah, n)` with `AdmitsEquipartition g l sh ah` and nowhere-vanishing
`nullShearTensor g l sh ah`, if neither `span{l, sh}` nor `span{l, ah}` is involutive, then no
unit transverse rotation `(u, v)` with continuous coefficients yields a null field sheet foliation
for `(u, l, v, n)`. -/
theorem flowchart_no_nullFieldSheetFoliation_of_neither_involutive [PreconnectedSpace M]
    {sh l ah n : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (heq : AdmitsEquipartition g l sh ah)
    (hnshear : ∀ x : M, ∃ w₁ w₂ : TangentSpace I x, nullShearTensor g l sh ah x w₁ w₂ ≠ 0)
    (hnot_sh : ¬ IsInvolutiveDistribution I (fun x ↦ Submodule.span ℝ {l x, sh x}))
    (hnot_ah : ¬ IsInvolutiveDistribution I (fun x ↦ Submodule.span ℝ {l x, ah x}))
    (c₁ c₂ : M → ℝ) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hunit : ∀ x : M, (c₁ x) ^ 2 + (c₂ x) ^ 2 = 1)
    {u v : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯}
    (hu : ∀ x, u x = c₁ x • sh x + c₂ x • ah x) (hv : ∀ x, v x = (-c₂ x) • sh x + c₁ x • ah x) :
    ¬ IsNullFieldSheetFoliation g (fun x ↦ Submodule.span ℝ {l x, u x}) u l v n := by
  intro hfs
  obtain ⟨hframe_u, heq_u⟩ := (isNullFieldSheetFoliation_iff _ _ _ _ _ _).mp hfs
  obtain ⟨_, _, _, hinv_u⟩ := (isFoliationAdaptedFrame_iff _ _ _ _ _ _).mp hframe_u
  have hprod0 : ∀ x : M, c₁ x * c₂ x = 0 := fun x ↦ by
    have heq_x := (admitsEquipartition_iff g l u v).mp heq_u x; rw [hu x, hv x] at heq_x
    exact rot_prod_zero_of_nonShear g
      ((admitsEquipartition_iff g l sh ah).mp heq x) (hnshear x) heq_x
  let A₁ : Set M := {x | c₁ x = 0}; let A₂ : Set M := {x | c₂ x = 0}
  have hdisj : Disjoint A₁ A₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have hu_x := hunit x; rw [Set.mem_ofPred_eq.mp hx₁, Set.mem_ofPred_eq.mp hx₂] at hu_x
    norm_num at hu_x
  have hclopen : IsClopen A₁ := ⟨isClosed_eq hc₁ continuous_const, by
    rw [← isClosed_compl_iff, show A₁ᶜ = A₂ from Set.ext fun x ↦
      ⟨fun hx ↦ (mul_eq_zero.mp (hprod0 x)).resolve_left hx,
       fun hx hx1 ↦ Set.disjoint_left.mp hdisj hx1 hx⟩]; exact isClosed_eq hc₂ continuous_const⟩
  rcases isClopen_iff.mp hclopen with hempty | hall
  · have h2 : ∀ x : M, c₂ x = 0 := fun x ↦ (mul_eq_zero.mp (hprod0 x)).resolve_left fun h ↦
      Set.notMem_empty x (hempty ▸ (show x ∈ A₁ from h))
    have hsp : (fun x ↦ Submodule.span ℝ {l x, u x}) = fun x ↦ Submodule.span ℝ {l x, sh x} := by
      funext x; rw [hu x, h2 x, zero_smul, add_zero]
      have hc1 : c₁ x ≠ 0 := fun h0 ↦ by have hu := hunit x; rw [h0, h2 x] at hu; norm_num at hu
      exact span_pair_smul_eq (l x) (sh x) hc1
    exact hnot_sh (hsp ▸ hinv_u)
  · have h1 : ∀ x : M, c₁ x = 0 := fun x ↦ show x ∈ A₁ from hall.symm ▸ Set.mem_univ x
    have hsp : (fun x ↦ Submodule.span ℝ {l x, u x}) = fun x ↦ Submodule.span ℝ {l x, ah x} := by
      funext x; rw [hu x, h1 x, zero_smul, zero_add]
      have hc2 : c₂ x ≠ 0 := fun h0 ↦ by have hu := hunit x; rw [h1 x, h0] at hu; norm_num at hu
      exact span_pair_smul_eq (l x) (ah x) hc2
    exact hnot_ah (hsp ▸ hinv_u)
end ManifoldResults

/-! ### 2. Cylindrical Minkowski Counterexample Without Equipartition -/
section CylindricalCounterexample
private def cylDomain : Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{p | 0 < p 1}, isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous⟩
private def cylRadSq (p : EuclideanSpace ℝ (Fin 4)) : ℝ := (p 1) ^ 2 + (p 2) ^ 2
private def cylRad (p : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.sqrt (cylRadSq p)
private def cylCos (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 1 * (cylRad p)⁻¹
private def cylSin (p : EuclideanSpace ℝ (Fin 4)) : ℝ := p 2 * (cylRad p)⁻¹

private theorem cylRadSq_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ cylDomain) :
    0 < cylRadSq p := by have hp1 : 0 < p 1 := hp; dsimp only [cylRadSq]; positivity
private theorem cylRad_pos {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ cylDomain) : 0 < cylRad p :=
  Real.sqrt_pos.mpr (cylRadSq_pos hp)

private def cylMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := cylDomain) :=
  mkCoordMetric cylDomain (fun _ ↦ Matrix.diagonal ![-1, 1, 1, 1])
    (fun _ _ ↦ contDiffOn_const) (fun _ _ ↦ Matrix.isSymm_diagonal _)
    (fun _ _ ↦ by rw [Matrix.det_diagonal]; simp [Fin.prod_univ_four])

private theorem cylMetric_apply_eq (p : cylDomain)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p) :
    cylMetric p v w = -(tangentCoordEquiv cylDomain p v 0 * tangentCoordEquiv cylDomain p w 0) +
      tangentCoordEquiv cylDomain p v 1 * tangentCoordEquiv cylDomain p w 1 +
      tangentCoordEquiv cylDomain p v 2 * tangentCoordEquiv cylDomain p w 2 +
      tangentCoordEquiv cylDomain p v 3 * tangentCoordEquiv cylDomain p w 3 := by
  dsimp only [cylMetric]; rw [mkCoordMetric_apply, Fin.sum_univ_four]; simp [Matrix.diagonal_apply]

private theorem hasDerivAt_coord_line (p : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (p + t • EuclideanSpace.single i (1 : ℝ)) j)
      (if j = i then 1 else 0) 0 := by
  have hlin : (fun t : ℝ ↦ (p + t • EuclideanSpace.single i (1 : ℝ)) j) =
      fun t : ℝ ↦ p j + t * (if j = i then 1 else 0) := by ext t; simp [PiLp.single_apply, eq_comm]
  rw [hlin]; exact ((hasDerivAt_const (0 : ℝ) (p j)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0))).congr_deriv (by ring)

private theorem hasDerivAt_cylRad_line {p : cylDomain} (i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ cylRad (p.1 + t • EuclideanSpace.single i (1 : ℝ)))
      ((p.1 1 * (if (1 : Fin 4) = i then 1 else 0) +
        p.1 2 * (if (2 : Fin 4) = i then 1 else 0)) / cylRad p.1) 0 := by
  have hp0 : p.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = p.1 := by simp
  have hsq : HasDerivAt (fun t : ℝ ↦ cylRadSq (p.1 + t • EuclideanSpace.single i (1 : ℝ)))
      (2 * p.1 1 * (if (1 : Fin 4) = i then 1 else 0) +
        2 * p.1 2 * (if (2 : Fin 4) = i then 1 else 0)) 0 := by
    dsimp only [cylRadSq]
    have hp1 := (hasDerivAt_coord_line p.1 i 1).pow 2
    have hp2 := (hasDerivAt_coord_line p.1 i 2).pow 2
    rw [hp0] at hp1 hp2; exact (hp1.add hp2).congr_deriv (by ring)
  exact ((Real.hasDerivAt_sqrt (cylRadSq_pos p.2).ne').comp_of_eq (0 : ℝ) hsq
    (congrArg cylRadSq hp0).symm).congr_deriv (by dsimp only [cylRad]; ring)

private theorem isLorentzianMetric_cylMetric : IsLorentzianMetric 3 cylMetric := by
  have _ : PreconnectedSpace cylDomain := Subtype.preconnectedSpace (convex_halfSpace_gt
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap.isLinear 0).isPreconnected
  let x₀ : cylDomain := ⟨!₂[0, 1, 0, 0], by simp [cylDomain]⟩
  refine isLorentzianMetric_of_signature_eq (x₀ := x₀) ?_
  let e : ((cylMetric x₀).toBilinForm.toQuadraticMap).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)) :=
    { toLinearEquiv := (tangentCoordEquiv cylDomain x₀).toLinearEquiv.trans
        (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ))
      map_app' := fun v ↦ by
        change QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)
            (fun i ↦ tangentCoordEquiv cylDomain x₀ v i) = cylMetric x₀ v v
        rw [QuadraticMap.weightedSumSquares_apply, cylMetric_apply_eq, Fin.sum_univ_four]
        simp [smul_eq_mul] }
  refine Prod.ext (by rw [ContMDiffNondegenerateMetric.signature_fst,
    QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩,
    show ({i : Fin 4 | (0 : ℝ) < ![-1, 1, 1, 1] i} : Set (Fin 4)) = {1, 2, 3} from by
      ext i; fin_cases i <;> simp]; simp)
    (by rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩,
      show ({i : Fin 4 | ![-1, 1, 1, 1] i < (0 : ℝ)} : Set (Fin 4)) = {0} from by
        ext i; fin_cases i <;> simp]; simp)

private def cylDl (p : EuclideanSpace ℝ (Fin 4)) (j i : Fin 4) : ℝ :=
  match j, i with
  | 1, 1 => p 2 ^ 2 / cylRad p ^ 3 | 1, 2 => -(p 1 * p 2) / cylRad p ^ 3
  | 2, 1 => -(p 1 * p 2) / cylRad p ^ 3 | 2, 2 => p 1 ^ 2 / cylRad p ^ 3 | _, _ => 0

private def cylDs (p : EuclideanSpace ℝ (Fin 4)) (j i : Fin 4) : ℝ :=
  match j, i with | 1, i => -cylDl p 2 i | 2, i => cylDl p 1 i | _, _ => 0

private theorem hasDerivAt_cylCos_line (p : cylDomain) {k : Fin 4} (hk : k = 1 ∨ k = 2)
    (i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (p.1 + t • EuclideanSpace.single i (1 : ℝ)) k *
        (cylRad (p.1 + t • EuclideanSpace.single i (1 : ℝ)))⁻¹) (cylDl p.1 k i) 0 := by
  have hp0 : p.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = p.1 := by simp
  have hq := (hasDerivAt_coord_line p.1 i k).fun_div (hasDerivAt_cylRad_line (p := p) i)
    (by rw [hp0]; exact (cylRad_pos p.2).ne')
  rw [hp0] at hq
  have hr2 : cylRad p.1 ^ 2 = p.1 1 ^ 2 + p.1 2 ^ 2 := Real.sq_sqrt (cylRadSq_pos p.2).le
  have hrne : cylRad p.1 ≠ 0 := (cylRad_pos p.2).ne'
  refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp [div_eq_mul_inv])).congr_deriv ?_
  rcases hk with rfl | rfl <;> fin_cases i <;>
    simp [cylDl] <;> field_simp [hrne] <;> nlinarith [hr2]

private theorem contDiffOn_cylRad_inv :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) ↦ (cylRad p)⁻¹) cylDomain := fun p hp ↦
  (((Real.contDiffAt_sqrt (cylRadSq_pos hp).ne').comp p
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.pow 2)).contDiffAt).inv
    (cylRad_pos hp).ne').contDiffWithinAt

private theorem contDiffOn_cylCoord (k : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 4) ↦ p k * (cylRad p)⁻¹) cylDomain :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn).mul contDiffOn_cylRad_inv

private def cylLComp (i : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  match i with | 0 => 1 | 1 => cylCos q | 2 => cylSin q | 3 => 0
private def cylSComp (i : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  match i with | 0 => 0 | 1 => -cylSin q | 2 => cylCos q | 3 => 0
private def cylNComp (i : Fin 4) (q : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  match i with | 0 => 1 / 2 | 1 => -(1 / 2) * cylCos q | 2 => -(1 / 2) * cylSin q | 3 => 0

private def cylL := mkCoordVecField cylDomain cylLComp fun i ↦ by
  fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_cylCoord 1;
    exact contDiffOn_cylCoord 2; exact contDiffOn_const]
private def cylS := mkCoordVecField cylDomain cylSComp fun i ↦ by
  fin_cases i <;> [exact contDiffOn_const; exact (contDiffOn_cylCoord 2).neg;
    exact contDiffOn_cylCoord 1; exact contDiffOn_const]
private def cylAlpha := coordVec cylDomain 3
private def cylN := mkCoordVecField cylDomain cylNComp fun i ↦ by
  fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const.mul (contDiffOn_cylCoord 1);
    exact contDiffOn_const.mul (contDiffOn_cylCoord 2); exact contDiffOn_const]

private def cylVec₀ (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ∑ i : Fin 4, C i q • EuclideanSpace.single i (1 : ℝ)

private theorem cylVec₀_apply (C : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ)
    (q : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) : cylVec₀ C q j = C j q := by
  simp [cylVec₀, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]

private theorem tangentCoordEquiv_cylL (y : cylDomain) :
    tangentCoordEquiv cylDomain y (cylL y) = cylVec₀ cylLComp y.1 :=
  tangentCoordEquiv_mkCoordVecField cylDomain cylLComp _ y
private theorem tangentCoordEquiv_cylS (y : cylDomain) :
    tangentCoordEquiv cylDomain y (cylS y) = cylVec₀ cylSComp y.1 :=
  tangentCoordEquiv_mkCoordVecField cylDomain cylSComp _ y

private theorem isNullTetrad_cyl : IsNullTetrad cylMetric cylS cylL cylAlpha cylN := by
  rw [isNullTetrad_iff]; intro p
  have hunit : cylCos p.1 ^ 2 + cylSin p.1 ^ 2 = 1 := by
    have hr2 : cylRad p.1 ^ 2 = cylRadSq p.1 := Real.sq_sqrt (cylRadSq_pos p.2).le
    calc cylCos p.1 ^ 2 + cylSin p.1 ^ 2
        = (p.1 1 ^ 2 + p.1 2 ^ 2) / cylRad p.1 ^ 2 := by dsimp [cylCos, cylSin]; ring
      _ = cylRadSq p.1 / cylRadSq p.1 := by rw [hr2]; rfl
      _ = 1 := div_self (cylRadSq_pos p.2).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [cylMetric_apply_eq, cylL, cylS, cylAlpha, cylN, mkCoordVecField_apply,
      coordVec_apply, cylLComp, cylSComp, cylNComp]
  · linear_combination hunit
  · norm_num
  · linear_combination -(1 / 2 : ℝ) * hunit
  · linear_combination hunit
  · linear_combination (1 / 4 : ℝ) * hunit
  · ring
  · simp
  · ring
  · simp
  · simp
private theorem differentiableAt_cylComp (p : cylDomain) (k : Fin 4) :
    DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 4) ↦ q k * (cylRad q)⁻¹) p.1 :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.mul
    ((contDiffOn_cylRad_inv.differentiableOn (by simp) p.1 p.2).differentiableAt
      (cylDomain.isOpen.mem_nhds p.2))
private theorem differentiableAt_cylL (p : cylDomain) (j : Fin 4) :
    DifferentiableAt ℝ (fun q ↦ cylVec₀ cylLComp q j) p.1 := by
  simp only [cylVec₀_apply]; fin_cases j <;>
    [exact differentiableAt_const _; exact differentiableAt_cylComp p 1;
     exact differentiableAt_cylComp p 2; exact differentiableAt_const _]
private theorem differentiableAt_cylS (p : cylDomain) (j : Fin 4) :
    DifferentiableAt ℝ (fun q ↦ cylVec₀ cylSComp q j) p.1 := by
  simp only [cylVec₀_apply]; fin_cases j <;>
    [exact differentiableAt_const _; exact (differentiableAt_cylComp p 2).neg;
     exact differentiableAt_cylComp p 1; exact differentiableAt_const _]
private theorem hasDerivAt_cylL (p : cylDomain) (j i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ cylVec₀ cylLComp (p.1 + t • EuclideanSpace.single i (1 : ℝ)) j)
      (cylDl p.1 j i) 0 := by
  simp only [cylVec₀_apply]; fin_cases j <;>
    [simpa [cylLComp, cylDl] using hasDerivAt_const (0 : ℝ) (1 : ℝ);
     exact hasDerivAt_cylCos_line p (Or.inl rfl) i; exact hasDerivAt_cylCos_line p (Or.inr rfl) i;
     simpa [cylLComp, cylDl] using hasDerivAt_const (0 : ℝ) (0 : ℝ)]
private theorem hasDerivAt_cylS (p : cylDomain) (j i : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ cylVec₀ cylSComp (p.1 + t • EuclideanSpace.single i (1 : ℝ)) j)
      (cylDs p.1 j i) 0 := by
  simp only [cylVec₀_apply]; fin_cases j <;>
    [simpa [cylSComp, cylDs] using hasDerivAt_const (0 : ℝ) (0 : ℝ);
     exact ((hasDerivAt_cylCos_line p (Or.inr rfl) i).neg).congr_of_eventuallyEq
       (Filter.Eventually.of_forall fun t ↦ by simp [cylSComp, cylSin]);
     exact hasDerivAt_cylCos_line p (Or.inl rfl) i;
     simpa [cylSComp, cylDs] using hasDerivAt_const (0 : ℝ) (0 : ℝ)]
private theorem isNullGeodesicField_cylL : IsNullGeodesicField cylMetric cylL := by
  rw [isNullGeodesicField_iff]; intro p
  have htet' := (isNullTetrad_iff cylMetric cylS cylL cylAlpha cylN).mp isNullTetrad_cyl p
  refine ⟨htet'.2.2.2.1, fun hl0 ↦ ?_, leviCivitaConnection_self_eq_zero_of_coordVec
    cylDomain cylMetric cylL p fun i ↦ ?_⟩
  · have hn0 := htet'.2.2.1; rw [hl0, map_zero] at hn0; norm_num at hn0
  · rw [two_apply_leviCivitaConnection_eq cylDomain cylMetric cylL cylL (coordVec cylDomain i) p]
    have hll_zero : (fun y : cylDomain ↦ cylMetric y (cylL y) (cylL y)) = fun _ ↦ 0 :=
      funext fun y ↦ ((isNullTetrad_iff cylMetric cylS cylL cylAlpha cylN).mp isNullTetrad_cyl
        y).2.2.2.1
    have hbr_ll : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL cylL p = 0 := by
      rw [← leviCivita_torsionFree cylMetric cylL cylL p, sub_self]
    rw [hll_zero, mvfderiv_const, zero_apply, hbr_ll, map_zero]
    set ηi : ℝ := if i = 0 then -1 else 1
    have hgli : ∀ y : cylDomain, cylMetric y (cylL y) (coordVec cylDomain i y) =
        ηi * cylVec₀ cylLComp y.1 i := fun y ↦ by
      rw [cylMetric_apply_eq]; fin_cases i <;>
        simp [ηi, coordVec_apply, cylL, mkCoordVecField_apply, cylVec₀_apply, cylLComp]
    have hd_gli : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun y : cylDomain ↦ cylMetric y (cylL y) (coordVec cylDomain i y)) p (cylL p) =
        ∑ k : Fin 4, cylVec₀ cylLComp p.1 k * (ηi * cylDl p.1 i k) :=
      (mvfderiv_coord_eq_sum_partial cylDomain hgli
        ((differentiableAt_const ηi).mul (differentiableAt_cylL p i))
        (fun k ↦ (hasDerivAt_cylL p i k).const_mul ηi) (cylL p)).trans
        (by rw [tangentCoordEquiv_cylL])
    have hbr_li : ∀ j : Fin 4, tangentCoordEquiv cylDomain p
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL (coordVec cylDomain i) p) j =
        -cylDl p.1 j i := fun j ↦ by
      rw [mlieBracket_coord_component cylDomain cylL (coordVec cylDomain i) tangentCoordEquiv_cylL
        (fun y ↦ coordVec_eq_single cylDomain i y) (differentiableAt_cylL p)
        (fun _ ↦ differentiableAt_const _) (hasDerivAt_cylL p) (fun _ _ ↦ hasDerivAt_const _ _) j]
      simp [PiLp.single_apply]
    have hg_br : cylMetric p (cylL p)
        (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL (coordVec cylDomain i) p) =
        -(cylCos p.1 * cylDl p.1 1 i + cylSin p.1 * cylDl p.1 2 i) := by
      rw [cylMetric_apply_eq, hbr_li 0, hbr_li 1, hbr_li 2, hbr_li 3]
      simp only [cylL, mkCoordVecField_apply, cylLComp]
      change -(1 * -0) + cylCos p.1 * -cylDl p.1 1 i + cylSin p.1 * -cylDl p.1 2 i + 0 * -0 = _
      ring
    rw [hd_gli, hg_br, show ∑ k : Fin 4, cylVec₀ cylLComp p.1 k * (ηi * cylDl p.1 i k) = 0 from by
      rw [Fin.sum_univ_four]; fin_cases i <;>
        simp [cylVec₀_apply, cylLComp, cylDl, cylCos, cylSin, ηi] <;> ring,
      show cylCos p.1 * cylDl p.1 1 i + cylSin p.1 * cylDl p.1 2 i = 0 from by
        fin_cases i <;> simp [cylDl, cylCos, cylSin] <;> ring]; ring
private theorem mlieBracket_cylL_cylS (p : cylDomain) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL cylS p = -(cylRad p.1)⁻¹ • cylS p := by
  apply (tangentCoordEquiv cylDomain p).injective; ext j
  rw [mlieBracket_coord_component cylDomain cylL cylS tangentCoordEquiv_cylL tangentCoordEquiv_cylS
    (differentiableAt_cylL p) (differentiableAt_cylS p) (hasDerivAt_cylL p) (hasDerivAt_cylS p) j,
    map_smul, PiLp.smul_apply, smul_eq_mul, cylS, mkCoordVecField_apply]
  have hr2 : cylRad p.1 ^ 2 = p.1 1 ^ 2 + p.1 2 ^ 2 := Real.sq_sqrt (cylRadSq_pos p.2).le
  have hrne : cylRad p.1 ≠ 0 := (cylRad_pos p.2).ne'
  fin_cases j <;> (rw [Fin.sum_univ_four]; simp [cylVec₀_apply, cylLComp, cylSComp, cylDl, cylDs,
    cylCos, cylSin]) <;> field_simp [hrne] <;> rw [hr2] <;> ring
private theorem mlieBracket_cylL_cylAlpha (p : cylDomain) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL cylAlpha p = 0 := by
  apply (tangentCoordEquiv cylDomain p).injective; ext j
  rw [mlieBracket_coord_component cylDomain cylL cylAlpha (Y₀ := fun _ ↦ EuclideanSpace.single 3 1)
    tangentCoordEquiv_cylL (fun y ↦ coordVec_eq_single cylDomain 3 y) (differentiableAt_cylL p)
    (fun _ ↦ differentiableAt_const _) (hasDerivAt_cylL p) (fun _ _ ↦ hasDerivAt_const _ _) j,
    map_zero, PiLp.zero_apply]
  fin_cases j <;> simp [PiLp.single_apply, cylDl]

/-- Genuine cylindrical Minkowski counterexample on $U = \{p \in \mathbb{R}^4 \mid p_1 > 0\}$ with
flat Minkowski metric $g = -dt^2 + dx^2 + dy^2 + dz^2$: the outgoing cylindrical null congruence
$l = \partial_t + (x/r)\partial_x + (y/r)\partial_y$, $s = -(y/r)\partial_x + (x/r)\partial_y$,
$\alpha = \partial_z$, $n = \frac{1}{2}(\partial_t - (x/r)\partial_x - (y/r)\partial_y)$ satisfies
`IsFoliationAdaptedFrame` for $\mathrm{span}\{l, s\}$ and `IsInvolutiveDistribution` for
$\mathrm{span}\{l, \alpha\}$, yet `¬ IsShearFree` because equipartition fails ($1/r \ne 0$). -/
theorem errata_theorem6_cylindrical_counterexample :
    ∃ (U : Opens (EuclideanSpace ℝ (Fin 4)))
      (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U))
      (s l α n : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
        fun p : U ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p⟯),
      IsLorentzianMetric 3 g ∧
      IsFoliationAdaptedFrame g (fun p ↦ Submodule.span ℝ {l p, s p}) s l α n ∧
      IsInvolutiveDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (fun p ↦ Submodule.span ℝ {l p, α p}) ∧ ¬ IsShearFree g l s α := by
  have hinv_ls : IsInvolutiveDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun p ↦ Submodule.span ℝ {cylL p, cylS p}) := by
    rw [isInvolutiveDistribution_of_isNullTetrad_iff cylMetric isNullTetrad_cyl (fun _ ↦ rfl)]
    intro p; rw [mlieBracket_cylL_cylS p]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hinv_lα : IsInvolutiveDistribution 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun p ↦ Submodule.span ℝ {cylL p, cylAlpha p}) := by
    rw [isInvolutiveDistribution_of_isNullTetrad_iff cylMetric
      (isNullTetrad_alpha_neg_s cylMetric isNullTetrad_cyl) (fun _ ↦ rfl)]
    intro p; rw [mlieBracket_cylL_cylAlpha p]; exact Submodule.zero_mem _
  have hnot_shear : ¬ IsShearFree cylMetric cylL cylS cylAlpha := by
    rw [isShearFree_iff_tetrad_eq cylMetric isNullTetrad_cyl]; rintro ⟨heq, _⟩
    let p₀ : cylDomain := ⟨!₂[0, 1, 0, 0], by simp [cylDomain]⟩
    have htet' := (isNullTetrad_iff cylMetric cylS cylL cylAlpha cylN).mp isNullTetrad_cyl
    have hdiag : ∀ (X : Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)); EuclideanSpace ℝ (Fin 4),
        fun p : cylDomain ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p⟯),
        (∀ y, cylMetric y (X y) (X y) = 1) →
        cylMetric p₀ (cylMetric.leviCivitaConnection cylL p₀ (X p₀)) (X p₀) =
          -cylMetric p₀ (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) cylL X p₀) (X p₀) := by
      intro X hXX
      have h1 := leviCivita_torsionFree cylMetric cylL X p₀
      have h2 := g_leviCivita_self_eq_zero_of_const cylMetric X hXX p₀ (cylL p₀)
      rw [← h1, map_sub, sub_apply, h2, zero_sub]; ring
    have hg_ls : cylMetric p₀ (cylMetric.leviCivitaConnection cylL p₀ (cylS p₀)) (cylS p₀) =
        (cylRad p₀.1)⁻¹ := by
      rw [hdiag cylS (fun y ↦ (htet' y).1), mlieBracket_cylL_cylS p₀, map_smul, smul_apply,
        smul_eq_mul, (htet' p₀).1]; ring
    have hg_lα : cylMetric p₀ (cylMetric.leviCivitaConnection cylL p₀ (cylAlpha p₀))
        (cylAlpha p₀) = 0 := by
      rw [hdiag cylAlpha (fun y ↦ (htet' y).2.1), mlieBracket_cylL_cylAlpha p₀, map_zero,
        zero_apply, neg_zero]
    exact inv_ne_zero (cylRad_pos p₀.2).ne' ((hg_ls.symm.trans (heq p₀)).trans hg_lα)
  exact ⟨cylDomain, cylMetric, cylS, cylL, cylAlpha, cylN, isLorentzianMetric_cylMetric,
    (isFoliationAdaptedFrame_iff _ _ _ _ _ _).mpr ⟨isNullTetrad_cyl, isNullGeodesicField_cylL,
      fun _ ↦ rfl, hinv_ls⟩, hinv_lα, hnot_shear⟩

end CylindricalCounterexample
end Papers.arxiv_2603_14046
end
