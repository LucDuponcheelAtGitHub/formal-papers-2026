/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.CylindricalWave
public import Papers.arxiv_2601_18355.MovingDomainLimit

import PaperLib.Analysis.FractionalSobolev.DirichletEigenbasis
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Time Discretization Existence Proof for Non-Cylindrical Fractional Wave Equations

Existence of weak solutions and pointwise energy inequalities for the fractional semilinear wave
equation $\ddot{u} + (-\Delta)^s u + \nabla W(u) = f$ on non-cylindrical expanding domains
$\mathcal{O} = \bigcup_{t \in (0, T)} \{t\} \times \Omega_t$ (`arXiv:2601.18355v3`, Section 4),
constructed via piecewise-cylindrical time discretization on $[0, 2T]$ and proved under standard
Lean axioms.

## Main declarations

* `exists_nonCylWeakSolution_timeDiscretization`: constructs a non-cylindrical weak solution
  `(u, u')` satisfying the pointwise energy inequality on `[0, T]` via uniform time
  discretization on `[0, 2 * T]`.

## Source correspondence

`BoLeMo_22_01_2026.tex` (`arXiv:2601.18355v3`):

* `\label{sec: time discr}`, `\label{eq for u^n_k}`, `\label{eq:uknproperties}`,
  `\label{eq: def u^n}`, `\label{eq: weak u^n}`, `\label{ineq: en bal u^n 2}`,
  `\label{eq: ddot u^n equibound}`, `\label{eq: convergence u^n to u}`,
  `\label{eq: convergence u^n to u in C0}`, `\label{thm main result}`:
  `exists_nonCylWeakSolution_timeDiscretization`.

## Formalization notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VFS (d m : ℕ) (s : ℝ) (Ω : Set (ES d)) :=
  VecFracSobolev.zeroOutsideSubmodule (ES d) m s Ω
private abbrev L2D (d m : ℕ) (Ω : Set (ES d)) := Lp (ES m) 2 (volume.restrict Ω)

/-! ### Section 1: Auxiliary Sobolev, L², Integrability, and Bochner Penalty Helpers -/

section Helpers

private lemma isFiniteMeasure_Ioo_td (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma nontrivial_euclideanSpace_td {d : ℕ} (hd : 1 ≤ d) : Nontrivial (ES d) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : ES d ↦ v ⟨0, hd⟩) h.symm⟩

private def zeroOutsideProjCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (m : ℕ) (s : ℝ) (A Ω : Set E) :
    VecFracSobolev.zeroOutsideSubmodule E m s Ω →L[ℝ]
      VecFracSobolev.zeroOutsideSubmodule E m s A :=
  (VecFracSobolev.zeroOutsideSubmodule E m s A).orthogonalProjectionOnto.comp
    (VecFracSobolev.zeroOutsideSubmodule E m s Ω).subtypeL

private lemma zeroOutsideProjCLM_eq_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} {s : ℝ} {A Ω : Set E} (u : VecFracSobolev.zeroOutsideSubmodule E m s Ω)
    (hu : u.1 ∈ VecFracSobolev.zeroOutsideSubmodule E m s A) :
    (zeroOutsideProjCLM m s A Ω u).1 = u.1 :=
  congrArg Subtype.val <| Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u.1, hu⟩

private lemma toL2DomainCLM_zeroOutsideInclusionCLM {d m : ℕ} {s : ℝ} {A Ω : Set (ES d)}
    (hA : MeasurableSet A) (hsub : A ⊆ Ω) (u : VFS d m s A) :
    VecFracSobolev.toL2DomainCLM (ES d) m s Ω (VecFracSobolev.zeroOutsideInclusionCLM hsub u) =
      extendZeroL2CLM (ES d) m hA hsub (VecFracSobolev.toL2DomainCLM (ES d) m s A u) := by
  refine Lp.ext ?_
  have h1 := (VecFracSobolev.toL2DomainCLM_ae
    (VecFracSobolev.zeroOutsideInclusionCLM hsub u)).trans
    (.of_forall fun _ ↦ by rw [VecFracSobolev.zeroOutsideInclusionCLM_apply_coe])
  have h3 : ∀ᵐ x ∂volume.restrict Ω,
      x ∈ A → (VecFracSobolev.toL2DomainCLM _ m s A u : _ → _) x = u.1.toLp x :=
    ae_restrict_of_ae ((ae_restrict_iff' hA).mp (VecFracSobolev.toL2DomainCLM_ae u))
  filter_upwards [h1, extendZeroL2CLM_ae hA hsub _, h3,
    ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp u.2)] with x h1 h2 h3 h4
  rw [h1, h2]; by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, h3 hxA]
  · rw [indicator_of_notMem hxA, h4 hxA]

private lemma toL2DomainCLM_zeroOutsideProjCLM {d m : ℕ} {s : ℝ} {A Ω : Set (ES d)}
    (hsub : A ⊆ Ω) (u : VFS d m s Ω) (hu : u.1 ∈ VFS d m s A) :
    VecFracSobolev.toL2DomainCLM (ES d) m s A (zeroOutsideProjCLM m s A Ω u) =
      restrictL2CLM (ES d) m hsub (VecFracSobolev.toL2DomainCLM (ES d) m s Ω u) := Lp.ext <| by
  filter_upwards [VecFracSobolev.toL2DomainCLM_ae (zeroOutsideProjCLM m s A Ω u),
    restrictL2CLM_ae hsub (VecFracSobolev.toL2DomainCLM _ m s Ω u),
    ae_mono (Measure.restrict_mono hsub le_rfl) (VecFracSobolev.toL2DomainCLM_ae u)] with
    x h1 h2 h3; rw [h1, zeroOutsideProjCLM_eq_of_mem u hu, h2, h3]

private lemma extendZeroL2CLM_restrictL2CLM_of_ae_zero {d m : ℕ} {A Ω : Set (ES d)}
    (hA : MeasurableSet A) (hsub : A ⊆ Ω) {v : L2D d m Ω}
    (hv : ∀ᵐ x ∂volume.restrict Ω, x ∉ A → v x = 0) :
    extendZeroL2CLM (ES d) m hA hsub (restrictL2CLM (ES d) m hsub v) = v := Lp.ext <| by
  have hres : ∀ᵐ x ∂volume.restrict Ω,
      x ∈ A → (restrictL2CLM (ES d) m hsub v : _ → _) x = v x :=
    ae_restrict_of_ae ((ae_restrict_iff' hA).mp (restrictL2CLM_ae hsub v))
  filter_upwards [extendZeroL2CLM_ae hA hsub _, hres, hv] with x he hrx hz
  rw [he]; by_cases hxA : x ∈ A
  · rw [indicator_of_mem hxA, hrx hxA]
  · rw [indicator_of_notMem hxA, hz hxA]

private lemma restrictL2CLM_extendZeroL2CLM_of_subset {d m : ℕ} {A B Ω : Set (ES d)}
    (hB : MeasurableSet B) (hAB : A ⊆ B) (hBΩ : B ⊆ Ω) (w : L2D d m B) :
    restrictL2CLM (ES d) m (hAB.trans hBΩ) (extendZeroL2CLM (ES d) m hB hBΩ w) =
      restrictL2CLM (ES d) m hAB w := Lp.ext <| by
  have hmem : ∀ᵐ x ∂volume.restrict A, x ∈ B := ae_iff.mpr <| by
    change (volume.restrict A) Bᶜ = 0
    rw [Measure.restrict_apply hB.compl, (disjoint_compl_left.mono_right hAB).inter_eq,
      measure_empty]
  filter_upwards [restrictL2CLM_ae (hAB.trans hBΩ) _,
    ae_mono (Measure.restrict_mono (hAB.trans hBΩ) le_rfl) (extendZeroL2CLM_ae hB hBΩ w),
    restrictL2CLM_ae hAB w, hmem] with x h1 h2 h3 hxB; rw [h1, h2, indicator_of_mem hxB, h3]

private lemma inner_extendZeroL2CLM_left {d m : ℕ} {A Ω : Set (ES d)} (hA : MeasurableSet A)
    (hsub : A ⊆ Ω) (w : L2D d m A) (g : L2D d m Ω) :
    ⟪extendZeroL2CLM (ES d) m hA hsub w, g⟫_ℝ = ⟪w, restrictL2CLM (ES d) m hsub g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, show ∫ x, ⟪(extendZeroL2CLM _ m hA hsub w : _ → _) x,
      g x⟫_ℝ ∂volume.restrict Ω = ∫ x in A, ⟪w x, g x⟫_ℝ ∂volume.restrict Ω by
    rw [← integral_indicator hA]; exact integral_congr_ae <| (extendZeroL2CLM_ae hA hsub w).mono
      fun x hx ↦ by dsimp only; rw [hx]; by_cases hxA : x ∈ A <;> simp [hxA],
    Measure.restrict_restrict_of_subset hsub]
  exact integral_congr_ae <| (restrictL2CLM_ae hsub g).mono fun _ hx ↦ by dsimp only; rw [hx]

private lemma inner_lpToLpRestrictCLM_extendZeroL2CLM {d m : ℕ} {A Ω : Set (ES d)}
    (hA : MeasurableSet A) (hsub : A ⊆ Ω)
    (g : Lp (ES m) 2 (volume : Measure (ES d))) (w : L2D d m A) :
    ⟪LpToLpRestrictCLM _ _ ℝ volume 2 A g, w⟫_ℝ =
      ⟪LpToLpRestrictCLM _ _ ℝ volume 2 Ω g, extendZeroL2CLM (ES d) m hA hsub w⟫_ℝ := by
  rw [← (Lp.ext <| by
      filter_upwards [restrictL2CLM_ae hsub _,
        ae_mono (Measure.restrict_mono hsub le_rfl) (LpToLpRestrictCLM_coeFn ℝ Ω g),
        LpToLpRestrictCLM_coeFn ℝ A g] with x h1 h2 h3; rw [h1, h2, h3] :
      restrictL2CLM (ES d) m hsub (LpToLpRestrictCLM _ _ ℝ volume 2 Ω g) =
        LpToLpRestrictCLM _ _ ℝ volume 2 A g), real_inner_comm]
  exact (inner_extendZeroL2CLM_left hA hsub w _).symm.trans (real_inner_comm _ _)

private lemma inner_restrictL2CLM_toL2DomainCLM_td {d m : ℕ} {s : ℝ} {A Ω : Set (ES d)}
    (hsub : A ⊆ Ω) (v : L2D d m Ω) (ψ : VFS d m s A) :
    ⟪restrictL2CLM (ES d) m hsub v, VecFracSobolev.toL2DomainCLM _ m s A ψ⟫_ℝ =
      ⟪v, VecFracSobolev.toL2DomainCLM _ m s Ω
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def, integral_congr_ae (by
      filter_upwards [restrictL2CLM_ae hsub v, VecFracSobolev.toL2DomainCLM_ae ψ] with x hv hψ
      rw [hv, hψ] : (fun x ↦ ⟪restrictL2CLM _ m hsub v x,
        VecFracSobolev.toL2DomainCLM _ m s A ψ x⟫_ℝ) =ᵐ[volume.restrict A] _),
    integral_congr_ae (by
      filter_upwards [VecFracSobolev.toL2DomainCLM_ae
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)] with x hψ
      rw [hψ, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe] :
        (fun x ↦ ⟪v x, VecFracSobolev.toL2DomainCLM _ m s Ω
          (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ) x⟫_ℝ) =ᵐ[volume.restrict Ω] _),
    ← Measure.restrict_restrict_of_subset hsub]
  exact setIntegral_eq_integral_of_ae_compl_eq_zero <|
    (ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp ψ.2)).mono
      fun x hx hnot ↦ by rw [hx hnot, inner_zero_right]

private lemma ae_norm_le_toReal_eLpNorm_top_td {F : Type*} [NormedAddCommGroup F] {μ : Measure ℝ}
    {g : ℝ → F} (hg : MemLp g ⊤ μ) : ∀ᵐ t ∂μ, ‖g t‖ ≤ (eLpNorm g ⊤ μ).toReal :=
  (ae_le_eLpNormEssSup (f := g) (μ := μ)).mono fun _ ht ↦ by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (ht.trans eLpNormEssSup_le_eLpNorm_top)

private lemma continuous_nemytskiiGradLp_td {d m : ℕ} {Ω : Set (ES d)} (W : ES m → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (hΩ_bdd : IsBounded Ω) : Continuous (nemytskiiGradLp W hK hLip_W hΩ_bdd) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
    exact norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd x y).continuous

private lemma integral_inner_gradient_eq_nemytskii_td {d m : ℕ} {s : ℝ} {Ω : Set (ES d)}
    {W : ES m → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (hΩ_bdd : IsBounded Ω) (u ψ : VFS d m s Ω) :
    (∫ x in Ω, ⟪gradient W (u.1.toLp x), ψ.1.toLp x⟫_ℝ) =
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
    VecFracSobolev.toL2DomainCLM_ae u, VecFracSobolev.toL2DomainCLM_ae ψ] with x hnem hu hψ
  rw [hnem, hu, hψ]

private lemma norm_nemytskiiGradLp_le_of_linear {d m : ℕ} {s : ℝ} {Ω : Set (ES d)}
    (W : ES m → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {C_W : ℝ} (hCW : ∀ y, ‖gradient W y‖ ≤ C_W * (1 + ‖y‖)) (hΩ_bdd : IsBounded Ω) {C_u : ℝ}
    {u : VFS d m s Ω} (hu : ‖u‖ ≤ C_u) :
    ‖nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u)‖ ≤
      Real.sqrt (2 * C_W ^ 2 * ((volume Ω).toReal + C_u ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ((norm_nemytskiiGradLp_sq_le W hK hLip_W hCW hΩ_bdd _).trans ?_)
  have h2 : ‖VecFracSobolev.toL2DomainCLM _ m s Ω u‖ ≤ C_u :=
    ((VecFracSobolev.norm_toL2DomainCLM_le u).trans (VecFracSobolev.norm_toLp_le u.1)).trans hu
  gcongr

private lemma memLp_nonCylExtendForcing_Ioo {d m : ℕ} {T a b : ℝ} (ha : 0 ≤ a)
    {f : ℝ → Lp (ES m) 2 (volume : Measure (ES d))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))) :
    MemLp (nonCylExtendForcing T f) ⊤ (volume.restrict (Ioo a b)) :=
  (((memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hf).mono_measure
    Measure.restrict_le_self).ae_eq <| (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      by_cases hlt : t < T
      · rw [nonCylExtendForcing_of_lt _ hlt,
          indicator_of_mem (mem_Ioo.mpr ⟨ha.trans_lt ht.1, hlt⟩)]
      · rw [nonCylExtendForcing_of_le _ (le_of_not_gt hlt),
          indicator_of_notMem fun (h : t ∈ Ioo 0 T) ↦ hlt h.2]

private lemma setIntegral_Ioo_split {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {g : ℝ → Y}
    (hg1 : IntegrableOn g (Ioo a b)) (hg2 : IntegrableOn g (Ioo b c)) :
    ∫ t in Ioo a c, g t = (∫ t in Ioo a b, g t) + ∫ t in Ioo b c, g t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    (hg1.congr_set_ae Ioo_ae_eq_Ioc.symm) (hg2.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma integrableOn_inner_of_memLp_top_td {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b : ℝ} {w g : ℝ → H}
    (hw : MemLp w ⊤ (volume.restrict (Ioo a b))) (hg : IntegrableOn g (Ioo a b)) :
    IntegrableOn (fun t ↦ ⟪w t, g t⟫_ℝ) (Ioo a b) :=
  (hg.norm.const_mul (eLpNorm w ⊤ (volume.restrict (Ioo a b))).toReal).mono'
    (hw.aestronglyMeasurable.inner hg.aestronglyMeasurable) <|
    (ae_norm_le_toReal_eLpNorm_top_td hw).mono fun _ ht ↦
      Real.norm_eq_abs _ ▸ (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma integrableOn_dirichlet_of_memLp_top_td {d m : ℕ} {s a b : ℝ} {Ω : Set (ES d)}
    {u φ : ℝ → VFS d m s Ω} (hu : MemLp u ⊤ (volume.restrict (Ioo a b)))
    (hφ : IntegrableOn φ (Ioo a b)) :
    IntegrableOn (fun t ↦ (u t).1.fracDirichletForm (φ t).1) (Ioo a b) := by
  let B := VecFracSobolev.zeroOutsideDirichletFormCLM (ES d) m s Ω
  simp_rw [← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
  exact (hφ.norm.const_mul (eLpNorm u ⊤ (volume.restrict (Ioo a b))).toReal).mono'
    (B.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hφ.aestronglyMeasurable))
    ((ae_norm_le_toReal_eLpNorm_top_td hu).mono fun _ ht ↦ Real.norm_eq_abs _ ▸
      (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans
        (mul_le_mul_of_nonneg_right ht (norm_nonneg _)))

private lemma integrableOn_nemytskii_of_memLp_top_td {d m : ℕ} {s a b : ℝ} {Ω : Set (ES d)}
    {W : ES m → ℝ} {K C_W C_u : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (hCW : ∀ y, ‖gradient W y‖ ≤ C_W * (1 + ‖y‖)) (hΩ_bdd : IsBounded Ω)
    {u φ : ℝ → VFS d m s Ω} (hu : MemLp u ⊤ (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C_u) (hφ : IntegrableOn φ (Ioo a b)) :
    IntegrableOn (fun t ↦ ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ)
      (Ioo a b) := by
  simp_rw [integral_inner_gradient_eq_nemytskii_td hK hLip_W hΩ_bdd]
  let J := VecFracSobolev.toL2DomainCLM (ES d) m s Ω; have hJφ := J.integrable_comp hφ
  let C_nem := Real.sqrt (2 * C_W ^ 2 * ((volume Ω).toReal + C_u ^ 2))
  exact (hJφ.norm.const_mul C_nem).mono' ((((continuous_nemytskiiGradLp_td W hK hLip_W
    hΩ_bdd).comp J.continuous).comp_aestronglyMeasurable hu.aestronglyMeasurable).inner
    hJφ.aestronglyMeasurable) (hu_bdd.mono fun _ ht ↦ Real.norm_eq_abs _ ▸
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (norm_nemytskiiGradLp_le_of_linear W hK hLip_W hCW hΩ_bdd ht) (norm_nonneg _)))

private lemma abs_integral_Ioo_le_const_mul_td {a b C : ℝ} {f η : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b)) (hη : IntegrableOn (fun t ↦ |η t|) (Ioo a b))
    (hbdd : ∀ᵐ t ∂volume.restrict (Ioo a b), |f t| ≤ C * |η t|) :
    |∫ t in Ioo a b, f t| ≤ C * ∫ t in Ioo a b, |η t| :=
  abs_integral_le_integral_abs.trans
    ((integral_mono_ae hf.abs (hη.const_mul C) hbdd).trans_eq (integral_const_mul _ _))

private lemma memLp_slicePenalty_td {d m : ℕ} {s a b : ℝ} {Ω : Set (ES d)}
    (eb : VecFracSobolev.DirichletEigenbasis (ES d) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × ES d))} (hS_pen : MeasurableSet S_pen)
    (w : Lp (L2D d m Ω) 2 (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (w t)) 2 (volume.restrict (Ioo a b)) :=
  have := isFiniteMeasure_Ioo_td a b
  (Lp.memLp w).norm.mono' (integrable_slicePenaltyCLM_comp eb hS_pen
    ((Lp.memLp w).integrable one_le_two)).aestronglyMeasurable
    (.of_forall fun t ↦ norm_slicePenaltyCLM_apply_le hS_pen Ω t (w t))

private def slicePenaltyBochnerCLM_td {d m : ℕ} {s a b : ℝ} {Ω : Set (ES d)}
    (eb : VecFracSobolev.DirichletEigenbasis (ES d) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × ES d))} (hS_pen : MeasurableSet S_pen) :
    Lp (L2D d m Ω) 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (L2D d m Ω) 2 (volume.restrict (Ioo a b)) :=
  let F (w : Lp (L2D d m Ω) 2 (volume.restrict (Ioo a b))) :=
    (memLp_slicePenalty_td eb hS_pen w).toLp (fun t ↦ slicePenaltyCLM m S_pen hS_pen Ω t (w t))
  LinearMap.mkContinuous
    ({ toFun := F
       map_add' := fun w₁ w₂ ↦ ((memLp_slicePenalty_td eb hS_pen (w₁ + w₂)).toLp_congr
         ((memLp_slicePenalty_td eb hS_pen w₁).add (memLp_slicePenalty_td eb hS_pen w₂))
         ((Lp.coeFn_add w₁ w₂).mono fun _ ht ↦ by
           dsimp only [Pi.add_apply]; rw [ht, Pi.add_apply, map_add])).trans
         (MemLp.toLp_add _ _)
       map_smul' := fun c w ↦ ((memLp_slicePenalty_td eb hS_pen (c • w)).toLp_congr
         ((memLp_slicePenalty_td eb hS_pen w).const_smul c)
         ((Lp.coeFn_smul c w).mono fun _ ht ↦ by
           dsimp only [Pi.smul_apply]; rw [ht, Pi.smul_apply, map_smul])).trans
         (MemLp.toLp_const_smul c _) } : Lp _ 2 _ →ₗ[ℝ] Lp _ 2 _)
    1 fun w ↦ by
      change ‖F w‖ ≤ 1 * ‖w‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_slicePenalty_td eb hS_pen w).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top w).ne
        (eLpNorm_mono (memLp_slicePenalty_td eb hS_pen w).aestronglyMeasurable
          fun t ↦ norm_slicePenaltyCLM_apply_le hS_pen Ω t (w t))

private lemma slicePenaltyBochnerCLM_td_ae {d m : ℕ} {s a b : ℝ} {Ω : Set (ES d)}
    (eb : VecFracSobolev.DirichletEigenbasis (ES d) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × ES d))} (hS_pen : MeasurableSet S_pen)
    (w : ℝ → L2D d m Ω) (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
    (slicePenaltyBochnerCLM_td eb hS_pen (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)]
      fun τ ↦ slicePenaltyCLM m S_pen hS_pen Ω τ (w τ) :=
  ((memLp_slicePenalty_td eb hS_pen (hw.toLp w)).coeFn_toLp).trans <|
    hw.coeFn_toLp.mono fun _ h2 ↦ by simp [h2]

end Helpers

/-! ### Section 2: Extended Partition, Discrete Slices, and Step Solutions -/

section Partition

private def discTime (T : ℝ) (n k : ℕ) : ℝ := uniformPartitionTime (2 * T) (2 * n) k

private lemma discTime_eq_uniformPartitionTime (T : ℝ) (n k : ℕ) :
    discTime T n k = uniformPartitionTime T n k := by
  rw [discTime, uniformPartitionTime_def, uniformPartitionTime_def]; push_cast; ring

private lemma discTime_zero (T : ℝ) (n : ℕ) : discTime T n 0 = 0 :=
  uniformPartitionTime_zero (2 * T) (2 * n)

private lemma discTime_self (T : ℝ) {n : ℕ} (hn : 1 ≤ n) : discTime T n n = T :=
  (discTime_eq_uniformPartitionTime T n n).trans (uniformPartitionTime_self T hn)

private lemma discTime_two_mul (T : ℝ) {n : ℕ} (hn : 1 ≤ n) : discTime T n (2 * n) = 2 * T :=
  uniformPartitionTime_self (2 * T) (by omega)

private lemma discTime_nonneg {T : ℝ} (hT : 0 ≤ T) (n k : ℕ) : 0 ≤ discTime T n k :=
  by rw [discTime, uniformPartitionTime_def]; positivity

private lemma discTime_lt_succ {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    discTime T n k < discTime T n (k + 1) :=
  strictMono_uniformPartitionTime (by linarith) (by omega) (Nat.lt_succ_self k)

private lemma discTime_mono {T : ℝ} (hT : 0 ≤ T) {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    discTime T n k₁ ≤ discTime T n k₂ :=
  by rw [discTime, discTime, uniformPartitionTime_def, uniformPartitionTime_def]; gcongr

private lemma discTime_mem_Icc_two_mul {T : ℝ} (hT : 0 ≤ T) {n k : ℕ} (hk : k ≤ 2 * n) :
    discTime T n k ∈ Icc 0 (2 * T) := uniformPartitionTime_mem_Icc (by linarith) hk

private lemma discTime_sub_eq (T : ℝ) (n k : ℕ) :
    discTime T n (k + 1) - discTime T n k = T / (n : ℝ) :=
  by simp only [discTime_eq_uniformPartitionTime, uniformPartitionTime_succ_sub]

private def slabIdx (T : ℝ) (n : ℕ) (t : ℝ) : ℕ := Nat.floor ((n : ℝ) * t / T)

private lemma slabIdx_eq_of_mem_Ico {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {j : ℕ} {t : ℝ}
    (ht : t ∈ Ico (discTime T n j) (discTime T n (j + 1))) : slabIdx T n t = j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases ht with ⟨h1, h2⟩
  rw [discTime_eq_uniformPartitionTime, uniformPartitionTime_def] at h1 h2
  have hlo : (j : ℝ) ≤ (n : ℝ) * t / T :=
    (le_div_iff₀ hT).mpr (((div_le_iff₀ hn_pos).mp h1).trans_eq (by ring))
  exact (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo)).mpr ⟨hlo, by
    rw [div_lt_iff₀ hT, mul_comm (n : ℝ) t]
    exact lt_of_lt_of_eq ((lt_div_iff₀ hn_pos).mp h2) (by push_cast; ring)⟩

private lemma slabIdx_discTime {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    slabIdx T n (discTime T n k) = k :=
  slabIdx_eq_of_mem_Ico hT hn ⟨le_rfl, discTime_lt_succ hT hn k⟩

private lemma slabIdx_lt_of_lt_discTime {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {k : ℕ}
    {t : ℝ} (ht0 : 0 ≤ t) (htk : t < discTime T n k) : slabIdx T n t < k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [discTime_eq_uniformPartitionTime, uniformPartitionTime_def] at htk
  refine (Nat.floor_lt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) hT.le)).mpr ?_
  rw [div_lt_iff₀ hT, mul_comm (n : ℝ) t]
  exact lt_of_lt_of_eq ((lt_div_iff₀ hn_pos).mp htk) (by ring)

private lemma mem_Icc_discTime_slabIdx {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) :
    t ∈ Icc (discTime T n (slabIdx T n t)) (discTime T n (slabIdx T n t + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := (le_div_iff₀ hT).mp
    (Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n) ht0) hT.le))
  have h2 := ((div_lt_iff₀ hT).mp (Nat.lt_floor_add_one ((n : ℝ) * t / T))).le
  rw [mem_Icc, discTime_eq_uniformPartitionTime, discTime_eq_uniformPartitionTime,
    uniformPartitionTime_def, uniformPartitionTime_def, div_le_iff₀ hn_pos, le_div_iff₀ hn_pos,
    slabIdx, Nat.cast_add, Nat.cast_one, mul_comm t (n : ℝ)]; exact ⟨h1, h2⟩

private def discSlice {d : ℕ} (Ω : ℝ → Set (ES d)) (T : ℝ) (n k : ℕ) : Set (ES d) :=
  nonCylExtendSlice T Ω (discTime T n (min k (2 * n)))

private lemma discSlice_zero {d : ℕ} (Ω : ℝ → Set (ES d)) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    discSlice Ω T n 0 = Ω 0 :=
  by simp only [discSlice, Nat.zero_min, discTime_zero, nonCylExtendSlice_of_le _ hT]

private lemma discSlice_eq_of_le {d : ℕ} (Ω : ℝ → Set (ES d)) {T : ℝ} (hT : 0 ≤ T)
    {n k : ℕ} (hk : k ≤ n) : discSlice Ω T n k = Ω (discTime T n k) := by
  rw [discSlice, Nat.min_eq_left (hk.trans (by omega)), discTime_eq_uniformPartitionTime,
    nonCylExtendSlice_of_le _ (uniformPartitionTime_mem_Icc hT hk).2]

private lemma discSlice_subset_target {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : ℝ → Set (ES d)}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂) (n k : ℕ) :
    discSlice Ω T n k ⊆ Ω T := by
  dsimp only [discSlice]; by_cases hle : discTime T n (min k (2 * n)) ≤ T
  · rw [nonCylExtendSlice_of_le _ hle]
    exact hmono (discTime_mem_Icc_two_mul hT (Nat.min_le_right k (2 * n))).1 hle le_rfl
  · rw [nonCylExtendSlice_of_gt _ (lt_of_not_ge hle)]

private lemma discSlice_mono {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : ℝ → Set (ES d)}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : discSlice Ω T n k₁ ⊆ discSlice Ω T n k₂ :=
  nonCylExtendSlice_mono hmono (discTime_mem_Icc_two_mul hT (Nat.min_le_right k₁ (2 * n))).1
    (discTime_mono hT (min_le_min_right (2 * n) hk))
    (discTime_mem_Icc_two_mul hT (Nat.min_le_right k₂ (2 * n))).2

private lemma isOpen_discSlice {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : ℝ → Set (ES d)}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)) (n k : ℕ) : IsOpen (discSlice Ω T n k) :=
  isOpen_nonCylExtendSlice hT hΩ_open _ (discTime_mem_Icc_two_mul hT (Nat.min_le_right k (2 * n)))

private lemma subset_discSlice_of_le {d : ℕ} {T : ℝ} (hT : 0 ≤ T) {Ω : ℝ → Set (ES d)}
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    {r : ℝ} (hr : r ∈ Icc 0 T) {n j : ℕ} (hn : 1 ≤ n) (hj : r ≤ discTime T n j) :
    Ω r ⊆ discSlice Ω T n j := by
  dsimp only [discSlice]; rcases le_or_gt j (2 * n) with h1 | h2
  · rw [Nat.min_eq_left h1, ← nonCylExtendSlice_of_le Ω hr.2]
    exact nonCylExtendSlice_mono hmono hr.1 hj (discTime_mem_Icc_two_mul hT h1).2
  · rw [Nat.min_eq_right h2.le, discTime_two_mul T hn, ← nonCylExtendSlice_of_le Ω hr.2]
    exact nonCylExtendSlice_mono hmono hr.1 (hr.2.trans (by linarith)) le_rfl

end Partition

section DiscConstruction

private structure TimeDiscCtx (d m : ℕ) (s T : ℝ) where
  hd : 1 ≤ d
  hm : 1 ≤ m
  hs : 0 < s
  hT : 0 < T
  Ω : ℝ → Set (ES d)
  hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t)
  hΩ_ne : ∀ t ∈ Icc 0 T, (Ω t).Nonempty
  hΩT_bdd : IsBounded (Ω T)
  hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂
  hCylOpen : IsOpen (nonCylindricalDomain T Ω)
  W : ES m → ℝ
  hW : ContDiff ℝ 1 W
  hW_nonneg : ∀ y, 0 ≤ W y
  hW_zero : W 0 = 0
  K : ℝ
  hK_pos : 0 < K
  hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖
  C_W : ℝ
  hCW_pos : 0 < C_W
  hCW : ∀ y, ‖gradient W y‖ ≤ C_W * (1 + ‖y‖)
  C_P : ℝ
  hCP_pos : 0 < C_P
  hPoincare : ∀ u ∈ VFS d m s (Ω T), ‖u‖ ^ 2 ≤ C_P * u.fracSeminormSq
  f : ℝ → Lp (ES m) 2 (volume : Measure (ES d))
  hf : MemLp f ⊤ (volume.restrict (Ioo 0 T))
  u₀ : VFS d m s (Ω 0)
  v₀ : L2D d m (Ω 0)

private structure DiscStep {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n k : ℕ) where
  u_end : VFS d m s (ctx.Ω T)
  v_end : L2D d m (ctx.Ω T)
  hu_mem : u_end.1 ∈ VFS d m s (discSlice ctx.Ω T n k)
  hv_zero : ∀ᵐ x ∂volume.restrict (ctx.Ω T), x ∉ discSlice ctx.Ω T n k → v_end x = 0

private def f_T {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (τ : ℝ) : L2D d m (ctx.Ω T) :=
  LpToLpRestrictCLM (ES d) (ES m) ℝ volume 2 (ctx.Ω T) (nonCylExtendForcing T ctx.f τ)

private lemma memLp_f_T {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) :
    MemLp (f_T ctx) ⊤ (volume.restrict (Ioo 0 (2 * T))) := by
  change MemLp (fun τ ↦ LpToLpRestrictCLM (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin m)) ℝ
    volume 2 (ctx.Ω T) (nonCylExtendForcing T ctx.f τ)) ⊤ (volume.restrict (Ioo 0 (2 * T)))
  exact ContinuousLinearMap.comp_memLp' _ (memLp_nonCylExtendForcing_top ctx.hf)

private def u₀_T {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : VFS d m s (ctx.Ω T) :=
  VecFracSobolev.zeroOutsideInclusionCLM (ctx.hmono le_rfl ctx.hT.le le_rfl) ctx.u₀

private def v₀_T {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : L2D d m (ctx.Ω T) :=
  extendZeroL2CLM (ES d) m (ctx.hΩ_open 0 ⟨le_rfl, ctx.hT.le⟩).measurableSet
    (ctx.hmono le_rfl ctx.hT.le le_rfl) ctx.v₀

private abbrev StepSolProp {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n k : ℕ) (prev : DiscStep ctx n k) (u_seg : ℝ → VFS d m s (discSlice ctx.Ω T n k))
    (v_seg : ℝ → L2D d m (discSlice ctx.Ω T n k))
    (u''_seg : ℝ → StrongDual ℝ (VFS d m s (discSlice ctx.Ω T n k))) : Prop :=
  IsCylWeakSolutionOn (discTime T n k) (discTime T n (k + 1)) s (discSlice ctx.Ω T n k) ctx.W
    (fun τ ↦ LpToLpRestrictCLM _ _ ℝ volume 2 (discSlice ctx.Ω T n k)
      (nonCylExtendForcing T ctx.f τ))
    ⟨prev.u_end.1, prev.hu_mem⟩
    (restrictL2CLM (ES d) m (discSlice_subset_target ctx.hT.le ctx.hmono n k) prev.v_end)
    u_seg v_seg u''_seg ∧
    ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (discSlice ctx.Ω T n k) (u_seg t))
      (Icc (discTime T n k) (discTime T n (k + 1))) ∧
    IsScalarlyContinuousOn u_seg (Icc (discTime T n k) (discTime T n (k + 1))) ∧
    ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (discSlice ctx.Ω T n k) (v_seg t))
      (Icc (discTime T n k) (discTime T n (k + 1))) ∧
    IsScalarlyContinuousOn v_seg (Icc (discTime T n k) (discTime T n (k + 1))) ∧
    ∀ t ∈ Icc (discTime T n k) (discTime T n (k + 1)),
      cylEnergy (discSlice ctx.Ω T n k) ctx.W (u_seg t) (v_seg t) ≤
        cylEnergy (discSlice ctx.Ω T n k) ctx.W ⟨prev.u_end.1, prev.hu_mem⟩
          (restrictL2CLM (ES d) m (discSlice_subset_target ctx.hT.le ctx.hmono n k) prev.v_end) +
        ∫ τ in Ioo (discTime T n k) t,
          ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (discSlice ctx.Ω T n k)
            (nonCylExtendForcing T ctx.f τ), v_seg τ⟫_ℝ

private lemma exists_stepSol {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (prev : DiscStep ctx n k) :
    ∃ u_seg v_seg u''_seg, StepSolProp ctx n k prev u_seg v_seg u''_seg :=
  exists_cylWeakSolutionOn ctx.hd ctx.hm ctx.hs (discTime_lt_succ ctx.hT hn k)
    (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k)
    ((ctx.hΩ_ne 0 ⟨le_rfl, ctx.hT.le⟩).mono
      (discSlice_zero ctx.Ω ctx.hT.le n ▸ discSlice_mono ctx.hT.le ctx.hmono n (Nat.zero_le k)))
    (ctx.hΩT_bdd.subset (discSlice_subset_target ctx.hT.le ctx.hmono n k)) ctx.hW ctx.hW_nonneg
    ⟨ctx.K, ctx.hK_pos, ctx.hLip_W⟩ (ContinuousLinearMap.comp_memLp' _
      (memLp_nonCylExtendForcing_Ioo (discTime_nonneg ctx.hT.le n k) ctx.hf))
    ⟨prev.u_end.1, prev.hu_mem⟩
    (restrictL2CLM (ES d) m (discSlice_subset_target ctx.hT.le ctx.hmono n k) prev.v_end)

private def stepU {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (prev : DiscStep ctx n k) :
    ℝ → VFS d m s (discSlice ctx.Ω T n k) := (exists_stepSol ctx n hn k prev).choose

private def stepV {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (prev : DiscStep ctx n k) :
    ℝ → L2D d m (discSlice ctx.Ω T n k) := (exists_stepSol ctx n hn k prev).choose_spec.choose

private lemma stepSpec {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (prev : DiscStep ctx n k) :
    StepSolProp ctx n k prev (stepU ctx n hn k prev) (stepV ctx n hn k prev)
      (exists_stepSol ctx n hn k prev).choose_spec.choose_spec.choose :=
  (exists_stepSol ctx n hn k prev).choose_spec.choose_spec.choose_spec

private def discStep {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) : ∀ k : ℕ, DiscStep ctx n k
  | 0 =>
    { u_end := u₀_T ctx, v_end := v₀_T ctx
      hu_mem := by
        rw [discSlice_zero _ ctx.hT.le n]; dsimp only [u₀_T]
        rw [VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]; exact ctx.u₀.2
      hv_zero := by
        rw [discSlice_zero _ ctx.hT.le n]; dsimp only [v₀_T]
        exact (extendZeroL2CLM_ae (ctx.hΩ_open 0 ⟨le_rfl, ctx.hT.le⟩).measurableSet
          (ctx.hmono le_rfl ctx.hT.le le_rfl) ctx.v₀).mono fun x hx hx0 ↦ by
            rw [hx, indicator_of_notMem hx0] }
  | k + 1 =>
    let prev := discStep ctx n hn k
    { u_end := VecFracSobolev.zeroOutsideInclusionCLM
        (discSlice_subset_target ctx.hT.le ctx.hmono n k)
        (stepU ctx n hn k prev (discTime T n (k + 1)))
      v_end := extendZeroL2CLM (ES d) m (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
        (discSlice_subset_target ctx.hT.le ctx.hmono n k)
        (stepV ctx n hn k prev (discTime T n (k + 1)))
      hu_mem := by
        rw [VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
        exact VecFracSobolev.zeroOutsideSubmodule_mono
          (discSlice_mono ctx.hT.le ctx.hmono n (Nat.le_succ k))
          (stepU ctx n hn k prev (discTime T n (k + 1))).2
      hv_zero := (extendZeroL2CLM_ae (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
        (discSlice_subset_target ctx.hT.le ctx.hmono n k)
        (stepV ctx n hn k prev (discTime T n (k + 1)))).mono fun _ hx hx0 ↦ by
          rw [hx, indicator_of_notMem fun hm ↦
            hx0 (discSlice_mono ctx.hT.le ctx.hmono n (Nat.le_succ k) hm)] }

private def segU {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) (t : ℝ) : VFS d m s (ctx.Ω T) :=
  VecFracSobolev.zeroOutsideInclusionCLM (discSlice_subset_target ctx.hT.le ctx.hmono n k)
    (stepU ctx n hn k (discStep ctx n hn k) t)

private def segV {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) (t : ℝ) : L2D d m (ctx.Ω T) :=
  extendZeroL2CLM (ES d) m (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
    (discSlice_subset_target ctx.hT.le ctx.hmono n k) (stepV ctx n hn k (discStep ctx n hn k) t)

private lemma segU_left {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) : segU ctx n hn k (discTime T n k) = (discStep ctx n hn k).u_end := by
  have hsol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
  rw [isCylWeakSolutionOn_iff] at hsol; dsimp only [segU]
  exact Subtype.ext (by rw [VecFracSobolev.zeroOutsideInclusionCLM_apply_coe, hsol.2.2.2.2.2.1])

private lemma segV_left {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (k : ℕ) : segV ctx n hn k (discTime T n k) = (discStep ctx n hn k).v_end := by
  have hsol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
  rw [isCylWeakSolutionOn_iff] at hsol; dsimp only [segV]; rw [hsol.2.2.2.2.2.2.1]
  exact extendZeroL2CLM_restrictL2CLM_of_ae_zero
    (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
    (discSlice_subset_target ctx.hT.le ctx.hmono n k) (discStep ctx n hn k).hv_zero

private def u_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (t : ℝ) : VFS d m s (ctx.Ω T) := segU ctx n hn (slabIdx T n t) t

private def v_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (t : ℝ) : L2D d m (ctx.Ω T) := segV ctx n hn (slabIdx T n t) t

private lemma u_disc_zero {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n) :
    u_disc ctx n hn 0 = u₀_T ctx := by
  rw [u_disc, show slabIdx T n 0 = 0 by simp [slabIdx], ← discTime_zero T n, segU_left]; rfl

private lemma v_disc_zero {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n) :
    v_disc ctx n hn 0 = v₀_T ctx := by
  rw [v_disc, show slabIdx T n 0 = 0 by simp [slabIdx], ← discTime_zero T n, segV_left]; rfl

private lemma u_disc_eqOn_Icc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    EqOn (u_disc ctx n hn) (segU ctx n hn j) (Icc (discTime T n j) (discTime T n (j + 1))) :=
  fun _ ht ↦ by
    dsimp only [u_disc]; rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [slabIdx_discTime ctx.hT hn (j + 1), segU_left]; rfl
    · rw [slabIdx_eq_of_mem_Ico ctx.hT hn ⟨ht.1, hlt⟩]

private lemma v_disc_eqOn_Icc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) (n : ℕ) (hn : 1 ≤ n)
    (j : ℕ) :
    EqOn (v_disc ctx n hn) (segV ctx n hn j) (Icc (discTime T n j) (discTime T n (j + 1))) :=
  fun _ ht ↦ by
    dsimp only [v_disc]; rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · rw [slabIdx_discTime ctx.hT hn (j + 1), segV_left]; rfl
    · rw [slabIdx_eq_of_mem_Ico ctx.hT hn ⟨ht.1, hlt⟩]

end DiscConstruction

/-! ### Section 3: Piecewise Regularity, Weak Derivative, and Wave Grönwall Bounds -/

section PiecewiseProperties

private lemma continuousOn_piecewise_Icc_td {Y : Type*} [TopologicalSpace Y] {T : ℝ}
    (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) {g : ℝ → Y}
    (hseg : ∀ k, ContinuousOn g (Icc (discTime T n k) (discTime T n (k + 1)))) :
    ContinuousOn g (Icc 0 (2 * T)) := by
  suffices h : ∀ k, ContinuousOn g (Icc 0 (discTime T n k)) from discTime_two_mul T hn ▸ h (2 * n)
  intro k; induction k with
  | zero => rw [discTime_zero, Icc_self]; exact continuousOn_singleton _ _
  | succ k ih =>
    rw [← Icc_union_Icc_eq_Icc (discTime_nonneg hT n k) (discTime_mono hT (Nat.le_succ k))]
    exact ih.union_of_isClosed (hseg k) isClosed_Icc isClosed_Icc

private lemma memLp_piecewise_Ioo_top_td {Y : Type*} [NormedAddCommGroup Y] {T : ℝ}
    (hT : 0 ≤ T) {n : ℕ} (hn : 1 ≤ n) {g : ℝ → Y}
    (hseg : ∀ k, MemLp g ⊤ (volume.restrict (Ioo (discTime T n k) (discTime T n (k + 1))))) :
    MemLp g ⊤ (volume.restrict (Ioo 0 (2 * T))) := by
  suffices h : ∀ k, MemLp g ⊤ (volume.restrict (Ioo 0 (discTime T n k))) from
    discTime_two_mul T hn ▸ h (2 * n)
  intro k; induction k with
  | zero => rw [discTime_zero, Ioo_eq_empty (lt_irrefl 0), Measure.restrict_empty]; simp [MemLp]
  | succ k ih =>
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← Ioc_union_Ioc_eq_Ioc (discTime_nonneg hT n k) (discTime_mono hT (Nat.le_succ k))]
    exact ((ih.mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge).add_measure
      ((hseg k).mono_measure (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge)).mono_measure
      (Measure.restrict_union_le _ _)

private lemma continuousOn_toL2_u_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn t))
      (Icc 0 (2 * T)) :=
  continuousOn_piecewise_Icc_td ctx.hT.le hn fun k ↦
    ((extendZeroL2CLM (ES d) m (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
      (discSlice_subset_target ctx.hT.le ctx.hmono n k)).continuous.comp_continuousOn
      (stepSpec ctx n hn k (discStep ctx n hn k)).2.1).congr fun t ht ↦ by
        dsimp only [Function.comp_apply]
        rw [u_disc_eqOn_Icc ctx n hn k ht, segU, toL2DomainCLM_zeroOutsideInclusionCLM]

private lemma continuousOn_dual0_v_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) :
    ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω 0)
      (restrictL2CLM _ m (ctx.hmono le_rfl ctx.hT.le le_rfl) (v_disc ctx n hn t)))
      (Icc 0 (2 * T)) :=
  continuousOn_piecewise_Icc_td ctx.hT.le hn fun k ↦ by
    have h0_sub : ctx.Ω 0 ⊆ discSlice ctx.Ω T n k :=
      discSlice_zero ctx.Ω ctx.hT.le n ▸ discSlice_mono ctx.hT.le ctx.hmono n (Nat.zero_le k)
    refine ((ContinuousLinearMap.precomp ℝ
      (VecFracSobolev.zeroOutsideInclusionCLM h0_sub)).continuous.comp_continuousOn
      (stepSpec ctx n hn k (discStep ctx n hn k)).2.2.2.1).congr fun t ht ↦ ?_
    ext ψ; dsimp only [Function.comp_apply]
    rw [v_disc_eqOn_Icc ctx n hn k ht, segV, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, VecFracSobolev.l2ToDualCLM_apply,
      VecFracSobolev.l2ToDualCLM_apply, restrictL2CLM_extendZeroL2CLM_of_subset
        (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet h0_sub
        (discSlice_subset_target ctx.hT.le ctx.hmono n k), inner_restrictL2CLM_toL2DomainCLM_td]

private lemma memLp_u_disc_top {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) : MemLp (u_disc ctx n hn) ⊤ (volume.restrict (Ioo 0 (2 * T))) :=
  memLp_piecewise_Ioo_top_td ctx.hT.le hn fun k ↦ by
    have hsol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
    rw [isCylWeakSolutionOn_iff] at hsol
    exact ((VecFracSobolev.zeroOutsideInclusionCLM
      (discSlice_subset_target ctx.hT.le ctx.hmono n k)).comp_memLp' hsol.1).ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun _ ht ↦
        (u_disc_eqOn_Icc ctx n hn k (Ioo_subset_Icc_self ht)).symm))

private lemma memLp_v_disc_top {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) : MemLp (v_disc ctx n hn) ⊤ (volume.restrict (Ioo 0 (2 * T))) :=
  memLp_piecewise_Ioo_top_td ctx.hT.le hn fun k ↦ by
    have hsol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
    rw [isCylWeakSolutionOn_iff] at hsol
    exact ((extendZeroL2CLM (ES d) m (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
      (discSlice_subset_target ctx.hT.le ctx.hmono n k)).comp_memLp' hsol.2.1).ae_eq
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun _ ht ↦
        (v_disc_eqOn_Icc ctx n hn k (Ioo_subset_Icc_self ht)).symm))

private lemma hasWeakLineDerivOn_u_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) :
    HasWeakLineDerivOn volume ⟨Ioo 0 (2 * T), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn t))
      (v_disc ctx n hn) 1 := by
  have := isFiniteMeasure_Ioo_td 0 (2 * T)
  have hv_int : IntegrableOn (v_disc ctx n hn) (Ioo 0 (2 * T)) :=
    (memLp_v_disc_top ctx n hn).integrable le_top
  have hsub_eq : ∀ k ≤ 2 * n, ∀ t ∈ Icc 0 (discTime T n k),
      VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn t) -
        VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn 0) =
        ∫ τ in 0..t, v_disc ctx n hn τ := by
    intro k; induction k with
    | zero => intro _ t ht; rw [discTime_zero, Icc_self, mem_singleton_iff] at ht; subst ht; simp
    | succ k ih =>
      intro hk1 t ht; rcases le_or_gt t (discTime T n k) with hle | hgt
      · exact ih (Nat.le_of_succ_le hk1) t ⟨ht.1, hle⟩
      · have h0k := discTime_nonneg ctx.hT.le n k
        have ht_slab : t ∈ Icc (discTime T n k) (discTime T n (k + 1)) := ⟨hgt.le, ht.2⟩
        have hk_slab : discTime T n k ∈ Icc (discTime T n k) (discTime T n (k + 1)) :=
          ⟨le_rfl, (discTime_lt_succ ctx.hT hn k).le⟩
        have hsol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
        rw [isCylWeakSolutionOn_iff] at hsol
        have hv_seg_int : IntegrableOn (stepV ctx n hn k (discStep ctx n hn k))
            (Ioo (discTime T n k) (discTime T n (k + 1))) :=
          have := isFiniteMeasure_Ioo_td (discTime T n k) (discTime T n (k + 1))
          hsol.2.1.integrable le_top
        have hA_meas := (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
        have hA_sub := discSlice_subset_target ctx.hT.le ctx.hmono n k
        have h_slab_eq : VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn t) -
            VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn (discTime T n k)) =
            ∫ τ in discTime T n k..t, v_disc ctx n hn τ := by
          rw [u_disc_eqOn_Icc ctx n hn k ht_slab, u_disc_eqOn_Icc ctx n hn k hk_slab, segU, segU,
            toL2DomainCLM_zeroOutsideInclusionCLM hA_meas hA_sub,
            toL2DomainCLM_zeroOutsideInclusionCLM hA_meas hA_sub, ← map_sub,
            ← hsol.2.2.2.1.integral_eq_sub hv_seg_int
              (stepSpec ctx n hn k (discStep ctx n hn k)).2.1 EventuallyEq.rfl hk_slab ht_slab,
            ← (extendZeroL2CLM (ES d) m hA_meas hA_sub).intervalIntegral_comp_comm
              ((intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr
                (hv_seg_int.mono_set (Ioo_subset_Ioo_right ht.2)))]
          exact intervalIntegral.integral_congr fun τ hτ ↦ by
            rw [uIcc_of_le hgt.le] at hτ
            exact (v_disc_eqOn_Icc ctx n hn k ⟨hτ.1, hτ.2.trans ht.2⟩).symm
        have ht_2T : t ≤ 2 * T := ht.2.trans (discTime_two_mul T hn ▸ discTime_mono ctx.hT.le hk1)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le h0k).mpr
            (hv_int.mono_set (Ioo_subset_Ioo_right (hgt.le.trans ht_2T))))
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr
            (hv_int.mono_set (Ioo_subset_Ioo h0k ht_2T))),
          ← ih (Nat.le_of_succ_le hk1) (discTime T n k) ⟨h0k, le_rfl⟩, ← h_slab_eq]; abel
  have heq : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u_disc ctx n hn t)) =ᵐ[
      volume.restrict (Ioo 0 (2 * T))] fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T)
        (u_disc ctx n hn 0) + ∫ τ in 0..t, v_disc ctx n hn τ :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      dsimp only; rw [← hsub_eq (2 * n) le_rfl t
        (discTime_two_mul T hn ▸ Ioo_subset_Icc_self ht), add_sub_cancel]
  exact (((hasWeakLineDerivOn_const _).add
    (hasWeakLineDerivOn_intervalIntegral_left hv_int)).congr_ae heq.symm).congr_ae_deriv
    (EventuallyEq.of_eq (zero_add _))

private lemma cylEnergy_u_disc_le {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) : ∀ t ∈ Icc 0 (2 * T),
      cylEnergy (ctx.Ω T) ctx.W (u_disc ctx n hn t) (v_disc ctx n hn t) ≤
        cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx) +
          ∫ τ in Ioo 0 t, ⟪f_T ctx τ, v_disc ctx n hn τ⟫_ℝ := by
  have := isFiniteMeasure_Ioo_td 0 (2 * T)
  have hfv_int := integrableOn_inner_of_memLp_top_td (memLp_f_T ctx)
    ((memLp_v_disc_top ctx n hn).integrable le_top)
  suffices h : ∀ k ≤ 2 * n, ∀ t ∈ Icc 0 (discTime T n k),
      cylEnergy (ctx.Ω T) ctx.W (u_disc ctx n hn t) (v_disc ctx n hn t) ≤
        cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx) +
          ∫ τ in Ioo 0 t, ⟪f_T ctx τ, v_disc ctx n hn τ⟫_ℝ from
    fun t ht ↦ h (2 * n) le_rfl t (discTime_two_mul T hn ▸ ht)
  intro k; induction k with
  | zero => intro _ t ht; rw [discTime_zero, Icc_self, mem_singleton_iff] at ht
            subst ht; rw [u_disc_zero, v_disc_zero, Ioo_self, setIntegral_empty, add_zero]
  | succ k ih =>
    intro hk1 t ht; rcases le_or_gt t (discTime T n k) with hle | hgt
    · exact ih (Nat.le_of_succ_le hk1) t ⟨ht.1, hle⟩
    · have h0k := discTime_nonneg ctx.hT.le n k
      have ht_slab : t ∈ Icc (discTime T n k) (discTime T n (k + 1)) := ⟨hgt.le, ht.2⟩
      have hk_slab : discTime T n k ∈ Icc (discTime T n k) (discTime T n (k + 1)) :=
        ⟨le_rfl, (discTime_lt_succ ctx.hT hn k).le⟩
      have hA_meas := (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
      have hA_sub := discSlice_subset_target ctx.hT.le ctx.hmono n k
      have h_lhs : cylEnergy (ctx.Ω T) ctx.W (u_disc ctx n hn t) (v_disc ctx n hn t) =
          cylEnergy (discSlice ctx.Ω T n k) ctx.W (stepU ctx n hn k (discStep ctx n hn k) t)
            (stepV ctx n hn k (discStep ctx n hn k) t) := by
        rw [u_disc_eqOn_Icc ctx n hn k ht_slab, v_disc_eqOn_Icc ctx n hn k ht_slab, segU, segV,
          cylEnergy_zeroOutsideInclusionCLM_extendZeroL2CLM hA_meas hA_sub ctx.hW_zero,
          cylEnergy_eq_nonCylInitialEnergy]
      have h_init : cylEnergy (discSlice ctx.Ω T n k) ctx.W
            ⟨(discStep ctx n hn k).u_end.1, (discStep ctx n hn k).hu_mem⟩
            (restrictL2CLM _ m hA_sub (discStep ctx n hn k).v_end) =
          cylEnergy (ctx.Ω T) ctx.W (u_disc ctx n hn (discTime T n k))
            (v_disc ctx n hn (discTime T n k)) := by
        rw [cylEnergy_eq_nonCylInitialEnergy,
          ← cylEnergy_zeroOutsideInclusionCLM_extendZeroL2CLM hA_meas hA_sub ctx.hW_zero,
          u_disc_eqOn_Icc ctx n hn k hk_slab, segU_left, v_disc_eqOn_Icc ctx n hn k hk_slab,
          segV_left, extendZeroL2CLM_restrictL2CLM_of_ae_zero hA_meas hA_sub
            (discStep ctx n hn k).hv_zero]
        congr 1; exact Subtype.ext (VecFracSobolev.zeroOutsideInclusionCLM_apply_coe _ _)
      have h_work : (∫ τ in Ioo (discTime T n k) t,
            ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (discSlice ctx.Ω T n k)
              (nonCylExtendForcing T ctx.f τ),
              stepV ctx n hn k (discStep ctx n hn k) τ⟫_ℝ) =
          ∫ τ in Ioo (discTime T n k) t, ⟪f_T ctx τ, v_disc ctx n hn τ⟫_ℝ :=
        setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
          rw [v_disc_eqOn_Icc ctx n hn k
            (Ioo_subset_Icc_self (Ioo_subset_Ioo_right ht.2 hτ)), segV]
          exact inner_lpToLpRestrictCLM_extendZeroL2CLM hA_meas hA_sub _ _
      have ht_2T : t ≤ 2 * T := ht.2.trans (discTime_two_mul T hn ▸ discTime_mono ctx.hT.le hk1)
      linarith [(stepSpec ctx n hn k (discStep ctx n hn k)).2.2.2.2.2 t ht_slab,
        ih (Nat.le_of_succ_le hk1) (discTime T n k) ⟨h0k, le_rfl⟩,
        setIntegral_Ioo_split h0k hgt.le
          (hfv_int.mono_set (Ioo_subset_Ioo_right (hgt.le.trans ht_2T)))
          (hfv_int.mono_set (Ioo_subset_Ioo h0k ht_2T))]

private def discGronwallB {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : ℝ :=
  waveGronwallBound 0 (2 * T) (cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx)) (f_T ctx)
private def discCv {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : ℝ :=
  Real.sqrt (discGronwallB ctx)
private def discCu {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : ℝ :=
  Real.sqrt (ctx.C_P * discGronwallB ctx)

private lemma norm_u_disc_and_v_disc_le {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ t ∈ Icc 0 (2 * T), ‖u_disc ctx n hn t‖ ≤ discCu ctx) ∧
      (∀ t ∈ Icc 0 (2 * T), ‖v_disc ctx n hn t‖ ≤ discCv ctx) := by
  have hΩT_meas := (ctx.hΩ_open T ⟨ctx.hT.le, le_rfl⟩).measurableSet
  have hgron := wave_gronwall_bound_of_memLp_top (by linarith [ctx.hT] : (0 : ℝ) ≤ 2 * T)
    (E₀ := cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx))
    (by rw [cylEnergy_of_nonneg _ ctx.hW_nonneg]
        exact add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity)
          (VecFracSobolev.fracSeminormSq_nonneg _)))
          (setIntegral_nonneg hΩT_meas fun _ _ ↦ ctx.hW_nonneg _))
    (memLp_f_T ctx) (memLp_v_disc_top ctx n hn)
    (semSq := fun t ↦ (u_disc ctx n hn t).1.fracSeminormSq)
    (fun _ _ ↦ VecFracSobolev.fracSeminormSq_nonneg _) fun t ht ↦ by
      have he := cylEnergy_u_disc_le ctx n hn t ht
      rw [cylEnergy_of_nonneg _ ctx.hW_nonneg] at he
      linarith [setIntegral_nonneg (μ := volume) hΩT_meas fun x _ ↦
        ctx.hW_nonneg ((u_disc ctx n hn t).1.toLp x)]
  exact ⟨fun t ht ↦ Real.le_sqrt_of_sq_le <| (ctx.hPoincare _ (u_disc ctx n hn t).2).trans
    (mul_le_mul_of_nonneg_left ((hgron t ht).2.trans' (le_add_of_nonneg_left (sq_nonneg _)))
      ctx.hCP_pos.le),
    fun t ht ↦ Real.le_sqrt_of_sq_le <| (hgron t ht).2.trans'
      (le_add_of_nonneg_right (VecFracSobolev.fracSeminormSq_nonneg _))⟩

end PiecewiseProperties

/-! ### Section 4: Telescoping Weak Equation and Uniform Dual Lipschitz Estimates -/

section TelescopingAndDualLipschitz

private lemma disc_telescoping_weak_eq {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) (K : ℕ) (hK_le : K ≤ 2 * n)
    {φ : ℝ → VFS d m s (ctx.Ω T)} {φ_cont φ' : ℝ → L2D d m (ctx.Ω T)}
    (hφ_int : Integrable φ (volume.restrict (Ioo 0 (discTime T n K))))
    (hφ'_int : Integrable φ' (volume.restrict (Ioo 0 (discTime T n K))))
    (hφ_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 (discTime T n K), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)) φ' 1)
    (hφ_cont : ContinuousOn φ_cont (Icc 0 (discTime T n K)))
    (hφ_ae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t))
      =ᵐ[volume.restrict (Ioo 0 (discTime T n K))] φ_cont)
    (hφ_0 : φ_cont 0 = 0) (hφ_K : φ_cont (discTime T n K) = 0)
    (hslab : ∀ j < K, ∀ᵐ t ∂volume.restrict (Ioo (discTime T n j) (discTime T n (j + 1))),
      (φ t).1 ∈ VFS d m s (discSlice ctx.Ω T n j)) :
    -(∫ t in Ioo 0 (discTime T n K), ⟪v_disc ctx n hn t, φ' t⟫_ℝ) +
      (∫ t in Ioo 0 (discTime T n K), (u_disc ctx n hn t).1.fracDirichletForm (φ t).1) +
      (∫ t in Ioo 0 (discTime T n K),
        ∫ x in ctx.Ω T, ⟪gradient ctx.W ((u_disc ctx n hn t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
    ∫ t in Ioo 0 (discTime T n K),
      ⟪f_T ctx t, VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)⟫_ℝ := by
  have hsub_K : Ioo 0 (discTime T n K) ⊆ Ioo 0 (2 * T) :=
    Ioo_subset_Ioo_right (discTime_two_mul T hn ▸ discTime_mono ctx.hT.le hK_le)
  have hu_top := (memLp_u_disc_top ctx n hn).mono_measure (Measure.restrict_mono hsub_K le_rfl)
  have hi_v := integrableOn_inner_of_memLp_top_td
    ((memLp_v_disc_top ctx n hn).mono_measure (Measure.restrict_mono hsub_K le_rfl)) hφ'_int
  have hi_dir := integrableOn_dirichlet_of_memLp_top_td hu_top hφ_int
  have hi_nem := integrableOn_nemytskii_of_memLp_top_td ctx.hK_pos.le ctx.hLip_W ctx.hCW
    ctx.hΩT_bdd hu_top ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (norm_u_disc_and_v_disc_le ctx n hn).1 t (Ioo_subset_Icc_self (hsub_K ht))) hφ_int
  have hi_f := integrableOn_inner_of_memLp_top_td
    ((memLp_f_T ctx).mono_measure (Measure.restrict_mono hsub_K le_rfl))
    ((VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T)).integrable_comp hφ_int)
  suffices hpart : ∀ k ≤ K,
      -(∫ t in Ioo 0 (discTime T n k), ⟪v_disc ctx n hn t, φ' t⟫_ℝ) +
        (∫ t in Ioo 0 (discTime T n k), (u_disc ctx n hn t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo 0 (discTime T n k), ∫ x in ctx.Ω T,
          ⟪gradient ctx.W ((u_disc ctx n hn t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
      ⟪v_disc ctx n hn 0, φ_cont 0⟫_ℝ -
        ⟪v_disc ctx n hn (discTime T n k), φ_cont (discTime T n k)⟫_ℝ +
        ∫ t in Ioo 0 (discTime T n k),
          ⟪f_T ctx t, VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)⟫_ℝ by
    simpa only [hφ_0, hφ_K, inner_zero_right, sub_zero, zero_add] using hpart K le_rfl
  intro k; induction k with
  | zero => intro _; rw [discTime_zero]; simp
  | succ k ih =>
    intro hk1
    have h0k := discTime_nonneg ctx.hT.le n k
    have hkk1 : discTime T n k ≤ discTime T n (k + 1) := (discTime_lt_succ ctx.hT hn k).le
    have hk1K : discTime T n (k + 1) ≤ discTime T n K := discTime_mono ctx.hT.le hk1
    have hsub_0k : Ioo 0 (discTime T n k) ⊆ Ioo 0 (discTime T n K) :=
      Ioo_subset_Ioo_right (hkk1.trans hk1K)
    have hsub_slab : Ioo (discTime T n k) (discTime T n (k + 1)) ⊆ Ioo 0 (discTime T n K) :=
      Ioo_subset_Ioo h0k hk1K
    let A := discSlice ctx.Ω T n k
    have hA_meas := (isOpen_discSlice ctx.hT.le ctx.hΩ_open n k).measurableSet
    have hA_sub := discSlice_subset_target ctx.hT.le ctx.hmono n k
    let φ_A := fun t ↦ zeroOutsideProjCLM m s A (ctx.Ω T) (φ t)
    let φ'_A := fun t ↦ restrictL2CLM _ m hA_sub (φ' t)
    let φ_cont_A := fun t ↦ restrictL2CLM _ m hA_sub (φ_cont t)
    have hφ_slab := hslab k (Nat.lt_of_succ_le hk1)
    have h_sol := (stepSpec ctx n hn k (discStep ctx n hn k)).1
    rw [isCylWeakSolutionOn_iff] at h_sol
    have h_J_ae : (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s A (φ_A t)) =ᵐ[
        volume.restrict (Ioo (discTime T n k) (discTime T n (k + 1)))]
        fun t ↦ restrictL2CLM _ m hA_sub (VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)) :=
      hφ_slab.mono fun t ht ↦ toL2DomainCLM_zeroOutsideProjCLM hA_sub (φ t) ht
    have hid_slab := h_sol.2.2.2.2.2.2.2 φ_A φ_cont_A φ'_A
      ((zeroOutsideProjCLM m s A (ctx.Ω T)).integrable_comp
        (IntegrableOn.mono_set hφ_int hsub_slab))
      ((restrictL2CLM _ m hA_sub).integrable_comp (IntegrableOn.mono_set hφ'_int hsub_slab))
      (((hφ_deriv.mono (hsub_slab : (⟨Ioo (discTime T n k) (discTime T n (k + 1)),
        isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Ioo 0 (discTime T n K), isOpen_Ioo⟩)).clm_comp
        (restrictL2CLM _ m hA_sub)).congr_ae h_J_ae.symm)
      ((restrictL2CLM _ m hA_sub).continuous.comp_continuousOn
        (hφ_cont.mono (Icc_subset_Icc h0k hk1K)))
      (h_J_ae.trans ((ae_restrict_of_ae_restrict_of_subset hsub_slab hφ_ae).mono
        fun _ ht ↦ congrArg (restrictL2CLM _ m hA_sub) ht))
    have h_v_eq : ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          ⟪stepV ctx n hn k (discStep ctx n hn k) t, φ'_A t⟫_ℝ =
        ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)), ⟪v_disc ctx n hn t, φ' t⟫_ℝ :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        rw [v_disc_eqOn_Icc ctx n hn k (Ioo_subset_Icc_self ht), segV]
        exact (inner_extendZeroL2CLM_left hA_meas hA_sub _ _).symm
    have h_dir_eq : ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          (stepU ctx n hn k (discStep ctx n hn k) t).1.fracDirichletForm (φ_A t).1 =
        ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          (u_disc ctx n hn t).1.fracDirichletForm (φ t).1 :=
      integral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mp (hφ_slab.mono fun t hmem ht ↦ by
        dsimp only; rw [u_disc_eqOn_Icc ctx n hn k (Ioo_subset_Icc_self ht), segU,
          VecFracSobolev.zeroOutsideInclusionCLM_apply_coe, zeroOutsideProjCLM_eq_of_mem _ hmem])
    have h_nem_eq : (∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          ∫ x in A, ⟪gradient ctx.W ((stepU ctx n hn k (discStep ctx n hn k) t).1.toLp x),
            (φ_A t).1.toLp x⟫_ℝ) =
        ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          ∫ x in ctx.Ω T, ⟪gradient ctx.W ((u_disc ctx n hn t).1.toLp x), (φ t).1.toLp x⟫_ℝ :=
      integral_congr_ae <| (ae_restrict_mem measurableSet_Ioo).mp (hφ_slab.mono fun t hmem ht ↦ by
        dsimp only; rw [u_disc_eqOn_Icc ctx n hn k (Ioo_subset_Icc_self ht), segU,
          VecFracSobolev.zeroOutsideInclusionCLM_apply_coe, zeroOutsideProjCLM_eq_of_mem _ hmem,
          ← Measure.restrict_restrict_of_subset hA_sub]
        exact setIntegral_eq_integral_of_ae_compl_eq_zero <|
          (ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp hmem)).mono
            fun x hx hnot ↦ by rw [hx hnot, inner_zero_right])
    have h_f_eq : (∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          ⟪LpToLpRestrictCLM _ _ ℝ volume 2 A (nonCylExtendForcing T ctx.f t),
            VecFracSobolev.toL2DomainCLM _ m s A (φ_A t)⟫_ℝ) =
        ∫ t in Ioo (discTime T n k) (discTime T n (k + 1)),
          ⟪f_T ctx t, VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)⟫_ℝ :=
      integral_congr_ae <| hφ_slab.mono fun t hmem ↦ by
        dsimp only [φ_A]
        rw [inner_lpToLpRestrictCLM_extendZeroL2CLM hA_meas hA_sub,
          toL2DomainCLM_zeroOutsideProjCLM hA_sub (φ t) hmem,
          extendZeroL2CLM_restrictL2CLM_of_ae_zero hA_meas hA_sub
            ((VecFracSobolev.toL2DomainCLM_ae (φ t)).mp
              ((ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp hmem)).mono
                fun _ hx2 hx1 hnot ↦ hx1.trans (hx2 hnot)))]; rfl
    have h_bdy (t : ℝ) (ht : t ∈ Icc (discTime T n k) (discTime T n (k + 1))) :
        ⟪stepV ctx n hn k (discStep ctx n hn k) t, φ_cont_A t⟫_ℝ =
          ⟪v_disc ctx n hn t, φ_cont t⟫_ℝ := by
      rw [v_disc_eqOn_Icc ctx n hn k ht, segV]
      exact (inner_extendZeroL2CLM_left hA_meas hA_sub _ _).symm
    rw [h_v_eq, h_dir_eq, h_nem_eq, h_f_eq, h_bdy _ ⟨le_rfl, hkk1⟩, h_bdy _ ⟨hkk1, le_rfl⟩]
      at hid_slab
    linarith [ih (Nat.le_of_succ_le hk1),
      setIntegral_Ioo_split h0k hkk1 (hi_v.mono_set hsub_0k) (hi_v.mono_set hsub_slab),
      setIntegral_Ioo_split h0k hkk1 (hi_dir.mono_set hsub_0k) (hi_dir.mono_set hsub_slab),
      setIntegral_Ioo_split h0k hkk1 (hi_nem.mono_set hsub_0k) (hi_nem.mono_set hsub_slab),
      setIntegral_Ioo_split h0k hkk1 (hi_f.mono_set hsub_0k) (hi_f.mono_set hsub_slab)]

private def discDualLipBound {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) : ℝ :=
  discCu ctx + Real.sqrt (2 * ctx.C_W ^ 2 * ((volume (ctx.Ω T)).toReal + discCu ctx ^ 2)) +
    (eLpNorm (f_T ctx) ⊤ (volume.restrict (Ioo 0 (2 * T)))).toReal

private lemma discDualLipBound_nonneg {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) :
    0 ≤ discDualLipBound ctx := by rw [discDualLipBound, discCu]; positivity

private lemma abs_integral_test_bound_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) {A : Set (ES d)} (hAT : A ⊆ ctx.Ω T) {η : ℝ → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_sub : tsupport η ⊆ Ioo 0 (2 * T)) (ψ : VFS d m s A)
    (hslab : ∀ j < 2 * n,
      Disjoint (Icc (discTime T n j) (discTime T n (j + 1))) (tsupport η) ∨
        A ⊆ discSlice ctx.Ω T n j) :
    |∫ t in Ioo 0 (2 * T), deriv η t *
        (VecFracSobolev.l2ToDualCLM _ m s A (restrictL2CLM _ m hAT (v_disc ctx n hn t)) ψ)| ≤
      discDualLipBound ctx * ‖ψ‖ * ∫ t in Ioo 0 (2 * T), |η t| := by
  have := isFiniteMeasure_Ioo_td 0 (2 * T)
  let ψ_T := VecFracSobolev.zeroOutsideInclusionCLM hAT ψ
  let w_T := VecFracSobolev.toL2DomainCLM (ES d) m s (ctx.Ω T) ψ_T
  let φ := fun t ↦ η t • ψ_T; let φ_cont := fun t ↦ η t • w_T; let φ' := fun t ↦ deriv η t • w_T
  have hη_zero : ∀ t ∉ Ioo 0 (2 * T), η t = 0 := fun _ ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
  have hφ_int : Integrable φ (volume.restrict (Ioo 0 (2 * T))) :=
    ((hη.continuous.smul (continuous_const (y := ψ_T))).integrableOn_Icc
      (μ := volume)).mono_set Ioo_subset_Icc_self
  have hφ'_int : Integrable φ' (volume.restrict (Ioo 0 (2 * T))) :=
    (((hη.continuous_deriv (by simp)).smul (continuous_const (y := w_T))).integrableOn_Icc
      (μ := volume)).mono_set Ioo_subset_Icc_self
  have hφ_eq (t : ℝ) : φ_cont t = VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t) := by
    dsimp only [φ, φ_cont, w_T]; rw [map_smul]
  have hφ_deriv : HasWeakLineDerivOn volume ⟨Ioo 0 (2 * T), isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)) φ' 1 :=
    (hasWeakLineDerivOn_of_hasLineDerivAt (u := φ_cont)
      ((hη.continuous.smul (continuous_const (y := w_T))).locallyIntegrable.locallyIntegrableOn
        _)
      (((hη.continuous_deriv (by simp)).smul
        (continuous_const (y := w_T))).locallyIntegrable.locallyIntegrableOn _) fun t _ ↦ by
      dsimp only [φ_cont]
      change HasLineDerivAt ℝ (fun y ↦ η y • w_T) (deriv η t • w_T) t 1
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((hη.differentiable (by simp) t).hasDerivAt.smul_const w_T).hasFDerivAt.hasLineDerivAt
          1).congr_ae (.of_forall hφ_eq)
  have h_slab_mem : ∀ j < 2 * n,
      ∀ᵐ t ∂volume.restrict (Ioo (discTime T n j) (discTime T n (j + 1))),
        (φ t).1 ∈ VFS d m s (discSlice ctx.Ω T n j) := fun j hj ↦ by
    rcases hslab j hj with hdisj | hsub_A
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
        have h0 : η t = 0 := image_eq_zero_of_notMem_tsupport
          (hdisj.notMem_of_mem_left (Ioo_subset_Icc_self ht))
        dsimp only [φ]; rw [h0, zero_smul, ZeroMemClass.coe_zero]
        exact (VecFracSobolev.zeroOutsideSubmodule _ m s _).zero_mem
    · refine ae_of_all _ fun t ↦ ?_; dsimp only [φ, ψ_T]; rw [Submodule.coe_smul_of_tower]
      refine (VecFracSobolev.zeroOutsideSubmodule _ m s _).smul_mem _ ?_
      rw [VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
      exact VecFracSobolev.zeroOutsideSubmodule_mono hsub_A ψ.2
  have hid := disc_telescoping_weak_eq ctx n hn (2 * n) le_rfl (φ_cont := φ_cont)
    (by rwa [discTime_two_mul T hn]) (by rwa [discTime_two_mul T hn])
    (by simpa only [discTime_two_mul T hn] using hφ_deriv)
    (discTime_two_mul T hn ▸ (hη.continuous.smul (continuous_const (y := w_T))).continuousOn)
    (by rw [discTime_two_mul T hn]; exact .of_forall fun t ↦ (hφ_eq t).symm)
    (by dsimp only [φ_cont]; rw [hη_zero 0 left_notMem_Ioo, zero_smul])
    (by dsimp only [φ_cont]
        rw [discTime_two_mul T hn, hη_zero (2 * T) right_notMem_Ioo, zero_smul])
    h_slab_mem
  rw [discTime_two_mul T hn] at hid
  have hlhs_eq : (∫ t in Ioo 0 (2 * T), deriv η t *
        (VecFracSobolev.l2ToDualCLM _ m s A (restrictL2CLM _ m hAT (v_disc ctx n hn t)) ψ)) =
      ∫ t in Ioo 0 (2 * T), ⟪v_disc ctx n hn t, φ' t⟫_ℝ :=
    setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      dsimp only [φ', w_T, ψ_T]
      rw [VecFracSobolev.l2ToDualCLM_apply, inner_restrictL2CLM_toL2DomainCLM_td,
        inner_smul_right, mul_comm]
  have hη_abs_int : IntegrableOn (fun t ↦ |η t|) (Ioo 0 (2 * T)) :=
    (hη.continuous.abs.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  have hφ_norm (t : ℝ) : ‖φ t‖ = |η t| * ‖ψ‖ := by
    simp only [φ, ψ_T, norm_smul, Real.norm_eq_abs,
      VecFracSobolev.norm_zeroOutsideInclusionCLM_apply]
  have hJφ_norm (t : ℝ) : ‖VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)‖ ≤ |η t| * ‖ψ‖ :=
    ((VecFracSobolev.norm_toL2DomainCLM_le _).trans (VecFracSobolev.norm_toLp_le _)).trans
      (hφ_norm t).le
  have hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)), ‖u_disc ctx n hn t‖ ≤ discCu ctx :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
      (norm_u_disc_and_v_disc_le ctx n hn).1 t (Ioo_subset_Icc_self ht)
  have h_dir_le := abs_integral_Ioo_le_const_mul_td (C := discCu ctx * ‖ψ‖)
    (integrableOn_dirichlet_of_memLp_top_td (memLp_u_disc_top ctx n hn) hφ_int) hη_abs_int <|
    hu_bdd.mono fun t ht ↦ by
      rw [← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
      exact (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans <| by
        rw [hφ_norm t]; exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring)
  let C_nem := Real.sqrt (2 * ctx.C_W ^ 2 * ((volume (ctx.Ω T)).toReal + discCu ctx ^ 2))
  have h_nem_le := abs_integral_Ioo_le_const_mul_td (C := C_nem * ‖ψ‖)
    (integrableOn_nemytskii_of_memLp_top_td ctx.hK_pos.le ctx.hLip_W ctx.hCW ctx.hΩT_bdd
      (memLp_u_disc_top ctx n hn) hu_bdd hφ_int) hη_abs_int <|
    hu_bdd.mono fun t ht ↦ by
      rw [integral_inner_gradient_eq_nemytskii_td ctx.hK_pos.le ctx.hLip_W ctx.hΩT_bdd]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_nemytskiiGradLp_le_of_linear
        ctx.W ctx.hK_pos.le ctx.hLip_W ctx.hCW ctx.hΩT_bdd ht) (hJφ_norm t) (norm_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq (by ring))
  have h_f_le := abs_integral_Ioo_le_const_mul_td
    (C := (eLpNorm (f_T ctx) ⊤ (volume.restrict (Ioo 0 (2 * T)))).toReal * ‖ψ‖)
    (integrableOn_inner_of_memLp_top_td (memLp_f_T ctx)
      ((VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T)).integrable_comp hφ_int)) hη_abs_int <|
    (ae_norm_le_toReal_eLpNorm_top_td (memLp_f_T ctx)).mono fun t ht ↦
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul ht (hJφ_norm t) (norm_nonneg _) ENNReal.toReal_nonneg).trans_eq (by ring))
  rw [← abs_neg, hlhs_eq, show -(∫ t in Ioo 0 (2 * T), ⟪v_disc ctx n hn t, φ' t⟫_ℝ) =
      (∫ t in Ioo 0 (2 * T), ⟪f_T ctx t, VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)⟫_ℝ) -
        (∫ t in Ioo 0 (2 * T), (u_disc ctx n hn t).1.fracDirichletForm (φ t).1) -
        (∫ t in Ioo 0 (2 * T), ∫ x in ctx.Ω T,
          ⟪gradient ctx.W ((u_disc ctx n hn t).1.toLp x), (φ t).1.toLp x⟫_ℝ) by linarith]
  refine (((abs_sub _ _).trans (by gcongr; exact abs_sub _ _)).trans
    (add_le_add (add_le_add h_f_le h_dir_le) h_nem_le)).trans_eq ?_
  rw [discDualLipBound]; dsimp only [C_nem]; ring

private lemma lipschitz_dual0_v_disc {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    (n : ℕ) (hn : 1 ≤ n) :
    LipschitzOnWith (Real.toNNReal (discDualLipBound ctx))
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω 0)
        (restrictL2CLM _ m (ctx.hmono le_rfl ctx.hT.le le_rfl) (v_disc ctx n hn t)))
      (Icc 0 (2 * T)) :=
  have hcont := continuousOn_dual0_v_disc ctx n hn
  lipschitzOnWith_of_continuousOn_of_deriv_test_bound (by linarith [ctx.hT])
    (discDualLipBound_nonneg ctx) hcont
    ((hcont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) fun η hη _ hη_sub ψ ↦
    abs_integral_test_bound_disc ctx n hn (ctx.hmono le_rfl ctx.hT.le le_rfl) hη hη_sub ψ
      fun j _ ↦ Or.inr (discSlice_zero ctx.Ω ctx.hT.le n ▸
        discSlice_mono ctx.hT.le ctx.hmono n (Nat.zero_le j))

end TelescopingAndDualLipschitz

/-! ### Section 5: Main Theorem via Time Discretization -/

section MainTheorem

private lemma hv_zero_of_timeDisc_limit {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    {σ : ℕ → ℕ} {v_raw : ℝ → L2D d m (ctx.Ω T)}
    (hv_seq_2 : ∀ n, MemLp (v_disc ctx (n + 1) (Nat.succ_pos n)) 2
      (volume.restrict (Ioo 0 (2 * T))))
    (hv_2 : MemLp v_raw 2 (volume.restrict (Ioo 0 (2 * T))))
    (hv_wL2 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp (L2D d m (ctx.Ω T)) 2
        (volume.restrict (Ioo 0 (2 * T))))
        ((hv_seq_2 (σ k)).toLp (v_disc ctx (σ k + 1) (Nat.succ_pos _)))) atTop
      (𝓝 (toWeakSpace ℝ (Lp (L2D d m (ctx.Ω T)) 2 (volume.restrict (Ioo 0 (2 * T))))
        (hv_2.toLp v_raw)))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (ctx.Ω T),
      x ∉ ctx.Ω t → v_raw t x = 0 := by
  have : Nontrivial (ES d) := nontrivial_euclideanSpace_td ctx.hd
  let S_pen : Set (WithLp 2 (ℝ × ES d)) := { p | p.fst ∈ Ioo 0 T ∧ p.snd ∉ ctx.Ω p.fst }
  have hS_pen : MeasurableSet S_pen := by
    rw [show S_pen = ((WithLp.fst (p := 2) : WithLp 2 (ℝ × ES d) → ℝ) ⁻¹' Ioo 0 T) \
        nonCylindricalDomain T ctx.Ω from Set.ext fun p ↦ by
      rw [Set.mem_sdiff, Set.mem_preimage, mem_nonCylindricalDomain_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h⟩ ↦ h2 h⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 ⟨h1, h⟩⟩⟩]
    exact (measurableSet_Ioo.preimage (WithLp.continuous_fst 2 ℝ _).measurable).diff
      ctx.hCylOpen.measurableSet
  let eb := VecFracSobolev.dirichletEigenbasis ctx.hm ctx.hs
    (ctx.hΩ_open T ⟨ctx.hT.le, le_rfl⟩) (ctx.hΩ_ne T ⟨ctx.hT.le, le_rfl⟩) ctx.hΩT_bdd
  let P_boch := slicePenaltyBochnerCLM_td (a := 0) (b := 2 * T) eb hS_pen
  have hP_seq : ∀ k, P_boch ((hv_seq_2 (σ k)).toLp
      (v_disc ctx (σ k + 1) (Nat.succ_pos _))) = 0 := fun k ↦ Lp.ext <| by
    filter_upwards [slicePenaltyBochnerCLM_td_ae eb hS_pen
        (v_disc ctx (σ k + 1) (Nat.succ_pos _)) (hv_seq_2 (σ k)),
      ae_restrict_mem measurableSet_Ioo,
      Lp.coeFn_zero (L2D d m (ctx.Ω T)) 2 (volume.restrict (Ioo 0 (2 * T)))] with t hP _ h0
    rw [hP, h0, Pi.zero_apply]; by_cases ht_0T : t ∈ Ioo 0 T
    · let n := σ k + 1; have hn : 1 ≤ n := Nat.succ_pos (σ k); let j := slabIdx T n t
      have hj_n : j < n := slabIdx_lt_of_lt_discTime ctx.hT hn ht_0T.1.le
        (by rw [discTime_self T hn]; exact ht_0T.2)
      have h_sub_t : discSlice ctx.Ω T n j ⊆ ctx.Ω t := by
        rw [discSlice_eq_of_le ctx.Ω ctx.hT.le hj_n.le]
        exact ctx.hmono (discTime_nonneg ctx.hT.le n j)
          (mem_Icc_discTime_slabIdx ctx.hT hn ht_0T.1.le).1 ht_0T.2.le
      refine slicePenaltyCLM_eq_zero_of_ae_zero hS_pen <| (extendZeroL2CLM_ae
        (isOpen_discSlice ctx.hT.le ctx.hΩ_open n j).measurableSet
        (discSlice_subset_target ctx.hT.le ctx.hmono n j)
        (stepV ctx n hn j (discStep ctx n hn j) t)).mono fun x hx hx_pen ↦ by
          have hx_not : x ∉ ctx.Ω t := (mem_penaltySlice_iff.mp hx_pen).2
          rw [v_disc_eqOn_Icc ctx n hn j (mem_Icc_discTime_slabIdx ctx.hT hn ht_0T.1.le),
            segV, hx, indicator_of_notMem fun hmem ↦ hx_not (h_sub_t hmem)]
    · exact slicePenaltyCLM_eq_zero_of_ae_zero hS_pen
        (.of_forall fun _ hx ↦ False.elim (ht_0T (mem_penaltySlice_iff.mp hx).1))
  have hP_le := norm_sq_clm_le_liminf_of_tendsto_toWeakSpace P_boch hv_wL2
  simp only [hP_seq, norm_zero, sq, mul_zero, liminf_const] at hP_le
  have hP_zero : P_boch (hv_2.toLp v_raw) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by simpa [sq] using hP_le) (sq_nonneg _)))
  have hae_2T : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      slicePenaltyCLM m S_pen hS_pen (ctx.Ω T) t (v_raw t) = 0 :=
    (slicePenaltyBochnerCLM_td_ae eb hS_pen v_raw hv_2).mp
      ((hP_zero ▸ Lp.coeFn_zero (L2D d m (ctx.Ω T)) 2 (volume.restrict (Ioo 0 (2 * T)))).mono
        fun _ h0 h1 ↦ h1.symm.trans (h0.trans (Pi.zero_apply _)))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (by linarith [ctx.hT])) hae_2T,
    ae_restrict_mem measurableSet_Ioo] with t ht ht_0T
  filter_upwards [slicePenaltyCLM_ae hS_pen (ctx.Ω T) t (v_raw t),
    ht ▸ Lp.coeFn_zero (ES m) 2 (volume.restrict (ctx.Ω T))] with x hx1 hx0 hx_not
  have hx_pen : x ∈ penaltySlice S_pen t := mem_penaltySlice_iff.mpr ⟨ht_0T, hx_not⟩
  rw [hx1, indicator_of_mem hx_pen] at hx0; exact hx0.trans (Pi.zero_apply x)

private lemma hy_cont_of_timeDisc_limit {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {v_raw : ℝ → L2D d m (ctx.Ω T)}
    (hv_top : MemLp v_raw ⊤ (volume.restrict (Ioo 0 (2 * T))))
    (hv_ws : ∀ ψ : ℝ → L2D d m (ctx.Ω T), Integrable ψ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_disc ctx (σ k + 1) (Nat.succ_pos _) t, ψ t⟫_ℝ)
        atTop (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, ψ t⟫_ℝ))) :
    ∀ r (hr : r ∈ Ioc 0 T), ∃ y_r : ℝ → StrongDual ℝ (VFS d m s (ctx.Ω r)),
      ContinuousOn y_r (Icc r (2 * T)) ∧
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω r)
          (restrictL2CLM _ m (ctx.hmono hr.1.le hr.2 le_rfl) (v_raw t)))
        =ᵐ[volume.restrict (Ioo r (2 * T))] y_r := by
  intro r hr; have hr_2T : r < 2 * T := hr.2.trans_lt (by linarith [ctx.hT])
  let W_dual := fun t ↦ VecFracSobolev.l2ToDualCLM (ES d) m s (ctx.Ω r)
    (restrictL2CLM _ m (ctx.hmono hr.1.le hr.2 le_rfl) (v_raw t))
  have hW_int : IntegrableOn W_dual (Ioo r (2 * T)) :=
    have := isFiniteMeasure_Ioo_td r (2 * T)
    (((VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω r)).comp
      (restrictL2CLM _ m (ctx.hmono hr.1.le hr.2 le_rfl))).comp_memLp' (hv_top.mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_left hr.1.le) le_rfl))).integrable le_top
  have htest : ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
      tsupport η ⊆ Ioo r (2 * T) → ∀ ψ : VFS d m s (ctx.Ω r),
        |∫ t in Ioo r (2 * T), deriv η t * (W_dual t ψ)| ≤
          discDualLipBound ctx * ‖ψ‖ * ∫ t in Ioo r (2 * T), |η t| := by
    intro η hη hη_supp hη_sub ψ
    let ψ_T := VecFracSobolev.zeroOutsideInclusionCLM (ctx.hmono hr.1.le hr.2 le_rfl) ψ
    let w_T := VecFracSobolev.toL2DomainCLM (ES d) m s (ctx.Ω T) ψ_T
    have hη_02T : tsupport η ⊆ Ioo 0 (2 * T) := hη_sub.trans (Ioo_subset_Ioo_left hr.1.le)
    have hlim_seq : Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T),
          deriv η t * (VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω r)
            (restrictL2CLM _ m (ctx.hmono hr.1.le hr.2 le_rfl)
              (v_disc ctx (σ k + 1) (Nat.succ_pos _) t)) ψ)) atTop
        (𝓝 (∫ t in Ioo r (2 * T), deriv η t * (W_dual t ψ))) := by
      let g_test := fun t ↦ deriv η t • w_T
      have hpair (v : ℝ → L2D d m (ctx.Ω T)) :
          (∫ t in Ioo 0 (2 * T), ⟪v t, g_test t⟫_ℝ) =
            ∫ t in Ioo 0 (2 * T), deriv η t * (VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω r)
              (restrictL2CLM _ m (ctx.hmono hr.1.le hr.2 le_rfl) (v t)) ψ) :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
          dsimp only [g_test, w_T, ψ_T]
          rw [inner_smul_right, VecFracSobolev.l2ToDualCLM_apply,
            inner_restrictL2CLM_toL2DomainCLM_td]
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_left hr.1.le) fun t ht ↦ by
          rw [notMem_support.mp fun hm ↦ ht.2 (hη_sub (support_deriv_subset hm)), zero_mul]]
      simpa only [hpair] using hv_ws g_test
        ((((hη.continuous_deriv (by simp)).smul (continuous_const (y := w_T))).integrableOn_Icc
          (a := 0) (b := 2 * T) (μ := volume)).mono_set Ioo_subset_Icc_self)
    have hη_int_eq : ∫ t in Ioo 0 (2 * T), |η t| = ∫ t in Ioo r (2 * T), |η t| :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
        (Ioo_subset_Ioo_left hr.1.le) fun t ht ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht.2 (hη_sub hm), abs_zero]
    refine le_of_tendsto hlim_seq.abs ?_
    rcases (tsupport η).eq_empty_or_nonempty with h_empty | h_ne
    · exact Eventually.of_forall fun k ↦ hη_int_eq ▸
        abs_integral_test_bound_disc ctx (σ k + 1) (Nat.succ_pos _)
          (ctx.hmono hr.1.le hr.2 le_rfl) hη hη_02T ψ fun j _ ↦ Or.inl (by simp [h_empty])
    · obtain ⟨t_min, ht_min_mem, ht_min⟩ := hη_supp.exists_isMinOn h_ne continuousOn_id
      have hr_lt_tmin : r < t_min := (hη_sub ht_min_mem).1
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * T / (t_min - r))
      obtain ⟨K0, hK0⟩ := eventually_atTop.mp
        (hσ.tendsto_atTop.eventually (eventually_ge_atTop N))
      refine eventually_atTop.mpr ⟨K0, fun k hk ↦ hη_int_eq ▸
        abs_integral_test_bound_disc ctx (σ k + 1) (Nat.succ_pos _)
          (ctx.hmono hr.1.le hr.2 le_rfl) hη hη_02T ψ fun j _ ↦ ?_⟩
      by_cases hjr : r ≤ discTime T (σ k + 1) j
      · exact Or.inr (subset_discSlice_of_le ctx.hT.le ctx.hmono ⟨hr.1.le, hr.2⟩
          (Nat.succ_pos _) hjr)
      · refine Or.inl (Set.disjoint_left.mpr fun t ht ht_supp ↦ ?_)
        have hstep_lt : T / ((σ k + 1 : ℕ) : ℝ) < (t_min - r) / 2 := by
          have h1 := (div_lt_iff₀ (sub_pos.mpr hr_lt_tmin)).mp
            (hN.trans_le (Nat.cast_le.mpr ((hK0 k hk).trans (Nat.le_succ _))))
          rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))]; linarith
        have h2 : t_min ≤ t := ht_min ht_supp
        linarith [ht.2, not_le.mp hjr, hstep_lt, discTime_sub_eq T (σ k + 1) j,
          hr_lt_tmin, h2]
  obtain ⟨y_r, hy_lip, hy_ae⟩ := exists_lipschitzOnWith_of_deriv_test_bound hr_2T
    (discDualLipBound_nonneg ctx) hW_int htest
  exact ⟨y_r, hy_lip.continuousOn, hy_ae⟩

private lemma hpde_of_timeDisc_limit {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {u : ℝ → VFS d m s (ctx.Ω T)} {v_raw : ℝ → L2D d m (ctx.Ω T)}
    (hu_seq_2 : ∀ n, MemLp (u_disc ctx (n + 1) (Nat.succ_pos n)) 2
      (volume.restrict (Ioo 0 (2 * T))))
    (hu_L2_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T)
        (u_disc ctx (σ k + 1) (Nat.succ_pos _) t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (u t)) atTop (Icc 0 (2 * T)))
    (hu_dir : ∀ φ : ℝ → VFS d m s (ctx.Ω T), Integrable φ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T),
        (u_disc ctx (σ k + 1) (Nat.succ_pos _) t).1.fracDirichletForm (φ t).1) atTop
        (𝓝 (∫ t in Ioo 0 (2 * T), (u t).1.fracDirichletForm (φ t).1)))
    (hv_ws : ∀ ψ : ℝ → L2D d m (ctx.Ω T), Integrable ψ (volume.restrict (Ioo 0 (2 * T))) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 (2 * T), ⟪v_disc ctx (σ k + 1) (Nat.succ_pos _) t, ψ t⟫_ℝ)
        atTop (𝓝 (∫ t in Ioo 0 (2 * T), ⟪v_raw t, ψ t⟫_ℝ))) :
    ∀ φ φ', IsNonCylTestFunction d m s T ctx.Ω φ φ' →
      -(∫ t in Ioo 0 T, ⟪v_raw t, φ' t⟫_ℝ) +
        (∫ t in Ioo 0 T, (u t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo 0 T, ∫ x in ctx.Ω T, ⟪gradient ctx.W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) =
      ∫ t in Ioo 0 T, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (ctx.Ω T) (ctx.f t),
        VecFracSobolev.toL2DomainCLM _ m s (ctx.Ω T) (φ t)⟫_ℝ := by
  intro φ φ' hφ
  obtain ⟨φ_cont, hφ_cont, hφ_ae, hφ_0, hφ_T⟩ :=
    hφ.exists_continuousOn_Icc_eq_zero_endpoints ctx.hT ctx.hmono ctx.hΩT_bdd
  obtain ⟨N, -, hN⟩ := hφ.exists_uniformPartition_zeroOutside ctx.hT ctx.hmono ctx.hCylOpen
    ctx.hΩT_bdd
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hσ.tendsto_atTop.eventually (eventually_ge_atTop N))
  rw [isNonCylTestFunction_iff] at hφ; rcases hφ with ⟨hφ_int, hφ'_int, hφ_deriv, -⟩
  have hsub_0T : Ioo 0 T ⊆ Ioo 0 (2 * T) := Ioo_subset_Ioo_right (by linarith [ctx.hT])
  let ψ' := (Ioo 0 T).indicator φ'
  have hpair_v (w : ℝ → L2D d m (ctx.Ω T)) :
      ∫ t in Ioo 0 (2 * T), ⟪w t, ψ' t⟫_ℝ = ∫ t in Ioo 0 T, ⟪w t, φ' t⟫_ℝ := by
    rw [show (fun t ↦ ⟪w t, ψ' t⟫_ℝ) = (Ioo 0 T).indicator fun t ↦ ⟪w t, φ' t⟫_ℝ from
      funext fun t ↦ by by_cases ht : t ∈ Ioo 0 T <;> simp [ψ', ht],
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_0T]
  have hlim_1 := hv_ws ψ' ((integrable_indicator_iff measurableSet_Ioo).mpr <| by
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub_0T])
  simp only [hpair_v] at hlim_1
  let ψ_φ := (Ioo 0 T).indicator φ
  have hpair_u (w : ℝ → VFS d m s (ctx.Ω T)) :
      ∫ t in Ioo 0 (2 * T), (w t).1.fracDirichletForm (ψ_φ t).1 =
        ∫ t in Ioo 0 T, (w t).1.fracDirichletForm (φ t).1 := by
    rw [show (fun t ↦ (w t).1.fracDirichletForm (ψ_φ t).1) =
      (Ioo 0 T).indicator fun t ↦ (w t).1.fracDirichletForm (φ t).1 from funext fun t ↦ by
        by_cases ht : t ∈ Ioo 0 T <;>
          simp [ψ_φ, ht, VecFracSobolev.fracDirichletForm_zero_right],
      setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub_0T]
  have hlim_2 := hu_dir ψ_φ ((integrable_indicator_iff measurableSet_Ioo).mpr <| by
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hsub_0T])
  simp only [hpair_u] at hlim_2
  have hlim_3 : Tendsto (fun k ↦ ∫ t in Ioo 0 T, ∫ x in ctx.Ω T,
        ⟪gradient ctx.W ((u_disc ctx (σ k + 1) (Nat.succ_pos _) t).1.toLp x),
          (φ t).1.toLp x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T,
        ∫ x in ctx.Ω T, ⟪gradient ctx.W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ)) := by
    simp_rw [integral_inner_gradient_eq_nemytskii_td ctx.hK_pos.le ctx.hLip_W ctx.hΩT_bdd]
    let J := VecFracSobolev.toL2DomainCLM (ES d) m s (ctx.Ω T)
    have hJφ := J.integrable_comp hφ_int
    let C_nem := Real.sqrt (2 * ctx.C_W ^ 2 * ((volume (ctx.Ω T)).toReal + discCu ctx ^ 2))
    have hnem_cont := continuous_nemytskiiGradLp_td ctx.W ctx.hK_pos.le ctx.hLip_W ctx.hΩT_bdd
    refine tendsto_integral_of_dominated_convergence (fun t ↦ C_nem * ‖J (φ t)‖)
      (fun k ↦ ((hnem_cont.comp J.continuous).comp_aestronglyMeasurable
        ((hu_seq_2 (σ k)).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsub_0T le_rfl))).inner hJφ.aestronglyMeasurable)
      (hJφ.norm.const_mul C_nem) (fun k ↦ (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦
        Real.norm_eq_abs _ ▸ (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          (norm_nemytskiiGradLp_le_of_linear ctx.W ctx.hK_pos.le ctx.hLip_W ctx.hCW ctx.hΩT_bdd
            ((norm_u_disc_and_v_disc_le ctx (σ k + 1) (Nat.succ_pos _)).1 t
              (Ioo_subset_Icc_self (hsub_0T ht)))) (norm_nonneg _)))
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ((hnem_cont.continuousAt.tendsto).comp
        (hu_L2_unif.tendsto_at (Ioo_subset_Icc_self (hsub_0T ht)))).inner tendsto_const_nhds)
  refine tendsto_nhds_unique ((hlim_1.neg.add hlim_2).add hlim_3)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K0, fun k hk ↦ ?_⟩))
  let n := σ k + 1; have hn : 1 ≤ n := Nat.succ_pos (σ k)
  have h_tele := disc_telescoping_weak_eq ctx n hn n (by omega)
    (by rwa [discTime_self T hn]) (by rwa [discTime_self T hn])
    (by simpa only [discTime_self T hn] using hφ_deriv) (by rwa [discTime_self T hn])
    (by rwa [discTime_self T hn]) hφ_0 (by rwa [discTime_self T hn]) fun j hj ↦ by
      rw [discSlice_eq_of_le ctx.Ω ctx.hT.le hj.le, discTime_eq_uniformPartitionTime]
      have hjn := hN n ((hK0 k hk).trans (Nat.le_succ _)) (j + 1) (Nat.succ_pos j) hj
      simpa only [Nat.add_sub_cancel, ← discTime_eq_uniformPartitionTime] using hjn
  rw [discTime_self T hn] at h_tele
  refine (h_tele.trans (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)).symm
  dsimp only [f_T]; rw [nonCylExtendForcing_of_lt _ ht.2]

private lemma exists_nonCylWeakSolution_of_ctx {d m : ℕ} {s T : ℝ} (ctx : TimeDiscCtx d m s T) :
    ∃ (u : ℝ → VecFracSobolev (ES d) m s) (u' : ℝ → Lp (ES m) 2 (volume : Measure (ES d))),
      IsNonCylWeakSolution T s ctx.Ω ctx.W ctx.f ctx.u₀ ctx.v₀ u u' ∧
      ∀ t ∈ Icc 0 T,
        nonCylEnergy ctx.Ω ctx.W u u' t ≤
          nonCylInitialEnergy (ctx.Ω 0) ctx.W ctx.u₀ ctx.v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (ctx.Ω τ) (ctx.f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (ctx.Ω τ) (u' τ)⟫_ℝ := by
  have : Nontrivial (ES d) := nontrivial_euclideanSpace_td ctx.hd
  have h2T : (0 : ℝ) < 2 * T := by linarith [ctx.hT]
  have hΩ0_open := ctx.hΩ_open 0 ⟨le_rfl, ctx.hT.le⟩
  have hΩT_open := ctx.hΩ_open T ⟨ctx.hT.le, le_rfl⟩
  have h0T_sub := ctx.hmono le_rfl ctx.hT.le le_rfl
  obtain ⟨σ, u, v_raw, hσ, ⟨hu_top, _⟩, ⟨hv_top, hv_bdd_ae, _⟩, ⟨hu_sc, _⟩,
      ⟨hu_L2_cont, hu_L2_unif⟩, ⟨hy₀_cont, hy₀_unif⟩, hu_wderiv, ⟨hu_seq_2, hu_2, hu_wL2⟩, _,
      hu_dir, ⟨hv_seq_2, hv_2, hv_wL2⟩, hv_ws⟩ :=
    exists_subseq_bochner_wave_limit ctx.hs h2T h0T_sub hΩ0_open hΩT_open ctx.hΩT_bdd
      (fun k ↦ (memLp_u_disc_top ctx (k + 1) (Nat.succ_pos k)).aestronglyMeasurable)
      (fun k ↦ (norm_u_disc_and_v_disc_le ctx (k + 1) (Nat.succ_pos k)).1)
      (fun k ↦ (memLp_v_disc_top ctx (k + 1) (Nat.succ_pos k)).aestronglyMeasurable)
      (fun k ↦ (norm_u_disc_and_v_disc_le ctx (k + 1) (Nat.succ_pos k)).2)
      (fun k ↦ continuousOn_toL2_u_disc ctx (k + 1) (Nat.succ_pos k))
      (fun k ↦ hasWeakLineDerivOn_u_disc ctx (k + 1) (Nat.succ_pos k))
      (fun k ↦ lipschitz_dual0_v_disc ctx (k + 1) (Nat.succ_pos k))
  have hu_zero_init : u 0 = u₀_T ctx :=
    VecFracSobolev.injective_toL2DomainCLM hΩT_open.measurableSet
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ by rw [u_disc_zero])
        (hu_L2_unif.tendsto_at (left_mem_Icc.mpr h2T.le))).symm
  have hy₀_zero : VecFracSobolev.l2ToDualCLM (ES d) m s (ctx.Ω 0)
      (restrictL2CLM _ m h0T_sub (v_raw 0)) =
      VecFracSobolev.l2ToDualCLM _ m s (ctx.Ω 0) ctx.v₀ :=
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ by
        rw [v_disc_zero, v₀_T,
          restrictL2CLM_extendZeroL2CLM hΩ0_open.measurableSet h0T_sub ctx.v₀])
      (hy₀_unif.tendsto_at (left_mem_Icc.mpr h2T.le))).symm
  have henergy_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 (2 * T)),
      cylEnergy (ctx.Ω T) ctx.W (u t) (v_raw t) ≤
        cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx) +
          ∫ τ in Ioo 0 t,
            ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (ctx.Ω T) (nonCylExtendForcing T ctx.f τ),
              v_raw τ⟫_ℝ := by
    have h := ae_cylindrical_energy_ineq h2T (le_rfl : (0 : ℝ) ≤ 0) ctx.hΩT_bdd ctx.hW
      ⟨ctx.K, ctx.hK_pos, ctx.hLip_W⟩ (fun k ↦ hu_seq_2 (σ k)) hu_2 hu_wL2
      (fun k ↦ hv_seq_2 (σ k)) hv_2 hv_wL2 hv_ws
      (fun k t ht ↦ (norm_u_disc_and_v_disc_le ctx (σ k + 1) (Nat.succ_pos _)).1 t ht)
      (fun k t ht ↦ (norm_u_disc_and_v_disc_le ctx (σ k + 1) (Nat.succ_pos _)).2 t ht)
      hu_L2_cont hu_L2_unif
      (P_bochner := (0 : Lp (L2D d m (ctx.Ω T)) 2 (volume.restrict (Ioo 0 (2 * T))) →L[ℝ] _))
      (P_op := fun _ _ ↦ 0) (fun _ _ ↦ (Lp.coeFn_zero (L2D d m (ctx.Ω T)) 2
        (volume.restrict (Ioo 0 (2 * T)))).mono fun _ hx ↦ hx)
      tendsto_const_nhds (memLp_f_T ctx) fun k t ht ↦ by
        simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          integral_zero, mul_zero, add_zero] using
          cylEnergy_u_disc_le ctx (σ k + 1) (Nat.succ_pos _) t ht
    filter_upwards [h] with t ht
    change cylEnergy (ctx.Ω T) ctx.W (u t) (v_raw t) ≤
      cylEnergy (ctx.Ω T) ctx.W (u₀_T ctx) (v₀_T ctx) + ∫ τ in Ioo 0 t, ⟪f_T ctx τ, v_raw τ⟫_ℝ
    simpa only [zero_mul, add_zero] using ht
  obtain ⟨u_sol, u'_sol, hsol, henergy⟩ :=
    exists_nonCylWeakSolution_of_extended_limit ctx.hT ctx.hΩ_open ctx.hΩT_bdd ctx.hmono
      ctx.hCylOpen ctx.hW ⟨ctx.K, ctx.hK_pos, ctx.hLip_W⟩ ctx.hf hu_top hu_sc hu_L2_cont
      hu_zero_init hv_top hv_bdd_ae (hv_zero_of_timeDisc_limit ctx hv_seq_2 hv_2 hv_wL2)
      hu_wderiv hy₀_cont EventuallyEq.rfl hy₀_zero
      (hy_cont_of_timeDisc_limit ctx hσ hv_top hv_ws)
      (hpde_of_timeDisc_limit ctx hσ hu_seq_2 hu_L2_unif hu_dir hv_ws) henergy_ae
  exact ⟨u_sol, u'_sol, hsol, henergy ctx.hW_zero⟩

/-- **Existence of non-cylindrical weak solutions via time discretization**: constructs a weak
solution `(u, u')` to `ü + (-Δ)^s u + ∇W(u) = f` on `nonCylindricalDomain T Ω` satisfying
`IsNonCylWeakSolution` and the pointwise energy inequality on `[0, T]`. -/
theorem exists_nonCylWeakSolution_timeDiscretization
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T : ℝ} (hs : 0 < s) (hT : 0 < T)
    {Ω : ℝ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : ∀ t ∈ Icc 0 T, IsOpen (Ω t))
    (hΩ_ne : ∀ t ∈ Icc 0 T, (Ω t).Nonempty)
    (hΩT_bdd : IsBounded (Ω T))
    (hmono : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T → Ω t₁ ⊆ Ω t₂)
    (hCylOpen : IsOpen (nonCylindricalDomain T Ω))
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hW_zero : W 0 = 0)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s (Ω 0))
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict (Ω 0))) :
    ∃ (u : ℝ → VecFracSobolev (EuclideanSpace ℝ (Fin d)) m s)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsNonCylWeakSolution T s Ω W f u₀ v₀ u u' ∧
      ∀ t ∈ Icc 0 T,
        nonCylEnergy Ω W u u' t ≤
          nonCylInitialEnergy (Ω 0) W u₀ v₀ +
          ∫ τ in Ioo 0 t, ⟪LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (f τ),
            LpToLpRestrictCLM _ _ ℝ volume 2 (Ω τ) (u' τ)⟫_ℝ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_td hd
  obtain ⟨K, hK_pos, hLip⟩ := hLip_W
  obtain ⟨C_W, hCW_pos, hCW⟩ := exists_norm_gradient_le_linear ⟨K, hK_pos, hLip⟩
  obtain ⟨C_P, hCP_pos, hPoincare⟩ :=
    VecFracSobolev.exists_norm_sq_le_fracSeminormSq_on_zeroOutside
      (E := EuclideanSpace ℝ (Fin d)) hs hΩT_bdd m
  exact exists_nonCylWeakSolution_of_ctx
    { hd, hm, hs, hT, Ω, hΩ_open, hΩ_ne, hΩT_bdd, hmono, hCylOpen, W, hW, hW_nonneg, hW_zero,
      K, hK_pos, hLip_W := hLip, C_W, hCW_pos, hCW, C_P, hCP_pos, hPoincare, f, hf, u₀, v₀ }

end MainTheorem

end Papers.arxiv_2601_18355
