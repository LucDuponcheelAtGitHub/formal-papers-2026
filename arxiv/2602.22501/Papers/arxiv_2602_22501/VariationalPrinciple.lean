module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v2),
   https://arxiv.org/abs/2602.22501v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2602_22501.WlpMetric

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Variational Principle for the Komar Mass Functional

Formalizes the variational characterization of the reduced axisymmetric stationary vacuum Einstein
equations (`double_periodic_Kerr.tex:520-526`, `Eq. (40)`) of Ortiz and Peraza
(`arXiv:2602.22501v2`):

* Exact first variations `hasDerivAt_komarMassFunctional_sigma` and
  `hasDerivAt_komarMassFunctional_omega` of `komarMassFunctional` with respect to $\sigma$ and
  $\omega$ for boundary-vanishing $C^1$ perturbations on coordinate rectangles
  $[\rho_1, \rho_2] \times [z_1, z_2]$ (`\rho_1 > 0`).
* Full 2D du Bois–Reymond equivalence `isStationary_komarMassFunctional_iff_isReducedEinsteinOn`
  between stationarity of `komarMassFunctional` and `IsReducedEinsteinOn`.
* One-dimensional $z$-independent Euler–Lagrange reduction `eulerLagrange1D_komarMass_sigma`,
  `eulerLagrange1D_komarMass_omega`, and `isActionStationary_komarMass_iff_isReducedEinsteinOn` via
  `TauCeti.eulerLagrange1D` and `TauCeti.isActionStationary_iff_eulerLagrange1D`.

## Main declarations

* `Papers.arxiv_2602_22501.komarMassLagrangian`, `komarMassFunctional`,
  `VanishesOnRectBoundary`, `komarMassLagrangian1D`.
* `Papers.arxiv_2602_22501.hasDerivAt_komarMassFunctional_sigma`,
  `hasDerivAt_komarMassFunctional_omega`,
  `isStationary_komarMassFunctional_iff_isReducedEinsteinOn`.
* `Papers.arxiv_2602_22501.eulerLagrange1D_komarMass_sigma`, `eulerLagrange1D_komarMass_omega`,
  `isActionStationary_komarMass_iff_isReducedEinsteinOn`.

## Source correspondence

* `double_periodic_Kerr.tex:520-526` (`Eq. (40)`): Komar mass functional and its
  Euler–Lagrange equations `Eqs. (9)–(10)`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

section VariationalPrinciple

/-- Pointwise Komar mass Lagrangian density in cylindrical coordinates (`Eq. (40)`):
`(1 / (32 * π)) * ((σ_ρ² + σ_z²) + e^{-2σ} (ω_ρ² + ω_z²) / ρ⁴) * ρ`. -/
def komarMassLagrangian (ρ σρ σz σ ωρ ωz : ℝ) : ℝ :=
  (1 / (32 * Real.pi)) *
    ((σρ ^ 2 + σz ^ 2) + Real.exp (-2 * σ) * (ωρ ^ 2 + ωz ^ 2) / ρ ^ 4) * ρ

theorem komarMassLagrangian_def (ρ σρ σz σ ωρ ωz : ℝ) :
    komarMassLagrangian ρ σρ σz σ ωρ ωz =
      (1 / (32 * Real.pi)) *
        ((σρ ^ 2 + σz ^ 2) + Real.exp (-2 * σ) * (ωρ ^ 2 + ωz ^ 2) / ρ ^ 4) * ρ := by rfl

/-- Komar mass functional `Eq. (40)` (`:524-525`) on a coordinate rectangle
`[ρ₁, ρ₂] × [z₁, z₂]`. -/
def komarMassFunctional (ρ₁ ρ₂ z₁ z₂ : ℝ) (σ ω : ℝ × ℝ → ℝ) : ℝ :=
  ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
    komarMassLagrangian ρ (partialRho σ (ρ, z)) (partialZ σ (ρ, z)) (σ (ρ, z))
      (partialRho ω (ρ, z)) (partialZ ω (ρ, z))

theorem komarMassFunctional_def (ρ₁ ρ₂ z₁ z₂ : ℝ) (σ ω : ℝ × ℝ → ℝ) :
    komarMassFunctional ρ₁ ρ₂ z₁ z₂ σ ω =
      ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        komarMassLagrangian ρ (partialRho σ (ρ, z)) (partialZ σ (ρ, z)) (σ (ρ, z))
          (partialRho ω (ρ, z)) (partialZ ω (ρ, z)) := by rfl

/-- Boundary-vanishing condition for test variations on the closed rectangle `[ρ₁, ρ₂] × [z₁, z₂]`.
-/
def VanishesOnRectBoundary (ρ₁ ρ₂ z₁ z₂ : ℝ) (ψ : ℝ × ℝ → ℝ) : Prop :=
  (∀ z ∈ Icc z₁ z₂, ψ (ρ₁, z) = 0 ∧ ψ (ρ₂, z) = 0) ∧
    (∀ ρ ∈ Icc ρ₁ ρ₂, ψ (ρ, z₁) = 0 ∧ ψ (ρ, z₂) = 0)

theorem vanishesOnRectBoundary_def (ρ₁ ρ₂ z₁ z₂ : ℝ) (ψ : ℝ × ℝ → ℝ) :
    VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ ↔
      (∀ z ∈ Icc z₁ z₂, ψ (ρ₁, z) = 0 ∧ ψ (ρ₂, z) = 0) ∧
        (∀ ρ ∈ Icc ρ₁ ρ₂, ψ (ρ, z₁) = 0 ∧ ψ (ρ, z₂) = 0) := Iff.rfl

/-- One-dimensional `z`-independent Komar mass Lagrangian density in the radial variable `ρ`. -/
def komarMassLagrangian1D (vσ vω σ _ω ρ : ℝ) : ℝ :=
  komarMassLagrangian ρ vσ 0 σ vω 0

theorem komarMassLagrangian1D_def (vσ vω σ _ω ρ : ℝ) :
    komarMassLagrangian1D vσ vω σ _ω ρ = komarMassLagrangian ρ vσ 0 σ vω 0 := by rfl

private lemma partialRho_add_smul {f ψ : ℝ × ℝ → ℝ} (t : ℝ)
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) (hψ : ContDiffOn ℝ 1 ψ meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (fun q ↦ f q + t * ψ q) p = partialRho f p + t * partialRho ψ p := by
  have df := (hf.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have dψ := (hψ.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  rw [partialRho_def, partialRho_def, partialRho_def]
  exact (df.fun_add (dψ.const_mul t)).deriv

private lemma partialZ_add_smul {f ψ : ℝ × ℝ → ℝ} (t : ℝ)
    (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) (hψ : ContDiffOn ℝ 1 ψ meridionalHalfPlane)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (fun q ↦ f q + t * ψ q) p = partialZ f p + t * partialZ ψ p := by
  have df := (hf.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  have dψ := (hψ.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl hp).hasDerivAt
  rw [partialZ_def, partialZ_def, partialZ_def]
  exact (df.fun_add (dψ.const_mul t)).deriv

private lemma contDiffOn_partialRho {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContDiffOn ℝ 1 (partialRho f) meridionalHalfPlane := by
  change ContDiffOn ℝ 1 (_root_.partialFst f) meridionalHalfPlane
  exact hf.partialFst isOpen_meridionalHalfPlane

private lemma contDiffOn_partialZ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f meridionalHalfPlane) :
    ContDiffOn ℝ 1 (partialZ f) meridionalHalfPlane := by
  change ContDiffOn ℝ 1 (_root_.partialSnd f) meridionalHalfPlane
  exact hf.partialSnd isOpen_meridionalHalfPlane

private lemma continuousOn_partialRho {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) :
    ContinuousOn (partialRho f) meridionalHalfPlane := by
  change ContinuousOn (_root_.partialFst f) meridionalHalfPlane
  exact (hf.partialFst (n := 0) isOpen_meridionalHalfPlane).continuousOn

private lemma continuousOn_partialZ {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f meridionalHalfPlane) :
    ContinuousOn (partialZ f) meridionalHalfPlane := by
  change ContinuousOn (_root_.partialSnd f) meridionalHalfPlane
  exact (hf.partialSnd (n := 0) isOpen_meridionalHalfPlane).continuousOn

private lemma rect_subset_meridional {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ₁ : 0 < ρ₁) :
    Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂ ⊆ meridionalHalfPlane :=
  fun _ hp ↦ lt_of_lt_of_le hρ₁ hp.1.1

private lemma integrableOn_rect_of_continuousOn {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    IntegrableOn g (uIoc ρ₁ ρ₂ ×ˢ uIoc z₁ z₂) := by
  have hint : IntegrableOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  refine hint.mono_set (Set.prod_mono ?_ ?_)
  · rw [uIoc_of_le hρ]; exact Ioc_subset_Icc_self
  · rw [uIoc_of_le hz]; exact Ioc_subset_Icc_self

private lemma hasDerivAt_double_intervalIntegral {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {F F' : ℝ → ℝ × ℝ → ℝ}
    (hF_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2)
      (Icc (-1 : ℝ) 1 ×ˢ (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2)
      (Icc (-1 : ℝ) 1 ×ˢ (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)))
    (hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂,
      HasDerivAt (fun s ↦ F s p) (F' t p) t) :
    HasDerivAt (fun t ↦ ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F t (ρ, z))
      (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F' 0 (ρ, z)) 0 := by
  let R : Set (ℝ × ℝ) := Ioc ρ₁ ρ₂ ×ˢ Ioc z₁ z₂
  let μ : Measure (ℝ × ℝ) := volume.restrict R
  have hR_sub : R ⊆ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂ := Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hK_box : IsCompact (Icc (-1 : ℝ) 1 ×ˢ (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M, hM⟩ := (hK_box.image_of_continuousOn hF'_cont.norm).bddAbove
  have hR_fin : volume R < ⊤ :=
    (measure_mono hR_sub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  let _ : Fact (volume R < ⊤) := ⟨hR_fin⟩
  have hF_meas : ∀ t ∈ Icc (-1 : ℝ) 1, AEStronglyMeasurable (F t) μ := fun t ht ↦
    ((hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦
      ⟨ht, hR_sub hp⟩).mono Subset.rfl).aestronglyMeasurable hR_meas
  have hF0_cont : ContinuousOn (F 0) (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦
      ⟨⟨by norm_num, by norm_num⟩, hp⟩
  have hF0_int : Integrable (F 0) μ :=
    (hF0_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hR_sub
  have hF'0_cont : ContinuousOn (F' 0) (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦
      ⟨⟨by norm_num, by norm_num⟩, hp⟩
  have hF'0_meas : AEStronglyMeasurable (F' 0) μ :=
    (hF'0_cont.mono hR_sub).aestronglyMeasurable hR_meas
  have hs : Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_ev : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hF_meas
  have h_bound : ∀ᵐ p ∂μ, ∀ t ∈ Ioo (-1 : ℝ) 1, ‖F' t p‖ ≤ M :=
    ae_restrict_of_forall_mem hR_meas fun p hp t ht ↦
      hM ⟨(t, p), ⟨Ioo_subset_Icc_self ht, hR_sub hp⟩, rfl⟩
  have h_diff : ∀ᵐ p ∂μ, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun s ↦ F s p) (F' t p) t :=
    ae_restrict_of_forall_mem hR_meas fun p hp t ht ↦ hderiv t ht p (hR_sub hp)
  have hd_prod := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_ev hF0_int hF'0_meas
    h_bound (integrable_const M) h_diff).2
  have hrewrite : ∀ {G : ℝ × ℝ → ℝ}, ContinuousOn G (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂) →
      ∫ p, G p ∂μ = ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, G (ρ, z) := fun {G} hG ↦ by
    have hGi : IntegrableOn G R (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hG.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hR_sub
    change ∫ p in R, G p = _
    rw [Measure.volume_eq_prod, setIntegral_prod G hGi]
    simp_rw [← intervalIntegral.integral_of_le hz]
    rw [← intervalIntegral.integral_of_le hρ]
  have h_ev_eq : (fun t ↦ ∫ p, F t p ∂μ) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F t (ρ, z) := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hrewrite (hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨ht, hp⟩)
  rw [hrewrite hF'0_cont] at hd_prod
  exact hd_prod.congr_of_eventuallyEq h_ev_eq.symm

private lemma integrable_fst_of_continuousOn_rect {ρ₁ ρ₂ z₁ z₂ : ℝ}
    (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    IntervalIntegrable (fun ρ ↦ ∫ z in z₁..z₂, g (ρ, z)) volume ρ₁ ρ₂ := by
  have hint := integrableOn_rect_of_continuousOn hρ hz hg
  rw [uIoc_of_le hρ, uIoc_of_le hz, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hint
  have hprod := hint.integral_prod_left
  rw [intervalIntegrable_iff, uIoc_of_le hρ]
  simp_rw [intervalIntegral.integral_of_le hz]
  exact hprod

private lemma intervalIntegrable_slice_z {ρ₁ ρ₂ z₁ z₂ ρ : ℝ} (hz : z₁ ≤ z₂)
    (hρm : ρ ∈ Icc ρ₁ ρ₂) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    IntervalIntegrable (fun z ↦ g (ρ, z)) volume z₁ z₂ :=
  ContinuousOn.intervalIntegrable_of_Icc hz
    (hg.comp (continuousOn_const.prodMk continuousOn_id) fun _ hz' ↦ ⟨hρm, hz'⟩)

private lemma intervalIntegrable_slice_rho {ρ₁ ρ₂ z₁ z₂ z : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hzm : z ∈ Icc z₁ z₂) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    IntervalIntegrable (fun ρ ↦ g (ρ, z)) volume ρ₁ ρ₂ :=
  ContinuousOn.intervalIntegrable_of_Icc hρ
    (hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hρ' ↦ ⟨hρ', hzm⟩)

private lemma double_intervalIntegral_add {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, f (ρ, z) + g (ρ, z)) =
      (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, f (ρ, z)) +
        (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, g (ρ, z)) := by
  have h1 : ∀ ρ ∈ uIcc ρ₁ ρ₂,
      (∫ z in z₁..z₂, f (ρ, z) + g (ρ, z)) =
        (∫ z in z₁..z₂, f (ρ, z)) + (∫ z in z₁..z₂, g (ρ, z)) := fun ρ hρm ↦ by
    rw [uIcc_of_le hρ] at hρm
    exact intervalIntegral.integral_add
      (intervalIntegrable_slice_z hz hρm hf) (intervalIntegrable_slice_z hz hρm hg)
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_add
    (integrable_fst_of_continuousOn_rect hρ hz hf)
    (integrable_fst_of_continuousOn_rect hρ hz hg)]

private lemma double_intervalIntegral_sub {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂)) :
    (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, f (ρ, z) - g (ρ, z)) =
      (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, f (ρ, z)) -
        (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, g (ρ, z)) := by
  have h1 : ∀ ρ ∈ uIcc ρ₁ ρ₂,
      (∫ z in z₁..z₂, f (ρ, z) - g (ρ, z)) =
        (∫ z in z₁..z₂, f (ρ, z)) - (∫ z in z₁..z₂, g (ρ, z)) := fun ρ hρm ↦ by
    rw [uIcc_of_le hρ] at hρm
    exact intervalIntegral.integral_sub
      (intervalIntegrable_slice_z hz hρm hf) (intervalIntegrable_slice_z hz hρm hg)
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_sub
    (integrable_fst_of_continuousOn_rect hρ hz hf)
    (integrable_fst_of_continuousOn_rect hρ hz hg)]

private lemma double_intervalIntegral_congr {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {f g : ℝ × ℝ → ℝ} (hfg : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂, f p = g p) :
    (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, f (ρ, z)) =
      ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, g (ρ, z) := by
  refine intervalIntegral.integral_congr fun ρ hρm ↦ ?_
  rw [uIcc_of_le hρ] at hρm
  refine intervalIntegral.integral_congr fun z hzm ↦ ?_
  rw [uIcc_of_le hz] at hzm
  exact hfg (ρ, z) ⟨hρm, hzm⟩

private lemma double_ibp_z {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {u u' v v' : ℝ × ℝ → ℝ}
    (hu'_cont : ContinuousOn u' (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hv'_cont : ContinuousOn v' (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hdu : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂, HasDerivAt (fun z ↦ u (p.1, z)) (u' p) p.2)
    (hdv : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂, HasDerivAt (fun z ↦ v (p.1, z)) (v' p) p.2)
    (hbdry : ∀ ρ ∈ Icc ρ₁ ρ₂, v (ρ, z₁) = 0 ∧ v (ρ, z₂) = 0) :
    (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u (ρ, z) * v' (ρ, z)) =
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u' (ρ, z) * v (ρ, z)) := by
  have hslice : ∀ ρ ∈ uIcc ρ₁ ρ₂,
      (∫ z in z₁..z₂, u (ρ, z) * v' (ρ, z)) =
        -(∫ z in z₁..z₂, u' (ρ, z) * v (ρ, z)) := fun ρ hρm ↦ by
    rw [uIcc_of_le hρ] at hρm
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := z₁) (b := z₂)
      (u := fun z ↦ u (ρ, z)) (v := fun z ↦ v (ρ, z))
      (u' := fun z ↦ u' (ρ, z)) (v' := fun z ↦ v' (ρ, z))
      (fun z hzm ↦ hdu (ρ, z) ⟨hρm, uIcc_of_le hz ▸ hzm⟩)
      (fun z hzm ↦ hdv (ρ, z) ⟨hρm, uIcc_of_le hz ▸ hzm⟩)
      (intervalIntegrable_slice_z hz hρm hu'_cont)
      (intervalIntegrable_slice_z hz hρm hv'_cont)
    rw [(hbdry ρ hρm).1, (hbdry ρ hρm).2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    exact hibp
  rw [intervalIntegral.integral_congr hslice, intervalIntegral.integral_neg]

private lemma double_ibp_rho {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hz : z₁ ≤ z₂)
    {u u' v v' : ℝ × ℝ → ℝ}
    (huv'_cont : ContinuousOn (fun p ↦ u p * v' p) (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hu'v_cont : ContinuousOn (fun p ↦ u' p * v p) (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hu'_cont : ContinuousOn u' (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hv'_cont : ContinuousOn v' (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hdu : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂, HasDerivAt (fun ρ ↦ u (ρ, p.2)) (u' p) p.1)
    (hdv : ∀ p ∈ Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂, HasDerivAt (fun ρ ↦ v (ρ, p.2)) (v' p) p.1)
    (hbdry : ∀ z ∈ Icc z₁ z₂, v (ρ₁, z) = 0 ∧ v (ρ₂, z) = 0) :
    (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u (ρ, z) * v' (ρ, z)) =
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u' (ρ, z) * v (ρ, z)) := by
  have hswap1 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u (ρ, z) * v' (ρ, z)) =
      ∫ z in z₁..z₂, ∫ ρ in ρ₁..ρ₂, u (ρ, z) * v' (ρ, z) :=
    intervalIntegral_intervalIntegral_swap (integrableOn_rect_of_continuousOn hρ hz huv'_cont)
  have hswap2 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u' (ρ, z) * v (ρ, z)) =
      ∫ z in z₁..z₂, ∫ ρ in ρ₁..ρ₂, u' (ρ, z) * v (ρ, z) :=
    intervalIntegral_intervalIntegral_swap (integrableOn_rect_of_continuousOn hρ hz hu'v_cont)
  have hslice : ∀ z ∈ uIcc z₁ z₂,
      (∫ ρ in ρ₁..ρ₂, u (ρ, z) * v' (ρ, z)) =
        -(∫ ρ in ρ₁..ρ₂, u' (ρ, z) * v (ρ, z)) := fun z hzm ↦ by
    rw [uIcc_of_le hz] at hzm
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := ρ₁) (b := ρ₂)
      (u := fun ρ ↦ u (ρ, z)) (v := fun ρ ↦ v (ρ, z))
      (u' := fun ρ ↦ u' (ρ, z)) (v' := fun ρ ↦ v' (ρ, z))
      (fun ρ hρm ↦ hdu (ρ, z) ⟨uIcc_of_le hρ ▸ hρm, hzm⟩)
      (fun ρ hρm ↦ hdv (ρ, z) ⟨uIcc_of_le hρ ▸ hρm, hzm⟩)
      (intervalIntegrable_slice_rho hρ hzm hu'_cont)
      (intervalIntegrable_slice_rho hρ hzm hv'_cont)
    rw [(hbdry z hzm).1, (hbdry z hzm).2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    exact hibp
  rw [hswap1, intervalIntegral.integral_congr hslice, intervalIntegral.integral_neg, ← hswap2]

private lemma continuousOn_snd_lift {K : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g K) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ g q.2) (Icc (-1 : ℝ) 1 ×ˢ K) :=
  hg.comp continuousOn_snd fun _ h ↦ h.2

private lemma continuousOn_fst_snd_lift {K : Set (ℝ × ℝ)} :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (Icc (-1 : ℝ) 1 ×ˢ K) :=
  continuousOn_fst.comp continuousOn_snd fun _ _ ↦ Set.mem_univ _

private lemma continuousOn_rexp {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → ℝ}
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ Real.exp (f x)) s :=
  Real.continuous_exp.continuousOn.comp hf fun _ _ ↦ Set.mem_univ _

/-- Exact first variation of `komarMassFunctional` with respect to `σ` (`Eq. (40)`,
`:520-526`) along a `C¹` variation vanishing on the rectangle boundary. -/
theorem hasDerivAt_komarMassFunctional_sigma {ρ₁ ρ₂ z₁ z₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hz : z₁ < z₂) {σ ω ψ : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane)
    (hψ : ContDiffOn ℝ 1 ψ meridionalHalfPlane)
    (hψ_bdry : VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ) :
    HasDerivAt (fun t ↦ komarMassFunctional ρ₁ ρ₂ z₁ z₂ (fun p ↦ σ p + t * ψ p) ω)
      (-(1 / (16 * Real.pi)) * ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        ρ * (axisymmetricLaplacian σ (ρ, z) +
          Real.exp (-2 * σ (ρ, z)) *
            (partialRho ω (ρ, z) ^ 2 + partialZ ω (ρ, z) ^ 2) / ρ ^ 4) * ψ (ρ, z)) 0 := by
  let K : Set (ℝ × ℝ) := Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂
  have hK_sub : K ⊆ meridionalHalfPlane := rect_subset_meridional hρ₁
  have hσ_cd1 : ContDiffOn ℝ 1 σ meridionalHalfPlane := hσ.of_le (by norm_num)
  have hω_cd1 : ContDiffOn ℝ 1 ω meridionalHalfPlane := hω.of_le (by norm_num)
  have hσ_cont : ContinuousOn σ K := hσ_cd1.continuousOn.mono hK_sub
  have hψ_cont : ContinuousOn ψ K := hψ.continuousOn.mono hK_sub
  have hσρ_cont : ContinuousOn (partialRho σ) K := (continuousOn_partialRho hσ_cd1).mono hK_sub
  have hσz_cont : ContinuousOn (partialZ σ) K := (continuousOn_partialZ hσ_cd1).mono hK_sub
  have hωρ_cont : ContinuousOn (partialRho ω) K := (continuousOn_partialRho hω_cd1).mono hK_sub
  have hωz_cont : ContinuousOn (partialZ ω) K := (continuousOn_partialZ hω_cd1).mono hK_sub
  have hψρ_cont : ContinuousOn (partialRho ψ) K := (continuousOn_partialRho hψ).mono hK_sub
  have hψz_cont : ContinuousOn (partialZ ψ) K := (continuousOn_partialZ hψ).mono hK_sub
  have hσρρ_cont : ContinuousOn (partialRho (partialRho σ)) K :=
    (continuousOn_partialRho (contDiffOn_partialRho hσ)).mono hK_sub
  have hσzz_cont : ContinuousOn (partialZ (partialZ σ)) K :=
    (continuousOn_partialZ (contDiffOn_partialZ hσ)).mono hK_sub
  let F : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    komarMassLagrangian p.1 (partialRho (fun q ↦ σ q + t * ψ q) p)
      (partialZ (fun q ↦ σ q + t * ψ q) p) (σ p + t * ψ p) (partialRho ω p) (partialZ ω p)
  let G : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    komarMassLagrangian p.1 (partialRho σ p + t * partialRho ψ p)
      (partialZ σ p + t * partialZ ψ p) (σ p + t * ψ p) (partialRho ω p) (partialZ ω p)
  let F' : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (1 / (16 * Real.pi)) *
      (p.1 * (partialRho σ p + t * partialRho ψ p) * partialRho ψ p +
       p.1 * (partialZ σ p + t * partialZ ψ p) * partialZ ψ p -
       p.1 * Real.exp (-2 * (σ p + t * ψ p)) *
         (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4 * ψ p)
  have hFG : ∀ t : ℝ, ∀ p ∈ K, F t p = G t p := fun t p hp ↦ by
    dsimp [F, G]
    rw [partialRho_add_smul t hσ_cd1 hψ (hK_sub hp), partialZ_add_smul t hσ_cd1 hψ (hK_sub hp)]
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialRho σ q.2 + q.1 * partialRho ψ q.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_snd_lift hσρ_cont).add (continuousOn_fst.mul (continuousOn_snd_lift hψρ_cont))
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialZ σ q.2 + q.1 * partialZ ψ q.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_snd_lift hσz_cont).add (continuousOn_fst.mul (continuousOn_snd_lift hψz_cont))
    have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-2 * (σ q.2 + q.1 * ψ q.2)))
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_rexp (continuousOn_const.mul ((continuousOn_snd_lift hσ_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hψ_cont))))
    have h4 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialRho ω q.2 ^ 2 + partialZ ω q.2 ^ 2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      ((continuousOn_snd_lift hωρ_cont).pow 2).add ((continuousOn_snd_lift hωz_cont).pow 2)
    have h5 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        Real.exp (-2 * (σ q.2 + q.1 * ψ q.2)) * (partialRho ω q.2 ^ 2 + partialZ ω q.2 ^ 2) /
          q.2.1 ^ 4) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (h3.mul h4).div (continuousOn_fst_snd_lift.pow 4)
        fun _ hq ↦ pow_ne_zero 4 (hK_sub hq.2).ne'
    have hG_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_const.mul (((h1.pow 2).add (h2.pow 2)).add h5)).mul continuousOn_fst_snd_lift
    exact hG_cont.congr fun q hq ↦ hFG q.1 q.2 hq.2
  have hF'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        q.2.1 * (partialRho σ q.2 + q.1 * partialRho ψ q.2) * partialRho ψ q.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_fst_snd_lift.mul ((continuousOn_snd_lift hσρ_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hψρ_cont)))).mul
        (continuousOn_snd_lift hψρ_cont)
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        q.2.1 * (partialZ σ q.2 + q.1 * partialZ ψ q.2) * partialZ ψ q.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_fst_snd_lift.mul ((continuousOn_snd_lift hσz_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hψz_cont)))).mul
        (continuousOn_snd_lift hψz_cont)
    have hexp : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-2 * (σ q.2 + q.1 * ψ q.2)))
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_rexp (continuousOn_const.mul ((continuousOn_snd_lift hσ_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hψ_cont))))
    have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        q.2.1 * Real.exp (-2 * (σ q.2 + q.1 * ψ q.2)) *
          (partialRho ω q.2 ^ 2 + partialZ ω q.2 ^ 2) / q.2.1 ^ 4 * ψ q.2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (((continuousOn_fst_snd_lift.mul hexp).mul
        (((continuousOn_snd_lift hωρ_cont).pow 2).add
          ((continuousOn_snd_lift hωz_cont).pow 2))).div
        (continuousOn_fst_snd_lift.pow 4)
        fun _ hq ↦ pow_ne_zero 4 (hK_sub hq.2).ne').mul (continuousOn_snd_lift hψ_cont)
    exact continuousOn_const.mul ((h1.add h2).sub h3)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ p ∈ K, HasDerivAt (fun s ↦ F s p) (F' t p) t := by
    intro t _ p hp
    rw [show (fun s ↦ F s p) = fun s ↦ G s p from funext fun s ↦ hFG s p hp]
    have hd1 : HasDerivAt (fun s ↦ (partialRho σ p + s * partialRho ψ p) ^ 2)
        (2 * (partialRho σ p + t * partialRho ψ p) * partialRho ψ p) t := by
      have ha : HasDerivAt (fun s ↦ partialRho σ p + s * partialRho ψ p) (partialRho ψ p) t :=
        ((hasDerivAt_const t (partialRho σ p)).fun_add
          ((hasDerivAt_id t).mul_const (partialRho ψ p))).congr_deriv (by ring)
      exact (ha.pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ (partialZ σ p + s * partialZ ψ p) ^ 2)
        (2 * (partialZ σ p + t * partialZ ψ p) * partialZ ψ p) t := by
      have ha : HasDerivAt (fun s ↦ partialZ σ p + s * partialZ ψ p) (partialZ ψ p) t :=
        ((hasDerivAt_const t (partialZ σ p)).fun_add
          ((hasDerivAt_id t).mul_const (partialZ ψ p))).congr_deriv (by ring)
      exact (ha.pow 2).congr_deriv (by ring)
    have hd3 : HasDerivAt (fun s ↦ Real.exp (-2 * (σ p + s * ψ p)))
        (Real.exp (-2 * (σ p + t * ψ p)) * (-2 * ψ p)) t := by
      have ha : HasDerivAt (fun s ↦ -2 * (σ p + s * ψ p)) (-2 * ψ p) t :=
        (((hasDerivAt_const t (σ p)).fun_add
          ((hasDerivAt_id t).mul_const (ψ p))).const_mul (-2)).congr_deriv (by ring)
      exact ha.exp.congr_deriv (by ring)
    refine ((((hd1.fun_add hd2).fun_add
      ((hd3.mul_const (partialRho ω p ^ 2 + partialZ ω p ^ 2)).div_const (p.1 ^ 4))).const_mul
      (1 / (32 * Real.pi))).mul_const p.1).congr_deriv ?_
    dsimp [F']; ring
  have hmain := hasDerivAt_double_intervalIntegral hρ.le hz.le hF_cont hF'_cont hderiv
  change HasDerivAt (fun t ↦ ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F t (ρ, z)) _ 0
  refine hmain.congr_deriv ?_
  let T₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * partialRho σ p * partialRho ψ p
  let T₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 * partialZ σ p * partialZ ψ p
  let T₃ : ℝ × ℝ → ℝ := fun p ↦
    p.1 * Real.exp (-2 * σ p) * (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4 * ψ p
  have hT₁_cont : ContinuousOn T₁ K := (continuousOn_fst.mul hσρ_cont).mul hψρ_cont
  have hT₂_cont : ContinuousOn T₂ K := (continuousOn_fst.mul hσz_cont).mul hψz_cont
  have hT₁₂_cont : ContinuousOn (fun p ↦ T₁ p + T₂ p) K := hT₁_cont.add hT₂_cont
  have hT₃_cont : ContinuousOn T₃ K :=
    ((((continuousOn_fst.mul (continuousOn_rexp (continuousOn_const.mul hσ_cont))).mul
      ((hωρ_cont.pow 2).add (hωz_cont.pow 2))).div (continuousOn_fst.pow 4)
      fun _ hp ↦ pow_ne_zero 4 (hK_sub hp).ne').mul hψ_cont)
  have hS₁_cont : ContinuousOn (fun p ↦ (p.1 * partialRho (partialRho σ) p + partialRho σ p) * ψ p)
      K := (((continuousOn_fst.mul hσρρ_cont).add hσρ_cont).mul hψ_cont)
  have hS₂_cont : ContinuousOn (fun p ↦ (p.1 * partialZ (partialZ σ) p) * ψ p) K :=
    (continuousOn_fst.mul hσzz_cont).mul hψ_cont
  have hS₁₂_cont : ContinuousOn (fun p ↦
      (p.1 * partialRho (partialRho σ) p + partialRho σ p) * ψ p +
        (p.1 * partialZ (partialZ σ) p) * ψ p) K := hS₁_cont.add hS₂_cont
  have hibp_rho := double_ibp_rho (u := fun p ↦ p.1 * partialRho σ p)
    (u' := fun p ↦ p.1 * partialRho (partialRho σ) p + partialRho σ p)
    (v := ψ) (v' := partialRho ψ) hρ.le hz.le hT₁_cont hS₁_cont
    ((continuousOn_fst.mul hσρρ_cont).add hσρ_cont) hψρ_cont
    (fun p hp ↦ by
      have hd1 : HasDerivAt (fun r : ℝ ↦ r) 1 p.1 := hasDerivAt_id p.1
      have hd2 : HasDerivAt (fun r ↦ partialRho σ (r, p.2))
          (partialRho (partialRho σ) p) p.1 := by
        rw [partialRho_def]
        exact ((contDiffOn_partialRho hσ).differentiableAt_fst
          isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt
      exact (hd1.fun_mul hd2).congr_deriv (by ring))
    (fun p hp ↦ by
      rw [partialRho_def]
      exact (hψ.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt)
    hψ_bdry.1
  have hibp_z := double_ibp_z (u := fun p ↦ p.1 * partialZ σ p)
    (u' := fun p ↦ p.1 * partialZ (partialZ σ) p)
    (v := ψ) (v' := partialZ ψ) hρ.le hz.le (continuousOn_fst.mul hσzz_cont) hψz_cont
    (fun p hp ↦ by
      have hd2 : HasDerivAt (fun z ↦ partialZ σ (p.1, z)) (partialZ (partialZ σ) p) p.2 := by
        rw [partialZ_def]
        exact ((contDiffOn_partialZ hσ).differentiableAt_snd
          isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt
      exact hd2.const_mul p.1)
    (fun p hp ↦ by
      rw [partialZ_def]
      exact (hψ.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt)
    hψ_bdry.2
  have hrew0 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F' 0 (ρ, z)) =
      (1 / (16 * Real.pi)) *
        ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, T₁ (ρ, z) + T₂ (ρ, z) - T₃ (ρ, z) := by
    rw [double_intervalIntegral_congr hρ.le hz.le (f := F' 0)
      (g := fun p ↦ (1 / (16 * Real.pi)) * (T₁ p + T₂ p - T₃ p))
      (fun p _ ↦ by dsimp [F', T₁, T₂, T₃]; simp only [zero_mul, add_zero])]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hrew0, double_intervalIntegral_sub hρ.le hz.le hT₁₂_cont hT₃_cont,
    double_intervalIntegral_add hρ.le hz.le hT₁_cont hT₂_cont, hibp_rho, hibp_z]
  have hsum : (-(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        (ρ * partialRho (partialRho σ) (ρ, z) + partialRho σ (ρ, z)) * ψ (ρ, z)) +
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, (ρ * partialZ (partialZ σ) (ρ, z)) * ψ (ρ, z)) -
      ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, T₃ (ρ, z)) =
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        ((ρ * partialRho (partialRho σ) (ρ, z) + partialRho σ (ρ, z)) * ψ (ρ, z) +
          (ρ * partialZ (partialZ σ) (ρ, z)) * ψ (ρ, z) + T₃ (ρ, z))) := by
    rw [double_intervalIntegral_add hρ.le hz.le hS₁₂_cont hT₃_cont,
      double_intervalIntegral_add hρ.le hz.le hS₁_cont hS₂_cont]
    ring
  have hrew1 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
      ((ρ * partialRho (partialRho σ) (ρ, z) + partialRho σ (ρ, z)) * ψ (ρ, z) +
        ρ * partialZ (partialZ σ) (ρ, z) * ψ (ρ, z) + T₃ (ρ, z))) =
      ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        ρ * (axisymmetricLaplacian σ (ρ, z) + Real.exp (-2 * σ (ρ, z)) *
          (partialRho ω (ρ, z) ^ 2 + partialZ ω (ρ, z) ^ 2) / ρ ^ 4) * ψ (ρ, z) :=
    double_intervalIntegral_congr hρ.le hz.le
      (f := fun p ↦ (p.1 * partialRho (partialRho σ) p + partialRho σ p) * ψ p +
        p.1 * partialZ (partialZ σ) p * ψ p + T₃ p)
      (g := fun p ↦ p.1 * (axisymmetricLaplacian σ p + Real.exp (-2 * σ p) *
        (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4) * ψ p)
      fun p hp ↦ by
        have hp0 : p.1 ≠ 0 := (hK_sub hp).ne'
        dsimp [T₃]; rw [axisymmetricLaplacian_def]; field_simp [hp0]
  rw [hsum, hrew1]; ring

/-- Exact first variation of `komarMassFunctional` with respect to `ω` (`Eq. (40)`,
`:520-526`) along a `C¹` variation vanishing on the rectangle boundary. -/
theorem hasDerivAt_komarMassFunctional_omega {ρ₁ ρ₂ z₁ z₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hz : z₁ < z₂) {σ ω χ : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane)
    (hχ : ContDiffOn ℝ 1 χ meridionalHalfPlane)
    (hχ_bdry : VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ χ) :
    HasDerivAt (fun t ↦ komarMassFunctional ρ₁ ρ₂ z₁ z₂ σ (fun p ↦ ω p + t * χ p))
      (-(1 / (16 * Real.pi)) * ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        ρ * (Real.exp (-2 * σ (ρ, z)) / ρ ^ 4) *
          (axisymmetricLaplacian ω (ρ, z) - 4 * partialRho ω (ρ, z) / ρ -
            2 * (partialRho ω (ρ, z) * partialRho σ (ρ, z) +
              partialZ ω (ρ, z) * partialZ σ (ρ, z))) * χ (ρ, z)) 0 := by
  let K : Set (ℝ × ℝ) := Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂
  have hK_sub : K ⊆ meridionalHalfPlane := rect_subset_meridional hρ₁
  have hσ_cd1 : ContDiffOn ℝ 1 σ meridionalHalfPlane := hσ.of_le (by norm_num)
  have hω_cd1 : ContDiffOn ℝ 1 ω meridionalHalfPlane := hω.of_le (by norm_num)
  have hσ_cont : ContinuousOn σ K := hσ_cd1.continuousOn.mono hK_sub
  have hσρ_cont : ContinuousOn (partialRho σ) K := (continuousOn_partialRho hσ_cd1).mono hK_sub
  have hσz_cont : ContinuousOn (partialZ σ) K := (continuousOn_partialZ hσ_cd1).mono hK_sub
  have hωρ_cont : ContinuousOn (partialRho ω) K := (continuousOn_partialRho hω_cd1).mono hK_sub
  have hωz_cont : ContinuousOn (partialZ ω) K := (continuousOn_partialZ hω_cd1).mono hK_sub
  have hχ_cont : ContinuousOn χ K := hχ.continuousOn.mono hK_sub
  have hχρ_cont : ContinuousOn (partialRho χ) K := (continuousOn_partialRho hχ).mono hK_sub
  have hχz_cont : ContinuousOn (partialZ χ) K := (continuousOn_partialZ hχ).mono hK_sub
  have hωρρ_cont : ContinuousOn (partialRho (partialRho ω)) K :=
    (continuousOn_partialRho (contDiffOn_partialRho hω)).mono hK_sub
  have hωzz_cont : ContinuousOn (partialZ (partialZ ω)) K :=
    (continuousOn_partialZ (contDiffOn_partialZ hω)).mono hK_sub
  let F : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    komarMassLagrangian p.1 (partialRho σ p) (partialZ σ p) (σ p)
      (partialRho (fun q ↦ ω q + t * χ q) p) (partialZ (fun q ↦ ω q + t * χ q) p)
  let G : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    komarMassLagrangian p.1 (partialRho σ p) (partialZ σ p) (σ p)
      (partialRho ω p + t * partialRho χ p) (partialZ ω p + t * partialZ χ p)
  let F' : ℝ → ℝ × ℝ → ℝ := fun t p ↦
    (1 / (16 * Real.pi)) *
      (p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) *
        ((partialRho ω p + t * partialRho χ p) * partialRho χ p +
         (partialZ ω p + t * partialZ χ p) * partialZ χ p))
  have hFG : ∀ t : ℝ, ∀ p ∈ K, F t p = G t p := fun t p hp ↦ by
    dsimp [F, G]
    rw [partialRho_add_smul t hω_cd1 hχ (hK_sub hp), partialZ_add_smul t hω_cd1 hχ (hK_sub hp)]
  have hF_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ partialRho σ q.2 ^ 2 + partialZ σ q.2 ^ 2)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      ((continuousOn_snd_lift hσρ_cont).pow 2).add ((continuousOn_snd_lift hσz_cont).pow 2)
    have hexp : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-2 * σ q.2))
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_rexp (continuousOn_const.mul (continuousOn_snd_lift hσ_cont))
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        (partialRho ω q.2 + q.1 * partialRho χ q.2) ^ 2 +
          (partialZ ω q.2 + q.1 * partialZ χ q.2) ^ 2) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (((continuousOn_snd_lift hωρ_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hχρ_cont))).pow 2).add
      (((continuousOn_snd_lift hωz_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hχz_cont))).pow 2)
    have h3 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        Real.exp (-2 * σ q.2) *
          ((partialRho ω q.2 + q.1 * partialRho χ q.2) ^ 2 +
            (partialZ ω q.2 + q.1 * partialZ χ q.2) ^ 2) / q.2.1 ^ 4)
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (hexp.mul h2).div (continuousOn_fst_snd_lift.pow 4)
        fun _ hq ↦ pow_ne_zero 4 (hK_sub hq.2).ne'
    have hG_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (continuousOn_const.mul (h1.add h3)).mul continuousOn_fst_snd_lift
    exact hG_cont.congr fun q hq ↦ hFG q.1 q.2 hq.2
  have hF'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2) (Icc (-1 : ℝ) 1 ×ˢ K) := by
    have hexp : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Real.exp (-2 * σ q.2))
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_rexp (continuousOn_const.mul (continuousOn_snd_lift hσ_cont))
    have h1 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1 * (Real.exp (-2 * σ q.2) / q.2.1 ^ 4))
        (Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_fst_snd_lift.mul (hexp.div (continuousOn_fst_snd_lift.pow 4)
        fun _ hq ↦ pow_ne_zero 4 (hK_sub hq.2).ne')
    have h2 : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦
        (partialRho ω q.2 + q.1 * partialRho χ q.2) * partialRho χ q.2 +
          (partialZ ω q.2 + q.1 * partialZ χ q.2) * partialZ χ q.2) (Icc (-1 : ℝ) 1 ×ˢ K) :=
      (((continuousOn_snd_lift hωρ_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hχρ_cont))).mul
        (continuousOn_snd_lift hχρ_cont)).add
      (((continuousOn_snd_lift hωz_cont).add
        (continuousOn_fst.mul (continuousOn_snd_lift hχz_cont))).mul
        (continuousOn_snd_lift hχz_cont))
    exact continuousOn_const.mul (h1.mul h2)
  have hderiv : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ p ∈ K, HasDerivAt (fun s ↦ F s p) (F' t p) t := by
    intro t _ p hp
    rw [show (fun s ↦ F s p) = fun s ↦ G s p from funext fun s ↦ hFG s p hp]
    have hd1 : HasDerivAt (fun s ↦ (partialRho ω p + s * partialRho χ p) ^ 2)
        (2 * (partialRho ω p + t * partialRho χ p) * partialRho χ p) t := by
      have ha : HasDerivAt (fun s ↦ partialRho ω p + s * partialRho χ p) (partialRho χ p) t :=
        ((hasDerivAt_const t (partialRho ω p)).fun_add
          ((hasDerivAt_id t).mul_const (partialRho χ p))).congr_deriv (by ring)
      exact (ha.pow 2).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s ↦ (partialZ ω p + s * partialZ χ p) ^ 2)
        (2 * (partialZ ω p + t * partialZ χ p) * partialZ χ p) t := by
      have ha : HasDerivAt (fun s ↦ partialZ ω p + s * partialZ χ p) (partialZ χ p) t :=
        ((hasDerivAt_const t (partialZ ω p)).fun_add
          ((hasDerivAt_id t).mul_const (partialZ χ p))).congr_deriv (by ring)
      exact (ha.pow 2).congr_deriv (by ring)
    refine ((((hasDerivAt_const t (partialRho σ p ^ 2 + partialZ σ p ^ 2)).fun_add
      (((hd1.fun_add hd2).const_mul (Real.exp (-2 * σ p))).div_const (p.1 ^ 4))).const_mul
      (1 / (32 * Real.pi))).mul_const p.1).congr_deriv ?_
    dsimp [F']; ring
  have hmain := hasDerivAt_double_intervalIntegral hρ.le hz.le hF_cont hF'_cont hderiv
  change HasDerivAt (fun t ↦ ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F t (ρ, z)) _ 0
  refine hmain.congr_deriv ?_
  let w : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-2 * σ p) / p.1 ^ 3
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ w p * partialRho ω p
  let u₂ : ℝ × ℝ → ℝ := fun p ↦ w p * partialZ ω p
  let u₁' : ℝ × ℝ → ℝ := fun p ↦
    p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) *
      (partialRho (partialRho ω) p - 3 * partialRho ω p / p.1 -
        2 * (partialRho ω p * partialRho σ p))
  let u₂' : ℝ × ℝ → ℝ := fun p ↦
    p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) *
      (partialZ (partialZ ω) p - 2 * (partialZ ω p * partialZ σ p))
  have hexp_cont : ContinuousOn (fun p ↦ Real.exp (-2 * σ p)) K :=
    continuousOn_rexp (continuousOn_const.mul hσ_cont)
  have hw_cont : ContinuousOn w K :=
    hexp_cont.div (continuousOn_fst.pow 3) fun _ hp ↦ pow_ne_zero 3 (hK_sub hp).ne'
  have hpre_cont : ContinuousOn (fun p ↦ p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4)) K :=
    continuousOn_fst.mul (hexp_cont.div (continuousOn_fst.pow 4)
      fun _ hp ↦ pow_ne_zero 4 (hK_sub hp).ne')
  have hT₁_cont : ContinuousOn (fun p ↦ u₁ p * partialRho χ p) K :=
    (hw_cont.mul hωρ_cont).mul hχρ_cont
  have hT₂_cont : ContinuousOn (fun p ↦ u₂ p * partialZ χ p) K :=
    (hw_cont.mul hωz_cont).mul hχz_cont
  have hu₁'_cont : ContinuousOn u₁' K :=
    hpre_cont.mul ((hωρρ_cont.sub ((continuousOn_const.mul hωρ_cont).div continuousOn_fst
      fun _ hp ↦ (hK_sub hp).ne')).sub (continuousOn_const.mul (hωρ_cont.mul hσρ_cont)))
  have hu₂'_cont : ContinuousOn u₂' K :=
    hpre_cont.mul (hωzz_cont.sub (continuousOn_const.mul (hωz_cont.mul hσz_cont)))
  have hibp_rho := double_ibp_rho (u := u₁) (u' := u₁') (v := χ) (v' := partialRho χ)
    hρ.le hz.le hT₁_cont (hu₁'_cont.mul hχ_cont) hu₁'_cont hχρ_cont
    (fun p hp ↦ by
      have hp0 : p.1 ≠ 0 := (hK_sub hp).ne'
      have hdσ : HasDerivAt (fun r ↦ σ (r, p.2)) (partialRho σ p) p.1 := by
        rw [partialRho_def]
        exact (hσ_cd1.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl
          (hK_sub hp)).hasDerivAt
      have hdexp : HasDerivAt (fun r ↦ Real.exp (-2 * σ (r, p.2)))
          (Real.exp (-2 * σ p) * (-2 * partialRho σ p)) p.1 :=
        ((hdσ.const_mul (-2)).exp).congr_deriv (by ring)
      have hdpow : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * p.1 ^ 2) p.1 :=
        (hasDerivAt_pow 3 p.1).congr_deriv (by ring)
      have hdw : HasDerivAt (fun r ↦ Real.exp (-2 * σ (r, p.2)) / r ^ 3)
          ((Real.exp (-2 * σ p) * (-2 * partialRho σ p) * p.1 ^ 3 -
            Real.exp (-2 * σ p) * (3 * p.1 ^ 2)) / (p.1 ^ 3) ^ 2) p.1 :=
        hdexp.div hdpow (pow_ne_zero 3 hp0)
      have hdω : HasDerivAt (fun r ↦ partialRho ω (r, p.2))
          (partialRho (partialRho ω) p) p.1 := by
        rw [partialRho_def]
        exact ((contDiffOn_partialRho hω).differentiableAt_fst
          isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt
      refine (hdw.fun_mul hdω).congr_deriv ?_
      dsimp [u₁']; field_simp [hp0]; ring)
    (fun p hp ↦ by
      rw [partialRho_def]
      exact (hχ.differentiableAt_fst isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt)
    hχ_bdry.1
  have hibp_z := double_ibp_z (u := u₂) (u' := u₂') (v := χ) (v' := partialZ χ)
    hρ.le hz.le hu₂'_cont hχz_cont
    (fun p hp ↦ by
      have hp0 : p.1 ≠ 0 := (hK_sub hp).ne'
      have hdσ : HasDerivAt (fun z ↦ σ (p.1, z)) (partialZ σ p) p.2 := by
        rw [partialZ_def]
        exact (hσ_cd1.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl
          (hK_sub hp)).hasDerivAt
      have hdexp : HasDerivAt (fun z ↦ Real.exp (-2 * σ (p.1, z)))
          (Real.exp (-2 * σ p) * (-2 * partialZ σ p)) p.2 :=
        ((hdσ.const_mul (-2)).exp).congr_deriv (by ring)
      have hdw : HasDerivAt (fun z ↦ Real.exp (-2 * σ (p.1, z)) / p.1 ^ 3)
          (Real.exp (-2 * σ p) * (-2 * partialZ σ p) / p.1 ^ 3) p.2 :=
        hdexp.div_const (p.1 ^ 3)
      have hdω : HasDerivAt (fun z ↦ partialZ ω (p.1, z)) (partialZ (partialZ ω) p) p.2 := by
        rw [partialZ_def]
        exact ((contDiffOn_partialZ hω).differentiableAt_snd
          isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt
      refine (hdw.fun_mul hdω).congr_deriv ?_
      dsimp [u₂']; field_simp [hp0]; ring)
    (fun p hp ↦ by
      rw [partialZ_def]
      exact (hχ.differentiableAt_snd isOpen_meridionalHalfPlane le_rfl (hK_sub hp)).hasDerivAt)
    hχ_bdry.2
  have hrew0 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, F' 0 (ρ, z)) =
      (1 / (16 * Real.pi)) * ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
        u₁ (ρ, z) * partialRho χ (ρ, z) + u₂ (ρ, z) * partialZ χ (ρ, z) := by
    rw [double_intervalIntegral_congr hρ.le hz.le (f := F' 0)
      (g := fun p ↦ (1 / (16 * Real.pi)) * (u₁ p * partialRho χ p + u₂ p * partialZ χ p))
      fun p hp ↦ by
        have hp0 : p.1 ≠ 0 := (hK_sub hp).ne'
        dsimp [F', u₁, u₂, w]; simp only [zero_mul, add_zero]; field_simp [hp0] ]
    have hinner : ∀ ρ : ℝ,
        (∫ z in z₁..z₂, (1 / (16 * Real.pi)) *
          (u₁ (ρ, z) * partialRho χ (ρ, z) + u₂ (ρ, z) * partialZ χ (ρ, z))) =
        (1 / (16 * Real.pi)) *
          ∫ z in z₁..z₂, u₁ (ρ, z) * partialRho χ (ρ, z) + u₂ (ρ, z) * partialZ χ (ρ, z) :=
      fun ρ ↦ intervalIntegral.integral_const_mul _ _
    simp_rw [hinner]
    exact intervalIntegral.integral_const_mul _ _
  rw [hrew0, double_intervalIntegral_add hρ.le hz.le hT₁_cont hT₂_cont, hibp_rho, hibp_z]
  have hsum : (-(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u₁' (ρ, z) * χ (ρ, z)) +
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u₂' (ρ, z) * χ (ρ, z))) =
      -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, (u₁' (ρ, z) + u₂' (ρ, z)) * χ (ρ, z)) := by
    have h1 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, (u₁' (ρ, z) + u₂' (ρ, z)) * χ (ρ, z)) =
        (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u₁' (ρ, z) * χ (ρ, z)) +
          (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, u₂' (ρ, z) * χ (ρ, z)) := by
      rw [double_intervalIntegral_congr hρ.le hz.le
        (g := fun p ↦ u₁' p * χ p + u₂' p * χ p) fun _ _ ↦ add_mul _ _ _]
      exact double_intervalIntegral_add hρ.le hz.le (hu₁'_cont.mul hχ_cont) (hu₂'_cont.mul hχ_cont)
    linarith
  rw [hsum, double_intervalIntegral_congr hρ.le hz.le (f := fun p ↦ (u₁' p + u₂' p) * χ p)
    (g := fun p ↦ p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) * (axisymmetricLaplacian ω p -
      4 * partialRho ω p / p.1 - 2 * (partialRho ω p * partialRho σ p +
        partialZ ω p * partialZ σ p)) * χ p) fun p hp ↦ by
    have hp0 : p.1 ≠ 0 := (hK_sub hp).ne'
    dsimp [u₁', u₂']; rw [axisymmetricLaplacian_def]; field_simp [hp0]; ring]
  ring

private lemma eq_zero_of_double_integral_bump {ρ₁ ρ₂ z₁ z₂ : ℝ} (hρ : ρ₁ < ρ₂) (hz : z₁ < z₂)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂))
    (hzero : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ → VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ →
      ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, g (ρ, z) * ψ (ρ, z) = 0)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioo ρ₁ ρ₂ ×ˢ Ioo z₁ z₂) : g p₀ = 0 := by
  by_contra hne
  wlog hg_pos : 0 < g p₀ generalizing g
  · exact this hg.neg (fun ψ hψ hbd ↦ by
      have h1 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, (-g) (ρ, z) * ψ (ρ, z)) =
          -(∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, g (ρ, z) * ψ (ρ, z)) := by
        simp_rw [Pi.neg_apply, neg_mul, intervalIntegral.integral_neg]
      rw [h1, hzero ψ hψ hbd, neg_zero]) (neg_ne_zero.mpr hne)
      (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hg_pos) hne))
  have hgc : ContinuousAt g p₀ :=
    hg.continuousAt (mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp₀)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hgc (g p₀ / 2) (half_pos hg_pos)
  let r : ℝ := min (min (r₁ / 2) (min (p₀.1 - ρ₁) (ρ₂ - p₀.1))) (min (p₀.2 - z₁) (z₂ - p₀.2))
  have hr : 0 < r := lt_min
    (lt_min (half_pos hr₁_pos) (lt_min (sub_pos.mpr hp₀.1.1) (sub_pos.mpr hp₀.1.2)))
    (lt_min (sub_pos.mpr hp₀.2.1) (sub_pos.mpr hp₀.2.2))
  let Bρ : ContDiffBump p₀.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let Bz : ContDiffBump p₀.2 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ : ℝ × ℝ → ℝ := fun p ↦ Bρ p.1 * Bz p.2
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (Bρ.contDiff.comp contDiff_fst).mul (Bz.contDiff.comp contDiff_snd)
  have hψ_bdry : VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ := by
    refine ⟨fun _ _ ↦ ⟨?_, ?_⟩, fun _ _ ↦ ⟨?_, ?_⟩⟩
    · have h1 : Bρ ρ₁ = 0 := Bρ.zero_of_le_dist (by
        have hle : r ≤ p₀.1 - ρ₁ := (min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hp₀.1.1)]; exact hle)
      dsimp [ψ]; rw [h1, zero_mul]
    · have h1 : Bρ ρ₂ = 0 := Bρ.zero_of_le_dist (by
        have hle : r ≤ ρ₂ - p₀.1 := (min_le_left _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₀.1.2)]; exact hle)
      dsimp [ψ]; rw [h1, zero_mul]
    · have h1 : Bz z₁ = 0 := Bz.zero_of_le_dist (by
        have hle : r ≤ p₀.2 - z₁ := (min_le_right _ _).trans (min_le_left _ _)
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hp₀.2.1)]; exact hle)
      dsimp [ψ]; rw [h1, mul_zero]
    · have h1 : Bz z₂ = 0 := Bz.zero_of_le_dist (by
        have hle : r ≤ z₂ - p₀.2 := (min_le_right _ _).trans (min_le_right _ _)
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp₀.2.2)]; exact hle)
      dsimp [ψ]; rw [h1, mul_zero]
  let h : ℝ × ℝ → ℝ := fun p ↦ g p * ψ p
  have hh_cont : ContinuousOn h (Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂) := hg.mul hψ_cd.continuous.continuousOn
  let R : Set (ℝ × ℝ) := Ioc ρ₁ ρ₂ ×ˢ Ioc z₁ z₂
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hR_int : IntegrableOn h R := by
    have := integrableOn_rect_of_continuousOn hρ.le hz.le hh_cont
    rwa [uIoc_of_le hρ.le, uIoc_of_le hz.le] at this
  have hint_eq : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, h (ρ, z)) = ∫ p in R, h p := by
    have hR_int_prod : IntegrableOn h R (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
    rw [Measure.volume_eq_prod, setIntegral_prod h hR_int_prod]
    simp_rw [← intervalIntegral.integral_of_le hz.le]
    rw [← intervalIntegral.integral_of_le hρ.le]
  let δ : ℝ := r / 4
  have hδ : 0 < δ := by positivity
  let S : Set (ℝ × ℝ) := Ioc (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioc (p₀.2 - δ) (p₀.2 + δ)
  have hS_sub_R : S ⊆ R := by
    have hδ_le : δ ≤ r := by dsimp [δ]; linarith
    have hr_ρ1 : δ ≤ p₀.1 - ρ₁ :=
      hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_ρ2 : δ ≤ ρ₂ - p₀.1 :=
      hδ_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hr_z1 : δ ≤ p₀.2 - z₁ :=
      hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_z2 : δ ≤ z₂ - p₀.2 :=
      hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact Set.prod_mono
      (fun _ hρm ↦ ⟨by linarith [hρm.1], by linarith [hρm.2]⟩)
      (fun _ hzm ↦ ⟨by linarith [hzm.1], by linarith [hzm.2]⟩)
  have hR_nonneg : ∀ p ∈ R, 0 ≤ h p := fun p _ ↦ by
    by_cases hball : p.1 ∈ Metric.ball p₀.1 r ∧ p.2 ∈ Metric.ball p₀.2 r
    · have hdist : dist p p₀ < r₁ := by
        have h1 : dist p.1 p₀.1 < r₁ / 2 := hball.1.trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
        have h2 : dist p.2 p₀.2 < r₁ / 2 := hball.2.trans_le
          ((min_le_left _ _).trans (min_le_left _ _))
        rw [Prod.dist_eq]; exact max_lt h1 h2 |>.trans (half_lt_self hr₁_pos)
      have hgp : g p₀ / 2 < g p := by
        have := (abs_lt.mp (by simpa [Real.dist_eq] using hr₁ hdist)).1; linarith
      have hgp0 : 0 ≤ g p := by linarith [hg_pos, hgp]
      exact mul_nonneg hgp0 (mul_nonneg Bρ.nonneg Bz.nonneg)
    · rw [not_and_or] at hball
      rcases hball with h1 | h2
      · have : Bρ p.1 = 0 := Bρ.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using h1)
        simp [h, ψ, this]
      · have : Bz p.2 = 0 := Bz.zero_of_le_dist (by simpa [Metric.mem_ball, not_lt] using h2)
        simp [h, ψ, this]
  have hS_ge : ∀ p ∈ S, g p₀ / 2 ≤ h p := fun p hp ↦ by
    have hδ_half : δ ≤ r / 2 := by dsimp [δ]; linarith
    have hp1 : p₀.1 - δ < p.1 ∧ p.1 ≤ p₀.1 + δ := hp.1
    have hp2 : p₀.2 - δ < p.2 ∧ p.2 ≤ p₀.2 + δ := hp.2
    have h1 : p.1 ∈ Metric.closedBall p₀.1 (r / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    have h2 : p.2 ∈ Metric.closedBall p₀.2 (r / 2) := by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
    have hψ1 : ψ p = 1 := by
      dsimp [ψ]; rw [Bρ.one_of_mem_closedBall h1, Bz.one_of_mem_closedBall h2, mul_one]
    have hdist : dist p p₀ < r₁ := by
      have hle : r ≤ r₁ / 2 := by dsimp [r]; exact (min_le_left _ _).trans (min_le_left _ _)
      have hr2 : r / 2 < r₁ / 2 := by linarith
      rw [Prod.dist_eq]; exact (max_le h1 h2).trans_lt (hr2.trans (half_lt_self hr₁_pos))
    have hgp : g p₀ / 2 < g p := by
      have := (abs_lt.mp (by simpa [Real.dist_eq] using hr₁ hdist)).1; linarith
    dsimp [h]; rw [hψ1, mul_one]; exact hgp.le
  have hS_int : IntegrableOn h S := hR_int.mono_set hS_sub_R
  have hS_meas : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hS_vol : 0 < (volume S).toReal ∧ volume S < ⊤ := by
    have hvol : volume S = ENNReal.ofReal (4 * δ ^ 2) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
        ← ENNReal.ofReal_mul (by linarith)]
      congr 1; ring
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    exact ⟨by positivity, ENNReal.ofReal_lt_top⟩
  have hS_const_int : IntegrableOn (fun _ : ℝ × ℝ ↦ g p₀ / 2) S :=
    integrableOn_const (hs := hS_vol.2.ne)
  have h_le1 : ∫ p in S, (g p₀ / 2) ≤ ∫ p in S, h p :=
    setIntegral_mono_on hS_const_int hS_int hS_meas hS_ge
  have h_le2 : ∫ p in S, h p ≤ ∫ p in R, h p :=
    setIntegral_mono_set hR_int (ae_restrict_of_forall_mem hR_meas hR_nonneg)
      (Eventually.of_forall hS_sub_R)
  have h_const_eq : ∫ _p in S, (g p₀ / 2) = (volume S).toReal * (g p₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def]
  have h_pos : 0 < ∫ p in R, h p := by
    have h1 : 0 < (volume S).toReal * (g p₀ / 2) := mul_pos hS_vol.1 (half_pos hg_pos)
    linarith [h_const_eq ▸ h_le1, h_le2]
  have h_zero := hzero ψ hψ_cd hψ_bdry
  rw [hint_eq] at h_zero
  linarith

/-- Variational equivalence (Eq. (40), `:520-526`): `(σ, ω)` is stationary for
`komarMassFunctional` with respect to `C²` boundary-vanishing variations on `[ρ₁, ρ₂] × [z₁, z₂]`
if and only if `(σ, ω)` satisfies `IsReducedEinsteinOn` on `(ρ₁, ρ₂) × (z₁, z₂)`. -/
theorem isStationary_komarMassFunctional_iff_isReducedEinsteinOn {ρ₁ ρ₂ z₁ z₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (hz : z₁ < z₂) {σ ω : ℝ × ℝ → ℝ}
    (hσ : ContDiffOn ℝ 2 σ meridionalHalfPlane)
    (hω : ContDiffOn ℝ 2 ω meridionalHalfPlane) :
    ((∀ ψ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ meridionalHalfPlane →
        VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ →
        HasDerivAt (fun t ↦ komarMassFunctional ρ₁ ρ₂ z₁ z₂ (fun p ↦ σ p + t * ψ p) ω) 0 0) ∧
      (∀ χ : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 χ meridionalHalfPlane →
        VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ χ →
        HasDerivAt (fun t ↦ komarMassFunctional ρ₁ ρ₂ z₁ z₂ σ (fun p ↦ ω p + t * χ p)) 0 0)) ↔
      IsReducedEinsteinOn σ ω (Ioo ρ₁ ρ₂ ×ˢ Ioo z₁ z₂) := by
  let K : Set (ℝ × ℝ) := Icc ρ₁ ρ₂ ×ˢ Icc z₁ z₂
  have hK_sub : K ⊆ meridionalHalfPlane := rect_subset_meridional hρ₁
  have hσ_cd1 : ContDiffOn ℝ 1 σ meridionalHalfPlane := hσ.of_le (by norm_num)
  have hω_cd1 : ContDiffOn ℝ 1 ω meridionalHalfPlane := hω.of_le (by norm_num)
  let res₁ : ℝ × ℝ → ℝ := fun p ↦ p.1 * (axisymmetricLaplacian σ p +
    Real.exp (-2 * σ p) * (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4)
  let res₂ : ℝ × ℝ → ℝ := fun p ↦ p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) *
    (axisymmetricLaplacian ω p - 4 * partialRho ω p / p.1 -
      2 * (partialRho ω p * partialRho σ p + partialZ ω p * partialZ σ p))
  have hlap_cont : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 f meridionalHalfPlane →
      ContinuousOn (axisymmetricLaplacian f) K := fun f hf ↦ by
    have hf1 : ContDiffOn ℝ 1 f meridionalHalfPlane := hf.of_le (by norm_num)
    have heq : EqOn (axisymmetricLaplacian f) (fun p ↦ partialRho (partialRho f) p +
        partialRho f p / p.1 + partialZ (partialZ f) p) K := fun p _ ↦
      axisymmetricLaplacian_def f p
    have h1 : ContinuousOn (fun p ↦ partialRho (partialRho f) p) K :=
      (continuousOn_partialRho (contDiffOn_partialRho hf)).mono hK_sub
    have h2 : ContinuousOn (fun p ↦ partialRho f p / p.1) K :=
      ((continuousOn_partialRho hf1).mono hK_sub).div continuousOn_fst
        fun _ hp ↦ (hK_sub hp).ne'
    have h3 : ContinuousOn (fun p ↦ partialZ (partialZ f) p) K :=
      (continuousOn_partialZ (contDiffOn_partialZ hf)).mono hK_sub
    exact ((h1.add h2).add h3).congr heq
  have hexp_cont : ContinuousOn (fun p ↦ Real.exp (-2 * σ p)) K :=
    continuousOn_rexp (continuousOn_const.mul (hσ_cd1.continuousOn.mono hK_sub))
  have hσρ_cont : ContinuousOn (partialRho σ) K := (continuousOn_partialRho hσ_cd1).mono hK_sub
  have hσz_cont : ContinuousOn (partialZ σ) K := (continuousOn_partialZ hσ_cd1).mono hK_sub
  have hωρ_cont : ContinuousOn (partialRho ω) K := (continuousOn_partialRho hω_cd1).mono hK_sub
  have hωz_cont : ContinuousOn (partialZ ω) K := (continuousOn_partialZ hω_cd1).mono hK_sub
  have hres₁_cont : ContinuousOn res₁ K :=
    continuousOn_fst.mul ((hlap_cont σ hσ).add
      ((hexp_cont.mul ((hωρ_cont.pow 2).add (hωz_cont.pow 2))).div
        (continuousOn_fst.pow 4) fun _ hp ↦ pow_ne_zero 4 (hK_sub hp).ne'))
  have hres₂_cont : ContinuousOn res₂ K :=
    (continuousOn_fst.mul (hexp_cont.div (continuousOn_fst.pow 4)
      fun _ hp ↦ pow_ne_zero 4 (hK_sub hp).ne')).mul
      (((hlap_cont ω hω).sub ((continuousOn_const.mul hωρ_cont).div continuousOn_fst
        fun _ hp ↦ (hK_sub hp).ne')).sub
        (continuousOn_const.mul ((hωρ_cont.mul hσρ_cont).add (hωz_cont.mul hσz_cont))))
  have hfac : -(1 / (16 * Real.pi)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  constructor
  · intro ⟨hs₁, hs₂⟩
    rw [isReducedEinsteinOn_def]
    intro p hp
    have hzero₁ : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 2 ψ → VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ ψ →
        ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₁ (ρ, z) * ψ (ρ, z) = 0 := fun ψ hψ hbd ↦ by
      have hd := (hasDerivAt_komarMassFunctional_sigma hρ₁ hρ hz hσ hω
        (hψ.contDiffOn.of_le (by norm_num)) hbd).unique (hs₁ ψ (hψ.contDiffOn) hbd)
      exact mul_left_cancel₀ hfac (by simpa [res₁] using hd)
    have hzero₂ : ∀ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ → VanishesOnRectBoundary ρ₁ ρ₂ z₁ z₂ χ →
        ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₂ (ρ, z) * χ (ρ, z) = 0 := fun χ hχ hbd ↦ by
      have hd := (hasDerivAt_komarMassFunctional_omega hρ₁ hρ hz hσ hω
        (hχ.contDiffOn.of_le (by norm_num)) hbd).unique (hs₂ χ (hχ.contDiffOn) hbd)
      exact mul_left_cancel₀ hfac (by simpa [res₂] using hd)
    have h1 := eq_zero_of_double_integral_bump hρ hz hres₁_cont hzero₁ hp
    have h2 := eq_zero_of_double_integral_bump hρ hz hres₂_cont hzero₂ hp
    have hp0 : p.1 ≠ 0 := (hK_sub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩).ne'
    have hpow : Real.exp (-2 * σ p) / p.1 ^ 4 ≠ 0 :=
      div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 4 hp0)
    refine ⟨?_, ?_⟩
    · rw [isREE1At_def]; dsimp [res₁] at h1
      linarith [mul_eq_zero.mp h1 |>.resolve_left hp0]
    · rw [isREE2At_def]; dsimp [res₂] at h2
      linarith [(mul_eq_zero.mp h2).resolve_left (mul_ne_zero hp0 hpow)]
  · intro hree
    rw [isReducedEinsteinOn_def] at hree
    have hmem_int : ∀ {q : ℝ × ℝ}, q ∈ K → q.1 ≠ ρ₁ ∧ q.1 ≠ ρ₂ → q.2 ≠ z₁ ∧ q.2 ≠ z₂ →
        q ∈ Ioo ρ₁ ρ₂ ×ˢ Ioo z₁ z₂ := fun hq hq1 hq2 ↦
      ⟨⟨lt_of_le_of_ne hq.1.1 hq1.1.symm, lt_of_le_of_ne hq.1.2 hq1.2⟩,
       ⟨lt_of_le_of_ne hq.2.1 hq2.1.symm, lt_of_le_of_ne hq.2.2 hq2.2⟩⟩
    refine ⟨fun ψ hψ hbd ↦ ?_, fun χ hχ hbd ↦ ?_⟩
    · have hd := hasDerivAt_komarMassFunctional_sigma hρ₁ hρ hz hσ hω (hψ.of_le (by norm_num)) hbd
      have h0 : ∀ q ∈ K, res₁ q * ψ q = 0 := fun q hq ↦ by
        by_cases hq1 : q.1 = ρ₁ ∨ q.1 = ρ₂
        · rcases hq1 with rfl | rfl <;> simp [((hbd.1 q.2 hq.2).1), ((hbd.1 q.2 hq.2).2)]
        · by_cases hq2 : q.2 = z₁ ∨ q.2 = z₂
          · rcases hq2 with rfl | rfl <;> simp [((hbd.2 q.1 hq.1).1), ((hbd.2 q.1 hq.1).2)]
          · push Not at hq1 hq2
            have hr1 := (hree q (hmem_int hq hq1 hq2)).1
            rw [isREE1At_def] at hr1; dsimp [res₁]
            rw [hr1, neg_add_cancel, mul_zero, zero_mul]
      have hint0 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₁ (ρ, z) * ψ (ρ, z)) = 0 := by
        rw [double_intervalIntegral_congr hρ.le hz.le (g := fun _ ↦ (0 : ℝ)) h0]; simp
      have h_eq : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
          ρ * (axisymmetricLaplacian σ (ρ, z) + Real.exp (-2 * σ (ρ, z)) *
            (partialRho ω (ρ, z) ^ 2 + partialZ ω (ρ, z) ^ 2) / ρ ^ 4) * ψ (ρ, z)) =
          ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₁ (ρ, z) * ψ (ρ, z) :=
        double_intervalIntegral_congr hρ.le hz.le
          (f := fun p ↦ p.1 * (axisymmetricLaplacian σ p + Real.exp (-2 * σ p) *
            (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4) * ψ p)
          (g := fun p ↦ res₁ p * ψ p) fun _ _ ↦ rfl
      rw [h_eq, hint0, mul_zero] at hd
      exact hd
    · have hd := hasDerivAt_komarMassFunctional_omega hρ₁ hρ hz hσ hω (hχ.of_le (by norm_num)) hbd
      have h0 : ∀ q ∈ K, res₂ q * χ q = 0 := fun q hq ↦ by
        by_cases hq1 : q.1 = ρ₁ ∨ q.1 = ρ₂
        · rcases hq1 with rfl | rfl <;> simp [((hbd.1 q.2 hq.2).1), ((hbd.1 q.2 hq.2).2)]
        · by_cases hq2 : q.2 = z₁ ∨ q.2 = z₂
          · rcases hq2 with rfl | rfl <;> simp [((hbd.2 q.1 hq.1).1), ((hbd.2 q.1 hq.1).2)]
          · push Not at hq1 hq2
            have hr2 := (hree q (hmem_int hq hq1 hq2)).2
            rw [isREE2At_def] at hr2; dsimp [res₂]; rw [hr2]; ring
      have hint0 : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₂ (ρ, z) * χ (ρ, z)) = 0 := by
        rw [double_intervalIntegral_congr hρ.le hz.le (g := fun _ ↦ (0 : ℝ)) h0]; simp
      have h_eq : (∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂,
          ρ * (Real.exp (-2 * σ (ρ, z)) / ρ ^ 4) * (axisymmetricLaplacian ω (ρ, z) -
            4 * partialRho ω (ρ, z) / ρ - 2 * (partialRho ω (ρ, z) * partialRho σ (ρ, z) +
              partialZ ω (ρ, z) * partialZ σ (ρ, z))) * χ (ρ, z)) =
          ∫ ρ in ρ₁..ρ₂, ∫ z in z₁..z₂, res₂ (ρ, z) * χ (ρ, z) :=
        double_intervalIntegral_congr hρ.le hz.le
          (f := fun p ↦ p.1 * (Real.exp (-2 * σ p) / p.1 ^ 4) * (axisymmetricLaplacian ω p -
            4 * partialRho ω p / p.1 - 2 * (partialRho ω p * partialRho σ p +
              partialZ ω p * partialZ σ p)) * χ p)
          (g := fun p ↦ res₂ p * χ p) fun _ _ ↦ rfl
      rw [h_eq, hint0, mul_zero] at hd
      exact hd

/-- Exact 1D `TauCeti.eulerLagrange1D` reduction for the `σ`-variation of `komarMassLagrangian1D`.
-/
theorem eulerLagrange1D_komarMass_sigma {σ ω : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ContDiffAt ℝ 2 σ ρ) :
    TauCeti.eulerLagrange1D
        (fun (vσ, σval, r) ↦ komarMassLagrangian1D vσ (deriv ω r) σval (ω r) r) σ ρ =
      (1 / (16 * Real.pi)) * ρ *
        (deriv (deriv σ) ρ + deriv σ ρ / ρ + Real.exp (-2 * σ ρ) * deriv ω ρ ^ 2 / ρ ^ 4) := by
  let Lσ : ℝ × ℝ × ℝ → ℝ :=
    fun (vσ, σval, r) ↦ komarMassLagrangian1D vσ (deriv ω r) σval (ω r) r
  have hm_fun : TauCeti.lagrangianMomentum Lσ σ = fun r ↦ (1 / (16 * Real.pi)) * r * deriv σ r := by
    ext r
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w ↦ Lσ (w, σ r, r)) ((1 / (16 * Real.pi)) * r * deriv σ r)
        (deriv σ r) := by
      have hrew : (fun w ↦ Lσ (w, σ r, r)) = fun w ↦
          (1 / (32 * Real.pi)) * ((w ^ 2 + 0 ^ 2) +
            Real.exp (-2 * σ r) * (deriv ω r ^ 2 + 0 ^ 2) / r ^ 4) * r := by
        ext w; simp [Lσ, komarMassLagrangian1D_def, komarMassLagrangian_def]
      rw [hrew]
      have hw : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 0 ^ 2) (2 * deriv σ r) (deriv σ r) := by
        simpa using (hasDerivAt_pow 2 (deriv σ r)).add_const (0 : ℝ)
      refine (((hw.add_const _).const_mul (1 / (32 * Real.pi))).mul_const r).congr_deriv ?_
      ring
    exact hd.deriv
  have hd_m : HasDerivAt (TauCeti.lagrangianMomentum Lσ σ)
      ((1 / (16 * Real.pi)) * (ρ * deriv (deriv σ) ρ + deriv σ ρ)) ρ := by
    rw [hm_fun]
    have hd1 : HasDerivAt (fun r : ℝ ↦ (1 / (16 * Real.pi)) * r) (1 / (16 * Real.pi)) ρ := by
      simpa using (hasDerivAt_id ρ).const_mul (1 / (16 * Real.pi))
    have hd2 := ((hσ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
    refine (hd1.fun_mul hd2).congr_deriv ?_; ring
  have hd_p : HasDerivAt (fun q ↦ Lσ (deriv σ ρ, q, ρ))
      (-(1 / (16 * Real.pi)) * Real.exp (-2 * σ ρ) * deriv ω ρ ^ 2 / ρ ^ 3) (σ ρ) := by
    have hrew : (fun q ↦ Lσ (deriv σ ρ, q, ρ)) = fun q ↦
        (1 / (32 * Real.pi)) * ((deriv σ ρ ^ 2 + 0 ^ 2) +
          Real.exp (-2 * q) * (deriv ω ρ ^ 2 + 0 ^ 2) / ρ ^ 4) * ρ := by
      ext q; simp [Lσ, komarMassLagrangian1D_def, komarMassLagrangian_def]
    rw [hrew]
    have hexp : HasDerivAt (fun q ↦ Real.exp (-2 * q)) (-2 * Real.exp (-2 * σ ρ)) (σ ρ) := by
      simpa [mul_comm] using ((hasDerivAt_id (σ ρ)).const_mul (-2)).exp
    refine ((((hexp.mul_const (deriv ω ρ ^ 2 + 0 ^ 2)).div_const (ρ ^ 4)).const_add
      (deriv σ ρ ^ 2 + 0 ^ 2)).const_mul (1 / (32 * Real.pi)) |>.mul_const ρ).congr_deriv ?_
    field_simp [hρ.ne']; ring
  rw [TauCeti.eulerLagrange1D_def, hd_m.deriv, TauCeti.lagrangianPosDeriv_def, hd_p.deriv]
  field_simp [hρ.ne']; ring

/-- Exact 1D `TauCeti.eulerLagrange1D` reduction for the `ω`-variation of `komarMassLagrangian1D`.
-/
theorem eulerLagrange1D_komarMass_omega {σ ω : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hσ : ContDiffAt ℝ 1 σ ρ) (hω : ContDiffAt ℝ 2 ω ρ) :
    TauCeti.eulerLagrange1D
        (fun (vω, ωval, r) ↦ komarMassLagrangian1D (deriv σ r) vω (σ r) ωval r) ω ρ =
      (1 / (16 * Real.pi)) * ρ * (Real.exp (-2 * σ ρ) / ρ ^ 4) *
        (deriv (deriv ω) ρ + deriv ω ρ / ρ - 4 * deriv ω ρ / ρ - 2 * deriv ω ρ * deriv σ ρ) := by
  let Lω : ℝ × ℝ × ℝ → ℝ :=
    fun (vω, ωval, r) ↦ komarMassLagrangian1D (deriv σ r) vω (σ r) ωval r
  have hm_fun : TauCeti.lagrangianMomentum Lω ω =
      fun r ↦ (1 / (16 * Real.pi)) * (Real.exp (-2 * σ r) / r ^ 3) * deriv ω r := by
    ext r
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w ↦ Lω (w, ω r, r))
        ((1 / (16 * Real.pi)) * (Real.exp (-2 * σ r) / r ^ 3) * deriv ω r) (deriv ω r) := by
      have hrew : (fun w ↦ Lω (w, ω r, r)) = fun w ↦
          (1 / (32 * Real.pi)) * ((deriv σ r ^ 2 + 0 ^ 2) +
            Real.exp (-2 * σ r) * (w ^ 2 + 0 ^ 2) / r ^ 4) * r := by
        ext w; simp [Lω, komarMassLagrangian1D_def, komarMassLagrangian_def]
      rw [hrew]
      have hw : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 0 ^ 2) (2 * deriv ω r) (deriv ω r) := by
        simpa using (hasDerivAt_pow 2 (deriv ω r)).add_const (0 : ℝ)
      refine (((((hw.const_mul (Real.exp (-2 * σ r))).div_const (r ^ 4)).const_add
        (deriv σ r ^ 2 + 0 ^ 2)).const_mul (1 / (32 * Real.pi))).mul_const r).congr_deriv ?_
      by_cases hr0 : r = 0
      · subst hr0; simp
      · field_simp [hr0]; ring
    exact hd.deriv
  have hd_m : HasDerivAt (TauCeti.lagrangianMomentum Lω ω)
      ((1 / (16 * Real.pi)) * ρ * (Real.exp (-2 * σ ρ) / ρ ^ 4) *
        (deriv (deriv ω) ρ + deriv ω ρ / ρ - 4 * deriv ω ρ / ρ -
          2 * deriv ω ρ * deriv σ ρ)) ρ := by
    rw [hm_fun]
    have hdσ := (hσ.differentiableAt one_ne_zero).hasDerivAt
    have hdexp : HasDerivAt (fun r ↦ Real.exp (-2 * σ r))
        (Real.exp (-2 * σ ρ) * (-2 * deriv σ ρ)) ρ := by
      simpa [mul_comm] using (hdσ.const_mul (-2)).exp
    have hdpow : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * ρ ^ 2) ρ := by
      simpa using hasDerivAt_pow 3 ρ
    have hdw : HasDerivAt (fun r ↦ (1 / (16 * Real.pi)) * (Real.exp (-2 * σ r) / r ^ 3))
        ((1 / (16 * Real.pi)) * ((Real.exp (-2 * σ ρ) * (-2 * deriv σ ρ) * ρ ^ 3 -
          Real.exp (-2 * σ ρ) * (3 * ρ ^ 2)) / (ρ ^ 3) ^ 2)) ρ :=
      (hdexp.div hdpow (pow_ne_zero 3 hρ.ne')).const_mul (1 / (16 * Real.pi))
    have hdω := ((hω.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
    refine (hdw.fun_mul hdω).congr_deriv ?_; field_simp [hρ.ne']; ring
  have hd_p : HasDerivAt (fun q ↦ Lω (deriv ω ρ, q, ρ)) 0 (ω ρ) :=
    hasDerivAt_const (ω ρ) _
  rw [TauCeti.eulerLagrange1D_def, hd_m.deriv, TauCeti.lagrangianPosDeriv_def, hd_p.deriv, sub_zero]

/-- Stationary 1D action bridge (`TauCeti.isActionStationary_iff_eulerLagrange1D`): for `z`-
independent `C³` fields `(σ, ω)` on `(0, ∞)`, joint 1D stationarity on `[ρ₁, ρ₂]` holds if and
only if `(σ ∘ fst, ω ∘ fst)` satisfies `IsReducedEinsteinOn` on `(ρ₁, ρ₂) × ℝ`. -/
theorem isActionStationary_komarMass_iff_isReducedEinsteinOn {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {σ ω : ℝ → ℝ}
    (hσ : ContDiffOn ℝ 3 σ (Ioi 0)) (hω : ContDiffOn ℝ 3 ω (Ioi 0)) :
    (TauCeti.IsActionStationary 2
        (fun r (qv : ℝ × ℝ) ↦ komarMassLagrangian1D qv.2 (deriv ω r) qv.1 (ω r) r) σ ρ₁ ρ₂ ∧
      TauCeti.IsActionStationary 2
        (fun r (qv : ℝ × ℝ) ↦ komarMassLagrangian1D (deriv σ r) qv.2 (σ r) qv.1 r) ω ρ₁ ρ₂) ↔
      IsReducedEinsteinOn (fun p ↦ σ p.1) (fun p ↦ ω p.1) (Ioo ρ₁ ρ₂ ×ˢ univ) := by
  have hmem : ∀ r ∈ uIcc ρ₁ ρ₂, (0 : ℝ) < r := fun r hr ↦ by
    rw [uIcc_of_le hρ.le] at hr; exact lt_of_lt_of_le hρ₁ hr.1
  have hσ_cd : ∀ r ∈ uIcc ρ₁ ρ₂, ContDiffAt ℝ 3 σ r := fun r hr ↦
    hσ.contDiffAt (isOpen_Ioi.mem_nhds (hmem r hr))
  have hω_cd : ∀ r ∈ uIcc ρ₁ ρ₂, ContDiffAt ℝ 3 ω r := fun r hr ↦
    hω.contDiffAt (isOpen_Ioi.mem_nhds (hmem r hr))
  have hLσ : ∀ r ∈ uIcc ρ₁ ρ₂, ContDiffAt ℝ 2
      (fun z : ℝ × ℝ × ℝ ↦ komarMassLagrangian1D z.2.2 (deriv ω z.1) z.2.1 (ω z.1) z.1)
      (r, σ r, deriv σ r) := fun r hr ↦ by
    have hr0 : r ≠ 0 := (hmem r hr).ne'
    have hdω : ContDiffAt ℝ 2 (fun t ↦ deriv ω t) r := (hω_cd r hr).derivWithin (m := 2) le_rfl
    have hz1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.1) (r, σ r, deriv σ r) := contDiffAt_fst
    have hz21 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (r, σ r, deriv σ r) :=
      contDiffAt_snd.fst
    have hz22 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (r, σ r, deriv σ r) :=
      contDiffAt_snd.snd
    have hdω_comp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ deriv ω z.1) (r, σ r, deriv σ r) :=
      ContDiffAt.comp (f := Prod.fst) (g := fun t ↦ deriv ω t) (r, σ r, deriv σ r) hdω hz1
    have h_num : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ × ℝ ↦ Real.exp (-2 * z.2.1) * (deriv ω z.1 ^ 2 + 0 ^ 2))
        (r, σ r, deriv σ r) :=
      ((contDiffAt_const.mul hz21).exp).mul ((hdω_comp.pow 2).add contDiffAt_const)
    have h_quot : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ × ℝ ↦ Real.exp (-2 * z.2.1) * (deriv ω z.1 ^ 2 + 0 ^ 2) / z.1 ^ 4)
        (r, σ r, deriv σ r) :=
      h_num.div (hz1.pow 4) (pow_ne_zero 4 hr0)
    have hc : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ (1 / (32 * Real.pi)) * ((z.2.2 ^ 2 + 0 ^ 2) +
        Real.exp (-2 * z.2.1) * (deriv ω z.1 ^ 2 + 0 ^ 2) / z.1 ^ 4) * z.1)
        (r, σ r, deriv σ r) :=
      (contDiffAt_const.mul (((hz22.pow 2).add contDiffAt_const).add h_quot)).mul hz1
    have hrew : (fun z : ℝ × ℝ × ℝ ↦ komarMassLagrangian1D z.2.2 (deriv ω z.1) z.2.1 (ω z.1) z.1) =
        fun z ↦ (1 / (32 * Real.pi)) * ((z.2.2 ^ 2 + 0 ^ 2) +
          Real.exp (-2 * z.2.1) * (deriv ω z.1 ^ 2 + 0 ^ 2) / z.1 ^ 4) * z.1 := by
      ext z; rw [komarMassLagrangian1D_def, komarMassLagrangian_def]
    rw [hrew]
    exact hc
  have hLω : ∀ r ∈ uIcc ρ₁ ρ₂, ContDiffAt ℝ 2
      (fun z : ℝ × ℝ × ℝ ↦ komarMassLagrangian1D (deriv σ z.1) z.2.2 (σ z.1) z.2.1 z.1)
      (r, ω r, deriv ω r) := fun r hr ↦ by
    have hr0 : r ≠ 0 := (hmem r hr).ne'
    have hσ1 : ContDiffAt ℝ 2 (fun t ↦ σ t) r := (hσ_cd r hr).of_le (by norm_num)
    have hdσ : ContDiffAt ℝ 2 (fun t ↦ deriv σ t) r := (hσ_cd r hr).derivWithin (m := 2) le_rfl
    have hz1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.1) (r, ω r, deriv ω r) := contDiffAt_fst
    have hz22 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (r, ω r, deriv ω r) :=
      contDiffAt_snd.snd
    have hσ_comp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ σ z.1) (r, ω r, deriv ω r) :=
      ContDiffAt.comp (f := Prod.fst) (g := fun t ↦ σ t) (r, ω r, deriv ω r) hσ1 hz1
    have hdσ_comp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ deriv σ z.1) (r, ω r, deriv ω r) :=
      ContDiffAt.comp (f := Prod.fst) (g := fun t ↦ deriv σ t) (r, ω r, deriv ω r) hdσ hz1
    have h_num : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ × ℝ ↦ Real.exp (-2 * σ z.1) * (z.2.2 ^ 2 + 0 ^ 2))
        (r, ω r, deriv ω r) :=
      ((contDiffAt_const.mul hσ_comp).exp).mul ((hz22.pow 2).add contDiffAt_const)
    have h_quot : ContDiffAt ℝ 2
        (fun z : ℝ × ℝ × ℝ ↦ Real.exp (-2 * σ z.1) * (z.2.2 ^ 2 + 0 ^ 2) / z.1 ^ 4)
        (r, ω r, deriv ω r) :=
      h_num.div (hz1.pow 4) (pow_ne_zero 4 hr0)
    have hc : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ (1 / (32 * Real.pi)) *
        (((deriv σ z.1) ^ 2 + 0 ^ 2) +
          Real.exp (-2 * σ z.1) * (z.2.2 ^ 2 + 0 ^ 2) / z.1 ^ 4) * z.1)
        (r, ω r, deriv ω r) :=
      (contDiffAt_const.mul (((hdσ_comp.pow 2).add contDiffAt_const).add h_quot)).mul hz1
    have hrew : (fun z : ℝ × ℝ × ℝ ↦ komarMassLagrangian1D (deriv σ z.1) z.2.2 (σ z.1) z.2.1 z.1) =
        fun z ↦ (1 / (32 * Real.pi)) * (((deriv σ z.1) ^ 2 + 0 ^ 2) +
          Real.exp (-2 * σ z.1) * (z.2.2 ^ 2 + 0 ^ 2) / z.1 ^ 4) * z.1 := by
      ext z; rw [komarMassLagrangian1D_def, komarMassLagrangian_def]
    rw [hrew]
    exact hc
  rw [TauCeti.isActionStationary_iff_eulerLagrange1D
      (L := fun (vσ, σval, r) ↦ komarMassLagrangian1D vσ (deriv ω r) σval (ω r) r)
      (n := 2) le_rfl (by simp) (fun r hr ↦ (hσ_cd r hr).of_le (by norm_num)) hLσ,
    TauCeti.isActionStationary_iff_eulerLagrange1D
      (L := fun (vω, ωval, r) ↦ komarMassLagrangian1D (deriv σ r) vω (σ r) ωval r)
      (n := 2) le_rfl (by simp) (fun r hr ↦ (hω_cd r hr).of_le (by norm_num)) hLω]
  have hp_fst : ∀ (f : ℝ → ℝ) (p : ℝ × ℝ), partialRho (fun q ↦ f q.1) p = deriv f p.1 :=
    fun _ _ ↦ rfl
  have hp_snd : ∀ (f : ℝ → ℝ) (p : ℝ × ℝ), partialZ (fun q ↦ f q.1) p = 0 := fun f p ↦ by
    rw [partialZ_def]; simp
  have hlap : ∀ (f : ℝ → ℝ) (p : ℝ × ℝ),
      axisymmetricLaplacian (fun q ↦ f q.1) p = deriv (deriv f) p.1 + deriv f p.1 / p.1 :=
    fun f p ↦ by
      rw [axisymmetricLaplacian_def, show partialRho (fun q ↦ f q.1) = fun q ↦ deriv f q.1 from rfl,
        show partialZ (fun q ↦ f q.1) = fun _ ↦ 0 from funext (hp_snd f), partialZ_def]
      simp [partialRho_def]
  rw [isReducedEinsteinOn_def]
  constructor
  · rintro ⟨hsσ, hsω⟩ ⟨r, z⟩ ⟨hr, _⟩
    have hr' : r ∈ uIoo ρ₁ ρ₂ := by rwa [uIoo_of_le hρ.le]
    have hr0 : 0 < r := lt_of_lt_of_le hρ₁ hr.1.le
    have hσ2 : ContDiffAt ℝ 2 σ r := (hσ_cd r (uIoo_subset_uIcc_self hr')).of_le (by norm_num)
    have hω2 : ContDiffAt ℝ 2 ω r := (hω_cd r (uIoo_subset_uIcc_self hr')).of_le (by norm_num)
    have he1 := hsσ r hr'
    have he2 := hsω r hr'
    rw [eulerLagrange1D_komarMass_sigma hr0 hσ2] at he1
    rw [eulerLagrange1D_komarMass_omega hr0 (hσ2.of_le (by norm_num)) hω2] at he2
    have hc1 : (1 / (16 * Real.pi)) * r ≠ 0 := by positivity
    have hc2 : (1 / (16 * Real.pi)) * r * (Real.exp (-2 * σ r) / r ^ 4) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · rw [isREE1At_def, hlap, hp_fst, hp_snd]
      dsimp only
      have h0 : deriv (deriv σ) r + deriv σ r / r +
          Real.exp (-2 * σ r) * deriv ω r ^ 2 / r ^ 4 = 0 :=
        (mul_eq_zero.mp he1).resolve_left hc1
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero]
      linarith
    · rw [isREE2At_def, hlap, hp_fst, hp_fst, hp_snd, hp_snd]
      dsimp only
      have h0 : deriv (deriv ω) r + deriv ω r / r - 4 * deriv ω r / r -
          2 * deriv ω r * deriv σ r = 0 :=
        (mul_eq_zero.mp he2).resolve_left hc2
      linarith
  · intro hree
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [uIoo_of_le hρ.le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hρ₁ hr.1.le
      have hσ2 : ContDiffAt ℝ 2 σ r :=
        (hσ_cd r (uIoo_subset_uIcc_self (uIoo_of_le hρ.le ▸ hr))).of_le (by norm_num)
      have hr1 := (hree (r, 0) ⟨hr, Set.mem_univ _⟩).1
      rw [isREE1At_def, hlap, hp_fst, hp_snd] at hr1
      rw [eulerLagrange1D_komarMass_sigma hr0 hσ2]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hr1
      linarith [mul_eq_zero_of_right ((1 / (16 * Real.pi)) * r) (by linarith :
        deriv (deriv σ) r + deriv σ r / r + Real.exp (-2 * σ r) * deriv ω r ^ 2 / r ^ 4 = 0)]
    · rw [uIoo_of_le hρ.le] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hρ₁ hr.1.le
      have hσ2 : ContDiffAt ℝ 2 σ r :=
        (hσ_cd r (uIoo_subset_uIcc_self (uIoo_of_le hρ.le ▸ hr))).of_le (by norm_num)
      have hω2 : ContDiffAt ℝ 2 ω r :=
        (hω_cd r (uIoo_subset_uIcc_self (uIoo_of_le hρ.le ▸ hr))).of_le (by norm_num)
      have hr2 := (hree (r, 0) ⟨hr, Set.mem_univ _⟩).2
      rw [isREE2At_def, hlap, hp_fst, hp_fst, hp_snd, hp_snd] at hr2
      rw [eulerLagrange1D_komarMass_omega hr0 (hσ2.of_le (by norm_num)) hω2]
      have h0 : deriv (deriv ω) r + deriv ω r / r - 4 * deriv ω r / r -
          2 * deriv ω r * deriv σ r = 0 := by linarith
      rw [h0, mul_zero]

end VariationalPrinciple

end Papers.arxiv_2602_22501

end
