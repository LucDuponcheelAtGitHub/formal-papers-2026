module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiyang Li, Fanheng Xu, "Interior gradient
   estimates for mean curvature equations on Riemannian manifolds", arXiv:2610.24745,
   https://arxiv.org/abs/2610.24745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_24745.Defs

import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null

/-!
# Weak-to-Classical Regularity, Log-Modulus Rigidity, and Auxiliary Profile Calculus

Weak-to-classical regularity on the nonvanishing-gradient locus, zero-section obstruction for
constant solutions, prescribed log-modulus structural rigidity on the slit tangent bundle,
elementary logarithmic inequalities, and scalar oscillation-shift profile calculus for
`arXiv:2610.24745v2` (*Interior gradient estimates for mean curvature equations on Riemannian
manifolds*, by Weiyang Li and Fanheng Xu), formalized under standard Lean axioms on canonical
`Mathlib`, `TauCeti`, and `PaperLib` Riemannian carriers.

## Main declarations

All declarations live in `Papers.«arxiv-2610.24745»`:
- `divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol`,
  `principalOp_eq_of_isWeakMeanCurvatureSol`,
  `divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn`,
  `principalOp_eq_of_isWeakMeanCurvatureSol_contMDiffOn`:
  pointwise divergence and nondivergence mean curvature identities on
  `Ω_* = nonvanishingGradSet I u Ω` derived from weak solutions.
- `apply_zeroSection_eq_zero_of_const_classical`,
  `apply_zeroSection_eq_zero_of_const_weak`,
  `apply_zeroSection_eq_zero_of_const_weak_univ`:
  vanishing of `f(x, 0_x)` for constant classical and weak solutions.
- `horizontalGradient_eq_zero_of_abs_eq_log_rpow`,
  `verticalGradient_eq_of_abs_eq_log_rpow`,
  `exists_sign_on_isPreconnected_of_abs_eq_log_rpow`,
  `verticalGradient_comp_mgradient_of_eq_sign_log_rpow`:
  horizontal vanishing, vertical gradient identity, and preconnected-component sign constancy under
  the prescribed log-modulus law `|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)`.
- `div_one_add_le_log_one_add`, `log_one_add_le_self`, `one_add_half_log_mul_div_ge_half_log`,
  `abs_log_one_add_sub_two_le_two_sqrt`, `rpow_log_one_add_one_sub_le`,
  `exp_mul_sub_one_le_mul_exp_mul`, `sub_two_div_two_one_add_ge_neg_one`,
  `abs_sub_two_le_two_sqrt_one_add_pow_three`, `two_add_div_two_one_add_sq_le_one`,
  `inv_sqrt_two_mul_rpow_le_div_sqrt_mul_log_rpow`:
  elementary logarithmic, rational, and exponential estimates used in the maximum-principle
  absorption arguments.
- `oscShiftProfile`, `oscShiftProfile_def`, `oscShiftProfile_apply`, `oscShiftProfile_pos`,
  `contDiffAt_oscShiftProfile`, `two_mul_rpow_le_oscShiftProfile`, `oscShiftProfile_le_rpow`,
  `oscShiftProfile_div_le_two_rpow`, `deriv_oscShiftProfile_div_self`,
  `deriv_deriv_oscShiftProfile_div_self_sub_sq`, `neg_sign_mul_deriv_oscShiftProfile_div_self`,
  `inv_two_mul_le_abs_deriv_oscShiftProfile_div_self`:
  oscillation-shift auxiliary profile `𝒯(s) = (A + δ (s - B))^{-1/b}`, two-sided bounds, and
  logarithmic derivative identities.

## Source correspondence

- `mean_curvature_equation.tex` (`arXiv:2610.24745v2`):
  - Theorem 1.4 (`\label{thm-main}`, L464–466):
    `divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol`,
    `principalOp_eq_of_isWeakMeanCurvatureSol`.
  - Remark 1.10(3) (`\label{rem5}` item (3), L1101–1105):
    `apply_zeroSection_eq_zero_of_const_classical`, `apply_zeroSection_eq_zero_of_const_weak`,
    `apply_zeroSection_eq_zero_of_const_weak_univ`.
  - Theorem 1.4(iii) (`\eqref{A3}`) and Section 3.3 (L2569–2605):
    `horizontalGradient_eq_zero_of_abs_eq_log_rpow`, `verticalGradient_eq_of_abs_eq_log_rpow`,
    `exists_sign_on_isPreconnected_of_abs_eq_log_rpow`,
    `verticalGradient_comp_mgradient_of_eq_sign_log_rpow`.
  - Section 3 (`\eqref{eq:log-elementary}`, L2263–2276, L2544–2564, L2616–2645, L2728–2731,
    L2836–2865, L3032): elementary logarithmic inequalities and `oscShiftProfile` calculus.
-/

public noncomputable section

namespace Papers.arxiv_2610_24745

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

/-! ### 1. Weak-to-classical regularity on `{‖∇u‖ > 0}` and zero-section vanishing
(Theorem 1.4 setup & Remark 1.10(3)) -/

section WeakRegularityAndZeroSection

private theorem isOpenPosMeasure_riemannianVolume
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    (TauCeti.riemannianVolume I M).IsOpenPosMeasure := by
  let _ : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE
  let _ : BorelSpace E := TauCeti.extChartAtBorelSpaceE
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  refine ⟨fun U hU hne ↦ ?_⟩
  rcases hne with ⟨x₀, hx₀⟩
  let e := extChartAt I x₀
  let V : Set M := U ∩ e.source
  have hV_open : IsOpen V := hU.inter (isOpen_extChartAt_source x₀)
  have heV_open : IsOpen (e '' V) := by
    rw [e.image_eq_target_inter_inv_preimage inter_subset_right]
    exact (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target x₀) hV_open
  have hμE_ne : μE (e '' V) ≠ 0 :=
    heV_open.measure_ne_zero μE ⟨e x₀, x₀, ⟨hx₀, mem_extChartAt_source x₀⟩, rfl⟩
  have hV_ne : TauCeti.riemannianVolume I M V ≠ 0 :=
    mt (TauCeti.riemannianVolume_eq_zero_iff_image_of_subset inter_subset_right μE).mp hμE_ne
  exact fun hU0 ↦ hV_ne (measure_mono_null inter_subset_left hU0)

private theorem continuous_mul_of_tsupport_subset
    {M : Type*} [TopologicalSpace M] {Ω : Set M} (hΩ : IsOpen Ω)
    {g φ : M → ℝ} (hg : ContinuousOn g Ω) (hφ : Continuous φ) (hsupp : tsupport φ ⊆ Ω) :
    Continuous (fun x ↦ g x * φ x) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact (hg.mul hφ.continuousOn).continuousAt (hΩ.mem_nhds hx)
  · have hx_not : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
    have hev : (fun y ↦ g y * φ y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx_not] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact continuousAt_const.congr hev.symm

section ManifoldSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem eq_zero_on_of_integral_mul_contMDiff_eq_zero
    [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {g : M → ℝ} (hg : ContinuousOn g Ω)
    (hint : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ x, g x * φ x ∂TauCeti.riemannianVolume I M = 0) :
    ∀ x ∈ Ω, g x = 0 := by
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume (I := I)
  have hnonpos : ∀ {h : M → ℝ}, ContinuousOn h Ω →
      (∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x, h x * φ x ∂TauCeti.riemannianVolume I M = 0) →
      ∀ x₀ ∈ Ω, ¬ 0 < h x₀ := by
    intro h hh h_zero x₀ hx₀ hpos
    let W : Set M := Ω ∩ h ⁻¹' Ioi (h x₀ / 2)
    have hW_open : IsOpen W := hh.isOpen_inter_preimage hΩ isOpen_Ioi
    obtain ⟨φ, hφ_smooth, hφ_one, hφ_cpt, hφ_supp, hφ_Icc⟩ :=
      (isCompact_singleton (x := x₀)).exists_contMDiff_one_nhds_tsupport_subset I hW_open
        (singleton_subset_iff.mpr ⟨hx₀, half_lt_self hpos⟩)
    have hφ1 : ContMDiff I 𝓘(ℝ) 1 φ := hφ_smooth.of_le (by simp)
    have hφ_Ω : tsupport φ ⊆ Ω := hφ_supp.trans inter_subset_left
    have hprod_cont : Continuous (fun y ↦ h y * φ y) :=
      continuous_mul_of_tsupport_subset hΩ hh hφ1.continuous hφ_Ω
    have hprod_int : Integrable (fun y ↦ h y * φ y) (TauCeti.riemannianVolume I M) :=
      hprod_cont.integrable_of_hasCompactSupport hφ_cpt.mul_left
    have hprod_nn : 0 ≤ᶠ[ae (TauCeti.riemannianVolume I M)] fun y ↦ h y * φ y := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      by_cases hy : y ∈ tsupport φ
      · exact mul_nonneg (lt_trans (half_pos hpos) (hφ_supp hy).2).le (hφ_Icc y).1
      · simp [image_eq_zero_of_notMem_tsupport hy]
    have hae_zero : (fun y ↦ h y * φ y) =ᵐ[TauCeti.riemannianVolume I M] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hprod_nn hprod_int).mp (h_zero φ hφ1 hφ_cpt hφ_Ω)
    rw [nhdsSet_singleton] at hφ_one
    have hne_pos : {y : M | h y * φ y ≠ 0}.Nonempty :=
      ⟨x₀, by rw [Set.mem_ofPred_eq, hφ_one.self_of_nhds, mul_one]; exact hpos.ne'⟩
    exact (isOpen_ne_fun hprod_cont continuous_const).measure_ne_zero
      (TauCeti.riemannianVolume I M) hne_pos (ae_iff.mp hae_zero)
  intro x hx
  refine le_antisymm (not_lt.mp (hnonpos hg hint x hx)) ?_
  by_contra hlt
  push Not at hlt
  refine hnonpos hg.neg (fun φ hφ1 hφc hsupp ↦ ?_) x hx (neg_pos.mpr hlt)
  have heq : (fun y ↦ (-g) y * φ y) = fun y ↦ -(g y * φ y) := funext fun y ↦ neg_mul (g y) (φ y)
  rw [heq, integral_neg, hint φ hφ1 hφc hsupp, neg_zero]

private theorem continuousOn_divergence_of_contMDiffOn
    [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {X : (x : M) → TangentSpace I x}
    (hX : ContMDiffOn I I.tangent 1 (T% X) Ω) :
    ContinuousOn (divergence I X) Ω := by
  intro x₀ hx₀
  obtain ⟨σ, hσ, hσ1, -, hσΩ, -⟩ :=
    (isCompact_singleton (x := x₀)).exists_contMDiff_one_nhds_tsupport_subset I hΩ
      (singleton_subset_iff.mpr hx₀)
  rw [nhdsSet_singleton] at hσ1
  set Y : (x : M) → TangentSpace I x := σ • X
  have hY : ContMDiff I I.tangent (0 + 1) (T% Y) := by
    simpa only [zero_add] using
      ((hσ.of_le (by simp)).contMDiffOn (s := Ω)).smul_section_of_tsupport hΩ hσΩ hX
  have hdivY_cont : Continuous (divergence I Y) :=
    (contMDiff_divergence (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) hY).continuous
  obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := mem_nhds_iff.mp (Filter.inter_mem hσ1 (hΩ.mem_nhds hx₀))
  have hev : divergence I Y =ᶠ[𝓝 x₀] divergence I X := by
    filter_upwards [hV_open.mem_nhds hx₀V] with y hy
    have hYX_ev : ∀ᶠ z in 𝓝 y, Y z = X z := by
      filter_upwards [hV_open.mem_nhds hy] with z hz
      change σ z • X z = X z
      rw [(hV_sub hz).1, one_smul]
    have hY_md : MDiffAt (T% Y) y := (hY y).mdifferentiableAt (by simp)
    have hX_md : MDiffAt (T% X) y :=
      (hX.contMDiffAt (hΩ.mem_nhds (hV_sub hy).2)).mdifferentiableAt one_ne_zero
    rw [divergence_def, divergence_def,
      (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hY_md hX_md Filter.univ_mem hYX_ev]
  exact (hdivY_cont.continuousAt.congr hev).continuousWithinAt

/-- Weak-to-classical regularity on the nonvanishing-gradient locus: if `Ω ⊆ M` is open,
`u ∈ C¹(Ω) ∩ C²({x ∈ Ω | ‖∇u(x)‖ > 0})` is a weak solution of the prescribed mean curvature
equation on `Ω`, and `f` is continuous on the slit tangent bundle `TM \ 0_M`, then
`div(∇u / W)(x) = f(x, ∇u(x))` holds pointwise at every `x ∈ nonvanishingGradSet I u Ω`. -/
theorem divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u (nonvanishingGradSet I u Ω))
    {f : TangentBundle I M → ℝ} (hf : ContinuousOn f (slitTangentBundle I M))
    (hweak : IsWeakMeanCurvatureSol I u f Ω) :
    ∀ x ∈ nonvanishingGradSet I u Ω,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)) := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let Ωs : Set M := nonvanishingGradSet I u Ω
  have hΩs : IsOpen Ωs := isOpen_nonvanishingGradSet hΩ hu1
  have hu11 : ContMDiffOn I 𝓘(ℝ) (((1 : ℕ∞) : ℕ∞ω) + 1) u Ωs := by
    simpa only [WithTop.coe_one, one_add_one_eq_two] using hu2
  have hdiv_cont : ContinuousOn (divergence I (meanCurvatureFlux I u)) Ωs :=
    continuousOn_divergence_of_contMDiffOn hΩs (contMDiffOn_meanCurvatureFlux (k := 1) hΩs hu11)
  have hgrad_cont : ContinuousOn (fun y : M ↦ TotalSpace.mk' E y (mgradient I u y)) Ωs := by
    intro y hy
    have hyΩ : y ∈ Ω := nonvanishingGradSet_subset u Ω hy
    have hy_at : ContMDiffAt I 𝓘(ℝ) (0 + 1) u y := by
      simpa only [zero_add] using (hu1 y hyΩ).contMDiffAt (hΩ.mem_nhds hyΩ)
    exact (contMDiffAt_mgradient (I := I) (n := 0) hy_at).continuousAt.continuousWithinAt
  have hgrad_slit : MapsTo (fun y : M ↦ TotalSpace.mk' E y (mgradient I u y)) Ωs
      (slitTangentBundle I M) :=
    fun y hy ↦ mk_mem_slitTangentBundle_iff.mpr
      (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hy).2
  have hf_cont : ContinuousOn (fun y : M ↦ f (TotalSpace.mk' E y (mgradient I u y))) Ωs :=
    hf.comp hgrad_cont hgrad_slit
  have hclass : IsWeakMeanCurvatureSol I u
      (fun v : TangentBundle I M ↦ divergence I (meanCurvatureFlux I u) v.proj) Ωs :=
    isWeakMeanCurvatureSol_of_classical hΩs hu2 fun _ _ ↦ rfl
  have hweak_s : IsWeakMeanCurvatureSol I u f Ωs := hweak.mono (nonvanishingGradSet_subset u Ω)
  have hdiff_zero : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ Ωs →
      ∫ x, (divergence I (meanCurvatureFlux I u) x -
          f (TotalSpace.mk' E x (mgradient I u x))) * φ x ∂TauCeti.riemannianVolume I M = 0 := by
    intro φ hφ hφc hsupp
    have hint1 : Integrable (fun x ↦ divergence I (meanCurvatureFlux I u) x * φ x)
        (TauCeti.riemannianVolume I M) :=
      (continuous_mul_of_tsupport_subset hΩs hdiv_cont hφ.continuous hsupp)
        |>.integrable_of_hasCompactSupport hφc.mul_left
    have hint2 : Integrable (fun x ↦ f (TotalSpace.mk' E x (mgradient I u x)) * φ x)
        (TauCeti.riemannianVolume I M) :=
      (continuous_mul_of_tsupport_subset hΩs hf_cont hφ.continuous hsupp)
        |>.integrable_of_hasCompactSupport hφc.mul_left
    have heq1 := (isWeakMeanCurvatureSol_iff.mp hclass) φ hφ hφc hsupp
    have heq2 := (isWeakMeanCurvatureSol_iff.mp hweak_s) φ hφ hφc hsupp
    have hsub : (fun x ↦ (divergence I (meanCurvatureFlux I u) x -
        f (TotalSpace.mk' E x (mgradient I u x))) * φ x) =
        (fun x ↦ divergence I (meanCurvatureFlux I u) x * φ x -
          f (TotalSpace.mk' E x (mgradient I u x)) * φ x) :=
      funext fun x ↦ sub_mul _ _ _
    rw [hsub, integral_sub hint1 hint2, ← heq1, ← heq2]
    ring
  intro x hx
  exact sub_eq_zero.mp (eq_zero_on_of_integral_mul_contMDiff_eq_zero hΩs
    (hdiv_cont.sub hf_cont) hdiff_zero x hx)

/-- Nondivergence form `ℒ u(x) = W(x) f(x, ∇u(x))` on `nonvanishingGradSet I u Ω` derived from a
weak solution `u ∈ C¹(Ω) ∩ C²(nonvanishingGradSet I u Ω)` when `f` is continuous on `TM \ 0_M`. -/
theorem principalOp_eq_of_isWeakMeanCurvatureSol
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu2 : ContMDiffOn I 𝓘(ℝ) 2 u (nonvanishingGradSet I u Ω))
    {f : TangentBundle I M → ℝ} (hf : ContinuousOn f (slitTangentBundle I M))
    (hweak : IsWeakMeanCurvatureSol I u f Ω) :
    ∀ x ∈ nonvanishingGradSet I u Ω,
      principalOp I u u x =
        areaFactor I u x * f (TotalSpace.mk' E x (mgradient I u x)) := by
  have hΩs : IsOpen (nonvanishingGradSet I u Ω) := isOpen_nonvanishingGradSet hΩ hu1
  have hdiv := divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol hΩ hu1 hu2 hf hweak
  intro x hx
  exact (divergence_meanCurvatureFlux_eq_iff ((hu2 x hx).contMDiffAt (hΩs.mem_nhds hx))).mp
    (hdiv x hx)

/-- Specialization of `divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol` to
`u ∈ C¹(Ω) ∩ C³(nonvanishingGradSet I u Ω)` and `f ∈ C¹(TM \ 0_M)`. -/
theorem divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol_contMDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hweak : IsWeakMeanCurvatureSol I u f Ω) :
    ∀ x ∈ nonvanishingGradSet I u Ω,
      divergence I (meanCurvatureFlux I u) x = f (TotalSpace.mk' E x (mgradient I u x)) :=
  divergence_meanCurvatureFlux_eq_of_isWeakMeanCurvatureSol hΩ hu1
    (hu3.of_le (by norm_num)) hf.continuousOn hweak

/-- Specialization of `principalOp_eq_of_isWeakMeanCurvatureSol` to
`u ∈ C¹(Ω) ∩ C³(nonvanishingGradSet I u Ω)` and `f ∈ C¹(TM \ 0_M)`. -/
theorem principalOp_eq_of_isWeakMeanCurvatureSol_contMDiffOn
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {u : M → ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u Ω)
    (hu3 : ContMDiffOn I 𝓘(ℝ) 3 u (nonvanishingGradSet I u Ω))
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    (hweak : IsWeakMeanCurvatureSol I u f Ω) :
    ∀ x ∈ nonvanishingGradSet I u Ω,
      principalOp I u u x =
        areaFactor I u x * f (TotalSpace.mk' E x (mgradient I u x)) :=
  principalOp_eq_of_isWeakMeanCurvatureSol hΩ hu1
    (hu3.of_le (by norm_num)) hf.continuousOn hweak

/-- If a constant function `u = fun _ ↦ c` satisfies the classical prescribed mean curvature
equation at `x`, then `f(x, 0_x) = 0`. -/
theorem apply_zeroSection_eq_zero_of_const_classical
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} {f : TangentBundle I M → ℝ} {x : M}
    (hsol : divergence I (meanCurvatureFlux I (fun _ : M ↦ c)) x =
      f (TotalSpace.mk' E x (mgradient I (fun _ : M ↦ c) x))) :
    f (TotalSpace.mk' E x 0) = 0 := by
  have hflux : meanCurvatureFlux I (fun _ : M ↦ c) = 0 := funext (meanCurvatureFlux_const c)
  rw [hflux, divergence_zero, mgradient_const] at hsol
  exact hsol.symm

/-- If a constant function `u = fun _ ↦ c` is a weak solution of the prescribed mean curvature
equation on an open subset `Ω ⊆ M` and `f` is continuous on `TM`, then `f(x, 0_x) = 0` for every
`x ∈ Ω`. -/
theorem apply_zeroSection_eq_zero_of_const_weak
    [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {c : ℝ} {f : TangentBundle I M → ℝ} (hf : Continuous f)
    (hweak : IsWeakMeanCurvatureSol I (fun _ : M ↦ c) f Ω) :
    ∀ x ∈ Ω, f (TotalSpace.mk' E x 0) = 0 := by
  have hz_sm : ContMDiff I I.tangent ∞ (Bundle.zeroSection E (TangentSpace I : M → Type _)) :=
    contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)
  have hz_cont : Continuous (fun y : M ↦ TotalSpace.mk' E y (0 : TangentSpace I y)) :=
    hz_sm.continuous
  refine eq_zero_on_of_integral_mul_contMDiff_eq_zero (I := I) hΩ (hf.comp hz_cont).continuousOn
    fun φ hφ hφc hsupp ↦ ?_
  have hw := (isWeakMeanCurvatureSol_iff.mp hweak) φ hφ hφc hsupp
  simp only [meanCurvatureFlux_const, inner_zero_left, integral_zero, neg_zero,
    mgradient_const] at hw
  exact hw.symm

/-- Global specialization of `apply_zeroSection_eq_zero_of_const_weak`: any entire constant weak
solution forces `f(x, 0_x) = 0` at every point `x ∈ M`. -/
theorem apply_zeroSection_eq_zero_of_const_weak_univ
    [I.Boundaryless] [T2Space M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {c : ℝ} {f : TangentBundle I M → ℝ} (hf : Continuous f)
    (hweak : IsWeakMeanCurvatureSol I (fun _ : M ↦ c) f univ) (x : M) :
    f (TotalSpace.mk' E x 0) = 0 :=
  apply_zeroSection_eq_zero_of_const_weak isOpen_univ hf hweak x (mem_univ x)

end ManifoldSetup

end WeakRegularityAndZeroSection

/-! ### 2. Log-modulus structural rigidity (`\eqref{A3}`, Section 3.3 L2569–2605) -/

section LogModulusRigidity

private theorem log_rpow_modulus_pos {m₁ : ℝ} (θ : ℝ) {r : ℝ} (hm₁ : 0 < m₁) (hr : 0 < r) :
    0 < m₁ * Real.log (1 + r ^ 2) ^ θ :=
  mul_pos hm₁ (Real.rpow_pos_of_pos (Real.log_pos (by nlinarith [sq_pos_of_pos hr])) θ)

private theorem hasDerivAt_log_rpow_modulus (m₁ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ m₁ * Real.log (1 + s ^ 2) ^ θ)
      (m₁ * (θ * Real.log (1 + r ^ 2) ^ (θ - 1) * (2 * r / (1 + r ^ 2)))) r := by
  have h1r2 : 0 < 1 + r ^ 2 := by positivity
  have hlog_pos : 0 < Real.log (1 + r ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_pos hr])
  have hd_sq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add 1
  have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * r / (1 + r ^ 2)) r :=
    hd_sq.log h1r2.ne'
  exact ((Real.hasDerivAt_rpow_const (p := θ) (Or.inl hlog_pos.ne')).comp r hd_log).const_mul m₁

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Vanishing of the horizontal gradient under prescribed logarithmic modulus: if
`f ∈ C¹(TM \ 0_M)` satisfies `|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)` on `TU \ 0_M` for an open set
`U ⊆ M` and `m₁ > 0`, then `∇^h f(x, ξ) = 0` for all `x ∈ U` and `ξ ≠ 0`. -/
theorem horizontalGradient_eq_zero_of_abs_eq_log_rpow
    [I.Boundaryless] [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {m₁ θ : ℝ} (hm₁ : 0 < m₁)
    (hA3 : ∀ x ∈ U, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0) :
    horizontalGradient I f x ξ = 0 := by
  let g_mod : ℝ → ℝ := fun r ↦ m₁ * Real.log (1 + r ^ 2) ^ θ
  have hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.2‖ := by
    rintro ⟨y, η⟩ hv
    rw [mk_mem_slitTangentOver_iff] at hv
    exact hA3 y hv.1 η hv.2
  exact horizontalGradient_eq_zero_of_abs_eq_comp_fiberNorm hf hU hmod hx hξ
    (log_rpow_modulus_pos θ hm₁ (norm_pos_iff.mpr hξ))

/-- Vertical gradient formula under prescribed logarithmic modulus: if `f ∈ C¹(TM \ 0_M)` satisfies
`|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)` on `TU \ 0_M` with `m₁ > 0`, then
`∇^v f(x, ξ) = (2 θ f(x, ξ) / ((1 + ‖ξ‖²) log(1 + ‖ξ‖²))) • ξ` for all `x ∈ U` and `ξ ≠ 0`. -/
theorem verticalGradient_eq_of_abs_eq_log_rpow
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} {m₁ θ : ℝ} (hm₁ : 0 < m₁)
    (hA3 : ∀ x ∈ U, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    {x : M} (hx : x ∈ U) {ξ : TangentSpace I x} (hξ : ξ ≠ 0) :
    verticalGradient I f x ξ =
      (2 * θ * f (TotalSpace.mk' E x ξ) /
        ((1 + ‖ξ‖ ^ 2) * Real.log (1 + ‖ξ‖ ^ 2))) • ξ := by
  let g_mod : ℝ → ℝ := fun r ↦ m₁ * Real.log (1 + r ^ 2) ^ θ
  have hmod : ∀ v ∈ slitTangentOver I U, |f v| = g_mod ‖v.2‖ := by
    rintro ⟨y, η⟩ hv
    rw [mk_mem_slitTangentOver_iff] at hv
    exact hA3 y hv.1 η hv.2
  have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h1r2 : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
  have hlog : 0 < Real.log (1 + ‖ξ‖ ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_pos hr])
  have hgd := hasDerivAt_log_rpow_modulus m₁ θ hr
  rw [verticalGradient_eq_div_smul_of_abs_eq_comp_fiberNorm hf hmod
    (fun r hr_pos ↦ log_rpow_modulus_pos θ hm₁ hr_pos) hx hξ hgd.differentiableAt, hgd.deriv]
  congr 1
  dsimp only [g_mod]
  have hrpow_ne : Real.log (1 + ‖ξ‖ ^ 2) ^ θ ≠ 0 := (Real.rpow_pos_of_pos hlog θ).ne'
  rw [Real.rpow_sub_one hlog.ne' θ]
  field_simp [hm₁.ne', hr.ne', h1r2.ne', hlog.ne', hrpow_ne]

/-- Sign constancy along a nonempty preconnected subset of the nonvanishing-gradient locus under
`|f(x, ξ)| = m₁ log^θ(1 + ‖ξ‖²)`: there exists `δ ∈ {1, -1}` such that
`f(y, ∇u(y)) = δ m₁ log^θ(1 + ‖∇u(y)‖²)` for every `y ∈ S`. -/
theorem exists_sign_on_isPreconnected_of_abs_eq_log_rpow
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {f : TangentBundle I M → ℝ} (hf : ContinuousOn f (slitTangentBundle I M))
    {U : Set M} (hU : IsOpen U) {u : M → ℝ} (hu1 : ContMDiffOn I 𝓘(ℝ) 1 u U)
    {m₁ θ : ℝ} (hm₁ : 0 < m₁)
    (hA3 : ∀ x ∈ U, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    {S : Set M} (hS_sub : S ⊆ nonvanishingGradSet I u U) (hS_ne : S.Nonempty)
    (hS_conn : IsPreconnected S) :
    ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧
      ∀ y ∈ S, f (TotalSpace.mk' E y (mgradient I u y)) =
        δ * m₁ * Real.log (1 + gradNormSq I u y) ^ θ := by
  let _ : IsManifold I (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let φ : M → ℝ := fun y ↦ f (TotalSpace.mk' E y (mgradient I u y))
  have hgrad_cont : ContinuousOn (fun y : M ↦ TotalSpace.mk' E y (mgradient I u y)) S := by
    intro y hy
    have hyU : y ∈ U := (mem_nonvanishingGradSet_iff.mp (hS_sub hy)).1
    have hy_at : ContMDiffAt I 𝓘(ℝ) (0 + 1) u y := by
      simpa only [zero_add] using (hu1 y hyU).contMDiffAt (hU.mem_nhds hyU)
    exact (contMDiffAt_mgradient (I := I) (n := 0) hy_at).continuousAt.continuousWithinAt
  have hmaps : MapsTo (fun y : M ↦ TotalSpace.mk' E y (mgradient I u y)) S
      (slitTangentBundle I M) :=
    fun y hy ↦ mk_mem_slitTangentBundle_iff.mpr
      (mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp (hS_sub hy)).2
  have hφ_cont : ContinuousOn φ S := hf.comp hgrad_cont hmaps
  have hφ_abs : ∀ y ∈ S, |φ y| = m₁ * Real.log (1 + gradNormSq I u y) ^ θ := by
    intro y hy
    have hy_nv := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp (hS_sub hy)
    simpa only [φ, gradNormSq_def] using hA3 y hy_nv.1 (mgradient I u y) hy_nv.2
  have hφ_ne : ∀ y ∈ S, φ y ≠ 0 := by
    intro y hy h0
    have hy_nv := mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp (hS_sub hy)
    have hpos := log_rpow_modulus_pos θ hm₁ (norm_pos_iff.mpr hy_nv.2)
    have habs := hφ_abs y hy
    rw [h0, abs_zero, gradNormSq_def] at habs
    linarith
  rcases hS_ne with ⟨y₀, hy₀⟩
  have hord : OrdConnected (φ '' S) := (hS_conn.image φ hφ_cont).ordConnected
  by_cases hpos₀ : 0 < φ y₀
  · refine ⟨1, Or.inl rfl, fun y hy ↦ ?_⟩
    rcases lt_or_gt_of_ne (hφ_ne y hy) with hneg | hpos
    · exfalso
      rcases hord.out ⟨y, hy, rfl⟩ ⟨y₀, hy₀, rfl⟩ ⟨hneg.le, hpos₀.le⟩ with ⟨w, hw, hw0⟩
      exact hφ_ne w hw hw0
    · have habs := hφ_abs y hy
      rw [abs_of_pos hpos] at habs
      change φ y = _
      linarith
  · refine ⟨-1, Or.inr rfl, fun y hy ↦ ?_⟩
    have hneg₀ : φ y₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos₀) (hφ_ne y₀ hy₀)
    rcases lt_or_gt_of_ne (hφ_ne y hy) with hneg | hpos
    · have habs := hφ_abs y hy
      rw [abs_of_neg hneg] at habs
      change φ y = _
      linarith
    · exfalso
      rcases hord.out ⟨y₀, hy₀, rfl⟩ ⟨y, hy, rfl⟩ ⟨hneg₀.le, hpos.le⟩ with ⟨w, hw, hw0⟩
      exact hφ_ne w hw hw0

/-- Evaluation of `verticalGradient I f y (mgradient I u y)` when `f(y, ∇u(y))` has fixed sign `δ`:
`∇^v f(y, ∇u(y)) = (2 δ m₁ θ log^{θ - 1}(1 + z(y)) / W(y)²) • ∇u(y)`. -/
theorem verticalGradient_comp_mgradient_of_eq_sign_log_rpow
    {f : TangentBundle I M → ℝ} (hf : ContMDiffOn I.tangent 𝓘(ℝ) 1 f (slitTangentBundle I M))
    {U : Set M} {u : M → ℝ} {m₁ θ δ : ℝ} (hm₁ : 0 < m₁)
    (hA3 : ∀ x ∈ U, ∀ ξ : TangentSpace I x, ξ ≠ 0 →
      |f (TotalSpace.mk' E x ξ)| = m₁ * Real.log (1 + ‖ξ‖ ^ 2) ^ θ)
    {y : M} (hy : y ∈ nonvanishingGradSet I u U)
    (hfy : f (TotalSpace.mk' E y (mgradient I u y)) =
      δ * m₁ * Real.log (1 + gradNormSq I u y) ^ θ) :
    verticalGradient I f y (mgradient I u y) =
      (2 * δ * m₁ * θ * Real.log (1 + gradNormSq I u y) ^ (θ - 1) /
        areaFactor I u y ^ 2) • mgradient I u y := by
  rcases mem_nonvanishingGradSet_iff_mgradient_ne_zero.mp hy with ⟨hyU, hgrad_ne⟩
  rw [verticalGradient_eq_of_abs_eq_log_rpow hf hm₁ hA3 hyU hgrad_ne, hfy, ← gradNormSq_def]
  have hz_pos : 0 < gradNormSq I u y := gradNormSq_pos_iff.mpr hgrad_ne
  have hlog_pos : 0 < Real.log (1 + gradNormSq I u y) := Real.log_pos (by linarith)
  have hW2_ne : areaFactor I u y ^ 2 ≠ 0 := pow_ne_zero 2 (areaFactor_ne_zero (I := I) u y)
  congr 1
  rw [Real.rpow_sub_one hlog_pos.ne' θ, ← areaFactor_sq]
  field_simp [hlog_pos.ne', hW2_ne]

end LogModulusRigidity

/-! ### 3. Elementary logarithmic inequalities and auxiliary profile `𝒯` calculus
(Section 3, L2263–2276, L2544–2564, L2616–2645, L2728–2731, L2836–2865, L3032) -/

section ElementaryInequalities

/-- Lower logarithmic bound `z / (1 + z) ≤ log(1 + z)` for `0 ≤ z`. -/
theorem div_one_add_le_log_one_add {z : ℝ} (hz : 0 ≤ z) :
    z / (1 + z) ≤ Real.log (1 + z) := by
  have h1z : 0 < 1 + z := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1z)
  rw [Real.log_inv] at hinv
  have hsub : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp [h1z.ne']; ring
  linarith

/-- Upper logarithmic bound `log(1 + z) ≤ z` for `0 ≤ z`. -/
theorem log_one_add_le_self {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1 + z) ≤ z := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + z)]

/-- Weighted logarithmic lower bound `log(1 + z) / 2 ≤ (1 + log(1 + z) / 2) * (z / (1 + z))` for
`0 ≤ z`. -/
theorem one_add_half_log_mul_div_ge_half_log {z : ℝ} (hz : 0 ≤ z) :
    Real.log (1 + z) / 2 ≤ (1 + Real.log (1 + z) / 2) * (z / (1 + z)) := by
  have h1z : 0 < 1 + z := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + z) ≤ z := log_one_add_le_self hz
  have hdiff : (1 + Real.log (1 + z) / 2) * (z / (1 + z)) - Real.log (1 + z) / 2 =
      (z - Real.log (1 + z) / 2) / (1 + z) := by field_simp [h1z.ne']; ring
  linarith [div_nonneg (by linarith : 0 ≤ z - Real.log (1 + z) / 2) h1z.le]

/-- Two-sided logarithmic shift bound `|log(1 + z) - 2| ≤ 2 √(1 + z)` for `0 ≤ z`. -/
theorem abs_log_one_add_sub_two_le_two_sqrt {z : ℝ} (hz : 0 ≤ z) :
    |Real.log (1 + z) - 2| ≤ 2 * Real.sqrt (1 + z) := by
  let w : ℝ := Real.sqrt (1 + z)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr (by linarith)
  have hw_sq : 1 + z = w ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hlog_eq : Real.log (1 + z) = 2 * Real.log w := by rw [hw_sq, Real.log_pow, Nat.cast_ofNat]
  have hlog_nn : 0 ≤ Real.log w := Real.log_nonneg hw1
  have hlog_le : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hw1)
  rw [hlog_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Subpolynomial logarithmic growth bound: for `1 ≤ z`, `0 < θ ≤ 1`, and `0 < β`,
`log(1 + z)^{1 - θ} ≤ (1 + 2^{1 + β / 2} / β) z^{β / 2}`. -/
theorem rpow_log_one_add_one_sub_le {z θ β : ℝ} (hz : 1 ≤ z) (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hβ : 0 < β) :
    Real.log (1 + z) ^ (1 - θ) ≤ (1 + 2 ^ (1 + β / 2) / β) * z ^ (β / 2) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have h1z_pos : 0 < 1 + z := by linarith
  have hlog_nn : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
  have hcoeff_pos : 0 < 2 ^ (1 + β / 2) / β := div_pos (Real.rpow_pos_of_pos two_pos _) hβ
  by_cases hlog1 : Real.log (1 + z) ≤ 1
  · have hlhs : Real.log (1 + z) ^ (1 - θ) ≤ 1 :=
      Real.rpow_le_one hlog_nn hlog1 (sub_nonneg.mpr hθ₁)
    have hz_rpow : 1 ≤ z ^ (β / 2) := Real.one_le_rpow hz (half_pos hβ).le
    exact hlhs.trans (by nlinarith)
  · push Not at hlog1
    have hlhs_le_log : Real.log (1 + z) ^ (1 - θ) ≤ Real.log (1 + z) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith : 1 - θ ≤ 1)
    have hlog_rpow : (β / 2) * Real.log (1 + z) ≤ (1 + z) ^ (β / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1z_pos (β / 2))
      rw [Real.log_rpow h1z_pos] at h1
      linarith
    have hlog_le : Real.log (1 + z) ≤ (2 / β) * (1 + z) ^ (β / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_rpow (div_nonneg two_pos.le hβ.le)
      have hcancel : (2 / β) * (β / 2 * Real.log (1 + z)) = Real.log (1 + z) := by
        field_simp [hβ.ne']
      linarith
    have h1z_rpow : (1 + z) ^ (β / 2) ≤ 2 ^ (β / 2) * z ^ (β / 2) :=
      (Real.rpow_le_rpow h1z_pos.le (by linarith) (half_pos hβ).le).trans_eq
        (Real.mul_rpow two_pos.le hz_pos.le)
    have h2_bound : (2 / β) * (2 ^ (β / 2) * z ^ (β / 2)) =
        (2 ^ (1 + β / 2) / β) * z ^ (β / 2) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hz_nn : 0 ≤ z ^ (β / 2) := Real.rpow_nonneg hz_pos.le _
    calc
      Real.log (1 + z) ^ (1 - θ) ≤ Real.log (1 + z) := hlhs_le_log
      _ ≤ (2 / β) * (1 + z) ^ (β / 2) := hlog_le
      _ ≤ (2 / β) * (2 ^ (β / 2) * z ^ (β / 2)) :=
        mul_le_mul_of_nonneg_left h1z_rpow (div_nonneg two_pos.le hβ.le)
      _ = (2 ^ (1 + β / 2) / β) * z ^ (β / 2) := h2_bound
      _ ≤ (1 + 2 ^ (1 + β / 2) / β) * z ^ (β / 2) := by nlinarith

/-- Linearized exponential upper bound `exp(C t) - 1 ≤ C exp(C) t` for `0 ≤ C` and `0 ≤ t ≤ 1`. -/
theorem exp_mul_sub_one_le_mul_exp_mul {C t : ℝ} (hC : 0 ≤ C) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    Real.exp (C * t) - 1 ≤ C * Real.exp C * t := by
  have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos (C * t)
  have h1 : (-(C * t) + 1) * Real.exp (C * t) ≤ Real.exp (-(C * t)) * Real.exp (C * t) :=
    mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C * t))) hexp_pos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  have h3 : C * t * Real.exp (C * t) ≤ C * t * Real.exp C :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hC ht₀)
  linarith

/-- Rational lower bound `-1 ≤ (z - 2) / (2 (1 + z))` for `0 ≤ z`. -/
theorem sub_two_div_two_one_add_ge_neg_one {z : ℝ} (hz : 0 ≤ z) :
    -1 ≤ (z - 2) / (2 * (1 + z)) := by
  rw [le_div_iff₀ (by linarith : 0 < 2 * (1 + z))]
  linarith

/-- Rational cubic bound `|z - 2| ≤ 2 (√(1 + z))³` for `0 ≤ z`. -/
theorem abs_sub_two_le_two_sqrt_one_add_pow_three {z : ℝ} (hz : 0 ≤ z) :
    |z - 2| ≤ 2 * Real.sqrt (1 + z) ^ 3 := by
  set w : ℝ := Real.sqrt (1 + z)
  have hw1 : 1 ≤ w := Real.one_le_sqrt.mpr (by linarith)
  have hz_eq : z = w ^ 2 - 1 := by linarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + z)]
  rw [hz_eq, abs_le]
  refine ⟨?_, ?_⟩
  · have hfac : 0 ≤ (w - 1) * (2 * w ^ 2 + 3 * w + 3) :=
      mul_nonneg (sub_nonneg.mpr hw1) (by positivity)
    linarith
  · have hfac : 0 ≤ w ^ 2 * (2 * w - 1) := mul_nonneg (sq_nonneg w) (by linarith)
    linarith

/-- Rational quartic bound `(2 + z) / (2 (1 + z)²) ≤ 1` for `0 ≤ z`. -/
theorem two_add_div_two_one_add_sq_le_one {z : ℝ} (hz : 0 ≤ z) :
    (2 + z) / (2 * (1 + z) ^ 2) ≤ 1 := by
  rw [div_le_iff₀ (by positivity : 0 < 2 * (1 + z) ^ 2)]
  nlinarith

/-- Small-gradient lower bound `(√2)⁻¹ z^θ ≤ (z / √(1 + z)) log(1 + z)^{θ - 1}` for `0 < z ≤ 1`
and `θ ≤ 1`. -/
theorem inv_sqrt_two_mul_rpow_le_div_sqrt_mul_log_rpow {z θ : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1)
    (hθ₁ : θ ≤ 1) :
    (Real.sqrt 2)⁻¹ * z ^ θ ≤ (z / Real.sqrt (1 + z)) * Real.log (1 + z) ^ (θ - 1) := by
  have hlog_pos : 0 < Real.log (1 + z) := Real.log_pos (by linarith)
  have hrpow_ge : z ^ (θ - 1) ≤ Real.log (1 + z) ^ (θ - 1) := by
    have h1 : Real.log (1 + z) ^ (1 - θ) ≤ z ^ (1 - θ) :=
      Real.rpow_le_rpow hlog_pos.le (log_one_add_le_self hz₀.le) (sub_nonneg.mpr hθ₁)
    simpa only [← Real.rpow_neg hlog_pos.le, ← Real.rpow_neg hz₀.le, neg_sub] using
      inv_anti₀ (Real.rpow_pos_of_pos hlog_pos (1 - θ)) h1
  have hsqrt_pos : 0 < Real.sqrt (1 + z) := Real.sqrt_pos.mpr (by linarith)
  have hdiv_ge : z / Real.sqrt 2 ≤ z / Real.sqrt (1 + z) :=
    div_le_div_of_nonneg_left hz₀.le hsqrt_pos (Real.sqrt_le_sqrt (by linarith))
  have hz_split : (Real.sqrt 2)⁻¹ * z ^ θ = (z / Real.sqrt 2) * z ^ (θ - 1) := by
    rw [Real.rpow_sub_one hz₀.ne' θ]; field_simp [hz₀.ne']
  rw [hz_split]
  exact mul_le_mul hdiv_ge hrpow_ge (Real.rpow_nonneg hz₀.le _) (div_nonneg hz₀.le hsqrt_pos.le)

end ElementaryInequalities

section OscShiftProfile

/-- Auxiliary scalar oscillation-shift profile `𝒯(s) = (A + δ * (s - B)) ^ (-(1 / b))`. -/
def oscShiftProfile (A B δ b s : ℝ) : ℝ :=
  (A + δ * (s - B)) ^ (-(1 / b))

theorem oscShiftProfile_def (A B δ b : ℝ) :
    oscShiftProfile A B δ b = fun s ↦ (A + δ * (s - B)) ^ (-(1 / b)) := by
  rfl

@[simp, grind =]
theorem oscShiftProfile_apply (A B δ b s : ℝ) :
    oscShiftProfile A B δ b s = (A + δ * (s - B)) ^ (-(1 / b)) := by
  rfl

/-- Strict positivity `0 < oscShiftProfile A B δ b s` whenever `0 < A + δ * (s - B)`. -/
theorem oscShiftProfile_pos_of_pos {A B δ b s : ℝ} (hw : 0 < A + δ * (s - B)) :
    0 < oscShiftProfile A B δ b s :=
  Real.rpow_pos_of_pos hw _

/-- Strict positivity `0 < oscShiftProfile A B δ b s` for `0 < A` and `0 ≤ δ * (s - B)`. -/
theorem oscShiftProfile_pos {A B δ b s : ℝ} (hA : 0 < A) (hs : 0 ≤ δ * (s - B)) :
    0 < oscShiftProfile A B δ b s :=
  oscShiftProfile_pos_of_pos (by linarith)

/-- Nonvanishing `oscShiftProfile A B δ b s ≠ 0` for `0 < A` and `0 ≤ δ * (s - B)`. -/
theorem oscShiftProfile_ne_zero {A B δ b s : ℝ} (hA : 0 < A) (hs : 0 ≤ δ * (s - B)) :
    oscShiftProfile A B δ b s ≠ 0 :=
  (oscShiftProfile_pos hA hs).ne'

/-- Arbitrary-order `ContDiffAt` smoothness of `oscShiftProfile A B δ b` at `s` whenever
`0 < A + δ * (s - B)`. -/
theorem contDiffAt_oscShiftProfile_of_pos {n : ℕ∞ω} {A B δ b s : ℝ}
    (hw : 0 < A + δ * (s - B)) :
    ContDiffAt ℝ n (oscShiftProfile A B δ b) s := by
  rw [oscShiftProfile_def]
  have hlin : ContDiffAt ℝ n (fun t : ℝ ↦ A + δ * (t - B)) s :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))
  exact (Real.contDiffAt_rpow_const_of_ne hw.ne').comp s hlin

/-- Pointwise `C²` smoothness of `oscShiftProfile A B δ b` at `s` for `0 < A` and
`0 ≤ δ * (s - B)`. -/
theorem contDiffAt_oscShiftProfile {A B δ b s : ℝ} (hA : 0 < A) (hs : 0 ≤ δ * (s - B)) :
    ContDiffAt ℝ 2 (oscShiftProfile A B δ b) s :=
  contDiffAt_oscShiftProfile_of_pos (by linarith)

/-- Continuity of `oscShiftProfile A B δ b` on `{s | 0 ≤ δ * (s - B)}` when `0 < A`. -/
theorem continuousOn_oscShiftProfile {A B δ b : ℝ} (hA : 0 < A) :
    ContinuousOn (oscShiftProfile A B δ b) {s : ℝ | 0 ≤ δ * (s - B)} :=
  fun _ hs ↦
    (contDiffAt_oscShiftProfile_of_pos (n := 0) (by linarith [hs.out])).continuousAt
      |>.continuousWithinAt

/-- Lower profile bound `(2 A)^{-1 / b} ≤ oscShiftProfile A B δ b s` when `0 < A`, `0 < b`,
`0 ≤ δ * (s - B)`, and `δ * (s - B) ≤ A`. -/
theorem two_mul_rpow_le_oscShiftProfile {A B δ b s : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hs₀ : 0 ≤ δ * (s - B)) (hs₁ : δ * (s - B) ≤ A) :
    (2 * A) ^ (-(1 / b)) ≤ oscShiftProfile A B δ b s := by
  have hw_pos : 0 < A + δ * (s - B) := by linarith
  have hpow : (A + δ * (s - B)) ^ (1 / b) ≤ (2 * A) ^ (1 / b) :=
    Real.rpow_le_rpow hw_pos.le (by linarith) (one_div_nonneg.mpr hb.le)
  rw [oscShiftProfile_apply, Real.rpow_neg (by positivity), Real.rpow_neg hw_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hw_pos (1 / b)) hpow

/-- Upper profile bound `oscShiftProfile A B δ b s ≤ A^{-1 / b}` when `0 < A`, `0 < b`, and
`0 ≤ δ * (s - B)`. -/
theorem oscShiftProfile_le_rpow {A B δ b s : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hs₀ : 0 ≤ δ * (s - B)) :
    oscShiftProfile A B δ b s ≤ A ^ (-(1 / b)) := by
  have hpow : A ^ (1 / b) ≤ (A + δ * (s - B)) ^ (1 / b) :=
    Real.rpow_le_rpow hA.le (by linarith) (one_div_nonneg.mpr hb.le)
  rw [oscShiftProfile_apply, Real.rpow_neg hA.le, Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hA (1 / b)) hpow

/-- Ratio bound `oscShiftProfile A B δ b s₁ / oscShiftProfile A B δ b s₂ ≤ 2^{1 / b}` when both
arguments satisfy `0 ≤ δ * (sᵢ - B) ≤ A` (`0 < A`, `0 < b`). -/
theorem oscShiftProfile_div_le_two_rpow {A B δ b s₁ s₂ : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hs₁ : 0 ≤ δ * (s₁ - B)) (hs₂₀ : 0 ≤ δ * (s₂ - B)) (hs₂₁ : δ * (s₂ - B) ≤ A) :
    oscShiftProfile A B δ b s₁ / oscShiftProfile A B δ b s₂ ≤ 2 ^ (1 / b) := by
  have hlow_pos : 0 < (2 * A) ^ (-(1 / b)) := Real.rpow_pos_of_pos (by positivity) _
  calc
    oscShiftProfile A B δ b s₁ / oscShiftProfile A B δ b s₂
        ≤ A ^ (-(1 / b)) / (2 * A) ^ (-(1 / b)) :=
          div_le_div₀ (Real.rpow_nonneg hA.le _) (oscShiftProfile_le_rpow hA hb hs₁) hlow_pos
            (two_mul_rpow_le_oscShiftProfile hA hb hs₂₀ hs₂₁)
    _ = 2 ^ (1 / b) := by
          have hAr_ne : A ^ (1 / b) ≠ 0 := (Real.rpow_pos_of_pos hA (1 / b)).ne'
          have h2r_ne : (2 : ℝ) ^ (1 / b) ≠ 0 := (Real.rpow_pos_of_pos two_pos (1 / b)).ne'
          rw [Real.rpow_neg hA.le, Real.rpow_neg (by positivity), Real.mul_rpow two_pos.le hA.le]
          field_simp [hAr_ne, h2r_ne]

private theorem hasDerivAt_oscShiftProfile_of_pos {A B δ b s : ℝ}
    (hw : 0 < A + δ * (s - B)) :
    HasDerivAt (oscShiftProfile A B δ b)
      (-(δ / b) * oscShiftProfile A B δ b s * (A + δ * (s - B))⁻¹) s := by
  rw [oscShiftProfile_apply, oscShiftProfile_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ A + δ * (t - B)) δ s := by
    simpa using (((hasDerivAt_id s).sub_const B).const_mul δ).const_add A
  refine ((Real.hasDerivAt_rpow_const (p := -(1 / b)) (Or.inl hw.ne')).comp s hlin).congr_deriv ?_
  rw [Real.rpow_sub_one hw.ne' (-(1 / b))]
  field_simp [hw.ne']

/-- Logarithmic first derivative identity
`𝒯'(s) / 𝒯(s) = -(δ / b) * (A + δ * (s - B))⁻¹` whenever `0 < A` and `0 ≤ δ * (s - B)`. -/
theorem deriv_oscShiftProfile_div_self {A B δ b s : ℝ} (hA : 0 < A) (hs : 0 ≤ δ * (s - B)) :
    deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s =
      -(δ / b) * (A + δ * (s - B))⁻¹ := by
  have hw : 0 < A + δ * (s - B) := by linarith
  have hT_ne : oscShiftProfile A B δ b s ≠ 0 := oscShiftProfile_ne_zero hA hs
  rw [(hasDerivAt_oscShiftProfile_of_pos hw).deriv]
  field_simp [hT_ne]

/-- Logarithmic second derivative identity
`𝒯''(s) / 𝒯(s) - (𝒯'(s) / 𝒯(s))² = b * (𝒯'(s) / 𝒯(s))²` for `0 < A`, `0 < b`, and
`0 ≤ δ * (s - B)`. -/
theorem deriv_deriv_oscShiftProfile_div_self_sub_sq {A B δ b s : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hs : 0 ≤ δ * (s - B)) :
    deriv (deriv (oscShiftProfile A B δ b)) s / oscShiftProfile A B δ b s -
        (deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s) ^ 2 =
      b * (deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s) ^ 2 := by
  have hw : 0 < A + δ * (s - B) := by linarith
  have hopen : IsOpen {t : ℝ | 0 < A + δ * (t - B)} :=
    isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  have hev_deriv : deriv (oscShiftProfile A B δ b) =ᶠ[𝓝 s]
      fun t : ℝ ↦ -(δ / b) * (A + δ * (t - B)) ^ (-(1 / b) - 1) := by
    filter_upwards [hopen.mem_nhds hw] with t ht
    rw [(hasDerivAt_oscShiftProfile_of_pos (b := b) ht).deriv, oscShiftProfile_apply,
      Real.rpow_sub_one ht.ne' (-(1 / b))]
    field_simp [ht.ne']
  have hlin : HasDerivAt (fun t : ℝ ↦ A + δ * (t - B)) δ s := by
    simpa using (((hasDerivAt_id s).sub_const B).const_mul δ).const_add A
  have hd2 : HasDerivAt (fun t : ℝ ↦ -(δ / b) * (A + δ * (t - B)) ^ (-(1 / b) - 1))
      (-(δ / b) * ((-(1 / b) - 1) * (A + δ * (s - B)) ^ (-(1 / b) - 1 - 1) * δ)) s :=
    ((Real.hasDerivAt_rpow_const (p := -(1 / b) - 1) (Or.inl hw.ne')).comp s hlin).const_mul
      (-(δ / b))
  have hT_ne : oscShiftProfile A B δ b s ≠ 0 := oscShiftProfile_ne_zero hA hs
  rw [hev_deriv.deriv_eq, hd2.deriv, deriv_oscShiftProfile_div_self hA hs,
    Real.rpow_sub_one hw.ne' (-(1 / b) - 1), Real.rpow_sub_one hw.ne' (-(1 / b)),
    ← oscShiftProfile_apply]
  field_simp [hT_ne, hw.ne', hb.ne']
  ring

/-- Signed absolute-value identity `-δ * (𝒯'(s) / 𝒯(s)) = |𝒯'(s) / 𝒯(s)|` when `δ ∈ {1, -1}`,
`0 < A`, `0 < b`, and `0 ≤ δ * (s - B)`. -/
theorem neg_sign_mul_deriv_oscShiftProfile_div_self {A B δ b s : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hδ : δ = 1 ∨ δ = -1) (hs : 0 ≤ δ * (s - B)) :
    -δ * (deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s) =
      |deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s| := by
  have hw : 0 < A + δ * (s - B) := by linarith
  rw [deriv_oscShiftProfile_div_self hA hs]
  rcases hδ with rfl | rfl
  · have hnonpos : -(1 / b) * (A + 1 * (s - B))⁻¹ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (one_div_nonneg.mpr hb.le))
        (inv_nonneg.mpr hw.le)
    rw [abs_of_nonpos hnonpos]
    ring
  · have hpos : 0 ≤ -((-1 : ℝ) / b) * (A + (-1) * (s - B))⁻¹ := by
      have : -((-1 : ℝ) / b) = 1 / b := by ring
      rw [this]; positivity
    rw [abs_of_nonneg hpos]
    ring

/-- Uniform lower bound `(2 b A)⁻¹ ≤ |𝒯'(s) / 𝒯(s)|` for `0 < A`, `0 < b`, `δ ∈ {1, -1}`, and
`0 ≤ δ * (s - B) ≤ A`. -/
theorem inv_two_mul_le_abs_deriv_oscShiftProfile_div_self {A B δ b s : ℝ} (hA : 0 < A)
    (hb : 0 < b) (hδ : δ = 1 ∨ δ = -1) (hs₀ : 0 ≤ δ * (s - B)) (hs₁ : δ * (s - B) ≤ A) :
    (2 * b * A)⁻¹ ≤ |deriv (oscShiftProfile A B δ b) s / oscShiftProfile A B δ b s| := by
  have hw : 0 < A + δ * (s - B) := by linarith
  have hδ_abs : |δ| = 1 := by rcases hδ with rfl | rfl <;> simp
  rw [deriv_oscShiftProfile_div_self hA hs₀, abs_mul, abs_neg, abs_div, hδ_abs,
    abs_of_pos hb, abs_of_pos (inv_pos.mpr hw)]
  have hprod : b * (A + δ * (s - B)) ≤ 2 * b * A := by nlinarith
  calc
    (2 * b * A)⁻¹ ≤ (b * (A + δ * (s - B)))⁻¹ := inv_anti₀ (mul_pos hb hw) hprod
    _ = 1 / b * (A + δ * (s - B))⁻¹ := by field_simp [hb.ne', hw.ne']

end OscShiftProfile

end Papers.arxiv_2610_24745
