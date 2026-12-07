module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volumetric Radiance Fields, Pinhole Camera Frustum Geometry, and Antialiased Rendering

This module formalizes the 3D scene representation, pinhole camera frustum change-of-variables
formula, volumetric ray rendering, distributional antialiasing, and multi-view photometric
reconstruction loss from Daniel Csillag, Rodrigo Schuller, Pedro Dall'Antonia, Leonidas Guibas,
Luiz Velho, and Tiago Novello, *Functional Gradient Descent with Adaptive Representations*
(`arXiv:2606.16926v1`), under standard Lean axioms.

## Main declarations

* `Space3`, `PixelPlane`, `UnitSphere2`, `RGBVec`, `sphericalKernel`, `RGBSpherical`, `RadianceL2`,
  `RadianceLInfty`, `lInftyPairToL2`: canonical Euclidean, spherical RKHS, and $L^2 / L^\infty$
  function-space carriers together with the continuous linear embedding $L^\infty \hookrightarrow
  L^2$ on finite-measure domains.
* `PinholeCamera`, `cameraRay`, `cameraDepth`, `cameraPixel`, `cameraUnitDir`, `cameraRayUnitDir`,
  `camera_frustum_integrable_iff`, `camera_frustum_integral_eq`: pinhole camera ray
  parameterization, inverse frustum coordinates, null-set transfer, and the frustum Jacobian
  change-of-variables formula.
* `transmittance`, `prefixVolumeRender`, `volumeRender`, `antialiasedRender`,
  `antialiasedRender_congr_ae`, `antialiasedRenderLInfty`, `radianceLoss`, `radianceLoss_nonneg`:
  optical transmittance, volumetric ray rendering, almost-everywhere invariance of antialiased
  rendering, and the non-negative multi-view photometric loss on `RadianceLInfty`.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 4.3 and Eq. (10) (`main.tex:519–545`), Appendix A.1.4 (`main.tex:927–968`):
    carriers, ray rendering, antialiased rendering, and photometric loss `radianceLoss`.
  * Camera frustum change-of-variables Lemma A.4 in Appendix A.1.4 (`main.tex:1324–1376`):
    `camera_frustum_integrable_iff`, `camera_frustum_integral_eq`.

## Formalization Notes

In `main.tex` (`arXiv:2606.16926v1`, Section 4.3 Eq. (10), `main.tex:530–533`, and Proposition A.3,
`main.tex:969–984`), the photometric loss is stated on
$L^2(\Omega \to \mathbb{R}) \times L^2(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$. Because optical
transmittance grows exponentially along negative density perturbations, the loss is neither
continuous nor Fréchet differentiable on unbounded $L^2(\Omega)$; here `radianceLoss` is defined on
the bounded measurable Banach space `RadianceLInfty Ω HS` (extending fields by zero outside
$\Omega$) and connected to `RadianceL2 Ω HS` via `lInftyPairToL2`. The closed-form Fréchet
gradient and $L^2(\Omega)$ / filter-integrability counterexamples are formalized in
`RadianceGradient` and `RadianceCounterexample`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix MeasureTheory Real Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_16926

/-! ### Canonical carriers, spherical RKHS helpers, and $L^\infty \hookrightarrow L^2$ -/

/-- Ambient three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Camera image plane $\mathbb{R}^2$. -/
abbrev PixelPlane : Type := EuclideanSpace ℝ (Fin 2)

/-- Unit sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev UnitSphere2 : Type := Metric.sphere (0 : Space3) 1

/-- Three-channel RGB color space $\mathbb{R}^3$. -/
abbrev RGBVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Scalar reproducing kernel $K_{\mathcal{H}^{\mathbb{S}}}(\omega_1, \omega_2) \in \mathbb{R}$
for a real scalar spherical RKHS on `UnitSphere2`. -/
def sphericalKernel (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ] (ω₁ ω₂ : UnitSphere2) : ℝ :=
  RKHS.kernel HS ω₁ ω₂ 1

/-- Definitional unfolding of `sphericalKernel`. -/
theorem sphericalKernel_def (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ] (ω₁ ω₂ : UnitSphere2) :
    sphericalKernel HS ω₁ ω₂ = RKHS.kernel HS ω₁ ω₂ 1 := by
  unfold sphericalKernel
  rfl

/-- Evaluation of the kernel function `RKHS.kerFun HS ω₂ 1` at `ω₁` equals `sphericalKernel`. -/
theorem sphericalKernel_eq_kerFun_apply (HS : Type*) [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (ω₁ ω₂ : UnitSphere2) :
    sphericalKernel HS ω₁ ω₂ = (RKHS.kerFun HS ω₂ 1) ω₁ := by
  rw [sphericalKernel_def, RKHS.kerFun_apply]

/-- Symmetry of `sphericalKernel` on a real scalar RKHS over `UnitSphere2`. -/
theorem sphericalKernel_symm (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ] (ω₁ ω₂ : UnitSphere2) :
    sphericalKernel HS ω₁ ω₂ = sphericalKernel HS ω₂ ω₁ := by
  have h1 : sphericalKernel HS ω₁ ω₂ = ⟪RKHS.kerFun HS ω₂ 1, RKHS.kerFun HS ω₁ 1⟫_ℝ := by
    rw [sphericalKernel_def]
    simp [RCLike.inner_apply]
  have h2 : sphericalKernel HS ω₂ ω₁ = ⟪RKHS.kerFun HS ω₁ 1, RKHS.kerFun HS ω₂ 1⟫_ℝ := by
    rw [sphericalKernel_def]
    simp [RCLike.inner_apply]
  rw [h1, h2, real_inner_comm]

/-- Reproducing property of `RKHS.kerFun HS ω 1` on a real scalar spherical RKHS. -/
theorem inner_kerFun_one_eq_apply {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (h : HS) (ω : UnitSphere2) :
    ⟪RKHS.kerFun HS ω 1, h⟫_ℝ = h ω := by
  simp [RKHS.kerFun_inner, RCLike.inner_apply]

/-- Uniform norm bound on `RKHS.kerFun HS ω 1` over the compact sphere `UnitSphere2` when
`RKHS.kernel HS` is jointly continuous. -/
theorem exists_bound_kerFun (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ω : UnitSphere2, ‖RKHS.kerFun HS ω 1‖ ≤ M := by
  have hKerCont : Continuous (fun ω : UnitSphere2 ↦ ‖RKHS.kerFun HS ω 1‖) :=
    ((RKHS.continuous_kernel_iff_continuous_kerFun HS).mp hKer).clm_apply continuous_const |>.norm
  have hCompact : IsCompact (Set.range fun ω : UnitSphere2 ↦ ‖RKHS.kerFun HS ω 1‖) :=
    isCompact_range hKerCont
  obtain ⟨M₀, hM₀⟩ := hCompact.bddAbove
  refine ⟨max M₀ 0, le_max_right _ _, fun ω ↦ (hM₀ ⟨ω, rfl⟩).trans (le_max_left _ _)⟩

/-- Joint continuity of point evaluation `(ω, h) ↦ h ω` when `RKHS.kernel HS` is continuous. -/
theorem continuous_rkhs_eval (HS : Type*) [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) :
    Continuous (fun p : UnitSphere2 × HS ↦ (p.2 : UnitSphere2 → ℝ) p.1) := by
  have hEvalCont : Continuous (fun p : UnitSphere2 × HS ↦ RKHS.eval HS p.1) :=
    ((RKHS.continuous_kernel_iff_continuous_eval HS).mp hKer).comp continuous_fst
  simpa only [RKHS.eval_apply] using hEvalCont.clm_apply continuous_snd

/-- Three-channel view-dependent spherical color space $[\mathcal{H}^{\mathbb{S}}]^3$. -/
abbrev RGBSpherical (HS : Type*) : Type _ := PiLp 2 (fun _ : Fin 3 ↦ HS)

/-- Hilbert space $L^2(\Omega \to \mathbb{R}) \times L^2(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$
equipped with the $L^2$ product inner product. -/
abbrev RadianceL2 (Ω : Set Space3) (HS : Type*) [NormedAddCommGroup HS] : Type _ :=
  WithLp 2 (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω) ×
    MeasureTheory.Lp (RGBSpherical HS) 2 (MeasureTheory.volume.restrict Ω))

/-- Banach space
$L^\infty(\Omega \to \mathbb{R}) \times L^\infty(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$
equipped with the product supremum norm. -/
abbrev RadianceLInfty (Ω : Set Space3) (HS : Type*) [NormedAddCommGroup HS] : Type _ :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict Ω) ×
    MeasureTheory.Lp (RGBSpherical HS) ⊤ (MeasureTheory.volume.restrict Ω)

private def lpTopToTwo {α E : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Lp E ⊤ μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ((Lp.memLp f).mono_exponent le_top).toLp f
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent le_top),
          Lp.coeFn_add f g,
          Lp.coeFn_add (((Lp.memLp f).mono_exponent le_top).toLp f)
            (((Lp.memLp g).mono_exponent le_top).toLp g),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top),
          MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent le_top)] with x h1 h2 h3 h4 h5
        rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5]
      map_smul' := fun r f ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (r • f)).mono_exponent le_top),
          Lp.coeFn_smul r f,
          Lp.coeFn_smul r (((Lp.memLp f).mono_exponent le_top).toLp f),
          MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)] with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4] }
    ((μ Set.univ).toReal ^ (1 / 2 : ℝ))
    fun f ↦ by
      have hle : eLpNorm (f : α → E) 2 μ ≤
          eLpNorm (f : α → E) ⊤ μ * μ Set.univ ^ (1 / 2 : ℝ) := by
        simpa [ENNReal.toReal_ofNat, ENNReal.toReal_top] using
          eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) le_top
            (Lp.aestronglyMeasurable f)
      rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
      have hf_top : eLpNorm (f : α → E) ⊤ μ ≠ ∞ := Lp.eLpNorm_ne_top f
      have hμ_top : μ Set.univ ^ (1 / 2 : ℝ) ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top μ Set.univ).ne).ne
      calc ENNReal.toReal (eLpNorm (f : α → E) 2 μ)
          ≤ ENNReal.toReal (eLpNorm (f : α → E) ⊤ μ * μ Set.univ ^ (1 / 2 : ℝ)) :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top hf_top hμ_top) hle
        _ = (μ Set.univ).toReal ^ (1 / 2 : ℝ) * ENNReal.toReal (eLpNorm (f : α → E) ⊤ μ) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]

private lemma coeFn_lpTopToTwo {α E : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Lp E ⊤ μ) :
    (lpTopToTwo μ f : α → E) =ᵐ[μ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent le_top)

/-- Continuous linear embedding $L^\infty(\Omega \to \mathbb{R}) \times
L^\infty(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3) \hookrightarrow
L^2(\Omega \to \mathbb{R}) \times L^2(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$
when `volume Ω ≠ ⊤`. -/
def lInftyPairToL2 (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] (hΩ : volume Ω ≠ ⊤) :
    RadianceLInfty Ω HS →L[ℝ] RadianceL2 Ω HS :=
  have : Fact (volume Ω < ∞) := ⟨lt_top_iff_ne_top.mpr hΩ⟩
  let μ := volume.restrict Ω
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Lp ℝ 2 μ)
    (Lp (RGBSpherical HS) 2 μ)).symm.toContinuousLinearMap.comp
    ((lpTopToTwo μ).prodMap (lpTopToTwo μ))

/-- Almost-everywhere agreement of the first component of `lInftyPairToL2` with `σc.1`. -/
theorem lInftyPairToL2_fst_ae (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] (hΩ : volume Ω ≠ ⊤) (σc : RadianceLInfty Ω HS) :
    ((WithLp.ofLp (lInftyPairToL2 Ω hΩ σc)).1 : Space3 → ℝ) =ᵐ[volume.restrict Ω] σc.1 := by
  have : Fact (volume Ω < ∞) := ⟨lt_top_iff_ne_top.mpr hΩ⟩
  unfold lInftyPairToL2
  exact coeFn_lpTopToTwo (volume.restrict Ω) σc.1

/-- Almost-everywhere agreement of the second component of `lInftyPairToL2` with `σc.2`. -/
theorem lInftyPairToL2_snd_ae (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] (hΩ : volume Ω ≠ ⊤) (σc : RadianceLInfty Ω HS) :
    ((WithLp.ofLp (lInftyPairToL2 Ω hΩ σc)).2 : Space3 → RGBSpherical HS) =ᵐ[volume.restrict Ω]
      σc.2 := by
  have : Fact (volume Ω < ∞) := ⟨lt_top_iff_ne_top.mpr hΩ⟩
  unfold lInftyPairToL2
  exact coeFn_lpTopToTwo (volume.restrict Ω) σc.2

/-- Pointwise-bounded strongly measurable representative of `f : Lp E ⊤ (volume.restrict Ω)`
extended by zero outside `Ω`. -/
def boundedLpRep {E : Type*} [NormedAddCommGroup E] (Ω : Set Space3)
    (f : Lp E ⊤ (volume.restrict Ω)) : Space3 → E :=
  Set.indicator {x ∈ Ω | ‖f x‖ ≤ ‖f‖} f

/-- `boundedLpRep Ω f` vanishes outside `Ω`. -/
theorem boundedLpRep_notMem {E : Type*} [NormedAddCommGroup E] {Ω : Set Space3}
    (f : Lp E ⊤ (volume.restrict Ω)) {x : Space3} (hx : x ∉ Ω) :
    boundedLpRep Ω f x = 0 :=
  Set.indicator_of_notMem (fun (h : x ∈ Ω ∧ ‖f x‖ ≤ ‖f‖) ↦ hx h.1) _

/-- `boundedLpRep Ω f` is pointwise bounded everywhere on `Space3` by `‖f‖`. -/
theorem norm_boundedLpRep_le {E : Type*} [NormedAddCommGroup E] {Ω : Set Space3}
    (f : Lp E ⊤ (volume.restrict Ω)) (x : Space3) :
    ‖boundedLpRep Ω f x‖ ≤ ‖f‖ := by
  dsimp only [boundedLpRep]
  by_cases hx : x ∈ {y ∈ Ω | ‖f y‖ ≤ ‖f‖}
  · rw [Set.indicator_of_mem hx]; exact hx.2
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg f

/-- `boundedLpRep Ω f` is strongly measurable on `Space3` when `Ω` is measurable. -/
theorem stronglyMeasurable_boundedLpRep {E : Type*} [NormedAddCommGroup E]
    {Ω : Set Space3} (hΩ : MeasurableSet Ω) (f : Lp E ⊤ (volume.restrict Ω)) :
    StronglyMeasurable (boundedLpRep Ω f) := by
  have hf : StronglyMeasurable (f : Space3 → E) := Lp.stronglyMeasurable f
  have hS : MeasurableSet {x ∈ Ω | ‖f x‖ ≤ ‖f‖} :=
    hΩ.inter (measurableSet_le hf.norm.measurable measurable_const)
  exact hf.indicator hS

/-- `boundedLpRep Ω f` agrees almost everywhere on `Space3` with `Ω.indicator f`. -/
theorem boundedLpRep_ae_eq {E : Type*} [NormedAddCommGroup E] {Ω : Set Space3}
    (hΩ : MeasurableSet Ω) (f : Lp E ⊤ (volume.restrict Ω)) :
    boundedLpRep Ω f =ᵐ[volume] Ω.indicator (f : Space3 → E) := by
  have hbound : ∀ᵐ x ∂(volume.restrict Ω), ‖f x‖ ≤ ‖f‖ := by
    have hEss := eNorm_ae_le_eLpNormEssSup (f : Space3 → E) (volume.restrict Ω)
    have hEq : eLpNormEssSup (f : Space3 → E) (volume.restrict Ω) = ENNReal.ofReal ‖f‖ := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f), ENNReal.ofReal_toReal]
      have hnt := Lp.eLpNorm_ne_top f
      rwa [eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at hnt
    filter_upwards [hEss] with x hx
    rw [hEq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg f)] at hx
    exact hx
  have hres : boundedLpRep Ω f =ᵐ[volume.restrict Ω] f := by
    filter_upwards [ae_restrict_mem hΩ, hbound] with x hxΩ hbx
    exact Set.indicator_of_mem (⟨hxΩ, hbx⟩ : x ∈ {y ∈ Ω | ‖f y‖ ≤ ‖f‖}) _
  have hInd : Ω.indicator (boundedLpRep Ω f) =ᵐ[volume] Ω.indicator (f : Space3 → E) :=
    (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hres
  have hSelf : Ω.indicator (boundedLpRep Ω f) = boundedLpRep Ω f :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ
      exact hx (boundedLpRep_notMem f hxΩ)
  rwa [hSelf] at hInd

/-- `boundedLpRep Ω f` agrees almost everywhere on `Ω` with `f`. -/
theorem boundedLpRep_ae_eq_restrict {E : Type*} [NormedAddCommGroup E] {Ω : Set Space3}
    (hΩ : MeasurableSet Ω) (f : Lp E ⊤ (volume.restrict Ω)) :
    boundedLpRep Ω f =ᵐ[volume.restrict Ω] f :=
  (ae_eq_restrict_iff_indicator_ae_eq hΩ).mpr <| by
    have hSelf : Ω.indicator (boundedLpRep Ω f) = boundedLpRep Ω f :=
      Set.indicator_eq_self.mpr fun x hx ↦ by
        by_contra hxΩ
        exact hx (boundedLpRep_notMem f hxΩ)
    rw [hSelf]
    exact boundedLpRep_ae_eq hΩ f

/-! ### Pinhole camera geometry and frustum change-of-variables -/

/-- Pinhole camera model parameterized by optical center `origin`, orientation/extrinsic matrix
`transform`, and focal length `focal`. -/
structure PinholeCamera where
  /-- Camera center $o \in \mathbb{R}^3$. -/
  origin : Space3
  /-- Camera-to-world transformation matrix $A \in \mathbb{R}^{3 \times 3}$. -/
  transform : Matrix (Fin 3) (Fin 3) ℝ
  /-- Camera focal length $f \in \mathbb{R}$. -/
  focal : ℝ

/-- Camera ray $\gamma(t) = o + t A (u/f, -v/f, -1)^\top$ through pixel `p = (u, v)`. -/
def cameraRay (cam : PinholeCamera) (p : PixelPlane) (t : ℝ) : Space3 :=
  cam.origin + t • WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1])

/-- Definitional unfolding of `cameraRay`. -/
theorem cameraRay_def (cam : PinholeCamera) (p : PixelPlane) (t : ℝ) :
    cameraRay cam p t = cam.origin +
      t • WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1]) := by rfl

/-- Inverse frustum depth coordinate $t(x; i) = -(A^{-1}(x - o))_2$ of `x : Space3`. -/
def cameraDepth (cam : PinholeCamera) (x : Space3) : ℝ :=
  -(cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 2

/-- Definitional unfolding of `cameraDepth`. -/
theorem cameraDepth_def (cam : PinholeCamera) (x : Space3) :
    cameraDepth cam x = -(cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 2 := by rfl

/-- Continuity of `cameraDepth cam` on `Space3`. -/
theorem continuous_cameraDepth (cam : PinholeCamera) : Continuous (cameraDepth cam) := by
  let L : Space3 →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (Matrix.toLpLin 2 2 cam.transform⁻¹).toContinuousLinearMap
  exact (((ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp L).continuous.comp
    (continuous_id.sub continuous_const)).neg

/-- Inverse frustum image-plane projection $p(x; i) \in \mathbb{R}^2$ of `x : Space3`. -/
def cameraPixel (cam : PinholeCamera) (x : Space3) : PixelPlane :=
  let z := cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)
  let d := -z 2
  WithLp.toLp 2 ![cam.focal * z 0 / d, -cam.focal * z 1 / d]

/-- Definitional unfolding of `cameraPixel`. -/
theorem cameraPixel_def (cam : PinholeCamera) (x : Space3) :
    cameraPixel cam x =
      let z := cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)
      let d := -z 2
      WithLp.toLp 2 ![cam.focal * z 0 / d, -cam.focal * z 1 / d] := by
  unfold cameraPixel
  rfl

/-- Measurability of `cameraPixel cam` on `Space3`. -/
theorem measurable_cameraPixel (cam : PinholeCamera) : Measurable (cameraPixel cam) := by
  let L : Space3 →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (Matrix.toLpLin 2 2 cam.transform⁻¹).toContinuousLinearMap
  have hz (i : Fin 3) :
      Measurable fun x : Space3 ↦ (cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) i :=
    (((ContinuousLinearMap.proj (R := ℝ) i).comp L).continuous.comp
      (continuous_id.sub continuous_const)).measurable
  have hpi : Measurable fun x : Space3 ↦
      (![cam.focal * (cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 0 /
          (-(cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 2),
        -cam.focal * (cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 1 /
          (-(cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)) 2)] : Fin 2 → ℝ) := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact (measurable_const.mul (hz 0)).div (hz 2).neg
    · exact (measurable_const.mul (hz 1)).div (hz 2).neg
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.measurable.comp hpi

/-- Camera-to-point viewing displacement $x - o$. -/
def cameraViewVector (cam : PinholeCamera) (x : Space3) : Space3 :=
  x - cam.origin

/-- Unit viewing direction $(\gamma(t_{\mathrm{far}}) - \gamma(t_{\mathrm{near}})) /
\lVert \gamma(t_{\mathrm{far}}) - \gamma(t_{\mathrm{near}}) \rVert$ of a ray $\gamma$. -/
def rayUnitDir (γ : ℝ → Space3) (t_near t_far : ℝ) : Space3 :=
  (1 / ‖γ t_far - γ t_near‖) • (γ t_far - γ t_near)

private def normalizeSpace3 (v : Space3) : UnitSphere2 :=
  if hv : v = 0 then ⟨EuclideanSpace.single 2 1, by simp⟩
  else ⟨(1 / ‖v‖) • v, by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, one_div, Real.norm_eq_abs,
      abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

private lemma normalizeSpace3_pos_smul {t : ℝ} (ht : 0 < t) (v : Space3) :
    normalizeSpace3 (t • v) = normalizeSpace3 v := by
  by_cases hv : v = 0
  · simp [hv]
  · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
    simp only [normalizeSpace3, htv, hv, ↓reduceDIte]
    ext i
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, one_div, PiLp.smul_apply, smul_eq_mul,
      mul_inv]
    field_simp [ht.ne']

private lemma measurable_normalizeSpace3 : Measurable normalizeSpace3 := by
  refine Measurable.subtype_mk ?_
  have h1 : Measurable fun v : Space3 ↦
      if v = 0 then (EuclideanSpace.single 2 1 : Space3) else (1 / ‖v‖) • v := by
    refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
    exact (measurable_const.div measurable_norm).smul measurable_id
  have heq : (fun v : Space3 ↦ (normalizeSpace3 v : Space3)) =
      fun v : Space3 ↦ if v = 0 then (EuclideanSpace.single 2 1 : Space3) else (1 / ‖v‖) • v := by
    funext v
    by_cases hv : v = 0 <;> simp [normalizeSpace3, hv]
  change Measurable fun v : Space3 ↦ (normalizeSpace3 v : Space3)
  rw [heq]
  exact h1

/-- Unit viewing direction $\omega(x; i) \in \mathbb{S}^2$ from the camera origin to `x`. -/
def cameraUnitDir (cam : PinholeCamera) (x : Space3) : UnitSphere2 :=
  normalizeSpace3 (cameraViewVector cam x)

/-- Unit viewing direction $\gamma_\omega \in \mathbb{S}^2$ along pixel ray `cameraRay cam p`. -/
def cameraRayUnitDir (cam : PinholeCamera) (p : PixelPlane) : UnitSphere2 :=
  normalizeSpace3 (WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1]))

/-- Measurability of `cameraUnitDir cam` on `Space3`. -/
theorem measurable_cameraUnitDir (cam : PinholeCamera) :
    Measurable (cameraUnitDir cam) :=
  show Measurable fun x ↦ normalizeSpace3 (x - cam.origin) from
    measurable_normalizeSpace3.comp (measurable_id.sub measurable_const)

private lemma rayDirVec_ne_zero {cam : PinholeCamera} (hdet : cam.transform.det ≠ 0)
    (p : PixelPlane) :
    WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1]) ≠ 0 := by
  intro h
  have hv : cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1] = 0 :=
    congrArg WithLp.ofLp h
  have hq : ![p 0 / cam.focal, -p 1 / cam.focal, -1] = 0 := by
    have := congrArg (cam.transform⁻¹ *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at this
  have h2 := congrFun hq 2
  norm_num at h2

private lemma continuous_rayDirVec (cam : PinholeCamera) :
    Continuous fun p : PixelPlane ↦
      WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1]) := by
  have hq : Continuous fun p : PixelPlane ↦
      WithLp.toLp 2 (![p 0 / cam.focal, -p 1 / cam.focal, -1] : Fin 3 → ℝ) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_id).div_const _
    · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_id).neg.div_const _
    · exact continuous_const
  exact (Matrix.toLpLin 2 2 cam.transform).toContinuousLinearMap.continuous.comp hq

/-- Joint continuity of `(p, t) ↦ cameraRay cam p t` on `PixelPlane × ℝ`. -/
theorem continuous_cameraRay (cam : PinholeCamera) :
    Continuous fun pt : PixelPlane × ℝ ↦ cameraRay cam pt.1 pt.2 :=
  continuous_const.add (continuous_snd.smul ((continuous_rayDirVec cam).comp continuous_fst))

/-- Continuity of `cameraRayUnitDir cam` when `cam.transform.det ≠ 0`. -/
theorem continuous_cameraRayUnitDir {cam : PinholeCamera} (hdet : cam.transform.det ≠ 0) :
    Continuous (cameraRayUnitDir cam) := by
  refine continuous_induced_rng.mpr ?_
  have hnorm : ContinuousOn (fun v : Space3 ↦ (1 / ‖v‖) • v) {0}ᶜ :=
    (continuousOn_const.div continuous_norm.continuousOn fun v hv ↦
      norm_ne_zero_iff.mpr hv).smul continuousOn_id
  refine (hnorm.comp_continuous (continuous_rayDirVec cam)
    fun p ↦ rayDirVec_ne_zero hdet p).congr fun q ↦ ?_
  have hq := rayDirVec_ne_zero hdet q
  simp [Function.comp_apply, cameraRayUnitDir, normalizeSpace3, hq]

/-- For `t_near < t_far`, `0 < t`, and `x = cameraRay cam p t ≠ cam.origin`, `rayUnitDir` agrees
with `(cameraUnitDir cam x : Space3)`. -/
theorem rayUnitDir_cameraRay_eq_cameraUnitDir {cam : PinholeCamera} {p : PixelPlane}
    {t_near t_far t : ℝ} (ht_lt : t_near < t_far) (ht : 0 < t) {x : Space3}
    (hx_eq : x = cameraRay cam p t) (hx_ne : x ≠ cam.origin) :
    rayUnitDir (cameraRay cam p) t_near t_far = (cameraUnitDir cam x : Space3) := by
  set d : Space3 := WithLp.toLp 2 (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1])
  have hx_sub : cameraViewVector cam x = t • d := by
    rw [cameraViewVector, hx_eq, cameraRay_def, add_sub_cancel_left]
  have hd_ne : d ≠ 0 := by
    intro hd
    apply hx_ne
    rw [hx_eq, cameraRay_def]
    simp [d, hd]
  have hdiff : cameraRay cam p t_far - cameraRay cam p t_near = (t_far - t_near) • d := by
    simp only [cameraRay_def, d]
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  have htfn : 0 < t_far - t_near := sub_pos.mpr ht_lt
  have hnorm_diff : ‖cameraRay cam p t_far - cameraRay cam p t_near‖ = (t_far - t_near) * ‖d‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos htfn]
  rw [rayUnitDir, hnorm_diff, hdiff, smul_smul, cameraUnitDir, hx_sub,
    normalizeSpace3_pos_smul ht]
  simp only [normalizeSpace3, hd_ne, ↓reduceDIte]
  congr 1
  field_simp [htfn.ne', (norm_pos_iff.mpr hd_ne).ne']

/-- Along any positive ray parameter `0 < t`, `cameraUnitDir` equals `cameraRayUnitDir`. -/
theorem cameraUnitDir_cameraRay_eq {cam : PinholeCamera} {p : PixelPlane} {t : ℝ} (ht : 0 < t) :
    cameraUnitDir cam (cameraRay cam p t) = cameraRayUnitDir cam p := by
  rw [cameraUnitDir, cameraViewVector, cameraRay_def, add_sub_cancel_left,
    normalizeSpace3_pos_smul ht, cameraRayUnitDir]

private lemma inv_mulVec_ray_eq {cam : PinholeCamera} (hdet : cam.transform.det ≠ 0)
    (p : PixelPlane) (t : ℝ) :
    cam.transform⁻¹ *ᵥ WithLp.ofLp (cameraRay cam p t - cam.origin) =
      t • ![p 0 / cam.focal, -p 1 / cam.focal, -1] := by
  rw [cameraRay_def, add_sub_cancel_left]
  change cam.transform⁻¹ *ᵥ (t • (cam.transform *ᵥ ![p 0 / cam.focal, -p 1 / cam.focal, -1])) = _
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

/-- Inverse frustum depth recovers `t` on `cameraRay cam p t` when `det A ≠ 0`. -/
theorem cameraDepth_cameraRay {cam : PinholeCamera} (hdet : cam.transform.det ≠ 0)
    (p : PixelPlane) (t : ℝ) :
    cameraDepth cam (cameraRay cam p t) = t := by
  rw [cameraDepth_def, inv_mulVec_ray_eq hdet]
  simp

/-- Inverse frustum pixel recovers `p` on `cameraRay cam p t` when `f ≠ 0`, `det A ≠ 0`, `t ≠ 0`. -/
theorem cameraPixel_cameraRay {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) (p : PixelPlane) {t : ℝ} (ht : t ≠ 0) :
    cameraPixel cam (cameraRay cam p t) = p := by
  rw [cameraPixel_def, inv_mulVec_ray_eq hdet]
  ext i
  fin_cases i
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul, mul_neg, mul_one, neg_neg,
      Fin.isValue, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hf, ht]
    rfl
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply, smul_eq_mul, mul_neg, mul_one, neg_neg,
      neg_div, Fin.isValue, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hf, ht]
    rfl

/-- `cameraRay` inverts `(cameraPixel, cameraDepth)` whenever `cameraDepth cam x ≠ 0`. -/
theorem cameraRay_cameraPixel_cameraDepth {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {x : Space3} (hd : cameraDepth cam x ≠ 0) :
    cameraRay cam (cameraPixel cam x) (cameraDepth cam x) = x := by
  let z : Fin 3 → ℝ := cam.transform⁻¹ *ᵥ WithLp.ofLp (x - cam.origin)
  have hd_eq : cameraDepth cam x = -z 2 := rfl
  have hq : cameraDepth cam x •
      ![(cameraPixel cam x) 0 / cam.focal, -(cameraPixel cam x) 1 / cam.focal, -1] = z := by
    ext i
    fin_cases i
    · simp only [cameraPixel_def, PiLp.toLp_apply, Matrix.cons_val_zero, Pi.smul_apply,
        smul_eq_mul, Fin.isValue]
      change cameraDepth cam x * (cam.focal * z 0 / cameraDepth cam x / cam.focal) = z 0
      field_simp [hf, hd]
    · simp only [cameraPixel_def, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.smul_apply, smul_eq_mul, Fin.isValue]
      change cameraDepth cam x * (-( -cam.focal * z 1 / cameraDepth cam x) / cam.focal) = z 1
      field_simp [hf, hd]
    · change cameraDepth cam x * (-1) = z 2
      rw [hd_eq]
      ring
  rw [cameraRay_def]
  have hvec : WithLp.toLp 2 (cam.transform *ᵥ
      (cameraDepth cam x • ![cameraPixel cam x 0 / cam.focal,
        -cameraPixel cam x 1 / cam.focal, -1])) = x - cam.origin := by
    rw [hq]
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, WithLp.toLp_ofLp]
  rw [Matrix.mulVec_smul, WithLp.toLp_smul] at hvec
  rw [hvec, add_sub_cancel]

/-- For `0 < cameraDepth cam x`, `cameraUnitDir cam x = cameraRayUnitDir cam (cameraPixel cam x)`.
-/
theorem cameraUnitDir_eq_cameraRayUnitDir_cameraPixel {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {x : Space3} (hd : 0 < cameraDepth cam x) :
    cameraUnitDir cam x = cameraRayUnitDir cam (cameraPixel cam x) := by
  have hrec := cameraRay_cameraPixel_cameraDepth hf hdet hd.ne'
  conv_lhs => rw [← hrec]
  exact cameraUnitDir_cameraRay_eq hd

private def frustumMap (cam : PinholeCamera) (y : Space3) : Space3 :=
  cameraRay cam (WithLp.toLp 2 ![y 0, y 1]) (y 2)

private def frustumJacobianMatrix (cam : PinholeCamera) (y : Space3) : Matrix (Fin 3) (Fin 3) ℝ :=
  cam.transform * Matrix.of ![![y 2 / cam.focal, 0, y 0 / cam.focal],
    ![0, -y 2 / cam.focal, -y 1 / cam.focal], ![0, 0, -1]]

private def frustumFDeriv (cam : PinholeCamera) (y : Space3) : Space3 →L[ℝ] Space3 :=
  (Matrix.toEuclideanLin (frustumJacobianMatrix cam y)).toContinuousLinearMap

private lemma det_frustumFDeriv (cam : PinholeCamera) (y : Space3) :
    (frustumFDeriv cam y).det = cam.transform.det * (y 2 ^ 2 / cam.focal ^ 2) := by
  unfold frustumFDeriv frustumJacobianMatrix
  rw [LinearMap.det_toContinuousLinearMap, Matrix.toEuclideanLin, LinearMap.det_toLpLin,
    Matrix.det_mul]
  congr 1
  rw [Matrix.det_fin_three]
  simp
  ring

private lemma hasFDerivAt_frustumMap (cam : PinholeCamera) (y : Space3) :
    HasFDerivAt (frustumMap cam) (frustumFDeriv cam y) y := by
  let proj : Fin 3 → (Space3 →L[ℝ] ℝ) := fun i ↦
    (ContinuousLinearMap.proj i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  have hproj (i : Fin 3) : HasFDerivAt (fun x : Space3 ↦ x i) (proj i) y :=
    (proj i).hasFDerivAt
  have h0 : HasFDerivAt (fun x : Space3 ↦ x 2 * (cam.focal⁻¹ * x 0))
      (y 2 • (cam.focal⁻¹ • proj 0) + (cam.focal⁻¹ * y 0) • proj 2) y :=
    (hproj 2).mul ((hproj 0).const_smul cam.focal⁻¹)
  have h1 : HasFDerivAt (fun x : Space3 ↦ x 2 * (-cam.focal⁻¹ * x 1))
      (y 2 • ((-cam.focal⁻¹) • proj 1) + (-cam.focal⁻¹ * y 1) • proj 2) y :=
    (hproj 2).mul ((hproj 1).const_smul (-cam.focal⁻¹))
  have h2 : HasFDerivAt (fun x : Space3 ↦ -x 2) (-(proj 2)) y :=
    (hproj 2).neg
  have hq : HasFDerivAt
      (fun x : Space3 ↦ ![x 2 * (cam.focal⁻¹ * x 0), x 2 * (-cam.focal⁻¹ * x 1), -x 2])
      (ContinuousLinearMap.pi fun i ↦ match i with
        | 0 => y 2 • (cam.focal⁻¹ • proj 0) + (cam.focal⁻¹ * y 0) • proj 2
        | 1 => y 2 • ((-cam.focal⁻¹) • proj 1) + (-cam.focal⁻¹ * y 1) • proj 2
        | 2 => -(proj 2)) y := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  let Lmul : (Fin 3 → ℝ) →L[ℝ] Space3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' cam.transform))
  have hMain := (Lmul.hasFDerivAt.comp y hq).const_add cam.origin
  convert hMain using 1
  · ext x j
    simp [frustumMap, cameraRay, Lmul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      div_eq_inv_mul]
    ring
  · ext h j
    simp [frustumFDeriv, frustumJacobianMatrix, Matrix.toEuclideanLin, proj, Lmul,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_inv_mul]
    ring

private def frustumInvMap (cam : PinholeCamera) (x : Space3) : Space3 :=
  WithLp.toLp 2 ![(cameraPixel cam x) 0, (cameraPixel cam x) 1, cameraDepth cam x]

private lemma frustumInvMap_frustumMap {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {y : Space3} (hy : y 2 ≠ 0) :
    frustumInvMap cam (frustumMap cam y) = y := by
  have hp := cameraPixel_cameraRay hf hdet (WithLp.toLp 2 ![y 0, y 1]) hy
  have hd := cameraDepth_cameraRay hdet (WithLp.toLp 2 ![y 0, y 1]) (y 2)
  dsimp only [frustumInvMap, frustumMap]
  rw [hp, hd]
  ext i
  fin_cases i <;> simp

private lemma differentiableOn_frustumInvMap {cam : PinholeCamera} :
    DifferentiableOn ℝ (frustumInvMap cam) {x : Space3 | 0 < cameraDepth cam x} := by
  intro x hx
  let hlin : Space3 →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (Matrix.toLpLin 2 2 cam.transform⁻¹).toContinuousLinearMap
  have hcoord_diff (i : Fin 3) : DifferentiableAt ℝ
      (fun w : Space3 ↦ (cam.transform⁻¹ *ᵥ WithLp.ofLp (w - cam.origin)) i) x := by
    have hsub : DifferentiableAt ℝ (fun w : Space3 ↦ w - cam.origin) x :=
      differentiableAt_id.sub_const _
    exact ((ContinuousLinearMap.proj (R := ℝ) i).comp hlin).differentiableAt.comp x hsub
  have hd_diff : DifferentiableAt ℝ (cameraDepth cam) x := (hcoord_diff 2).neg
  have hd_ne : cameraDepth cam x ≠ 0 := hx.ne'
  have hp0 : DifferentiableAt ℝ (fun w : Space3 ↦ (cameraPixel cam w) 0) x := by
    change DifferentiableAt ℝ (fun w : Space3 ↦
      cam.focal * (cam.transform⁻¹ *ᵥ WithLp.ofLp (w - cam.origin)) 0 / cameraDepth cam w) x
    simpa only [div_eq_mul_inv] using
      ((hcoord_diff 0).const_mul _).fun_mul (hd_diff.fun_inv hd_ne)
  have hp1 : DifferentiableAt ℝ (fun w : Space3 ↦ (cameraPixel cam w) 1) x := by
    change DifferentiableAt ℝ (fun w : Space3 ↦
      -cam.focal * (cam.transform⁻¹ *ᵥ WithLp.ofLp (w - cam.origin)) 1 / cameraDepth cam w) x
    simpa only [div_eq_mul_inv] using
      ((hcoord_diff 1).const_mul _).fun_mul (hd_diff.fun_inv hd_ne)
  have hpi : DifferentiableAt ℝ
      (fun w : Space3 ↦ ![(cameraPixel cam w) 0, (cameraPixel cam w) 1, cameraDepth cam w]) x := by
    rw [differentiableAt_pi]
    intro i; fin_cases i <;> [exact hp0; exact hp1; exact hd_diff]
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt.comp x
    hpi).differentiableWithinAt

private def planeTimeEquiv : WithLp 2 (PixelPlane × ℝ) ≃ₗᵢ[ℝ] Space3 where
  toFun z := WithLp.toLp 2 ![(WithLp.ofLp z).1 0, (WithLp.ofLp z).1 1, (WithLp.ofLp z).2]
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 ![y 0, y 1], y 2)
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv z := by
    apply (WithLp.equiv 2 (PixelPlane × ℝ)).injective
    apply Prod.ext
    · ext i; fin_cases i <;> simp
    · simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

private def planeTimeMeas : PixelPlane × ℝ ≃ᵐ Space3 :=
  (MeasurableEquiv.toLp 2 (PixelPlane × ℝ)).trans planeTimeEquiv.toMeasurableEquiv

private lemma measurePreserving_planeTimeMeas :
    @MeasurePreserving (PixelPlane × ℝ) Space3 inferInstance inferInstance
      planeTimeMeas volume volume :=
  (WithLp.volume_preserving_toLp PixelPlane ℝ).trans planeTimeEquiv.measurePreserving

private lemma frustumMap_planeTimeMeas (cam : PinholeCamera) (p : PixelPlane) (t : ℝ) :
    frustumMap cam (planeTimeMeas (p, t)) = cameraRay cam p t := by
  have hp : WithLp.toLp 2 ![(planeTimeMeas (p, t)) 0, (planeTimeMeas (p, t)) 1] = p := by
    ext i; fin_cases i <;> rfl
  have ht : (planeTimeMeas (p, t)) 2 = t := rfl
  rw [frustumMap, hp, ht]

private lemma continuous_frustumMap (cam : PinholeCamera) : Continuous (frustumMap cam) := by
  have hp : Continuous fun y : Space3 ↦
      WithLp.toLp 2 (cam.transform *ᵥ ![y 0 / cam.focal, -y 1 / cam.focal, -1]) := by
    have hq : Continuous fun y : Space3 ↦
        WithLp.toLp 2 (![y 0 / cam.focal, -y 1 / cam.focal, -1] : Fin 3 → ℝ) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp ?_
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_id).div_const _
      · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_id).neg.div_const _
      · exact continuous_const
    exact (Matrix.toLpLin 2 2 cam.transform).toContinuousLinearMap.continuous.comp hq
  exact continuous_const.add ((PiLp.continuous_apply 2 _ 2).smul hp)

/-- Preimage of any `volume`-null set in `Space3` under `cameraRay` is null for the product
measure `volume.prod (volume.restrict (Set.Icc t_near t_far))`. -/
theorem volume_frustum_preimage_eq_zero {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    {N : Set Space3} (hN : volume N = 0) :
    (volume.prod (volume.restrict (Set.Icc t_near t_far)))
      {pt : PixelPlane × ℝ | cameraRay cam pt.1 pt.2 ∈ N} = 0 := by
  obtain ⟨N', hNN', hN'meas, hN'null⟩ := exists_measurable_superset_of_null hN
  let S : Set Space3 := {y : Space3 | y 2 ∈ Set.Icc t_near t_far}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 2).measurable
  have hfrustum_meas : Measurable (frustumMap cam) := (continuous_frustumMap cam).measurable
  have hImg_sub : S ∩ frustumMap cam ⁻¹' N' ⊆
      frustumInvMap cam '' (N' ∩ {x : Space3 | 0 < cameraDepth cam x}) := by
    intro y ⟨hyS, hyN⟩
    refine ⟨frustumMap cam y, ⟨hyN, ?_⟩, ?_⟩
    · simp only [frustumMap, Set.mem_ofPred_eq, cameraDepth_cameraRay hdet]
      exact lt_of_lt_of_le ht_near hyS.1
    · exact frustumInvMap_frustumMap hf hdet (lt_of_lt_of_le ht_near hyS.1).ne'
  have hNullImg : volume (S ∩ frustumMap cam ⁻¹' N') = 0 := by
    refine measure_mono_null hImg_sub ?_
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiableOn_frustumInvMap.mono Set.inter_subset_right)
      (measure_mono_null Set.inter_subset_left hN'null)
  have hpre : planeTimeMeas ⁻¹' (S ∩ frustumMap cam ⁻¹' N') =
      (Set.univ ×ˢ Set.Icc t_near t_far) ∩
        {pt : PixelPlane × ℝ | cameraRay cam pt.1 pt.2 ∈ N'} := by
    ext ⟨p, t⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, frustumMap_planeTimeMeas,
      Set.mem_prod, Set.mem_univ, true_and, S]
    rfl
  have hProdNull : (volume : Measure (PixelPlane × ℝ))
      ((Set.univ ×ˢ Set.Icc t_near t_far) ∩
        {pt : PixelPlane × ℝ | cameraRay cam pt.1 pt.2 ∈ N'}) = 0 := by
    rw [← hpre, measurePreserving_planeTimeMeas.measure_preimage
      (hS_meas.inter (hN'meas.preimage hfrustum_meas)).nullMeasurableSet]
    exact hNullImg
  have hSub : {pt : PixelPlane × ℝ | cameraRay cam pt.1 pt.2 ∈ N} ⊆
      {pt : PixelPlane × ℝ | cameraRay cam pt.1 pt.2 ∈ N'} :=
    fun _ h ↦ hNN' h
  refine measure_mono_null hSub ?_
  rw [← Measure.restrict_univ (μ := (volume : Measure PixelPlane)), Measure.prod_restrict,
    Measure.restrict_apply]
  · rw [Set.inter_comm]
    exact hProdNull
  · exact hN'meas.preimage (continuous_cameraRay cam).measurable

/-- Almost-everywhere transfer from `Space3` volume to almost every pixel ray `cameraRay cam p'`. -/
theorem ae_ray_of_ae_space3 {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    {P : Space3 → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ p' ∂volume, ∀ᵐ s ∂(volume.restrict (Set.Icc t_near t_far)),
      P (cameraRay cam p' s) := by
  have hProd : ∀ᵐ pt ∂(volume.prod (volume.restrict (Set.Icc t_near t_far))),
      P (cameraRay cam pt.1 pt.2) := by
    rw [ae_iff] at hP ⊢
    exact volume_frustum_preimage_eq_zero hf hdet ht_near hP
  exact Measure.ae_ae_of_ae_prod hProd

/-- If `P p'` holds for `volume`-almost every pixel `p' : PixelPlane`, then for `volume`-almost
every `x : Space3` with `cameraDepth cam x ∈ Set.Icc t_near t_far`, `P (cameraPixel cam x)` holds.
-/
theorem ae_frustum_of_ae_pixel {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    {P : PixelPlane → Prop} (hP : ∀ᵐ p' ∂volume, P p') :
    ∀ᵐ x ∂volume, cameraDepth cam x ∈ Set.Icc t_near t_far → P (cameraPixel cam x) := by
  rw [ae_iff] at hP ⊢
  obtain ⟨E', hEE', hE'meas, hE'null⟩ := exists_measurable_superset_of_null hP
  let Q : Set (PixelPlane × ℝ) := E' ×ˢ Set.Icc t_near t_far
  have hQ_meas : MeasurableSet Q := hE'meas.prod measurableSet_Icc
  have hQ_null : (volume : Measure (PixelPlane × ℝ)) Q = 0 := by
    change (volume.prod (volume : Measure ℝ)) (E' ×ˢ Set.Icc t_near t_far) = 0
    rw [Measure.prod_prod, hE'null, zero_mul]
  let M : Set Space3 := planeTimeMeas '' Q
  have hM_null : volume M = 0 := by
    have hpre : planeTimeMeas.symm ⁻¹' Q = M := by
      ext y
      constructor
      · intro hy
        exact ⟨planeTimeMeas.symm y, hy, planeTimeMeas.apply_symm_apply y⟩
      · rintro ⟨z, hz, rfl⟩
        simpa using hz
    rw [← hpre, measurePreserving_planeTimeMeas.symm.measure_preimage hQ_meas.nullMeasurableSet]
    exact hQ_null
  have hSub : {x : Space3 | ¬(cameraDepth cam x ∈ Set.Icc t_near t_far → P (cameraPixel cam x))} ⊆
      frustumMap cam '' M := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
    rcases hx with ⟨hxIcc, hnP⟩
    have hd_ne : cameraDepth cam x ≠ 0 := (lt_of_lt_of_le ht_near hxIcc.1).ne'
    refine ⟨planeTimeMeas (cameraPixel cam x, cameraDepth cam x),
      ⟨(cameraPixel cam x, cameraDepth cam x), ⟨hEE' hnP, hxIcc⟩, rfl⟩, ?_⟩
    rw [frustumMap_planeTimeMeas]
    exact cameraRay_cameraPixel_cameraDepth hf hdet hd_ne
  refine measure_mono_null hSub ?_
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun y _ ↦ (hasFDerivAt_frustumMap cam y).differentiableAt.differentiableWithinAt) hM_null

/-- Integrability transfer between pixel-time frustum coordinates and $\mathbb{R}^3$ volume. -/
theorem camera_frustum_integrable_iff {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    (p_ij : PixelPlane) (k_tilde : PixelPlane → ℝ) (g : Space3 → ℝ) :
    Integrable (fun pt : PixelPlane × ℝ ↦ g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij))
        (volume.prod (volume.restrict (Set.Icc t_near t_far))) ↔
      Integrable (fun x : Space3 ↦
        (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / (cameraDepth cam x) ^ 2)
            (cameraDepth cam x) *
          g x * k_tilde (cameraPixel cam x - p_ij)) volume := by
  let S : Set Space3 := {y : Space3 | y 2 ∈ Set.Icc t_near t_far}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 2).measurable
  have hInj : Set.InjOn (frustumMap cam) S := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h1 : y₁ 2 ≠ 0 := (lt_of_lt_of_le ht_near hy₁.1).ne'
    have h2 : y₂ 2 ≠ 0 := (lt_of_lt_of_le ht_near hy₂.1).ne'
    have := congrArg (frustumInvMap cam) heq
    rwa [frustumInvMap_frustumMap hf hdet h1, frustumInvMap_frustumMap hf hdet h2] at this
  have hImg : frustumMap cam '' S = {x : Space3 | cameraDepth cam x ∈ Set.Icc t_near t_far} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      dsimp only [frustumMap]
      rwa [Set.mem_ofPred_eq, cameraDepth_cameraRay hdet]
    · intro hx
      refine ⟨frustumInvMap cam x, ?_, ?_⟩
      · simpa [S, frustumInvMap] using hx
      · have hd_ne : cameraDepth cam x ≠ 0 := (lt_of_lt_of_le ht_near hx.1).ne'
        have hp_eq : WithLp.toLp 2 ![(cameraPixel cam x) 0, (cameraPixel cam x) 1] =
            cameraPixel cam x := by
          ext i; fin_cases i <;> rfl
        dsimp only [frustumMap, frustumInvMap]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Fin.isValue, Function.comp_apply,
          Fin.succ_zero_eq_one]
        rw [hp_eq]
        exact cameraRay_cameraPixel_cameraDepth hf hdet hd_ne
  let h : Space3 → ℝ := fun x ↦
    (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / (cameraDepth cam x) ^ 2)
      (cameraDepth cam x) * g x * k_tilde (cameraPixel cam x - p_ij)
  have hJac := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas
    (fun y _ ↦ (hasFDerivAt_frustumMap cam y).hasFDerivWithinAt) hInj h
  have hSupport : IntegrableOn h (frustumMap cam '' S) volume ↔ Integrable h volume := by
    rw [hImg, integrableOn_iff_integrable_of_support_subset]
    intro x hx
    contrapose hx
    have hx' : cameraDepth cam x ∉ Set.Icc t_near t_far := hx
    simp only [Function.mem_support, ne_eq, not_not, h]
    rw [Set.indicator_of_notMem hx']
    simp
  have hLHS : Integrable
      (fun pt : PixelPlane × ℝ ↦ g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij))
      (volume.prod (volume.restrict (Set.Icc t_near t_far))) ↔
      IntegrableOn (fun y : Space3 ↦
        |(frustumFDeriv cam y).det| * h (frustumMap cam y)) S volume := by
    have hProdSet :
        (volume.prod (volume.restrict (Set.Icc t_near t_far))) =
          (((volume : Measure PixelPlane).prod (volume : Measure ℝ)).restrict
            (Set.univ ×ˢ Set.Icc t_near t_far)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hPreSet : planeTimeMeas ⁻¹' S = Set.univ ×ˢ Set.Icc t_near t_far := by
      ext ⟨p, t⟩; simp [S, planeTimeMeas, planeTimeEquiv]
    have hScale :
        IntegrableOn (fun y : Space3 ↦
          |(frustumFDeriv cam y).det| * h (frustumMap cam y)) S volume ↔
        IntegrableOn (fun y : Space3 ↦
          g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij)) S volume := by
      have hc_ne : |cam.transform.det| / cam.focal ^ 2 ≠ 0 :=
        div_ne_zero (abs_ne_zero.mpr hdet) (pow_ne_zero 2 hf)
      have hCongr : Set.EqOn
          (fun y : Space3 ↦ |(frustumFDeriv cam y).det| * h (frustumMap cam y))
          (fun y : Space3 ↦ (|cam.transform.det| / cam.focal ^ 2) *
            (g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij))) S := by
        intro y hy
        have hy_mem : y 2 ∈ Set.Icc t_near t_far := hy
        have hy_pos : 0 < y 2 := lt_of_lt_of_le ht_near hy_mem.1
        dsimp only [h]
        rw [det_frustumFDeriv, abs_mul, abs_div, abs_sq, abs_sq]
        have hd_eq : cameraDepth cam (frustumMap cam y) = y 2 := by
          dsimp only [frustumMap]; exact cameraDepth_cameraRay hdet _ _
        have hp_eq : cameraPixel cam (frustumMap cam y) = WithLp.toLp 2 ![y 0, y 1] := by
          dsimp only [frustumMap]; exact cameraPixel_cameraRay hf hdet _ hy_pos.ne'
        rw [hd_eq, hp_eq, Set.indicator_of_mem hy_mem]
        field_simp [hf, hy_pos.ne']
      rw [integrableOn_congr_fun hCongr hS_meas]
      exact ⟨fun hi ↦ (hi.const_mul (|cam.transform.det| / cam.focal ^ 2)⁻¹).congr
        (Eventually.of_forall fun y ↦ inv_mul_cancel_left₀ hc_ne _),
        fun hi ↦ hi.const_mul _⟩
    let F : Space3 → ℝ := fun y ↦
      g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij)
    have hPull : IntegrableOn (F ∘ planeTimeMeas) (planeTimeMeas ⁻¹' S)
        (volume : Measure (PixelPlane × ℝ)) ↔ IntegrableOn F S volume :=
      measurePreserving_planeTimeMeas.integrableOn_comp_preimage planeTimeMeas.measurableEmbedding
    rw [hScale, hProdSet]
    change IntegrableOn _ (Set.univ ×ˢ Set.Icc t_near t_far)
      (volume : Measure (PixelPlane × ℝ)) ↔ IntegrableOn F S volume
    rw [← hPreSet, ← hPull]
    refine integrableOn_congr_fun (fun pt _ ↦ ?_)
      (hS_meas.preimage measurePreserving_planeTimeMeas.measurable)
    dsimp only [F, Function.comp_apply]
    rw [frustumMap_planeTimeMeas]
    have hp_pt : WithLp.toLp 2 ![(planeTimeMeas pt) 0, (planeTimeMeas pt) 1] = pt.1 := by
      ext i; fin_cases i <;> rfl
    rw [hp_pt]
  exact hLHS.trans (hJac.symm.trans hSupport)

/-- Camera frustum change-of-variables lemma: transforms the pixel-ray integral over
`PixelPlane × [t_near, t_far]` into a weighted volumetric integral over $\mathbb{R}^3$. -/
theorem camera_frustum_integral_eq {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    (p_ij : PixelPlane) (k_tilde : PixelPlane → ℝ) (g : Space3 → ℝ)
    (hint : Integrable (fun pt : PixelPlane × ℝ ↦
      g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij))
      (volume.prod (volume.restrict (Set.Icc t_near t_far)))) :
    ∫ p' : PixelPlane, (∫ t in Set.Icc t_near t_far, g (cameraRay cam p' t)) *
        k_tilde (p' - p_ij) =
      (cam.focal ^ 2 / |cam.transform.det|) *
        ∫ x : Space3,
          (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / (cameraDepth cam x) ^ 2)
              (cameraDepth cam x) *
            g x * k_tilde (cameraPixel cam x - p_ij) := by
  let S : Set Space3 := {y : Space3 | y 2 ∈ Set.Icc t_near t_far}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 2).measurable
  have hInj : Set.InjOn (frustumMap cam) S := fun y₁ hy₁ y₂ hy₂ heq ↦ by
    have h1 : y₁ 2 ≠ 0 := (lt_of_lt_of_le ht_near hy₁.1).ne'
    have h2 : y₂ 2 ≠ 0 := (lt_of_lt_of_le ht_near hy₂.1).ne'
    have := congrArg (frustumInvMap cam) heq
    rwa [frustumInvMap_frustumMap hf hdet h1, frustumInvMap_frustumMap hf hdet h2] at this
  have hImg : frustumMap cam '' S = {x : Space3 | cameraDepth cam x ∈ Set.Icc t_near t_far} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      dsimp only [frustumMap]
      rwa [Set.mem_ofPred_eq, cameraDepth_cameraRay hdet]
    · intro hx
      refine ⟨frustumInvMap cam x, ?_, ?_⟩
      · simpa [S, frustumInvMap] using hx
      · have hd_ne : cameraDepth cam x ≠ 0 := (lt_of_lt_of_le ht_near hx.1).ne'
        have hp_eq : WithLp.toLp 2 ![(cameraPixel cam x) 0, (cameraPixel cam x) 1] =
            cameraPixel cam x := by
          ext i; fin_cases i <;> rfl
        dsimp only [frustumMap, frustumInvMap]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Fin.isValue, Function.comp_apply,
          Fin.succ_zero_eq_one]
        rw [hp_eq]
        exact cameraRay_cameraPixel_cameraDepth hf hdet hd_ne
  let h : Space3 → ℝ := fun x ↦
    (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / (cameraDepth cam x) ^ 2)
      (cameraDepth cam x) * g x * k_tilde (cameraPixel cam x - p_ij)
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
    (fun y _ ↦ (hasFDerivAt_frustumMap cam y).hasFDerivWithinAt) hInj h
  have hLHS_fub :
      ∫ p' : PixelPlane, (∫ t in Set.Icc t_near t_far, g (cameraRay cam p' t)) *
          k_tilde (p' - p_ij) =
        ∫ pt : PixelPlane × ℝ, g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij)
          ∂(volume.prod (volume.restrict (Set.Icc t_near t_far))) := by
    rw [integral_prod _ hint]
    refine integral_congr_ae (Eventually.of_forall fun p' ↦ ?_)
    exact (integral_mul_const _ _).symm
  have hProd_eq :
      ∫ pt : PixelPlane × ℝ, g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij)
          ∂(volume.prod (volume.restrict (Set.Icc t_near t_far))) =
        ∫ y in S, g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij) := by
    have hProdSet :
        (volume.prod (volume.restrict (Set.Icc t_near t_far))) =
          (((volume : Measure PixelPlane).prod (volume : Measure ℝ)).restrict
            (Set.univ ×ˢ Set.Icc t_near t_far)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    have hPreSet : planeTimeMeas ⁻¹' S = Set.univ ×ˢ Set.Icc t_near t_far := by
      ext ⟨p, t⟩; simp [S, planeTimeMeas, planeTimeEquiv]
    let F : Space3 → ℝ := fun y ↦
      g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij)
    rw [hProdSet]
    change ∫ pt in Set.univ ×ˢ Set.Icc t_near t_far,
      g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij)
      ∂(volume : Measure (PixelPlane × ℝ)) = ∫ y in S, F y
    rw [← hPreSet]
    have hCongr : ∫ pt in planeTimeMeas ⁻¹' S,
        g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij)
        ∂(volume : Measure (PixelPlane × ℝ)) =
        ∫ pt in planeTimeMeas ⁻¹' S, F (planeTimeMeas pt)
        ∂(volume : Measure (PixelPlane × ℝ)) := by
      refine setIntegral_congr_fun (hS_meas.preimage planeTimeMeas.measurable) fun pt _ ↦ ?_
      dsimp only [F]
      rw [frustumMap_planeTimeMeas]
      have hp_pt : WithLp.toLp 2 ![(planeTimeMeas pt) 0, (planeTimeMeas pt) 1] = pt.1 := by
        ext i; fin_cases i <;> rfl
      rw [hp_pt]
    rw [hCongr, measurePreserving_planeTimeMeas.setIntegral_preimage_emb
      planeTimeMeas.measurableEmbedding F S]
  have hScale :
      ∫ y in S, |(frustumFDeriv cam y).det| * h (frustumMap cam y) =
        (|cam.transform.det| / cam.focal ^ 2) *
          ∫ y in S, g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hS_meas fun y hy ↦ ?_
    have hy_mem : y 2 ∈ Set.Icc t_near t_far := hy
    have hy_pos : 0 < y 2 := lt_of_lt_of_le ht_near hy_mem.1
    dsimp only [h]
    rw [det_frustumFDeriv, abs_mul, abs_div, abs_sq, abs_sq]
    have hd_eq : cameraDepth cam (frustumMap cam y) = y 2 := by
      dsimp only [frustumMap]; exact cameraDepth_cameraRay hdet _ _
    have hp_eq : cameraPixel cam (frustumMap cam y) = WithLp.toLp 2 ![y 0, y 1] := by
      dsimp only [frustumMap]; exact cameraPixel_cameraRay hf hdet _ hy_pos.ne'
    rw [hd_eq, hp_eq, Set.indicator_of_mem hy_mem]
    field_simp [hf, hy_pos.ne']
  have hCompl : ∫ x in frustumMap cam '' S, h x = ∫ x : Space3, h x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [hImg] at hx
    have hx' : cameraDepth cam x ∉ Set.Icc t_near t_far := hx
    dsimp only [h]
    rw [Set.indicator_of_notMem hx']
    simp
  rw [hLHS_fub, hProd_eq]
  have h_eq := hCompl.symm.trans (hJac.trans hScale)
  have hconst : (cam.focal ^ 2 / |cam.transform.det|) * (|cam.transform.det| / cam.focal ^ 2) = 1 :=
    by field_simp [hf, abs_ne_zero.mpr hdet]
  calc ∫ y in S, g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij)
      = (cam.focal ^ 2 / |cam.transform.det|) *
          ((|cam.transform.det| / cam.focal ^ 2) *
            ∫ y in S, g (frustumMap cam y) * k_tilde (WithLp.toLp 2 ![y 0, y 1] - p_ij)) := by
          rw [← mul_assoc, hconst, one_mul]
    _ = (cam.focal ^ 2 / |cam.transform.det|) * ∫ x : Space3, h x := by
          rw [← h_eq]

/-! ### Volumetric rendering, antialiased rendering, and photometric loss -/

/-- Optical transmittance $T_\sigma(t; \gamma) = \exp(-\int_{t_{\mathrm{near}}}^t \sigma(\gamma(s))
\,\mathrm{d}s)$ along a ray $\gamma$. -/
def transmittance (σ : Space3 → ℝ) (γ : ℝ → Space3) (t_near t : ℝ) : ℝ :=
  Real.exp (- ∫ s in Set.Icc t_near t, σ (γ s))

/-- Definitional unfolding of `transmittance`. -/
theorem transmittance_def (σ : Space3 → ℝ) (γ : ℝ → Space3) (t_near t : ℝ) :
    transmittance σ γ t_near t = Real.exp (- ∫ s in Set.Icc t_near t, σ (γ s)) := by
  unfold transmittance
  rfl

/-- Prefix volumetric color integral $R_{\sigma, c}^{[t_{\mathrm{near}}, t]}(\gamma)$ without the
background term. -/
def prefixVolumeRender {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (t_near t : ℝ)
    (γ : ℝ → Space3) (ω : UnitSphere2) : RGBVec :=
  WithLp.toLp 2 fun k : Fin 3 ↦
    ∫ s in Set.Icc t_near t, transmittance σ γ t_near s * σ (γ s) * ((c (γ s) k : HS) ω)

/-- Component evaluation of `prefixVolumeRender`. -/
@[simp, grind =]
theorem prefixVolumeRender_apply {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (t_near t : ℝ)
    (γ : ℝ → Space3) (ω : UnitSphere2) (k : Fin 3) :
    prefixVolumeRender σ c t_near t γ ω k =
      ∫ s in Set.Icc t_near t, transmittance σ γ t_near s * σ (γ s) * ((c (γ s) k : HS) ω) := by
  unfold prefixVolumeRender
  rfl

/-- Full volumetric ray rendering $R_{\sigma, c}(\gamma) = R_{\sigma, c}^{[t_{\mathrm{near}},
t_{\mathrm{far}}]}(\gamma) + T_\sigma(t_{\mathrm{far}}; \gamma)\,b$. -/
def volumeRender {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (b : RGBVec)
    (t_near t_far : ℝ) (γ : ℝ → Space3) (ω : UnitSphere2) : RGBVec :=
  prefixVolumeRender σ c t_near t_far γ ω + transmittance σ γ t_near t_far • b

/-- Definitional unfolding of `volumeRender`. -/
theorem volumeRender_def {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (b : RGBVec)
    (t_near t_far : ℝ) (γ : ℝ → Space3) (ω : UnitSphere2) :
    volumeRender σ c b t_near t_far γ ω =
      prefixVolumeRender σ c t_near t_far γ ω + transmittance σ γ t_near t_far • b := by
  unfold volumeRender
  rfl

/-- Component evaluation of `volumeRender`. -/
@[simp, grind =]
theorem volumeRender_apply {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (b : RGBVec)
    (t_near t_far : ℝ) (γ : ℝ → Space3) (ω : UnitSphere2) (k : Fin 3) :
    volumeRender σ c b t_near t_far γ ω k =
      prefixVolumeRender σ c t_near t_far γ ω k + transmittance σ γ t_near t_far * b k := by
  rw [volumeRender_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

/-- Antialiased pixel rendering $\widetilde{R}_{\sigma, c}(p) =
\iint R_{\sigma, c}(\gamma_{p'})\,\widetilde{k}(p' - p)\,\mathrm{d}p'$ for a pinhole camera. -/
def antialiasedRender {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (cam : PinholeCamera) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    (t_near t_far : ℝ) (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (p : PixelPlane) :
    RGBVec :=
  ∫ p' : PixelPlane,
    k_tilde (p' - p) •
      volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p')

/-- Definitional unfolding of `antialiasedRender`. -/
theorem antialiasedRender_def {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] (cam : PinholeCamera) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    (t_near t_far : ℝ) (σ : Space3 → ℝ) (c : Space3 → RGBSpherical HS) (p : PixelPlane) :
    antialiasedRender cam k_tilde b t_near t_far σ c p =
      ∫ p' : PixelPlane,
        k_tilde (p' - p) •
          volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') := by rfl

/-- Almost-everywhere invariance of `antialiasedRender` under $L^2 / L^\infty$ equivalence on a
measurable domain $\Omega$: if $\sigma_1 = \sigma_2$ and $c_1 = c_2$ almost everywhere on $\Omega$
and fields vanish outside $\Omega$, then `antialiasedRender` agrees identically at every pixel. -/
theorem antialiasedRender_congr_ae {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] {Ω : Set Space3} (hΩ : MeasurableSet Ω) {cam : PinholeCamera}
    (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near) {σ₁ σ₂ : Space3 → ℝ}
    {c₁ c₂ : Space3 → RGBSpherical HS} (hσ : σ₁ =ᵐ[volume.restrict Ω] σ₂)
    (hc : c₁ =ᵐ[volume.restrict Ω] c₂) (p : PixelPlane) :
    antialiasedRender cam k_tilde b t_near t_far (Ω.indicator σ₁) (Ω.indicator c₁) p =
      antialiasedRender cam k_tilde b t_near t_far (Ω.indicator σ₂) (Ω.indicator c₂) p := by
  have hσ_vol : Ω.indicator σ₁ =ᵐ[volume] Ω.indicator σ₂ :=
    (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hσ
  have hc_vol : Ω.indicator c₁ =ᵐ[volume] Ω.indicator c₂ :=
    (ae_eq_restrict_iff_indicator_ae_eq hΩ).mp hc
  have hray_σ : ∀ᵐ p' ∂volume, ∀ᵐ s ∂(volume.restrict (Set.Icc t_near t_far)),
      Ω.indicator σ₁ (cameraRay cam p' s) = Ω.indicator σ₂ (cameraRay cam p' s) :=
    ae_ray_of_ae_space3 hf hdet ht_near hσ_vol
  have hray_c : ∀ᵐ p' ∂volume, ∀ᵐ s ∂(volume.restrict (Set.Icc t_near t_far)),
      Ω.indicator c₁ (cameraRay cam p' s) = Ω.indicator c₂ (cameraRay cam p' s) :=
    ae_ray_of_ae_space3 hf hdet ht_near hc_vol
  refine integral_congr_ae ?_
  filter_upwards [hray_σ, hray_c] with p' hpσ hpc
  have hT_eq : ∀ t ∈ Set.Icc t_near t_far,
      transmittance (Ω.indicator σ₁) (cameraRay cam p') t_near t =
        transmittance (Ω.indicator σ₂) (cameraRay cam p') t_near t := by
    intro t ht
    rw [transmittance_def, transmittance_def]
    congr 2
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hsub : Set.Icc t_near t ⊆ Set.Icc t_near t_far := Set.Icc_subset_Icc_right ht.2
    have hres := hpσ.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    exact (ae_restrict_iff' measurableSet_Icc).mp hres
  have hPre : prefixVolumeRender (Ω.indicator σ₁) (Ω.indicator c₁) t_near t_far
      (cameraRay cam p') (cameraRayUnitDir cam p') =
      prefixVolumeRender (Ω.indicator σ₂) (Ω.indicator c₂) t_near t_far
      (cameraRay cam p') (cameraRayUnitDir cam p') := by
    ext k
    simp only [prefixVolumeRender_apply]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    have hpσ' := (ae_restrict_iff' measurableSet_Icc).mp hpσ
    have hpc' := (ae_restrict_iff' measurableSet_Icc).mp hpc
    filter_upwards [hpσ', hpc'] with s hsσ hsc hsIcc
    rw [hT_eq s hsIcc, hsσ hsIcc, hsc hsIcc]
  have hT_far : transmittance (Ω.indicator σ₁) (cameraRay cam p') t_near t_far =
      transmittance (Ω.indicator σ₂) (cameraRay cam p') t_near t_far := by
    by_cases htf : t_near ≤ t_far
    · exact hT_eq t_far ⟨htf, le_rfl⟩
    · have hEmpty : Set.Icc t_near t_far = ∅ := Set.Icc_eq_empty htf
      simp [transmittance_def, hEmpty]
  rw [volumeRender_def, volumeRender_def, hPre, hT_far]

/-- Antialiased rendering operator $\widetilde{R}_{\sigma, c}(p)$ lifted to
$L^\infty(\Omega \to \mathbb{R}) \times L^\infty(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$
by extending fields by zero outside $\Omega$. -/
def antialiasedRenderLInfty (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] (cam : PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ) (σc : RadianceLInfty Ω HS)
    (p : PixelPlane) : RGBVec :=
  antialiasedRender cam k_tilde b t_near t_far
    (Ω.indicator (σc.1 : Space3 → ℝ)) (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) p

/-- Definitional unfolding of `antialiasedRenderLInfty`. -/
theorem antialiasedRenderLInfty_def (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] (cam : PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ) (σc : RadianceLInfty Ω HS)
    (p : PixelPlane) :
    antialiasedRenderLInfty Ω cam k_tilde b t_near t_far σc p =
      antialiasedRender cam k_tilde b t_near t_far
        (Ω.indicator (σc.1 : Space3 → ℝ)) (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) p
    := by rfl

/-- Evaluation of `antialiasedRenderLInfty` via pointwise-bounded representatives `boundedLpRep`.
-/
theorem antialiasedRenderLInfty_eq_boundedLpRep {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {cam : PinholeCamera} (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near)
    (σc : RadianceLInfty Ω HS) (p : PixelPlane) :
    antialiasedRenderLInfty Ω cam k_tilde b t_near t_far σc p =
      antialiasedRender cam k_tilde b t_near t_far
        (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) p := by
  have h1 := antialiasedRender_congr_ae hΩ hf hdet k_tilde b t_far ht_near
    (boundedLpRep_ae_eq_restrict hΩ σc.1).symm (boundedLpRep_ae_eq_restrict hΩ σc.2).symm p
  have hInd1 : Ω.indicator (boundedLpRep Ω σc.1) = boundedLpRep Ω σc.1 :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ; exact hx (boundedLpRep_notMem σc.1 hxΩ)
  have hInd2 : Ω.indicator (boundedLpRep Ω σc.2) = boundedLpRep Ω σc.2 :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ; exact hx (boundedLpRep_notMem σc.2 hxΩ)
  rw [antialiasedRenderLInfty, h1, hInd1, hInd2]

/-- Evaluation of `antialiasedRenderLInfty` at `σc + v` via sums of `boundedLpRep`
representatives. -/
theorem antialiasedRenderLInfty_add_eq_boundedLpRep {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    {cam : PinholeCamera} (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near)
    (σc v : RadianceLInfty Ω HS) (p : PixelPlane) :
    antialiasedRenderLInfty Ω cam k_tilde b t_near t_far (σc + v) p =
      antialiasedRender cam k_tilde b t_near t_far
        (boundedLpRep Ω σc.1 + boundedLpRep Ω v.1)
        (boundedLpRep Ω σc.2 + boundedLpRep Ω v.2) p := by
  have hσ_ae : ((σc + v).1 : Space3 → ℝ) =ᵐ[volume.restrict Ω]
      boundedLpRep Ω σc.1 + boundedLpRep Ω v.1 := by
    filter_upwards [Lp.coeFn_add σc.1 v.1, boundedLpRep_ae_eq_restrict hΩ σc.1,
      boundedLpRep_ae_eq_restrict hΩ v.1] with x hadd h1 h2
    rw [Prod.fst_add, hadd, Pi.add_apply, Pi.add_apply, h1, h2]
  have hc_ae : ((σc + v).2 : Space3 → RGBSpherical HS) =ᵐ[volume.restrict Ω]
      boundedLpRep Ω σc.2 + boundedLpRep Ω v.2 := by
    filter_upwards [Lp.coeFn_add σc.2 v.2, boundedLpRep_ae_eq_restrict hΩ σc.2,
      boundedLpRep_ae_eq_restrict hΩ v.2] with x hadd h1 h2
    rw [Prod.snd_add, hadd, Pi.add_apply, Pi.add_apply, h1, h2]
  have h1 := antialiasedRender_congr_ae hΩ hf hdet k_tilde b t_far ht_near hσ_ae hc_ae p
  have hInd1 : Ω.indicator (boundedLpRep Ω σc.1 + boundedLpRep Ω v.1) =
      boundedLpRep Ω σc.1 + boundedLpRep Ω v.1 :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ
      exact hx (by simp [boundedLpRep_notMem σc.1 hxΩ, boundedLpRep_notMem v.1 hxΩ])
  have hInd2 : Ω.indicator (boundedLpRep Ω σc.2 + boundedLpRep Ω v.2) =
      boundedLpRep Ω σc.2 + boundedLpRep Ω v.2 :=
    Set.indicator_eq_self.mpr fun x hx ↦ by
      by_contra hxΩ
      exact hx (by simp [boundedLpRep_notMem σc.2 hxΩ, boundedLpRep_notMem v.2 hxΩ])
  rw [antialiasedRenderLInfty, h1, hInd1, hInd2]

/-- Multi-view photometric reconstruction loss
$L_{\mathrm{CV}}(\sigma, c) = \frac{1}{N} \sum_{i=1}^N \frac{1}{P} \sum_{j=1}^P
\frac{1}{2} \lVert \widetilde{R}_{\sigma, c}(p_{i,j}) - Y_{i,j} \rVert^2$
on $L^\infty(\Omega \to \mathbb{R}) \times L^\infty(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$. -/
def radianceLoss (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
    (1 / 2) * ‖antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) -
      targets i j‖ ^ 2

/-- Definitional unfolding of `radianceLoss`. -/
theorem radianceLoss_def (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) :
    radianceLoss Ω cams k_tilde b t_near t_far pixels targets σc =
      (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
        (1 / 2) * ‖antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) -
          targets i j‖ ^ 2 := by
  unfold radianceLoss
  rfl

/-- The photometric loss `radianceLoss` is everywhere non-negative. -/
theorem radianceLoss_nonneg (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) :
    0 ≤ radianceLoss Ω cams k_tilde b t_near t_far pixels targets σc := by
  rw [radianceLoss_def]
  positivity

/-- Ray transmittance is everywhere strictly positive. -/
theorem transmittance_pos (σ : Space3 → ℝ) (γ : ℝ → Space3) (t_near t : ℝ) :
    0 < transmittance σ γ t_near t := by
  rw [transmittance_def]; exact Real.exp_pos _

/-- Pointwise evaluation bound in a spherical RKHS from a uniform kernel-vector norm bound. -/
theorem norm_rkhs_apply_le {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ] {M : ℝ}
    (hM : ∀ ω : UnitSphere2, ‖RKHS.kerFun HS ω 1‖ ≤ M) (h : HS) (ω : UnitSphere2) :
    |(h : UnitSphere2 → ℝ) ω| ≤ M * ‖h‖ := by
  rw [← inner_kerFun_one_eq_apply, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM ω) (norm_nonneg h))

/-- Uniform upper bound on ray transmittance for uniformly bounded density fields. -/
theorem transmittance_le_exp_mul {σ : Space3 → ℝ} {M : ℝ} (hM : ∀ x, |σ x| ≤ M)
    (hM0 : 0 ≤ M) (γ : ℝ → Space3) {t_near t t_far : ℝ} (ht_le : t_near ≤ t_far)
    (ht : t ≤ t_far) :
    transmittance σ γ t_near t ≤ Real.exp (M * (t_far - t_near)) := by
  rw [transmittance_def]; apply Real.exp_le_exp.mpr
  by_cases hnt : t_near ≤ t
  · calc - ∫ s in Set.Icc t_near t, σ (γ s)
        ≤ ‖∫ s in Set.Icc t_near t, σ (γ s)‖ := neg_le_abs _
      _ ≤ M * (volume (Set.Icc t_near t)).toReal :=
          norm_setIntegral_le_of_norm_le_const (by simp) fun s _ ↦ by
            simpa only [Real.norm_eq_abs] using hM (γ s)
      _ = M * (t - t_near) := by simp [Real.volume_Icc, sub_nonneg.mpr hnt]
      _ ≤ M * (t_far - t_near) := by gcongr
  · rw [Set.Icc_eq_empty hnt]; simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]
    exact mul_nonneg hM0 (sub_nonneg.mpr ht_le)

/-- Uniform channelwise bound on `prefixVolumeRender` for uniformly bounded fields. -/
theorem abs_prefixVolumeRender_le {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    {M_K M_σ M_c : ℝ} (hMK0 : 0 ≤ M_K) (hMK : ∀ ω : UnitSphere2, ‖RKHS.kerFun HS ω 1‖ ≤ M_K)
    (hMσ0 : 0 ≤ M_σ) (hMc0 : 0 ≤ M_c) {σ : Space3 → ℝ} {c : Space3 → RGBSpherical HS}
    (hσ : ∀ x, |σ x| ≤ M_σ) (hc : ∀ x, ‖c x‖ ≤ M_c) {t_near u t_far : ℝ}
    (ht_le : t_near ≤ t_far) (hu : u ≤ t_far) (γ : ℝ → Space3) (ω : UnitSphere2) (k : Fin 3) :
    |prefixVolumeRender σ c t_near u γ ω k| ≤
      Real.exp (M_σ * (t_far - t_near)) * M_σ * (M_K * M_c) * (t_far - t_near) := by
  rw [prefixVolumeRender_apply, ← Real.norm_eq_abs]
  let T_max : ℝ := Real.exp (M_σ * (t_far - t_near))
  by_cases hnu : t_near ≤ u
  · calc ‖∫ s in Set.Icc t_near u, transmittance σ γ t_near s * σ (γ s) * ((c (γ s) k : HS) ω)‖
        ≤ (T_max * M_σ * (M_K * M_c)) * (volume (Set.Icc t_near u)).toReal := by
          refine norm_setIntegral_le_of_norm_le_const (by simp) fun s hs ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
          have hTs := transmittance_le_exp_mul hσ hMσ0 γ ht_le (hs.2.trans hu)
          have hσs := hσ (γ s)
          have hcs : |(c (γ s) k : HS) ω| ≤ M_K * M_c :=
            (norm_rkhs_apply_le hMK (c (γ s) k) ω).trans
              (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (c (γ s)) k).trans (hc (γ s))) hMK0)
          have hT0 : 0 ≤ T_max := (Real.exp_pos _).le; gcongr
      _ = (T_max * M_σ * (M_K * M_c)) * (u - t_near) := by
          simp [Real.volume_Icc, sub_nonneg.mpr hnu]
      _ ≤ (T_max * M_σ * (M_K * M_c)) * (t_far - t_near) := by
          have hpos : 0 ≤ T_max * M_σ * (M_K * M_c) := by positivity
          gcongr
  · rw [Set.Icc_eq_empty hnu]; simp only [Measure.restrict_empty, integral_zero_measure, norm_zero]
    have htf : 0 ≤ t_far - t_near := sub_nonneg.mpr ht_le; positivity

/-- Uniform channelwise bound on `volumeRender` for uniformly bounded fields. -/
theorem abs_volumeRender_le {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    {M_K M_σ M_c : ℝ} (hMK0 : 0 ≤ M_K) (hMK : ∀ ω : UnitSphere2, ‖RKHS.kerFun HS ω 1‖ ≤ M_K)
    (hMσ0 : 0 ≤ M_σ) (hMc0 : 0 ≤ M_c) {σ : Space3 → ℝ} {c : Space3 → RGBSpherical HS}
    (hσ : ∀ x, |σ x| ≤ M_σ) (hc : ∀ x, ‖c x‖ ≤ M_c) (b : RGBVec) {t_near t_far : ℝ}
    (ht_le : t_near ≤ t_far) (γ : ℝ → Space3) (ω : UnitSphere2) (k : Fin 3) :
    |volumeRender σ c b t_near t_far γ ω k| ≤
      Real.exp (M_σ * (t_far - t_near)) * M_σ * (M_K * M_c) * (t_far - t_near) +
        Real.exp (M_σ * (t_far - t_near)) * |b k| := by
  rw [volumeRender_apply]
  refine (abs_add_le _ _).trans
    (add_le_add (abs_prefixVolumeRender_le hMK0 hMK hMσ0 hMc0 hσ hc ht_le le_rfl γ ω k) ?_)
  rw [abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (transmittance_le_exp_mul hσ hMσ0 γ ht_le le_rfl) (abs_nonneg _)

/-- Strong measurability of a parametrized integral over `[l a, u a]`. -/
theorem stronglyMeasurable_setIntegral_Icc {α : Type*} [MeasurableSpace α]
    {l u : α → ℝ} (hl : Measurable l) (hu : Measurable u) {f : α × ℝ → ℝ}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable fun a : α ↦ ∫ s in Set.Icc (l a) (u a), f (a, s) := by
  let S : Set (α × ℝ) := {as : α × ℝ | l as.1 ≤ as.2 ∧ as.2 ≤ u as.1}
  have hS : MeasurableSet S :=
    (measurableSet_le (hl.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd (hu.comp measurable_fst))
  have hProd := (hf.indicator hS).integral_prod_right' (ν := volume)
  have hEq : (fun a : α ↦ ∫ s in Set.Icc (l a) (u a), f (a, s)) =
      fun a : α ↦ ∫ s : ℝ, S.indicator f (a, s) := by
    ext a; rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : l a ≤ s ∧ s ≤ u a <;> simp [S, Set.mem_Icc, hs]
  rwa [hEq]

/-- Integrability on a compact interval `[a, b]` from a uniform bound. -/
theorem integrableOn_Icc_of_bound {a b M : ℝ} {f : ℝ → ℝ} (hf : StronglyMeasurable f)
    (hb : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    IntegrableOn f (Set.Icc a b) volume := by
  refine (integrableOn_const (C := M) (by simp)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht

/-- Pointwise coordinate evaluation of a finite sum in `PiLp 2 (fun _ : Fin 3 ↦ E)`. -/
theorem piLp_sum_fin_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (s : Finset (Fin n)) (f : Fin n → PiLp 2 (fun _ : Fin 3 ↦ E)) (k : Fin 3) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- Finite-sum integrability indexed over `Finset (Fin n)`. -/
theorem integrable_sum_fin {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {n : ℕ} (s : Finset (Fin n)) {f : Fin n → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum `MemLp` closure indexed over `Finset (Fin n)`. -/
theorem memLp_sum_fin {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} {n : ℕ} (s : Finset (Fin n)) {f : Fin n → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of Bochner integrals over `Finset (Fin n)` sums. -/
theorem integral_sum_fin {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {n : ℕ} (s : Finset (Fin n)) {f : Fin n → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hRest : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_fin s hRest), ih hRest]

/-- Coordinatewise `MemLp` criterion for `PiLp 2 (fun _ : Fin 3 ↦ E)` valued maps. -/
theorem memLp_piLpThree_of_apply {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞} {g : α → PiLp 2 (fun _ : Fin 3 ↦ E)}
    (hg : ∀ k : Fin 3, MemLp (fun x ↦ g x k) p μ) : MemLp g p μ := by
  let single (k : Fin 3) : E →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ E) :=
    LinearMap.mkContinuous
      { toFun := fun h ↦ WithLp.toLp 2 fun l : Fin 3 ↦ if l = k then h else 0
        map_add' := fun _ _ ↦ by ext l; by_cases hlk : l = k <;> simp [hlk]
        map_smul' := fun _ _ ↦ by ext l; by_cases hlk : l = k <;> simp [hlk] } 1
      fun h ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, PiLp.norm_eq_of_L2, one_mul]
        have hsq : ∑ l : Fin 3, ‖(if l = k then h else (0 : E))‖ ^ 2 = ‖h‖ ^ 2 := by
          fin_cases k <;> simp [Fin.sum_univ_three]
        rw [hsq, Real.sqrt_sq (norm_nonneg h)]
  have hEq : g = fun x ↦ ∑ k : Fin 3, single k (g x k) := by
    ext x l; rw [piLp_sum_fin_apply]; fin_cases l <;> simp [single]
  rw [hEq]
  refine memLp_sum_fin Finset.univ fun k _ ↦ ((hg k).norm.const_mul ‖single k‖).mono'
    ((single k).continuous.comp_aestronglyMeasurable (hg k).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ (single k).le_opNorm (g x k))

end Papers.arxiv_2606_16926
