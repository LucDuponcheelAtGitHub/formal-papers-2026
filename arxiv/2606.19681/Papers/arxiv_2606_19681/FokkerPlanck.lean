module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Papers.arxiv_2606_19681.DetFlow

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Diffusion Tensor, Fokker–Planck PDE, PDF Moments, and PDF-Based vFTLE

Formalization of Section 2.2 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering the diffusion tensor, classical and weak Fokker–Planck PDEs, PDF first and second central
moments, PDF-based vFTLE, probability-measure covariance bridge, and a concrete 1D Gaussian
heat-advection Fokker–Planck witness.

## Main declarations

- **Diffusion & divergence**: `Papers.arxiv_2606_19681.diffusionTensor`,
  `Papers.arxiv_2606_19681.posSemidef_diffusionTensor`,
  `Papers.arxiv_2606_19681.spatialDiv`,
  `Papers.arxiv_2606_19681.spatialDiv_eq_trace_jacMatrix`.
- **Fokker–Planck PDE**: `Papers.arxiv_2606_19681.fokkerPlanckRHS`,
  `Papers.arxiv_2606_19681.IsClassicalFokkerPlanckSolution`,
  `Papers.arxiv_2606_19681.kolmogorovGenerator`,
  `Papers.arxiv_2606_19681.IsWeakFokkerPlanckSolution`,
  `Papers.arxiv_2606_19681.isWeakFokkerPlanckSolution_of_isClassical`.
- **PDF moments & vFTLE**: `Papers.arxiv_2606_19681.pdfMean`,
  `Papers.arxiv_2606_19681.pdfCov`, `Papers.arxiv_2606_19681.covMatrixVFTLE`,
  `Papers.arxiv_2606_19681.pdfVFTLE`,
  `Papers.arxiv_2606_19681.pdfCov_withDensity_eq_covMatrix`.
- **1D heat-advection witness**: `Papers.arxiv_2606_19681.heatAdvectionPDF`,
  `Papers.arxiv_2606_19681.isClassicalFokkerPlanckSolution_heatAdvectionPDF`,
  `Papers.arxiv_2606_19681.integral_heatAdvectionPDF_eq_one`,
  `Papers.arxiv_2606_19681.pdfMean_heatAdvectionPDF`,
  `Papers.arxiv_2606_19681.pdfCov_heatAdvectionPDF`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Section 2.2
  (Eqs. (2.2), (2.3), (2.4), and (2.5), lines 181–223).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal ProbabilityTheory

namespace Papers.arxiv_2606_19681

/-! ### 1. Diffusion Tensor, Spatial Divergence, and Fokker–Planck PDE -/

section DiffusionAndFokkerPlanck

variable {d m : ℕ}

/-- Diffusion tensor `D(x, t) = B(x, t) * B(x, t)ᵀ`. -/
@[expose]
def diffusionTensor (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ := B x t * (B x t)ᵀ

/-- Unfolded definition of `diffusionTensor`. -/
theorem diffusionTensor_def (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : diffusionTensor B x t = B x t * (B x t)ᵀ := rfl

@[simp, grind =]
theorem diffusionTensor_apply (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin d) :
    diffusionTensor B x t i j = ∑ k : Fin m, B x t i k * B x t j k := by
  simp only [diffusionTensor_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Symmetry of `diffusionTensor`. -/
theorem isSymm_diffusionTensor (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : (diffusionTensor B x t).IsSymm := by
  rw [diffusionTensor_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Hermitian symmetry of `diffusionTensor`. -/
theorem isHermitian_diffusionTensor (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : (diffusionTensor B x t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_diffusionTensor B x t)

/-- Positive semidefiniteness of `diffusionTensor`. -/
theorem posSemidef_diffusionTensor (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : (diffusionTensor B x t).PosSemidef := by
  simpa only [diffusionTensor_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using Matrix.posSemidef_conjTranspose_mul_self (B x t)ᵀ

/-- Spatial divergence `∇_y · F(y) = ∑ i, ∂_{y_i} F_i(y)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose]
noncomputable def spatialDiv (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun z ↦ F z i) y (EuclideanSpace.single i 1)

/-- Unfolded definition of `spatialDiv`. -/
theorem spatialDiv_def (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin d)) :
    spatialDiv F y = ∑ i : Fin d, fderiv ℝ (fun z ↦ F z i) y (EuclideanSpace.single i 1) := rfl

/-- When `F` is differentiable at `y`, `spatialDiv F y` equals `(jacMatrix F y).trace`. -/
theorem spatialDiv_eq_trace_jacMatrix {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F y) :
    spatialDiv F y = (jacMatrix F y).trace := by
  rw [spatialDiv_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).hasFDerivAt.comp y hF.hasFDerivAt
  rw [Matrix.diag_apply, jacMatrix_apply]
  change (fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i) ∘ F) y)
    (EuclideanSpace.single i 1) = _
  rw [hproj.fderiv]; rfl

/-- Right-hand side `(ε² / 2) ∑_{i, j} ∂²_{y_i y_j}(D_{ij} p)` of the Fokker–Planck PDE. -/
@[expose]
noncomputable def fokkerPlanckRHS (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fun z ↦
    fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1))
    y (EuclideanSpace.single i 1)

/-- Unfolded definition of `fokkerPlanckRHS`. -/
theorem fokkerPlanckRHS_def (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fokkerPlanckRHS B ε p y t = (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fun z ↦
      fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1))
      y (EuclideanSpace.single i 1) := rfl

/-- Classical solution of the Fokker–Planck PDE
`∂_t p + ∇_y · (u p) = (ε² / 2) ∑_{i, j} ∂²_{y_i y_j}(D_{ij} p)` on `Ω × I`. -/
structure IsClassicalFokkerPlanckSolution
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Pointwise differentiability of `p(y, ·)` in time on `Ω × I`. -/
  differentiable_time : ∀ y ∈ Ω, ∀ t ∈ I, DifferentiableAt ℝ (fun τ ↦ p y τ) t
  /-- Spatial differentiability of each advective flux component `p(·, t) u_i(·, t)` on `Ω`. -/
  differentiable_flux : ∀ t ∈ I, ∀ y ∈ Ω, ∀ i : Fin d,
    DifferentiableAt ℝ (fun z ↦ p z t * u z t i) y
  /-- Spatial differentiability of each diffusive flux `D_{ij}(·, t) p(·, t)` on `Ω`. -/
  differentiable_diffFlux : ∀ t ∈ I, ∀ y ∈ Ω, ∀ i j : Fin d,
    DifferentiableAt ℝ (fun w ↦ diffusionTensor B w t i j * p w t) y
  /-- Spatial differentiability of first partial derivatives of `D_{ij} p` on `Ω`. -/
  differentiable_diffFlux_deriv : ∀ t ∈ I, ∀ y ∈ Ω, ∀ i j : Fin d, DifferentiableAt ℝ (fun z ↦
    fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1)) y
  /-- Pointwise Fokker–Planck PDE identity on `Ω × I`. -/
  pde : ∀ y ∈ Ω, ∀ t ∈ I,
    deriv (fun τ ↦ p y τ) t + spatialDiv (fun z ↦ p z t • u z t) y = fokkerPlanckRHS B ε p y t

/-- Kolmogorov backward generator `L_t φ(y) = Dφ(y)(u) + (ε² / 2) ∑ D_{ij} ∂²_{y_i y_j} φ`. -/
@[expose]
noncomputable def kolmogorovGenerator
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  fderiv ℝ φ y (u y t) + (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, diffusionTensor B y t i j *
    fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1)

/-- Unfolded definition of `kolmogorovGenerator`. -/
theorem kolmogorovGenerator_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    kolmogorovGenerator u B ε φ y t =
      fderiv ℝ φ y (u y t) + (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, diffusionTensor B y t i j *
        fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) :=
  rfl

/-- Weak Fokker–Planck formulation: `d/dt ∫ φ(y) p(y, t) dy = ∫ (L_t φ)(y) p(y, t) dy`. -/
@[expose]
def IsWeakFokkerPlanckSolution
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ I,
    HasDerivAt (fun τ ↦ ∫ y, φ y * p y τ) (∫ y, kolmogorovGenerator u B ε φ y t * p y t) t

/-- Definitional unfolding of `IsWeakFokkerPlanckSolution`. -/
theorem isWeakFokkerPlanckSolution_def
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ)
    (ε : ℝ) (p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (I : Set ℝ) :
    IsWeakFokkerPlanckSolution u B ε p I =
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ I,
        HasDerivAt (fun τ ↦ ∫ y, φ y * p y τ)
          (∫ y, kolmogorovGenerator u B ε φ y t * p y t) t) := rfl

/-- Characterization of `IsWeakFokkerPlanckSolution`. -/
@[grind =]
theorem isWeakFokkerPlanckSolution_iff
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ε : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {I : Set ℝ} :
    IsWeakFokkerPlanckSolution u B ε p I ↔
      ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → ∀ t ∈ I,
        HasDerivAt (fun τ ↦ ∫ y, φ y * p y τ)
          (∫ y, kolmogorovGenerator u B ε φ y t * p y t) t := Iff.rfl

private lemma integrable_mul_supp {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (hg_cont : Continuous g) :
    Integrable (fun y ↦ f y * g y) :=
  (hf_cont.mul hg_cont).integrable_of_hasCompactSupport hf_supp.mul_right

private lemma hasCompactSupport_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasCompactSupport f) (v : EuclideanSpace ℝ (Fin d)) :
    HasCompactSupport fun y ↦ fderiv ℝ f y v :=
  (hf.fderiv ℝ).comp_left (g := ContinuousLinearMap.apply ℝ ℝ v) rfl

private lemma weakFP_time_deriv {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {I : Set ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ)
    {t : ℝ} (ht : t ∈ I) (hp_cont : Continuous fun y ↦ p y t)
    (hp_dt_cont : Continuous fun y ↦ deriv (fun τ ↦ p y τ) t)
    (hp_dt_loc : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t ∈ I,
      ∃ s ∈ 𝓝 t, ∃ M : ℝ, (∀ τ ∈ s, ContinuousOn (fun y ↦ p y τ) K) ∧
        (∀ y ∈ K, ∀ τ ∈ s, DifferentiableAt ℝ (fun r ↦ p y r) τ ∧
          ‖deriv (fun r ↦ p y r) τ‖ ≤ M)) :
    HasDerivAt (fun τ ↦ ∫ y, φ y * p y τ) (∫ y, φ y * deriv (fun τ ↦ p y τ) t) t := by
  obtain ⟨s, hs, M, hp_s, hdt_s⟩ := hp_dt_loc (tsupport φ) hφ_supp.isCompact t ht
  let bound : EuclideanSpace ℝ (Fin d) → ℝ := (tsupport φ).indicator (fun y ↦ ‖φ y‖ * max M 0)
  have hbound_int : Integrable bound := by
    rw [integrable_indicator_iff (isClosed_tsupport φ).measurableSet]
    exact (hφ_cont.norm.mul continuous_const).continuousOn.integrableOn_compact hφ_supp.isCompact
  have hmeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun y ↦ φ y * p y τ) volume := by
    filter_upwards [hs] with τ hτ
    have hsub : Function.support (fun y ↦ φ y * p y τ) ⊆ tsupport φ :=
      (Function.support_mul_subset_left _ _).trans (subset_tsupport φ)
    exact ((integrableOn_iff_integrable_of_support_subset hsub).mp
      ((hφ_cont.continuousOn.mul (hp_s τ hτ)).integrableOn_compact
        hφ_supp.isCompact)).aestronglyMeasurable
  have hbound_pt : ∀ᵐ y ∂volume, ∀ τ ∈ s, ‖φ y * deriv (fun r ↦ p y r) τ‖ ≤ bound y :=
    Eventually.of_forall fun y τ hτ ↦ by
      by_cases hy : y ∈ tsupport φ
      · simp only [bound, Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul_of_nonneg_left ((hdt_s y hy τ hτ).2.trans (le_max_left _ _))
          (norm_nonneg _)
      · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simpa only [h0, zero_mul, norm_zero] using
          Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (le_max_right _ _)) y
  have hdiff_pt : ∀ᵐ y ∂volume, ∀ τ ∈ s,
      HasDerivAt (fun r ↦ φ y * p y r) (φ y * deriv (fun r ↦ p y r) τ) τ :=
    Eventually.of_forall fun y τ hτ ↦ by
      by_cases hy : y ∈ tsupport φ
      · exact (hdt_s y hy τ hτ).1.hasDerivAt.const_mul (φ y)
      · have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simpa only [h0, zero_mul] using hasDerivAt_const τ 0
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hmeas
    (integrable_mul_supp hφ_cont hφ_supp hp_cont)
    (hφ_cont.mul hp_dt_cont).aestronglyMeasurable hbound_pt hbound_int hdiff_pt).2

private lemma weakFP_ibp_terms
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ} {ε : ℝ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hφ_c2 : ContDiff ℝ 2 φ) (hφ_supp : HasCompactSupport φ)
    (hp_cont : Continuous fun y ↦ p y t) (hu_cont : Continuous fun y ↦ u y t)
    (hflux_diff : ∀ y, ∀ i : Fin d, DifferentiableAt ℝ (fun z ↦ p z t * u z t i) y)
    (hflux_cont : ∀ i : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ p z t * u z t i) y (EuclideanSpace.single i 1))
    (hD_cont : ∀ i j : Fin d, Continuous fun y ↦ diffusionTensor B y t i j)
    (hD1_diff : ∀ y, ∀ i j : Fin d,
      DifferentiableAt ℝ (fun w ↦ diffusionTensor B w t i j * p w t) y)
    (hD2_diff : ∀ y, ∀ i j : Fin d, DifferentiableAt ℝ (fun z ↦
      fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1)) y)
    (hD1_cont : ∀ i j : Fin d, Continuous fun y ↦
      fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) y (EuclideanSpace.single j 1))
    (hD2_cont : ∀ i j : Fin d, Continuous fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single i 1)) :
    (∫ y, φ y * spatialDiv (fun z ↦ p z t • u z t) y = -∫ y, fderiv ℝ φ y (u y t) * p y t) ∧
    (∫ y, φ y * fokkerPlanckRHS B ε p y t = ∫ y, ((ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      diffusionTensor B y t i j * fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1))
        y (EuclideanSpace.single j 1)) * p y t) := by
  have hφ_cont := hφ_c2.continuous
  have hφ_diff : ∀ y, DifferentiableAt ℝ φ y :=
    fun y ↦ (hφ_c2.of_le (by norm_cast)).differentiable (by simp) y
  have hφ'_cont := hφ_c2.continuous_fderiv (by simp)
  have hadv : ∫ y, φ y * spatialDiv (fun z ↦ p z t • u z t) y =
      -∫ y, fderiv ℝ φ y (u y t) * p y t := by
    have hpt (y) : φ y * spatialDiv (fun z ↦ p z t • u z t) y =
        ∑ i : Fin d, φ y * fderiv ℝ (fun z ↦ p z t * u z t i) y (EuclideanSpace.single i 1) := by
      simp only [spatialDiv_def, Finset.mul_sum]; rfl
    have hpu_cont (i : Fin d) : Continuous fun y ↦ p y t * u y t i := by
      have h1 := hp_cont
      have h2 : Continuous fun y ↦ u y t i :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp hu_cont
      fun_prop
    have hi (i : Fin d) := integrable_mul_supp hφ_cont hφ_supp (hflux_cont i)
    have hr (i : Fin d) := integrable_mul_supp (hφ'_cont.clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hφ_supp (EuclideanSpace.single i 1)) (hpu_cont i)
    have hibp (i : Fin d) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hr i) (hi i)
      (integrable_mul_supp hφ_cont hφ_supp (hpu_cont i))
      (fun y _ ↦ hφ_diff y) (fun y _ ↦ hflux_diff y i)
    calc _ = ∫ y, ∑ i : Fin d, φ y * fderiv ℝ (fun z ↦ p z t * u z t i) y
            (EuclideanSpace.single i 1) := integral_congr_ae (Eventually.of_forall hpt)
      _ = -∫ y, ∑ i : Fin d, fderiv ℝ φ y (EuclideanSpace.single i 1) * (p y t * u y t i) := by
          rw [integral_finsetSum _ fun i _ ↦ hi i]
          simp_rw [hibp]; rw [Finset.sum_neg_distrib, integral_finsetSum _ fun i _ ↦ hr i]
      _ = -∫ y, fderiv ℝ φ y (u y t) * p y t := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
          have hbasis : u y t = ∑ i : Fin d, (u y t i) • EuclideanSpace.single i 1 := by
            ext j; simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
          have hfu : fderiv ℝ φ y (u y t) =
              ∑ i : Fin d, u y t i * fderiv ℝ φ y (EuclideanSpace.single i 1) := by
            conv_lhs => rw [hbasis, map_sum]
            simp_rw [map_smul, smul_eq_mul]
          dsimp only; rw [hfu, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨hadv, ?_⟩
  have hφ_d2_cont (i j : Fin d) : Continuous fun y ↦
      fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) :=
    (((hφ_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have hφ_d2_supp (i j : Fin d) := hasCompactSupport_fderiv_apply
    (hasCompactSupport_fderiv_apply hφ_supp (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)
  have hDp_cont (i j : Fin d) : Continuous fun y ↦ diffusionTensor B y t i j * p y t := by
    have h1 := hD_cont i j; have h2 := hp_cont; fun_prop
  have hij (i j : Fin d) := integrable_mul_supp hφ_cont hφ_supp (hD2_cont i j)
  have hrhs (i j : Fin d) := integrable_mul_supp (hφ_d2_cont i j) (hφ_d2_supp i j)
    (hDp_cont i j)
  have hibp2 (i j : Fin d) :
      ∫ y, φ y * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z
          (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1) =
        ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1) * (diffusionTensor B y t i j * p y t) := by
    have h1 := integrable_mul_supp (hφ'_cont.clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply hφ_supp (EuclideanSpace.single i 1)) (hD1_cont i j)
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 (hij i j)
      (integrable_mul_supp hφ_cont hφ_supp (hD1_cont i j))
      (fun y _ ↦ hφ_diff y) (fun y _ ↦ hD2_diff y i j),
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hrhs i j) h1
      (integrable_mul_supp (hφ'_cont.clm_apply continuous_const)
        (hasCompactSupport_fderiv_apply hφ_supp _) (hDp_cont i j))
      (fun y _ ↦ (((hφ_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero)
        y).clm_apply (differentiableAt_const _)) (fun y _ ↦ hD1_diff y i j), neg_neg]
  have hpt (y) : φ y * fokkerPlanckRHS B ε p y t = (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      φ y * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1) := by
    simp only [fokkerPlanckRHS_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hinner_rhs (i : Fin d) :
      (∑ j : Fin d, ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1) * (diffusionTensor B y t i j * p y t)) =
        ∫ y, ∑ j : Fin d, fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single j 1) * (diffusionTensor B y t i j * p y t) :=
    (integral_finsetSum _ fun j _ ↦ hrhs i j).symm
  calc _ = (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d, ∫ y, φ y * fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
          diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1)) y
          (EuclideanSpace.single i 1) := by
        simp_rw [hpt, integral_const_mul,
          integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij i j]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij i j
    _ = (ε ^ 2 / 2) * ∫ y, ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fun z ↦ fderiv ℝ φ z
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) *
          (diffusionTensor B y t i j * p y t) := by
        simp_rw [hibp2, hinner_rhs]
        rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hrhs i j]
    _ = _ := by
        rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Every classical Fokker–Planck solution on `ℝᵈ` with continuous coefficients and locally
dominated time derivatives satisfies `IsWeakFokkerPlanckSolution`. -/
theorem isWeakFokkerPlanckSolution_of_isClassical
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin m) ℝ}
    {ε : ℝ} {p : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {I : Set ℝ}
    (hsol : IsClassicalFokkerPlanckSolution u B ε p I univ)
    (hp_cont : ∀ t ∈ I, Continuous fun y ↦ p y t)
    (hflux_cont : ∀ t ∈ I, ∀ i : Fin d, Continuous fun y ↦
      fderiv ℝ (fun z ↦ p z t * u z t i) y (EuclideanSpace.single i 1))
    (hu_cont : ∀ t ∈ I, Continuous fun y ↦ u y t)
    (hD_cont : ∀ t ∈ I, ∀ i j : Fin d, Continuous fun y ↦ diffusionTensor B y t i j)
    (hD1_cont : ∀ t ∈ I, ∀ i j : Fin d, Continuous fun y ↦
      fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) y (EuclideanSpace.single j 1))
    (hD2_cont : ∀ t ∈ I, ∀ i j : Fin d, Continuous fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      diffusionTensor B w t i j * p w t) z (EuclideanSpace.single j 1)) y
      (EuclideanSpace.single i 1))
    (hp_dt_loc : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → ∀ t ∈ I,
      ∃ s ∈ 𝓝 t, ∃ M : ℝ, (∀ τ ∈ s, ContinuousOn (fun y ↦ p y τ) K) ∧
        (∀ y ∈ K, ∀ τ ∈ s, DifferentiableAt ℝ (fun r ↦ p y r) τ ∧
          ‖deriv (fun r ↦ p y r) τ‖ ≤ M))
    (hp_dt_cont : ∀ t ∈ I, Continuous fun y ↦ deriv (fun τ ↦ p y τ) t) :
    IsWeakFokkerPlanckSolution u B ε p I := by
  intro φ hφ_c2 hφ_supp t ht
  have hφ_cont := hφ_c2.continuous; have hφ'_cont := hφ_c2.continuous_fderiv (by simp)
  have hdt := weakFP_time_deriv hφ_cont hφ_supp ht (hp_cont t ht) (hp_dt_cont t ht) hp_dt_loc
  obtain ⟨hadv, hdiff⟩ := weakFP_ibp_terms (ε := ε) hφ_c2 hφ_supp (hp_cont t ht) (hu_cont t ht)
    (fun y i ↦ hsol.differentiable_flux t ht y (mem_univ y) i) (hflux_cont t ht) (hD_cont t ht)
    (fun y i j ↦ hsol.differentiable_diffFlux t ht y (mem_univ y) i j)
    (fun y i j ↦ hsol.differentiable_diffFlux_deriv t ht y (mem_univ y) i j)
    (hD1_cont t ht) (hD2_cont t ht)
  have hfp_cont : Continuous fun y ↦ fokkerPlanckRHS B ε p y t := by
    change Continuous fun y ↦ (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ diffusionTensor B w t i j * p w t) z
        (EuclideanSpace.single j 1)) y (EuclideanSpace.single i 1)
    fun_prop (disch := exact hD2_cont t ht)
  have hadv_cont : Continuous fun y ↦ spatialDiv (fun z ↦ p z t • u z t) y := by
    change Continuous fun y ↦ ∑ i : Fin d,
      fderiv ℝ (fun z ↦ p z t * u z t i) y (EuclideanSpace.single i 1)
    fun_prop (disch := exact hflux_cont t ht)
  have hint_fp := integrable_mul_supp hφ_cont hφ_supp hfp_cont
  have hint_adv := integrable_mul_supp hφ_cont hφ_supp hadv_cont
  have hsupp_k1 : HasCompactSupport fun y ↦ fderiv ℝ φ y (u y t) :=
    HasCompactSupport.intro' hφ_supp.isCompact (isClosed_tsupport φ) fun y hy ↦ by
      have h0 : fderiv ℝ φ y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (tsupport_fderiv_subset ℝ h)
      simp [h0]
  have hint_k1 := integrable_mul_supp (hφ'_cont.clm_apply (hu_cont t ht)) hsupp_k1 (hp_cont t ht)
  have hcont_k2 : Continuous fun y ↦ (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      diffusionTensor B y t i j * fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1))
        y (EuclideanSpace.single j 1) := by
    have hd2 (i j : Fin d) : Continuous fun y ↦ fderiv ℝ (fun z ↦ fderiv ℝ φ z
        (EuclideanSpace.single i 1)) y (EuclideanSpace.single j 1) :=
      (((hφ_c2.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const).continuous_fderiv
        one_ne_zero).clm_apply continuous_const
    fun_prop (disch := exact fun i j ↦ (hD_cont t ht i j).mul (hd2 i j))
  have hsupp_k2 : HasCompactSupport fun y ↦ (ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
      diffusionTensor B y t i j * fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1))
        y (EuclideanSpace.single j 1) := by
    refine HasCompactSupport.intro' hφ_supp.isCompact (isClosed_tsupport φ) fun y hy ↦ ?_
    have h0 : fderiv ℝ (fderiv ℝ φ) y = 0 := by
      by_contra hne
      exact hy (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ (subset_tsupport _ hne)))
    have h0_ij (i j : Fin d) : fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single j 1) = 0 := by
      have hd := ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp
        y ((hφ_c2.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero y).hasFDerivAt)
      rw [show (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1) ∘ fderiv ℝ φ) =
        fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1) from rfl] at hd
      rw [hd.fderiv, h0]; simp
    simp [h0_ij]
  have hint_k2 := integrable_mul_supp hcont_k2 hsupp_k2 (hp_cont t ht)
  refine hdt.congr_deriv ?_
  calc ∫ y, φ y * deriv (fun τ ↦ p y τ) t
      = ∫ y, (φ y * fokkerPlanckRHS B ε p y t - φ y * spatialDiv (fun z ↦ p z t • u z t) y) :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          linear_combination φ y * hsol.pde y (mem_univ y) t ht)
    _ = (∫ y, φ y * fokkerPlanckRHS B ε p y t) -
          ∫ y, φ y * spatialDiv (fun z ↦ p z t • u z t) y :=
        integral_sub hint_fp hint_adv
    _ = (∫ y, fderiv ℝ φ y (u y t) * p y t) + ∫ y, ((ε ^ 2 / 2) * ∑ i : Fin d, ∑ j : Fin d,
          diffusionTensor B y t i j * fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single i 1))
            y (EuclideanSpace.single j 1)) * p y t := by
        rw [hdiff, hadv, sub_neg_eq_add, add_comm]
    _ = ∫ y, kolmogorovGenerator u B ε φ y t * p y t := by
        rw [← integral_add hint_k1 hint_k2]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [kolmogorovGenerator_def]; ring

end DiffusionAndFokkerPlanck

/-! ### 2. PDF Mean, PDF Covariance, vFTLE, and Probability-Measure Covariance Bridge -/

section PDFCovarianceAndVFTLE

variable {d : ℕ}

/-- First moment `m(Ω, p) = ∫_{y ∈ Ω} p(y) y dy`. -/
@[expose]
noncomputable def pdfMean (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∫ y in Ω, p y • y

/-- Unfolded definition of `pdfMean`. -/
theorem pdfMean_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdfMean Ω p = ∫ y in Ω, p y • y := rfl

/-- PDF-based covariance matrix `Σ(Ω, p)_{ij} = ∫_{y ∈ Ω} p(y) (y_i - m_i)(y_j - m_j) dy`. -/
@[expose]
noncomputable def pdfCov (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ y in Ω, p y * ((y i - pdfMean Ω p i) * (y j - pdfMean Ω p j))

/-- Unfolded definition of `pdfCov`. -/
theorem pdfCov_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    pdfCov Ω p = Matrix.of fun i j ↦
      ∫ y in Ω, p y * ((y i - pdfMean Ω p i) * (y j - pdfMean Ω p j)) := rfl

@[simp, grind =]
theorem pdfCov_apply (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) :
    pdfCov Ω p i j = ∫ y in Ω, p y * ((y i - pdfMean Ω p i) * (y j - pdfMean Ω p j)) := rfl

/-- Symmetry of `pdfCov`. -/
theorem isSymm_pdfCov (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    (pdfCov Ω p).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pdfCov_apply]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)

/-- Hermitian symmetry of `pdfCov`. -/
theorem isHermitian_pdfCov (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → ℝ) :
    (pdfCov Ω p).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_pdfCov Ω p)

/-- Variance-based FTLE `|T|⁻¹ * log √(λ_max(S))` of a matrix `S` (via its symmetric part). -/
@[expose]
noncomputable def covMatrixVFTLE [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) : ℝ :=
  (|T|)⁻¹ * Real.log (Real.sqrt ((isHermitian_symPart S).eigenvalues₀ ⟨0, Fintype.card_pos⟩))

/-- Unfolded definition of `covMatrixVFTLE`. -/
theorem covMatrixVFTLE_def [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    covMatrixVFTLE S T = (|T|)⁻¹ * Real.log (Real.sqrt
      ((isHermitian_symPart S).eigenvalues₀ ⟨0, Fintype.card_pos⟩)) := rfl

/-- Evaluation of `covMatrixVFTLE` on any symmetric (`IsHermitian`) matrix `S`. -/
theorem covMatrixVFTLE_eq_of_isHermitian [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsHermitian) (T : ℝ) :
    covMatrixVFTLE S T =
      (|T|)⁻¹ * Real.log (Real.sqrt (hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩)) := by
  rw [covMatrixVFTLE_def]; congr 4; exact symPart_eq_self hS

section CovOpNorm

open scoped Matrix.Norms.L2Operator

/-- For positive-semidefinite `S`, `covMatrixVFTLE S T = Matrix.ftle (√‖S‖) |T|`. -/
theorem covMatrixVFTLE_eq_ftle_opNorm [NeZero d] {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (T : ℝ) :
    covMatrixVFTLE S T = Matrix.ftle (Real.sqrt ‖S‖) |T| := by
  rw [covMatrixVFTLE_eq_of_isHermitian hS.isHermitian T,
    hS.l2_opNorm_eq_eigenvalues₀_zero, Matrix.ftle_def, div_eq_inv_mul]

end CovOpNorm

/-- PDF-based variance FTLE `v_{t₀}^{t₁}` on `Ω` for arrival density `p`. -/
@[expose]
noncomputable def pdfVFTLE [NeZero d] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  covMatrixVFTLE (pdfCov Ω p) (t₁ - t₀)

/-- Unfolded definition of `pdfVFTLE`. -/
theorem pdfVFTLE_def [NeZero d] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ) :
    pdfVFTLE Ω p t₀ t₁ = covMatrixVFTLE (pdfCov Ω p) (t₁ - t₀) := rfl

/-- Direct eigenvalue formula for `pdfVFTLE`. -/
theorem pdfVFTLE_eq [NeZero d] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (t₀ t₁ : ℝ) :
    pdfVFTLE Ω p t₀ t₁ = (|t₁ - t₀|)⁻¹ * Real.log (Real.sqrt
      ((isHermitian_pdfCov Ω p).eigenvalues₀ ⟨0, Fintype.card_pos⟩)) :=
  covMatrixVFTLE_eq_of_isHermitian (isHermitian_pdfCov Ω p) (t₁ - t₀)

/-- **Covariance bridge**: when `p` is a.e. nonnegative and measurable and
`μ = volume.withDensity (fun y ↦ ENNReal.ofReal (p y))` is a probability measure with
`MemLp id 2 μ`, `pdfMean univ p = ∫ y, y ∂μ` and `pdfCov univ p = TauCeti.covMatrix μ`. -/
theorem pdfCov_withDensity_eq_covMatrix {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_meas : AEMeasurable p volume) (hp_nonneg : ∀ᵐ y ∂volume, 0 ≤ p y)
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ_eq : μ = volume.withDensity (fun y ↦ ENNReal.ofReal (p y)))
    [IsProbabilityMeasure μ] (hμ_mem : MemLp id 2 μ) :
    pdfMean univ p = ∫ y, y ∂μ ∧ pdfCov univ p = TauCeti.covMatrix μ := by
  have htoReal : (fun y ↦ (ENNReal.ofReal (p y)).toReal) =ᵐ[volume] p :=
    hp_nonneg.mono fun y hy ↦ ENNReal.toReal_ofReal hy
  have hm_eq : pdfMean univ p = ∫ z, z ∂μ := by
    rw [pdfMean_def, setIntegral_univ, hμ_eq, integral_withDensity_eq_integral_toReal_smul₀
      hp_meas.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (htoReal.mono fun y hy ↦ by simp [hy])
  refine ⟨hm_eq, ?_⟩
  let m : EuclideanSpace ℝ (Fin d) := ∫ z, z ∂μ
  ext i j
  have hmean_k (k : Fin d) : ∫ z, z k ∂μ = m k := by
    change ∫ z, z k ∂μ = (∫ z, z ∂μ) k
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hμ_mem.integrable one_le_two)
  have houter : ∫ z, (z i - m i) * (z j - m j) ∂μ =
      ∫ y, p y * ((y i - m i) * (y j - m j)) := by
    rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul₀ hp_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (htoReal.mono fun y hy ↦ by simp only [smul_eq_mul, hy])
  rw [pdfCov_apply, setIntegral_univ, hm_eq, TauCeti.covMatrix_apply,
    ProbabilityTheory.covariance, hmean_k, hmean_k, houter]

end PDFCovarianceAndVFTLE

/-! ### 3. Concrete 1D Gaussian Heat-Advection Fokker–Planck Witness -/

section HeatAdvectionWitness

/-- Explicit 1D Gaussian heat-advection fundamental solution
`p(y, t) = (√(2π ε² t))⁻¹ exp(-(y₀ - x₀₀ - t a₀)² / (2 ε² t))`. -/
@[expose]
noncomputable def heatAdvectionPDF (x₀ a : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
    Real.exp (-((y 0 - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t))

/-- Unfolded definition of `heatAdvectionPDF`. -/
theorem heatAdvectionPDF_def (x₀ a : EuclideanSpace ℝ (Fin 1)) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    heatAdvectionPDF x₀ a ε y t = (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
      Real.exp (-((y 0 - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t)) := rfl

private lemma hasFDerivAt_proj_zero {φ : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 1)} {dφ : ℝ}
    (hφ : HasDerivAt φ dφ (y 0)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0))
      (dφ • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) y := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    hφ.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt

private lemma fderiv_proj_zero_single {φ : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 1)} {dφ : ℝ}
    (hφ : HasDerivAt φ dφ (y 0)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z 0)) y (EuclideanSpace.single 0 1) = dφ := by
  rw [(hasFDerivAt_proj_zero hφ).fderiv]; simp [EuclideanSpace.proj]

private lemma heatAdvectionPDF_spatial_deriv {x₀ a : EuclideanSpace ℝ (Fin 1)} {ε t : ℝ}
    (hε : 0 < ε) (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun s ↦ (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
        Real.exp (-((s - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t)))
      ((-(r - x₀ 0 - t * a 0) / (ε ^ 2 * t)) * ((Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
        Real.exp (-((r - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t)))) r := by
  have h1 : HasDerivAt (fun s ↦ s - x₀ 0 - t * a 0) 1 r :=
    ((hasDerivAt_id r).sub_const _).sub_const _
  have hsq : HasDerivAt (fun s ↦ (s - x₀ 0 - t * a 0) ^ 2) (2 * (r - x₀ 0 - t * a 0)) r := by
    convert h1.pow 2 using 1
    simp only [Nat.add_one_sub_one, pow_one, mul_one, Nat.cast_ofNat]
  have h2 : HasDerivAt (fun s ↦ -((s - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t))
      (-(r - x₀ 0 - t * a 0) / (ε ^ 2 * t)) r := by
    refine (hsq.neg.div_const (2 * ε ^ 2 * t)).congr_deriv ?_; field_simp
  refine ((h2.exp).const_mul (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹).congr_deriv ?_; ring

/-- **Concrete classical Fokker–Planck PDE witness**: for constant drift `u(x, t) = a` and unit
diffusion `B(x, t) = 1` in 1D, `heatAdvectionPDF x₀ a ε` solves
`IsClassicalFokkerPlanckSolution` on `Set.univ × Set.Ioi 0` for every `ε > 0`. -/
theorem isClassicalFokkerPlanckSolution_heatAdvectionPDF
    (x₀ a : EuclideanSpace ℝ (Fin 1)) {ε : ℝ} (hε : 0 < ε) :
    IsClassicalFokkerPlanckSolution (fun _ _ ↦ a) (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ε
      (heatAdvectionPDF x₀ a ε) (Set.Ioi 0) univ := by
  let B : EuclideanSpace ℝ (Fin 1) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  have hD00 (w : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : diffusionTensor B w t 0 0 = 1 := by
    simp [diffusionTensor_apply, B]
  have hdt (y : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t ∈ Set.Ioi 0) :
      HasDerivAt (fun τ ↦ heatAdvectionPDF x₀ a ε y τ) (heatAdvectionPDF x₀ a ε y t *
        (-(1 / (2 * t)) + (y 0 - x₀ 0 - t * a 0) * a 0 / (ε ^ 2 * t) +
          (y 0 - x₀ 0 - t * a 0) ^ 2 / (2 * ε ^ 2 * t ^ 2))) t := by
    have ht_pos : 0 < t := ht; have hv_pos : 0 < 2 * Real.pi * ε ^ 2 * t := by positivity
    have hcoeff : HasDerivAt (fun τ ↦ (Real.sqrt (2 * Real.pi * ε ^ 2 * τ))⁻¹)
        (-(1 / (2 * t)) * (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹) t := by
      have hlin : HasDerivAt (fun τ ↦ 2 * Real.pi * ε ^ 2 * τ) (2 * Real.pi * ε ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * ε ^ 2)
      have hinv := (hlin.sqrt hv_pos.ne').inv (Real.sqrt_ne_zero'.mpr hv_pos)
      refine hinv.congr_deriv ?_; field_simp; rw [Real.sq_sqrt hv_pos.le]
    have harg : HasDerivAt (fun τ ↦ -((y 0 - x₀ 0 - τ * a 0) ^ 2) / (2 * ε ^ 2 * τ))
        ((y 0 - x₀ 0 - t * a 0) * a 0 / (ε ^ 2 * t) +
          (y 0 - x₀ 0 - t * a 0) ^ 2 / (2 * ε ^ 2 * t ^ 2)) t := by
      have hz : HasDerivAt (fun τ ↦ y 0 - x₀ 0 - τ * a 0) (-a 0) t := by
        simpa using (hasDerivAt_const t (y 0 - x₀ 0)).fun_sub ((hasDerivAt_id t).mul_const (a 0))
      have hz2 : HasDerivAt (fun τ ↦ -((y 0 - x₀ 0 - τ * a 0) ^ 2))
          (-(2 * (y 0 - x₀ 0 - t * a 0) * (-a 0))) t := by
        convert (hz.pow 2).neg using 1
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      have hden : HasDerivAt (fun τ ↦ 2 * ε ^ 2 * τ) (2 * ε ^ 2) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * ε ^ 2)
      refine (hz2.div hden (by positivity)).congr_deriv ?_; field_simp; ring
    refine (hcoeff.mul harg.exp).congr_deriv ?_; simp only [heatAdvectionPDF_def]; ring
  have hspace1 (t : ℝ) (ht : t ∈ Set.Ioi 0) (y : EuclideanSpace ℝ (Fin 1)) :
      HasFDerivAt (fun z ↦ heatAdvectionPDF x₀ a ε z t)
        ((-(y 0 - x₀ 0 - t * a 0) / (ε ^ 2 * t) * heatAdvectionPDF x₀ a ε y t) •
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) y :=
    hasFDerivAt_proj_zero (heatAdvectionPDF_spatial_deriv hε ht (y 0))
  have hspace2_fn (t : ℝ) (ht : t ∈ Set.Ioi 0) (z : EuclideanSpace ℝ (Fin 1)) :
      fderiv ℝ (fun w ↦ diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) z
        (EuclideanSpace.single 0 1) =
      -(z 0 - x₀ 0 - t * a 0) / (ε ^ 2 * t) * heatAdvectionPDF x₀ a ε z t := by
    have hfn : (fun w ↦ diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) =
        fun w ↦ (fun s ↦ (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
          Real.exp (-((s - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t))) (w 0) :=
      funext fun w ↦ by rw [hD00 w t, one_mul, heatAdvectionPDF_def]
    rw [hfn, fderiv_proj_zero_single (heatAdvectionPDF_spatial_deriv hε ht (z 0)),
      heatAdvectionPDF_def]
  have hspace2_deriv (t : ℝ) (ht : t ∈ Set.Ioi 0) (r : ℝ) :
      HasDerivAt (fun s ↦ -(s - x₀ 0 - t * a 0) / (ε ^ 2 * t) *
          ((Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
            Real.exp (-((s - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t))))
        ((-(1 / (ε ^ 2 * t)) + (r - x₀ 0 - t * a 0) ^ 2 / (ε ^ 2 * t) ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
            Real.exp (-((r - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t)))) r := by
    have ht_pos : 0 < t := ht
    have h1 : HasDerivAt (fun s ↦ -(s - x₀ 0 - t * a 0) / (ε ^ 2 * t))
        (-(1 : ℝ) / (ε ^ 2 * t)) r := by
      simpa using (((hasDerivAt_id r).sub_const _).sub_const _).neg.div_const (ε ^ 2 * t)
    refine (h1.mul (heatAdvectionPDF_spatial_deriv hε ht r)).congr_deriv ?_; field_simp
  have hfn_eq (t : ℝ) : (fun w ↦ diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) =
      fun w ↦ heatAdvectionPDF x₀ a ε w t :=
    funext fun w ↦ by rw [hD00 w t, one_mul]
  have hfn2_eq (t : ℝ) (ht : t ∈ Set.Ioi 0) :
      (fun z ↦ fderiv ℝ (fun w ↦ diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) z
        (EuclideanSpace.single 0 1)) =
      fun z ↦ -(z 0 - x₀ 0 - t * a 0) / (ε ^ 2 * t) * heatAdvectionPDF x₀ a ε z t :=
    funext (hspace2_fn t ht)
  refine ⟨fun y _ t ht ↦ (hdt y ht).differentiableAt, fun t ht y _ i ↦ ?_,
    fun t ht y _ i j ↦ ?_, fun t ht y _ i j ↦ ?_, fun y _ t ht ↦ ?_⟩
  · fin_cases i; exact (hspace1 t ht y).differentiableAt.mul_const (a 0)
  · fin_cases i; fin_cases j
    change DifferentiableAt ℝ (fun w ↦ diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) y
    rw [hfn_eq t]; exact (hspace1 t ht y).differentiableAt
  · fin_cases i; fin_cases j
    change DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦
      diffusionTensor B w t 0 0 * heatAdvectionPDF x₀ a ε w t) z (EuclideanSpace.single 0 1)) y
    rw [hfn2_eq t ht]; exact (hasFDerivAt_proj_zero (hspace2_deriv t ht (y 0))).differentiableAt
  · have ht_pos : 0 < t := ht
    rw [(hdt y ht).deriv, spatialDiv_def, Fin.sum_univ_one, fokkerPlanckRHS_def, Fin.sum_univ_one,
      Fin.sum_univ_one]
    have hadv : fderiv ℝ (fun z ↦ (heatAdvectionPDF x₀ a ε z t • a) 0) y
        (EuclideanSpace.single 0 1) =
        -(y 0 - x₀ 0 - t * a 0) * a 0 / (ε ^ 2 * t) * heatAdvectionPDF x₀ a ε y t := by
      rw [show (fun z ↦ (heatAdvectionPDF x₀ a ε z t • a) 0) =
        fun z ↦ heatAdvectionPDF x₀ a ε z t * a 0 from rfl,
        ((hspace1 t ht y).mul_const (a 0)).fderiv]
      simp only [smul_apply, smul_eq_mul, EuclideanSpace.coe_proj, EuclideanSpace.single,
        PiLp.ofLp_single, Pi.single_eq_same, mul_one]
      ring
    have hrhs : fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ diffusionTensor B w t 0 0 *
        heatAdvectionPDF x₀ a ε w t) z (EuclideanSpace.single 0 1)) y (EuclideanSpace.single 0 1) =
        (-(1 / (ε ^ 2 * t)) + (y 0 - x₀ 0 - t * a 0) ^ 2 / (ε ^ 2 * t) ^ 2) *
          heatAdvectionPDF x₀ a ε y t := by
      rw [hfn2_eq t ht]; exact fderiv_proj_zero_single (hspace2_deriv t ht (y 0))
    rw [hadv, hrhs]; field_simp; ring

private noncomputable def euclidFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_euclidFinOneEquiv :
    MeasurePreserving euclidFinOneEquiv (volume : Measure (EuclideanSpace ℝ (Fin 1))) volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma heatAdvectionPDF_eq_gaussianPDFReal (x₀ a : EuclideanSpace ℝ (Fin 1))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin 1)) :
    heatAdvectionPDF x₀ a ε y t = ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0)
      ⟨ε ^ 2 * t, by positivity⟩ (euclidFinOneEquiv y) := by
  simp only [heatAdvectionPDF_def, ProbabilityTheory.gaussianPDFReal, euclidFinOneEquiv,
    MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.funUnique_apply,
    Fin.default_eq_zero]
  change (Real.sqrt (2 * Real.pi * ε ^ 2 * t))⁻¹ *
      Real.exp (-((y 0 - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t)) =
    (Real.sqrt (2 * Real.pi * (ε ^ 2 * t)))⁻¹ *
      Real.exp (-((y 0 - (x₀ 0 + t * a 0)) ^ 2) / (2 * (ε ^ 2 * t)))
  have h1 : 2 * Real.pi * ε ^ 2 * t = 2 * Real.pi * (ε ^ 2 * t) := by ring
  have h2 : -((y 0 - x₀ 0 - t * a 0) ^ 2) / (2 * ε ^ 2 * t) =
      -((y 0 - (x₀ 0 + t * a 0)) ^ 2) / (2 * (ε ^ 2 * t)) := by
    congr 1; · congr 1; ring
    · ring
  rw [h1, h2]

/-- Total mass normalization: `∫ y, heatAdvectionPDF x₀ a ε y t = 1` for `ε > 0`, `t > 0`. -/
theorem integral_heatAdvectionPDF_eq_one (x₀ a : EuclideanSpace ℝ (Fin 1))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) : ∫ y, heatAdvectionPDF x₀ a ε y t = 1 := by
  let v : ℝ≥0 := ⟨ε ^ 2 * t, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos (pow_pos hε 2) ht).ne'
  calc ∫ y, heatAdvectionPDF x₀ a ε y t
      = ∫ y, ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v (euclidFinOneEquiv y) :=
        integral_congr_ae (Eventually.of_forall (heatAdvectionPDF_eq_gaussianPDFReal x₀ a hε ht))
    _ = ∫ r : ℝ, ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r :=
        measurePreserving_euclidFinOneEquiv.integral_comp'
          (g := ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v)
    _ = 1 := ProbabilityTheory.integral_gaussianPDFReal_eq_one (x₀ 0 + t * a 0) hv

/-- Exact mean of the 1D Gaussian heat-advection Fokker–Planck solution: `x₀ + t • a`. -/
theorem pdfMean_heatAdvectionPDF (x₀ a : EuclideanSpace ℝ (Fin 1))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    pdfMean univ (fun y ↦ heatAdvectionPDF x₀ a ε y t) = x₀ + t • a := by
  let v : ℝ≥0 := ⟨ε ^ 2 * t, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos (pow_pos hε 2) ht).ne'
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hvec (y : EuclideanSpace ℝ (Fin 1)) : y = (euclidFinOneEquiv y) • e₀ := by
    ext j; fin_cases j; simp [euclidFinOneEquiv, e₀]
  rw [pdfMean_def, setIntegral_univ]
  calc ∫ y, heatAdvectionPDF x₀ a ε y t • y
      = ∫ y, (ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v (euclidFinOneEquiv y) *
          euclidFinOneEquiv y) • e₀ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          change heatAdvectionPDF x₀ a ε y t • y = _
          rw [heatAdvectionPDF_eq_gaussianPDFReal x₀ a hε ht y]
          nth_rw 2 [hvec y]; rw [smul_smul])
    _ = ∫ r : ℝ, (ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r * r) • e₀ :=
        measurePreserving_euclidFinOneEquiv.integral_comp'
          (g := fun r : ℝ ↦ (ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r * r) • e₀)
    _ = (∫ r : ℝ, ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r • r) • e₀ :=
        integral_smul_const _ e₀
    _ = (∫ r : ℝ, r ∂ProbabilityTheory.gaussianReal (x₀ 0 + t * a 0) v) • e₀ := by
        rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv]
    _ = (x₀ 0 + t * a 0) • e₀ := by rw [ProbabilityTheory.integral_id_gaussianReal]
    _ = x₀ + t • a := by ext j; fin_cases j; simp [e₀]

/-- Exact covariance of the 1D Gaussian heat-advection Fokker–Planck solution: `(ε² t) • 1`. -/
theorem pdfCov_heatAdvectionPDF (x₀ a : EuclideanSpace ℝ (Fin 1))
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    pdfCov univ (fun y ↦ heatAdvectionPDF x₀ a ε y t) = (ε ^ 2 * t) • 1 := by
  let v : ℝ≥0 := ⟨ε ^ 2 * t, by positivity⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (mul_pos (pow_pos hε 2) ht).ne'
  have hmean := pdfMean_heatAdvectionPDF x₀ a hε ht
  ext i j; fin_cases i; fin_cases j
  rw [pdfCov_apply, setIntegral_univ, hmean]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  calc ∫ y, heatAdvectionPDF x₀ a ε y t * ((y 0 - (x₀ + t • a) 0) * (y 0 - (x₀ + t • a) 0))
      = ∫ y, ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v (euclidFinOneEquiv y) *
          (euclidFinOneEquiv y - (x₀ 0 + t * a 0)) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun y ↦ by
          change heatAdvectionPDF x₀ a ε y t * _ = _
          rw [heatAdvectionPDF_eq_gaussianPDFReal x₀ a hε ht y]
          simp only [euclidFinOneEquiv, MeasurableEquiv.trans_apply,
            MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          congr 1; ring)
    _ = ∫ r : ℝ, ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r *
          (r - (x₀ 0 + t * a 0)) ^ 2 :=
        measurePreserving_euclidFinOneEquiv.integral_comp'
          (g := fun r : ℝ ↦ ProbabilityTheory.gaussianPDFReal (x₀ 0 + t * a 0) v r *
            (r - (x₀ 0 + t * a 0)) ^ 2)
    _ = ∫ r : ℝ, (r - (x₀ 0 + t * a 0)) ^ 2 ∂ProbabilityTheory.gaussianReal (x₀ 0 + t * a 0) v := by
        simpa [smul_eq_mul] using
          (ProbabilityTheory.integral_gaussianReal_eq_integral_smul (μ := x₀ 0 + t * a 0) hv
            (f := fun r : ℝ ↦ (r - (x₀ 0 + t * a 0)) ^ 2)).symm
    _ = Var[fun r : ℝ ↦ r; ProbabilityTheory.gaussianReal (x₀ 0 + t * a 0) v] := by
        rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
          ProbabilityTheory.integral_id_gaussianReal]
    _ = ε ^ 2 * t := by rw [ProbabilityTheory.variance_fun_id_gaussianReal]; rfl

end HeatAdvectionWitness

end Papers.arxiv_2606_19681
